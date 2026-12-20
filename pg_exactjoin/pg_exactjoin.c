/*
 * pg_exactjoin.c
 *
 * Practical: certify a connected merge forest, then cost the remaining
 * core using native PostgreSQL dynamic programming. Exact: certify a
 * support-only logical model, not physical costs or execution latency.
 */

#include "postgres.h"

#include <math.h>

#include "access/table.h"
#include "access/tableam.h"
#include "catalog/pg_am_d.h"
#include "catalog/pg_operator_d.h"
#include "varatt.h"
#include "catalog/pg_statistic.h"
#include "storage/bufmgr.h"
#include "utils/acl.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"

#include "fmgr.h"
#include "miscadmin.h"
#include "nodes/pathnodes.h"
#include "optimizer/cost.h"
#include "optimizer/geqo.h"
#include "optimizer/joininfo.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "pgstat.h"
#include "portability/instr_time.h"
#include "utils/guc.h"
#include "utils/memutils.h"

#include "exactjoin.h"

PG_MODULE_MAGIC;

void _PG_init(void);

static join_search_hook_type prev_join_search_hook = NULL;

/* GUC parameters */
static bool exactjoin_enabled = true;
static int exactjoin_ec_topk = 1;
static int exactjoin_timeout_ms = 500;
static int exactjoin_min_rels = 3;
static bool exactjoin_log_stats = false;

#define MAX_RELS 128
/* Each EC has at least two members, so nnz <= 2 * sum(rank - 1). */
#define MAX_RANK_SUM 256

enum JoinMode
{
	MODE_PRACTICAL,
	MODE_EXACT,
	MODE_OFF
};

static int exactjoin_mode = MODE_PRACTICAL;
static int exactjoin_dp_core_limit = 11;
static int exactjoin_practical_timeout_ms = 5;
static int exactjoin_probe_guard = 1;
static bool exactjoin_interior_guard = false;
static bool exactjoin_filter_pilot = false;
static const struct config_enum_entry join_modes[] = {
	{"practical", MODE_PRACTICAL, false},
	{"exact", MODE_EXACT, false},
	{"research", MODE_EXACT, true},
	{"off", MODE_OFF, false},
	{NULL, 0, false}
};

enum EcMode
{
	EC_AUTO,
	EC_TIED,
	EC_CLIQUE
};

static int exactjoin_ec_mode = EC_AUTO;
static const struct config_enum_entry ec_modes[] = {
	{"auto", EC_AUTO, false},
	{"tied", EC_TIED, false},
	{"clique", EC_CLIQUE, false},
	{NULL, 0, false}
};

typedef struct
{
	int			n;
	int			m;			/* factor count passed to the selected solver */
	RelOptInfo *rels[MAX_RELS];
	double		bases[MAX_RELS];
	int32_t    *left;
	int32_t    *right;
	int32_t    *parent;
	uint8_t		pinned[MAX_RELS];
	int32_t		roots[MAX_RELS];
	uint32_t	core_size;		/* zero for a complete plan / pooled DAG */
	uint32_t	plans;
	uint32_t	joins;
	int32_t		engine;
	double		ms;
} JoinProblem;

typedef struct
{
	int			m;
	int			nnz;
	EquivalenceClass *classes[MAX_RANK_SUM];
	uint32_t	offsets[MAX_RANK_SUM + 1];
	uint32_t	members[2 * MAX_RANK_SUM];
} EcGraph;

static const char *
engine_name(int32_t engine_id)
{
	switch (engine_id)
	{
		case 1:  return "tree-bnb-quotient";
		case 2:  return "cyclic-wings";
		case 3:  return "bf-dense-cyclic";
		case 4:  return "cyclic-wings-bnb";
		case 5:  return "support-bnb-cyclic";
		case 6:  return "bf-dense-table";
		case 7:  return "uniform-clique";
		case 8:  return "weighted-twin";
		case 9:  return "mt-exact";
		case 10: return "tied-ec-ports";
		case 11: return "tied-ec-general";
		default: return "unknown";
	}
}

static RelOptInfo *
fallback_search(PlannerInfo *root, int levels_needed, List *initial_rels)
{
	if (prev_join_search_hook)
		return prev_join_search_hook(root, levels_needed, initial_rels);
	if (enable_geqo && levels_needed >= geqo_threshold)
	{
		if (exactjoin_log_stats && exactjoin_enabled)
			elog(NOTICE, "pg_exactjoin: delegate=geqo n=%d", levels_needed);
		return geqo(root, levels_needed, initial_rels);
	}
	return standard_join_search(root, levels_needed, initial_rels);
}

/* Only a single ungrouped search containing all base aliases. */
static bool
collect_bases(PlannerInfo *root, List *initial_rels, JoinProblem *p)
{
	ListCell   *lc;
	int			i = 0;

	if ((root->join_info_list && exactjoin_mode != MODE_PRACTICAL) ||
		root->hasLateralRTEs ||
		root->placeholder_list != NIL || root->join_rel_list != NIL ||
		root->join_rel_hash || root->join_rel_level ||
		list_length(initial_rels) != p->n ||
		bms_num_members(root->all_baserels) != p->n)
		return false;
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sj = lfirst_node(SpecialJoinInfo, lc);

		if (sj->jointype != JOIN_LEFT && sj->jointype != JOIN_SEMI)
			return false;
	}

	foreach(lc, initial_rels)
	{
		RelOptInfo *r = lfirst(lc);

		if (r->reloptkind != RELOPT_BASEREL || r->rtekind != RTE_RELATION ||
			root->simple_rte_array[r->relid]->inh || r->part_scheme ||
			r->lateral_relids || r->direct_lateral_relids || r->lateral_referencers ||
			(!root->join_info_list && (r->joininfo || r->nulling_relids)) ||
			IS_DUMMY_REL(r) || !isfinite(r->rows) ||
			r->rows < 1.0 || r->rows > 9007199254740991.0)
			return false;
		p->rels[i] = r;
		p->bases[i++] = r->rows;
	}
	foreach(lc, root->fkey_list)
	{
		ForeignKeyOptInfo *fk = lfirst(lc);

		if (fk->nkeys != 1 || fk->nmatched_ec != 1 || !fk->eclass[0] ||
			fk->nconst_ec || fk->nmatched_ri)
			return false;
	}
	return true;
}

/* Closure in the EC graph induced by the remaining unpinned aliases. */
static Relids
ec_component(PlannerInfo *root, Relids remaining, Index first)
{
	Relids		reached = bms_make_singleton(first);
	int			prev;

	do
	{
		ListCell   *lc;

		prev = bms_num_members(reached);
		foreach(lc, root->eq_classes)
		{
			EquivalenceClass *ec = lfirst_node(EquivalenceClass, lc);

			if (!ec->ec_has_const && bms_overlap(reached, ec->ec_relids))
			{
				reached = bms_add_members(reached, ec->ec_relids);
				reached = bms_int_members(reached, remaining);
			}
		}
	} while (bms_num_members(reached) != prev);
	return reached;
}

static bool
collect_ecs(PlannerInfo *root, const JoinProblem *p, EcGraph *g, Relids region)
{
	ListCell   *lc;

	foreach(lc, root->eq_classes)
	{
		EquivalenceClass *ec = lfirst(lc);
		ListCell   *mc;
		Relids		seen = NULL;
		int			rank;

		/* Even a multi-alias constant EC is a set of local restrictions. */
		if (ec->ec_has_const)
			continue;
		if (ec->ec_broken || ec->ec_merged || ec->ec_has_volatile)
			return false;
		rank = bms_num_members(region ? bms_intersect(ec->ec_relids, region) : ec->ec_relids);
		if (rank < 2 && (region || list_length(ec->ec_members) < 2))
			continue;
		if (rank < 2 || g->nnz - g->m + rank - 1 > MAX_RANK_SUM)
			return false;
		foreach(mc, ec->ec_members)
		{
			EquivalenceMember *em = lfirst(mc);
			Var		   *var;
			int			rti;

			if (em->em_is_child || !IsA(em->em_expr, Var) ||
				em->em_datatype != INT4OID ||
				!bms_get_singleton_member(em->em_relids, &rti) ||
				bms_is_member(rti, seen))
				return false;
			var = (Var *) em->em_expr;
			if (var->varno != rti || var->varattno <= 0 ||
				var->varlevelsup || var->varnullingrels)
				return false;
			seen = bms_add_member(seen, rti);
		}
		if (!bms_equal(seen, ec->ec_relids))
			return false;
		for (int i = 0; i < p->n; i++)
			if (bms_is_member(p->rels[i]->relid, seen))
				g->members[g->nnz++] = i;
		if (g->nnz - (int) g->offsets[g->m] != rank)
			return false;
		g->classes[g->m++] = ec;
		g->offsets[g->m] = g->nnz;
	}

	/* The rank equation alone does not exclude a cycle plus an isolate. */
	return region || bms_equal(root->all_baserels,
							   ec_component(root, root->all_baserels, p->rels[0]->relid));
}

/* PG17's calc_joinrel_size_estimate is static and rounds the product. For
 * the guarded single-column fragment, recover its factor BEFORE clamp_row_est:
 * an FK consumes its matching EC clause, otherwise use join selectivity. */
static bool
pair_factor(PlannerInfo *root, EquivalenceClass *ec, RelOptInfo *a,
			RelOptInfo *b, double *factor)
{
	SpecialJoinInfo info;
	List	   *quals;
	ListCell   *lc;

	init_dummy_sjinfo(&info, a->relids, b->relids);
	quals = generate_join_implied_equalities_for_ecs(root, list_make1(ec),
													bms_union(a->relids, b->relids),
													a->relids, b);
	if (list_length(quals) != 1 || linitial_node(RestrictInfo, quals)->parent_ec != ec)
		return false;
	foreach(lc, root->fkey_list)
	{
		ForeignKeyOptInfo *fk = lfirst(lc);

		if (fk->eclass[0] == ec &&
			((fk->con_relid == a->relid && fk->ref_relid == b->relid) ||
			 (fk->con_relid == b->relid && fk->ref_relid == a->relid)))
		{
			double		tuples = root->simple_rel_array[fk->ref_relid]->tuples;

			if (!isfinite(tuples) || tuples < 0.0)
				return false;
			*factor = 1.0 / Max(tuples, 1.0);
			return true;
		}
	}
	*factor = clauselist_selectivity(root, quals, 0, JOIN_INNER, &info);
	return isfinite(*factor) && *factor >= 0.0 && *factor <= 1.0;
}

static int
compare_factor(const void *x, const void *y)
{
	double		a = *(const double *) x;
	double		b = *(const double *) y;

	return (a > b) - (a < b);
}

/* Equal row counts alone say nothing about indexes or required outputs.
 * Allow swaps only between unfiltered copies used solely for a join key. */
static AttrNumber
interchangeable_key(PlannerInfo *root, RelOptInfo *r)
{
	Var		   *key;

	if (r->fdwroutine || root->simple_rte_array[r->relid]->tablesample ||
		r->baserestrictinfo != NIL || list_length(r->reltarget->exprs) != 1 ||
		!IsA(linitial(r->reltarget->exprs), Var) ||
		bms_num_members(r->eclass_indexes) != 1)
		return InvalidAttrNumber;
	key = linitial_node(Var, r->reltarget->exprs);
	if (key->varno != r->relid || key->varattno <= 0 ||
		key->varattno < r->min_attr || key->varattno > r->max_attr ||
		bms_is_member(0, r->attr_needed[key->varattno - r->min_attr]))
		return InvalidAttrNumber;
	return key->varattno;
}

static void
physical_colors(PlannerInfo *root, const JoinProblem *p, uint32_t *colors)
{
	for (int i = 0; i < p->n; i++)
	{
		RelOptInfo *r = p->rels[i];
		AttrNumber	key = interchangeable_key(root, r);

		colors[i] = i;
		if (key == InvalidAttrNumber)
			continue;
		for (int j = 0; j < i; j++)
		{
			RelOptInfo *other = p->rels[j];

			if (root->simple_rte_array[r->relid]->relid ==
				root->simple_rte_array[other->relid]->relid &&
				bms_equal(r->eclass_indexes, other->eclass_indexes) &&
				key == interchangeable_key(root, other))
			{
				colors[i] = colors[j];
				break;
			}
		}
	}
}

/* Protect every alias of an interesting EC, not just its first Var. */
static void
pin_pathkeys(PlannerInfo *root, JoinProblem *p)
{
	List	   *orders[] = {root->query_pathkeys, root->sort_pathkeys,
		root->group_pathkeys, root->distinct_pathkeys, root->window_pathkeys,
		root->setop_pathkeys};
	Relids		needed = NULL;

	for (int i = 0; i < lengthof(orders); i++)
	{
		ListCell   *lc;

		foreach(lc, orders[i])
		{
			PathKey    *key = lfirst_node(PathKey, lc);

			needed = bms_add_members(needed, key->pk_eclass->ec_relids);
		}
	}
	for (int i = 0; i < p->n; i++)
		p->pinned[i] = bms_is_member(p->rels[i]->relid, needed);
}

/* PG17 stores nulling RTIs in clause_relids, and can enlarge required_relids
 * or clone ON quals to delay them to a particular outer join. */
static bool
has_outer_qual(PlannerInfo *root, List *quals)
{
	ListCell   *lc;

	foreach(lc, quals)
	{
		RestrictInfo *ri = lfirst_node(RestrictInfo, lc);

		if (!ri->is_pushed_down || ri->has_clone || ri->is_clone ||
			ri->outer_relids || ri->incompatible_relids ||
			!bms_equal(ri->required_relids, ri->clause_relids) ||
			bms_overlap(ri->clause_relids, root->outer_join_rels))
			return true;
	}
	return false;
}

static bool
straddles(Relids relids, Relids side)
{
	return bms_overlap(relids, side) && !bms_is_subset(relids, side);
}

/* Keep both minimum sides and the complete syntactic RHS as singleton DP
 * items. In particular no reduction can match a SEMI unique-ification or
 * even pass the first min_righthand overlap test in PG17 join_is_legal. */
static void
pin_conflicts(PlannerInfo *root, JoinProblem *p)
{
	Relids		blocked = NULL;
	ListCell   *lc;

	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sj = lfirst_node(SpecialJoinInfo, lc);
		ListCell   *ec_cell;

		blocked = bms_add_members(blocked, sj->min_lefthand);
		blocked = bms_add_members(blocked, sj->min_righthand);
		blocked = bms_add_members(blocked, sj->syn_righthand);
		foreach(ec_cell, root->eq_classes)
		{
			EquivalenceClass *ec = lfirst_node(EquivalenceClass, ec_cell);

			if (straddles(ec->ec_relids, sj->syn_lefthand) ||
				straddles(ec->ec_relids, sj->syn_righthand))
				blocked = bms_add_members(blocked, ec->ec_relids);
		}
	}
	foreach(lc, root->eq_classes)
	{
		EquivalenceClass *ec = lfirst_node(EquivalenceClass, lc);

		if (bms_overlap(ec->ec_relids, root->outer_join_rels) ||
			has_outer_qual(root, ec->ec_sources))
			blocked = bms_add_members(blocked, ec->ec_relids);
	}
	for (int i = 0; i < p->n; i++)
	{
		RelOptInfo *r = p->rels[i];

		/* Residual join quals are attached to every required base. */
		if (r->nulling_relids || r->joininfo || bms_is_member(r->relid, blocked) ||
			has_outer_qual(root, r->baserestrictinfo))
			p->pinned[i] = 1;
	}
}

static int
reduce_core(JoinProblem *p, const EcGraph *g, const double *factors, int target)
{
	instr_time	start;
	instr_time	elapsed;
	int			rc;

	INSTR_TIME_SET_CURRENT(start);
	rc = exactjoin_preprocess_ec(p->n, g->m, g->nnz, g->offsets, g->members,
								 p->bases, factors, p->pinned, target,
								 p->left, p->right, p->roots, &p->core_size);
	INSTR_TIME_SET_CURRENT(elapsed);
	INSTR_TIME_SUBTRACT(elapsed, start);
	if (exactjoin_log_stats)
		elog(NOTICE, "pg_exactjoin: preprocess n=%d core=%u rc=%d preprocess_ms=%.3f",
			 p->n, p->core_size, rc, INSTR_TIME_GET_MILLISEC(elapsed));
	if (rc == 0)
	{
		if (p->core_size < target || p->core_size > p->n)
			return -1;
		p->joins = p->n - p->core_size;
		for (uint32_t i = 0; i < p->joins; i++)
			p->parent[i] = p->n + i;
	}
	return rc;
}

static double *
sample_factors(PlannerInfo *root, const JoinProblem *p, const EcGraph *g)
{
	double	   *factors = palloc_array(double, g->m);
	double	   *samples = palloc_array(double, p->n * (p->n - 1) / 2);

	for (int j = 0; j < g->m; j++)
	{
		int			count = 0;
		int			end = g->offsets[j + 1];

		for (int x = g->offsets[j]; x < end; x++)
		{
			RelOptInfo *a = p->rels[g->members[x]];

			CHECK_FOR_INTERRUPTS();
			for (int y = x + 1; y < end; y++)
			{
				RelOptInfo *b = p->rels[g->members[y]];

				if (!pair_factor(root, g->classes[j], a, b, &samples[count++]))
					return NULL;
			}
		}
		qsort(samples, count, sizeof(double), compare_factor);
		factors[j] = samples[(count - 1) / 2];
	}
	return factors;
}

static int
solve_tied(PlannerInfo *root, JoinProblem *p, const EcGraph *g)
{
	bool		practical = exactjoin_mode == MODE_PRACTICAL;
	/* Pooling extra splits can make PG prefer a badly underestimated
	 * parameterized loop. K > 1 is an explicit research-only policy. */
	int			k = practical ? 1 : exactjoin_ec_topk;
	int			timeout = practical ? exactjoin_practical_timeout_ms : exactjoin_timeout_ms;
	double	   *factors = sample_factors(root, p, g);
	uint32_t	colors[MAX_RELS];

	if (!factors)
		return -1;
	p->m = g->m;
	if (practical && g->nnz - g->m == p->n - 1)
	{
		int			rc = reduce_core(p, g, factors, exactjoin_dp_core_limit);

		if (rc != 0 || p->core_size <= exactjoin_dp_core_limit)
			return rc;
		/* No replay yet. Discard the partial reduction and solve the original
		 * EC problem, avoiding a second rounding of the contracted weights. */
		p->core_size = 0;
	}
	if (k > 1)
		physical_colors(root, p, colors);
	return exactjoin_solve_ec_topk(p->n, g->m, g->nnz, g->offsets, g->members,
								   p->bases, factors, 1.0, timeout,
								   p->left, p->right, &p->ms, &p->engine, NULL,
								   k, k > 1 ? colors : NULL,
								   p->parent, &p->plans, &p->joins);
}

/* Original pairwise model: one rounded PG probe per primal edge. */
static int
solve_clique(PlannerInfo *root, JoinProblem *p)
{
	int			max_edges = p->n * (p->n - 1) / 2;
	uint32_t   *u = palloc_array(uint32_t, max_edges);
	uint32_t   *v = palloc_array(uint32_t, max_edges);
	double	   *sels = palloc_array(double, max_edges);
	int			m = 0;

	for (int i = 0; i < p->n; i++)
	{
		for (int j = i + 1; j < p->n; j++)
		{
			RelOptInfo *pair;

			if (!have_relevant_joinclause(root, p->rels[i], p->rels[j]))
				continue;
			root->join_rel_list = NIL;
			root->join_rel_hash = NULL;
			pair = make_join_rel(root, p->rels[i], p->rels[j]);
			if (!pair || !isfinite(pair->rows) || pair->rows < 1.0)
				return -1;
			u[m] = i;
			v[m] = j;
			sels[m++] = pair->rows / (p->bases[i] * p->bases[j]);
		}
	}
	p->m = m;
	p->plans = 1;
	p->joins = p->n - 1;
	for (int i = 0; i < p->n - 1; i++)
		p->parent[i] = p->n + i;
	return exactjoin_solve_factorized(p->n, m, u, v, p->bases, sels, 1.0,
									 exactjoin_timeout_ms, p->left, p->right,
									 &p->ms, &p->engine);
}

/* The certificate is local to one induced inner component. Translate its
 * postorder into the common forest; never ask Rust to order special joins. */
static int
reduce_wings(PlannerInfo *root, JoinProblem *p, EcGraph *g)
{
	Relids		remaining = NULL;

	for (int i = 0; i < p->n; i++)
	{
		if (p->pinned[i])
			p->roots[p->core_size++] = i;
		else
			remaining = bms_add_member(remaining, p->rels[i]->relid);
	}
	if (p->core_size >= exactjoin_dp_core_limit)
		return 1;
	while (remaining)
	{
		int			need = p->n - (int) p->joins - exactjoin_dp_core_limit;
		int			first = bms_next_member(remaining, -1);
		Relids		region = ec_component(root, remaining, first);
		JoinProblem wing = {0};
		int32_t		ids[2 * MAX_RELS];
		double	   *factors;

		remaining = bms_del_members(remaining, region);
		for (int i = 0; i < p->n; i++)
		{
			if (!bms_is_member(p->rels[i]->relid, region))
				continue;
			ids[wing.n] = i;
			wing.rels[wing.n] = p->rels[i];
			wing.bases[wing.n++] = p->bases[i];
		}
		g->m = g->nnz = 0;
		if (need <= 0 || wing.n < 2 || !collect_ecs(root, &wing, g, region) ||
			g->nnz - g->m != wing.n - 1)
		{
			for (int i = 0; i < wing.n; i++)
				p->roots[p->core_size++] = ids[i];
			continue;
		}
		factors = sample_factors(root, &wing, g);
		wing.left = p->left + p->joins;
		wing.right = p->right + p->joins;
		wing.parent = p->parent + p->joins;
		if (!factors || reduce_core(&wing, g, factors, Max(1, wing.n - need)) != 0)
			return -1;
		for (uint32_t j = 0; j < wing.joins; j++)
		{
			int			next = wing.n + j;

			if (wing.left[j] < 0 || wing.left[j] >= next ||
				wing.right[j] < 0 || wing.right[j] >= next)
				return -1;
			wing.left[j] = ids[wing.left[j]];
			wing.right[j] = ids[wing.right[j]];
			ids[next] = p->n + p->joins++;
			wing.parent[j] = ids[next];
		}
		for (uint32_t j = 0; j < wing.core_size; j++)
		{
			int			id = wing.roots[j];

			if (id < 0 || id >= wing.n + (int) wing.joins)
				return -1;
			p->roots[p->core_size++] = ids[id];
		}
	}
	return p->core_size <= exactjoin_dp_core_limit ? 0 : 1;
}

static int
choose_plan(PlannerInfo *root, JoinProblem *p, MemoryContext output)
{
	bool		mixed = root->join_info_list != NIL;
	bool		practical = exactjoin_mode == MODE_PRACTICAL;
	EcGraph    *g = palloc0(sizeof(EcGraph));
	int			lambda;
	bool		tied;
	int			capacity;
	int			rc;

	if (!mixed && !collect_ecs(root, p, g, NULL))
		return -1;
	if (practical)
	{
		pin_pathkeys(root, p);
		if (mixed)
			pin_conflicts(root, p);
		if (p->n <= exactjoin_dp_core_limit)
		{
			p->core_size = p->n;
			return 0;
		}
	}
	/* Outputs must survive deletion of the probe context. */
	lambda = g->nnz - g->m - p->n + 1;
	tied = practical || exactjoin_ec_mode == EC_TIED ||
		(exactjoin_ec_mode == EC_AUTO && lambda == 0);
	capacity = (tied && !practical ? exactjoin_ec_topk : 1) * (p->n - 1);
	p->left = MemoryContextAlloc(output, sizeof(int32_t) * capacity);
	p->right = MemoryContextAlloc(output, sizeof(int32_t) * capacity);
	p->parent = MemoryContextAlloc(output, sizeof(int32_t) * capacity);
	if (mixed)
		return reduce_wings(root, p, g);
	if (!tied)
		rc = solve_clique(root, p);
	else if (lambda == 0 || p->n <= 20)
		rc = solve_tied(root, p, g);
	else
		rc = -1;
	if (exactjoin_log_stats && !p->core_size)
		elog(NOTICE, "pg_exactjoin: n=%d m=%d rc=%d engine=%s solve_ms=%.3f ecs=%d lambda=%d",
			 p->n, p->m, rc, engine_name(p->engine), p->ms, g->m, lambda);
	return rc;
}

/* collect_bases requires the join cache and join_rel_level to be empty. */
static int
probe_and_solve(PlannerInfo *root, JoinProblem *p)
{
	MemoryContext probe = AllocSetContextCreate(CurrentMemoryContext,
											  "ExactJoinProbe", ALLOCSET_DEFAULT_SIZES);
	MemoryContext old = MemoryContextSwitchTo(probe);
	int			savecur = root->join_cur_level;
	int			rc = -1;

	PG_TRY();
	{
		root->join_cur_level = 0;
		rc = choose_plan(root, p, old);
	}
	PG_FINALLY();
	{
		root->join_rel_list = NIL;
		root->join_rel_hash = NULL;
		root->join_cur_level = savecur;
		MemoryContextSwitchTo(old);
		MemoryContextDelete(probe);
	}
	PG_END_TRY();
	return rc;
}

/* join_rel_level counts level-one items, not base RTIs. A forest support
 * is contained in one item, so it cannot collide with any DP union of two
 * or more items. Keep its finalized native paths and the planner cache. */
static RelOptInfo *
core_search(PlannerInfo *root, const JoinProblem *p, RelOptInfo **nodes)
{
	List	   *saved = root->initial_rels;
	List	   *core = NIL;
	Relids		seen = NULL;
	RelOptInfo *result;

	for (uint32_t i = 0; i < p->core_size; i++)
	{
		int			id = p->roots[i];

		if (id < 0 || id >= p->n + p->joins || bms_overlap(seen, nodes[id]->relids))
			return NULL;
		seen = bms_add_members(seen, nodes[id]->relids);
		core = lappend(core, nodes[id]);
	}
	if (!bms_equal(seen, root->all_baserels))
		return NULL;
	root->initial_rels = core;
	result = standard_join_search(root, p->core_size, core);
	root->initial_rels = saved;
	return result;
}

/* Pool all splits for a support before finalizing paths. No parent ever
 * sees a child whose pathlist can still be pruned by make_join_rel. */
static RelOptInfo *
replay(PlannerInfo *root, const JoinProblem *p)
{
	int			n = p->n;
	RelOptInfo **nodes = palloc_array(RelOptInfo *, n + p->joins);
	int			next = n;
	RelOptInfo *group = NULL;

	if (root->join_rel_list != NIL || root->join_rel_hash || root->join_rel_level)
		return NULL;
	for (int i = 0; i < n; i++)
		nodes[i] = p->rels[i];
	for (uint32_t k = 0; k < p->joins; k++)
	{
		int			l = p->left[k];
		int			r = p->right[k];
		RelOptInfo *join;

		CHECK_FOR_INTERRUPTS();
		if (p->parent[k] != next || l < 0 || l >= next || r < 0 || r >= next ||
			(p->core_size && ((l < n && p->pinned[l]) || (r < n && p->pinned[r]))) ||
			bms_overlap(nodes[l]->relids, nodes[r]->relids) ||
			!have_relevant_joinclause(root, nodes[l], nodes[r]))
			return NULL;
		join = make_join_rel(root, nodes[l], nodes[r]);
		if (!join || IS_DUMMY_REL(join) || (group && group != join) ||
			bms_overlap(join->relids, root->outer_join_rels))
			return NULL;
		group = join;
		if (k + 1 == p->joins || p->parent[k + 1] != next)
		{
			if (!join->pathlist)
				return NULL;
			generate_useful_gather_paths(root, join, false);
			set_cheapest(join);
			nodes[next++] = join;
			group = NULL;
		}
	}
	if (list_length(root->join_rel_list) != next - n)
		return NULL;
	if (p->core_size)
		return core_search(root, p, nodes);
	if (!bms_equal(nodes[next - 1]->relids, root->all_baserels))
		return NULL;
	if (exactjoin_log_stats)
		elog(NOTICE, "pg_exactjoin: plans=%u replay_joins=%u supports=%d",
			 p->plans, p->joins, next - n);
	return nodes[next - 1];
}

/* One changed filtered base at a time; never compound overlapping shocks. */
static double
probe_factor(PlannerInfo *root, Relids outer)
{
	double		factor = 1.0;
	int			rti = -1;

	while ((rti = bms_next_member(outer, rti)) >= 0)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];
		PgStat_StatTabEntry *stats;

		if (!rel->baserestrictinfo || rel->fdwroutine)
			continue;
		stats = pgstat_fetch_stat_tabentry(root->simple_rte_array[rti]->relid);
		if (stats && stats->mod_since_analyze > 0)
		{
			double		scale = exactjoin_probe_factor(rel->rows, rel->tuples,
													 stats->mod_since_analyze,
													 exactjoin_probe_guard);

			factor = Max(factor, scale);
		}
	}
	return factor;
}

typedef struct
{
	Cost		loop;
	Cost		hash;
	int			batches;
} ProbeCosts;

/* Cost only the change in repeat count. PG17 costsize reads the Path
 * prefix of the shared input. Neither stressed path escapes this call. */
static ProbeCosts
probe_costs(PlannerInfo *root, double factor, NestPath *incumbent, HashPath *candidate,
			JoinPathExtraData *loop_extra, JoinPathExtraData *hash_extra)
{
	NestPath	loop = *incumbent;
	HashPath	hash = *candidate;
	Path		input = *loop.jpath.outerjoinpath;
	JoinCostWorkspace costs;

	input.rows = clamp_row_est(input.rows * factor);
	loop.jpath.outerjoinpath = &input;
	initial_cost_nestloop(root, &costs, JOIN_INNER, &input, loop.jpath.innerjoinpath,
						  loop_extra);
	final_cost_nestloop(root, &loop, &costs, loop_extra);
	hash.jpath.innerjoinpath = &input;
	initial_cost_hashjoin(root, &costs, JOIN_INNER, hash.path_hashclauses,
						  hash.jpath.outerjoinpath, &input, hash_extra, false);
	final_cost_hashjoin(root, &hash, &costs, hash_extra);
	return (ProbeCosts) {loop.jpath.path.total_cost, hash.jpath.path.total_cost,
		hash.num_batches};
}

/* Opt-in SELECT-only experiment. Never evaluate arbitrary SQL expressions
 * in the planner: inspect only whitelisted slots on locally readable heaps.
 * Refuse partial counts, non-heap AMs, RLS and security barriers. */
static bool
pilot_eligible(PlannerInfo *root)
{
	Query	   *q = root->parse;

	return !root->join_info_list && !root->tuple_fraction && !root->query_pathkeys &&
		q->commandType == CMD_SELECT && !q->hasModifyingCTE && !q->rowMarks &&
		!q->hasRowSecurity && !q->limitCount && !q->limitOffset && ActiveSnapshotSet();
}

/* A hot MCV alone says nothing about which key a selective predicate
 * chooses. Accept a byte-identical built-in text equality on the most
 * frequent referenced key as positive evidence. Never detoast user data. */
typedef struct
{
	AttrNumber	key;
	int32		value;
	AttrNumber	column;
	text	   *literal;
} HotKey;

static bool
bind_hot_key(RelOptInfo *rel, HotKey *hot)
{
	RestrictInfo *ri;
	OpExpr	   *op;
	Var		   *var;
	Const	   *arg;

	if (list_length(rel->baserestrictinfo) != 1)
		return false;
	ri = linitial_node(RestrictInfo, rel->baserestrictinfo);
	if (ri->security_level || !IsA(ri->clause, OpExpr))
		return false;
	op = (OpExpr *) ri->clause;
	if (op->opno != TextEqualOperator || list_length(op->args) != 2 ||
		!IsA(linitial(op->args), Var) || !IsA(lsecond(op->args), Const))
		return false;
	var = linitial_node(Var, op->args);
	arg = lsecond_node(Const, op->args);
	if (var->varno != rel->relid || var->varlevelsup || var->varattno <= 0 ||
		var->vartype != TEXTOID || arg->consttype != TEXTOID || arg->constisnull)
		return false;
	hot->column = var->varattno;
	hot->literal = (text *) DatumGetPointer(arg->constvalue);
	return !VARATT_IS_EXTERNAL(hot->literal) && !VARATT_IS_COMPRESSED(hot->literal);
}

static bool
hot_match(TupleTableSlot *slot, const HotKey *hot)
{
	bool		isnull;
	Datum		key = slot_getattr(slot, hot->key, &isnull);
	text	   *value;

	if (isnull || DatumGetInt32(key) != hot->value)
		return false;
	value = (text *) DatumGetPointer(slot_getattr(slot, hot->column, &isnull));
	return !isnull && !VARATT_IS_EXTERNAL(value) && !VARATT_IS_COMPRESSED(value) &&
		VARSIZE_ANY_EXHDR(value) == VARSIZE_ANY_EXHDR(hot->literal) &&
		memcmp(VARDATA_ANY(value), VARDATA_ANY(hot->literal), VARSIZE_ANY_EXHDR(value)) == 0;
}

/* Return -1 on abstention. Absolute limits: two small scans per search,
 * 32 heap pages and at most 4097 visible tuples inspected per scan. */
static int
count_filter(PlannerInfo *root, RelOptInfo *rel, int *budget, HotKey *hot)
{
	RangeTblEntry *rte = root->simple_rte_array[rel->relid];
	Relation	heap;
	TableScanDesc scan;
	TupleTableSlot *slot;
	AttrNumber	cols[4];
	ListCell   *lc;
	int			n = 0;
	int			seen = 0;
	int			hits = 0;

	if (!*budget || !rel->baserestrictinfo || rel->tuples > 4096 ||
		rel->rows > rel->tuples / 4 || rte->relkind != RELKIND_RELATION ||
		rte->tablesample || rte->securityQuals || rel->fdwroutine)
		return -1;
	if (hot && !bind_hot_key(rel, hot))
		return -1;
	foreach(lc, hot ? NIL : rel->baserestrictinfo)
	{
		RestrictInfo *ri = lfirst_node(RestrictInfo, lc);
		Var		   *var;

		if (n == lengthof(cols) || ri->security_level || !IsA(ri->clause, Var))
			return -1;
		var = (Var *) ri->clause;
		if (var->varno != rel->relid || var->varlevelsup || var->varattno <= 0 ||
			var->vartype != BOOLOID || var->varnullingrels)
			return -1;
		cols[n++] = var->varattno;
	}
	/* A change counter only schedules a read; it can never authorize a swap. */
	if (n == 1)
	{
		PgStat_StatTabEntry *stats = pgstat_track_counts ?
			pgstat_fetch_stat_tabentry(rte->relid) : NULL;

		if (!stats || stats->mod_since_analyze == 0)
			return -1;
	}
	if (pg_class_aclcheck(rte->relid, GetUserId(), ACL_SELECT) != ACLCHECK_OK)
		return -1;
	heap = table_open(rte->relid, NoLock); /* planner already holds AccessShareLock */
	if (heap->rd_rel->relam != HEAP_TABLE_AM_OID || heap->rd_rel->relrowsecurity ||
		RelationGetNumberOfBlocks(heap) > 32)
	{
		table_close(heap, NoLock);
		return -1;
	}
	(*budget)--;
	slot = table_slot_create(heap, NULL);
	scan = table_beginscan(heap, GetActiveSnapshot(), 0, NULL);
	while (table_scan_getnextslot(scan, ForwardScanDirection, slot))
	{
		int			i;

		if (++seen > 4096)
		{
			hits = -1;
			break;
		}
		if (hot)
		{
			hits += hot_match(slot, hot);
			continue;
		}
		for (i = 0; i < n; i++)
		{
			bool		isnull;
			Datum		value = slot_getattr(slot, cols[i], &isnull);

			if (isnull || !DatumGetBool(value))
				break;
		}
		hits += i == n;
	}
	table_endscan(scan);
	ExecDropSingleTupleTableSlot(slot);
	table_close(heap, NoLock);
	if (exactjoin_log_stats)
		elog(NOTICE, "pg_exactjoin: filter_rti=%u estimated=%.0f seen=%d hits=%d hot=%d",
			 rel->relid, rel->rows, seen, hits, hot != NULL);
	return hits;
}

/* Stage B: leave base access costs and parameterized estimates alone.
 * For projection-free filters, correct the row stream seen by the first
 * DP join. No path is added, reordered or pruned by this update. */
static void
pilot_before_dp(PlannerInfo *root, const JoinProblem *p)
{
	int			budget = 2;

	for (int i = 0; i < p->n && budget; i++)
	{
		RelOptInfo *rel = p->rels[i];
		ListCell   *lc;
		int			hits;

		if (rel->partial_pathlist || rel->reltarget->cost.per_tuple != 0 ||
			rel->cheapest_total_path->pathtype != T_SeqScan)
			continue;
		hits = count_filter(root, rel, &budget, NULL);
		/* Heap-page growth alone can move rel->tuples and its FK denominator.
		 * Do not turn small density or rounding differences into a new plan. */
		if (hits < 0 || (hits < 2.0 * rel->rows && rel->rows < 2.0 * hits))
			continue;
		rel->rows = clamp_row_est(hits);
		foreach(lc, rel->pathlist)
		{
			Path	   *path = lfirst(lc);

			if (!path->param_info)
				path->rows = rel->rows;
		}
	}
}

/* One selective dimension can expose a hot FK bucket. Use
 * the largest MCV mass divided by the uniform predicted selected mass.
 * Require a dimension witness before passing this scenario to the guard. */
static double
fk_exposure(PlannerInfo *root, Relids outer, int *budget)
{
	ListCell   *lc;
	double		factor = 1.0;

	foreach(lc, root->fkey_list)
	{
		ForeignKeyOptInfo *fk = lfirst(lc);
		RelOptInfo *dim = root->simple_rel_array[fk->ref_relid];
		RangeTblEntry *fact = root->simple_rte_array[fk->con_relid];
		HeapTuple	tuple;
		AttStatsSlot slot;

		if (!bms_is_member(fk->ref_relid, outer) || !bms_is_member(fk->con_relid, outer) ||
			!dim->baserestrictinfo || dim->rows != 1 || fact->securityQuals ||
			fk->conpfeqop[0] != Int4EqualOperator || fact->tablesample ||
			pg_class_aclcheck(fact->relid, GetUserId(), ACL_SELECT) != ACLCHECK_OK)
			continue;
		tuple = SearchSysCache3(STATRELATTINH, ObjectIdGetDatum(fact->relid),
								Int16GetDatum(fk->conkey[0]), BoolGetDatum(false));
		if (!HeapTupleIsValid(tuple))
			continue;
		if (get_attstatsslot(&slot, tuple, STATISTIC_KIND_MCV, Int4EqualOperator,
							 ATTSTATSSLOT_NUMBERS | ATTSTATSSLOT_VALUES))
		{
			if (slot.valuetype == INT4OID && slot.nvalues && slot.nnumbers &&
				slot.numbers[0] * dim->tuples >= 4.0)
			{
				HotKey		hot = {.key = fk->confkey[0], .value = DatumGetInt32(slot.values[0])};

				if (count_filter(root, dim, budget, &hot) == 1)
					factor = Max(factor, slot.numbers[0] * dim->tuples);
			}
			free_attstatsslot(&slot);
		}
		ReleaseSysCache(tuple);
	}
	return factor;
}

/* Legacy root-only policy and Wave 13 both cost the very same PG split. */
static Path *
price_loop(PlannerInfo *root, Path *chosen, double factor, bool directional)
{
	RelOptInfo *join = chosen->parent;
	Path	   *outer;
	Path	   *index;
	Path	   *scan;
	NestPath   *loop;
	HashPath   *hash;
	ProbeCosts	low;
	ProbeCosts	high;
	SpecialJoinInfo info;
	SpecialJoinInfo reverse;
	JoinPathExtraData extra = {0};
	JoinPathExtraData hash_extra = {0};
	JoinCostWorkspace costs;
	RestrictInfo *clause;
	bool		swap;

	if (factor <= 1.0 || !IsA(chosen, NestPath) || chosen->param_info || chosen->pathkeys)
		return chosen;
	loop = (NestPath *) chosen;
	outer = loop->jpath.outerjoinpath;
	index = loop->jpath.innerjoinpath;
	if (loop->jpath.jointype != JOIN_INNER || outer->param_info ||
		!IsA(index, IndexPath) || index->pathtype != T_IndexScan ||
		!index->param_info || index->parent->reloptkind != RELOPT_BASEREL)
		return chosen;
	scan = index->parent->cheapest_total_path;
	if (scan->param_info || scan->pathtype != T_SeqScan)
		return chosen;

	/* NestPath may have removed the very clause used by its index. Query
	 * the existing joinrel for the full split quals, without adding paths. */
	init_dummy_sjinfo(&info, outer->parent->relids, scan->parent->relids);
	extra.sjinfo = &info;
	if (build_join_rel(root, join->relids, outer->parent, scan->parent,
					   &info, NIL, &extra.restrictlist) != join ||
		list_length(extra.restrictlist) != 1)
		return chosen;
	clause = linitial_node(RestrictInfo, extra.restrictlist);
	if (!clause->can_join || !OidIsValid(clause->hashjoinoperator) ||
		!((bms_is_subset(clause->left_relids, outer->parent->relids) &&
		   bms_is_subset(clause->right_relids, scan->parent->relids)) ||
		  (bms_is_subset(clause->right_relids, outer->parent->relids) &&
		   bms_is_subset(clause->left_relids, scan->parent->relids))))
		return chosen;

	extra.inner_unique = loop->jpath.inner_unique;
	if (extra.inner_unique)
		compute_semi_anti_join_factors(root, join, outer->parent, scan->parent,
									   JOIN_INNER, &info, extra.restrictlist,
									   &extra.semifactors);

	/* Reverse the inputs: uniqueness on the indexed side does not transfer. */
	init_dummy_sjinfo(&reverse, scan->parent->relids, outer->parent->relids);
	hash_extra.sjinfo = &reverse;
	hash_extra.restrictlist = extra.restrictlist;
	initial_cost_hashjoin(root, &costs, JOIN_INNER, extra.restrictlist,
						  scan, outer, &hash_extra, false);
	hash = create_hashjoin_path(root, join, JOIN_INNER, &costs, &hash_extra,
								scan, outer, false, extra.restrictlist, NULL,
								extra.restrictlist);

	/* Only the old unsigned counter needs a mirrored downward scenario. */
	low = probe_costs(root, directional ? 1.0 : Max(1.0 / exactjoin_probe_guard, 2.0 - factor),
					  loop, hash, &extra, &hash_extra);
	high = probe_costs(root, factor, loop, hash, &extra, &hash_extra);
	swap = low.batches == 1 && hash->num_batches == 1 && high.batches == 1 &&
		exactjoin_prefer_hash(low.loop, chosen->total_cost, high.loop,
							  low.hash, hash->jpath.path.total_cost, high.hash);
	if (exactjoin_log_stats)
		elog(NOTICE, "pg_exactjoin: probe_factor=%.3f loop=%.2f/%.2f/%.2f hash=%.2f/%.2f/%.2f batches=%d/%d/%d choose=%s",
			 factor, low.loop, chosen->total_cost, high.loop,
			 low.hash, hash->jpath.path.total_cost, high.hash,
			 low.batches, hash->num_batches, high.batches, swap ? "hash" : "loop");
	return swap ? &hash->jpath.path : chosen;
}

typedef struct
{
	int			budget;
	Relids		checked;
	double	   *growth;
} Exposure;

/* Stage A: walk the winner, never the exponential candidate space. Only
 * descend through one-pass, unordered inner joins. Copy on write: neither
 * child pathlists nor aliases reachable from other paths are mutated. */
static Path *
repair_path(PlannerInfo *root, Path *path, Exposure *risk)
{
	JoinPath   *join;
	Path	   *outer;
	Path	   *inner;

	if ((!IsA(path, NestPath) && !IsA(path, HashPath)) || path->param_info ||
		path->pathkeys || path->parallel_aware || path->parallel_workers)
		return path;
	join = (JoinPath *) path;
	if (join->jointype != JOIN_INNER)
		return path;
	outer = repair_path(root, join->outerjoinpath, risk);
	inner = join->innerjoinpath;
	if (IsA(path, HashPath))
		inner = repair_path(root, inner, risk);
	if (outer != join->outerjoinpath || inner != join->innerjoinpath)
	{
		Size		size = IsA(path, HashPath) ? sizeof(HashPath) : sizeof(NestPath);
		JoinPath   *copy = palloc(size);
		Cost		build = inner->total_cost - join->innerjoinpath->total_cost;

		/* Same row count, width and pathkeys. Both parents charge the outer
		 * once; a hash parent also charges the full build at startup. */
		memcpy(copy, join, size);
		copy->outerjoinpath = outer;
		copy->innerjoinpath = inner;
		copy->path.startup_cost += build + outer->startup_cost - join->outerjoinpath->startup_cost;
		copy->path.total_cost += build + outer->total_cost - join->outerjoinpath->total_cost;
		copy->path.parallel_safe &= outer->parallel_safe && inner->parallel_safe;
		path = &copy->path;
	}
	if (IsA(path, NestPath) && join->inner_unique && IsA(inner, IndexPath) &&
		inner->param_info && inner->pathtype == T_IndexScan && outer->rows >= 256)
	{
		Relids		ids = outer->parent->relids;
		int			rti = -1;
		double		factor = 1.0;

		while ((rti = bms_next_member(ids, rti)) >= 0)
		{
			if (!bms_is_member(rti, risk->checked))
			{
				RelOptInfo *base = root->simple_rel_array[rti];
				int			hits = count_filter(root, base, &risk->budget, NULL);

				risk->checked = bms_add_member(risk->checked, rti);
				risk->growth[rti] = hits / base->rows;
			}
			factor = Max(factor, risk->growth[rti]);
		}
		if (factor < 4.0 && inner->parent->baserestrictinfo)
			factor = fk_exposure(root, ids, &risk->budget);
		if (factor >= 4.0)
			return price_loop(root, path, Min(factor, 16.0), true);
	}
	return path;
}

static void
guard_winner(PlannerInfo *root, RelOptInfo *result)
{
	Path	   *chosen = result->cheapest_total_path;
	Path	   *newpath = chosen;

	if (!enable_hashjoin || root->tuple_fraction > 0 || result->partial_pathlist ||
		list_length(result->pathlist) != 1 || root->join_info_list)
		return;
	if (exactjoin_interior_guard && pilot_eligible(root))
	{
		Exposure	risk = {.budget = 2};

		risk.growth = palloc0_array(double, root->simple_rel_array_size);
		newpath = repair_path(root, chosen, &risk);
	}
	else if (!exactjoin_interior_guard && exactjoin_mode == MODE_PRACTICAL &&
			 exactjoin_probe_guard > 1 &&
			 pgstat_track_counts && IsA(chosen, NestPath))
	{
		NestPath   *loop = (NestPath *) chosen;
		double		factor = probe_factor(root, loop->jpath.outerjoinpath->parent->relids);

		newpath = price_loop(root, chosen, factor, false);
	}
	if (newpath != chosen)
	{
		result->pathlist = list_make1(newpath);
		set_cheapest(result);
	}
}

static RelOptInfo *
exactjoin_join_search(PlannerInfo *root, int levels_needed, List *initial_rels)
{
	JoinProblem p = {.n = levels_needed};

	if (!exactjoin_enabled || exactjoin_mode == MODE_OFF ||
		levels_needed < exactjoin_min_rels ||
		levels_needed > MAX_RELS)
		return fallback_search(root, levels_needed, initial_rels);

	if (collect_bases(root, initial_rels, &p) && probe_and_solve(root, &p) == 0)
	{
		RelOptInfo *result;
		bool		pilot = exactjoin_filter_pilot && exactjoin_mode == MODE_PRACTICAL &&
			p.core_size == p.n && pilot_eligible(root);

		if (pilot)
			pilot_before_dp(root, &p);
		result = p.core_size == p.n ?
			standard_join_search(root, levels_needed, initial_rels) : replay(root, &p);
		if (result && exactjoin_log_stats && p.core_size)
		{
			int			pins = 0;
			int			semis = 0;
			ListCell   *lc;

			for (int i = 0; i < p.n; i++)
				pins += p.pinned[i];
			foreach(lc, root->join_info_list)
				semis += lfirst_node(SpecialJoinInfo, lc)->jointype == JOIN_SEMI;
			elog(NOTICE, "pg_exactjoin: engine=dp-core n=%d core=%u pinned=%d left=%d semi=%d",
				 p.n, p.core_size, pins, list_length(root->join_info_list) - semis, semis);
		}
		if (result)
		{
			if (!pilot && (exactjoin_interior_guard || exactjoin_probe_guard > 1))
				guard_winner(root, result);
			return result;
		}
		root->join_rel_list = NIL;
		root->join_rel_hash = NULL;
	}
	if (exactjoin_log_stats)
		elog(NOTICE, "pg_exactjoin: fallback n=%d", levels_needed);
	return fallback_search(root, levels_needed, initial_rels);
}

void
_PG_init(void)
{
	DefineCustomBoolVariable("exactjoin.enabled",
							 "Enable exactjoin bushy join-order optimizer.",
							 NULL,
							 &exactjoin_enabled,
							 true,
							 PGC_USERSET,
							 0,
							 NULL, NULL, NULL);

	DefineCustomEnumVariable("exactjoin.mode",
							 "Use native DP on a reduced core (practical), certify a logical model (exact), or delegate (off).",
							 NULL, &exactjoin_mode, MODE_PRACTICAL, join_modes,
							 PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomBoolVariable("exactjoin.interior_guard",
							 "Price exposed index loops in the winning inner-join path tree.",
							 NULL, &exactjoin_interior_guard, false, PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomBoolVariable("exactjoin.filter_pilot",
							 "Measure eligible small boolean filters before practical DP.",
							 NULL, &exactjoin_filter_pilot, false, PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.probe_guard",
							"Maximum stale outer-row multiplier for practical root index-loop hedging (1 disables).",
							NULL, &exactjoin_probe_guard, 1, 1, 10,
							PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.dp_core_limit",
							"Maximum number of core relations for native dynamic programming in practical mode.",
							NULL, &exactjoin_dp_core_limit, 11, 2, 16,
							PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.practical_timeout_ms",
							"Time budget for the practical oversized-core EC solver, in milliseconds.",
							NULL, &exactjoin_practical_timeout_ms, 5, 1, 60000,
							PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomEnumVariable("exactjoin.ec_mode",
							 "Use tied EC factors on incidence trees (auto), all supported graphs (tied), or pairwise PG probes (clique).",
							 NULL, &exactjoin_ec_mode, EC_AUTO, ec_modes,
							 PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.ec_topk",
							"Maximum distinct tied-EC tree orbits to replay as pooled PostgreSQL paths.",
							NULL, &exactjoin_ec_topk, 1, 1, EXACTJOIN_MAX_TOPK,
							PGC_USERSET, 0, NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.timeout_ms",
							"Logical solver timeout in milliseconds in exact mode.",
							NULL,
							&exactjoin_timeout_ms,
							500,
							1,
							60000,
							PGC_USERSET,
							0,
							NULL, NULL, NULL);

	DefineCustomIntVariable("exactjoin.min_rels",
							"Minimum number of join relations for exactjoin interception.",
							NULL,
							&exactjoin_min_rels,
							3,
							3,
							128,
							PGC_USERSET,
							0,
							NULL, NULL, NULL);

	DefineCustomBoolVariable("exactjoin.log_stats",
							 "Emit NOTICE with exactjoin solve time and dispatch engine.",
							 NULL,
							 &exactjoin_log_stats,
							 false,
							 PGC_USERSET,
							 0,
							 NULL, NULL, NULL);

	prev_join_search_hook = join_search_hook;
	join_search_hook = exactjoin_join_search;
}
