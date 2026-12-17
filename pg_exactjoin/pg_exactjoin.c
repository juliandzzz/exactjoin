/*
 * pg_exactjoin.c
 *
 * PostgreSQL join_search_hook extension backed by libexactjoin (`exact-auto`).
 * Extracts PostgreSQL's native join graph, base cardinalities, and pairwise
 * selectivities (floor F = 1), computes an exact cross-product-free bushy
 * join tree under C_out, and replays it via make_join_rel so PostgreSQL's
 * physical optimizer chooses optimal join operators, indexes, and paths.
 */

#include "postgres.h"

#include "fmgr.h"
#include "nodes/pathnodes.h"
#include "optimizer/cost.h"
#include "optimizer/geqo.h"
#include "optimizer/joininfo.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "utils/guc.h"
#include "utils/memutils.h"

#include "exactjoin.h"

PG_MODULE_MAGIC;

void _PG_init(void);

static join_search_hook_type prev_join_search_hook = NULL;

/* GUC parameters */
static bool exactjoin_enabled = true;
static int exactjoin_timeout_ms = 500;
static int exactjoin_min_rels = 3;
static bool exactjoin_log_stats = false;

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
		default: return "unknown";
	}
}

static RelOptInfo *
fallback_search(PlannerInfo *root, int levels_needed, List *initial_rels)
{
	if (prev_join_search_hook)
		return prev_join_search_hook(root, levels_needed, initial_rels);
	if (enable_geqo && levels_needed >= geqo_threshold)
		return geqo(root, levels_needed, initial_rels);
	return standard_join_search(root, levels_needed, initial_rels);
}

static bool
is_graph_connected(int n, int m, const uint32_t *eu, const uint32_t *ev)
{
	bool visited[128];
	int queue[128];
	int head = 0, tail = 0;

	if (n <= 1)
		return true;
	memset(visited, 0, sizeof(visited));
	visited[0] = true;
	queue[tail++] = 0;

	while (head < tail)
	{
		int u = queue[head++];
		for (int i = 0; i < m; i++)
		{
			int next = -1;
			if ((int) eu[i] == u)
				next = (int) ev[i];
			else if ((int) ev[i] == u)
				next = (int) eu[i];
			if (next >= 0 && !visited[next])
			{
				visited[next] = true;
				queue[tail++] = next;
			}
		}
	}
	return tail == n;
}

static RelOptInfo *
exactjoin_join_search(PlannerInfo *root, int levels_needed, List *initial_rels)
{
	int			n;
	RelOptInfo *rels[128];
	double		base_cards[128];
	uint32_t   *edge_u = NULL;
	uint32_t   *edge_v = NULL;
	double	   *edge_sels = NULL;
	int			max_edges;
	int			m = 0;
	int32_t		out_left[128];
	int32_t		out_right[128];
	double		solve_ms = 0.0;
	int32_t		engine_id = 0;
	int32_t		rc;
	ListCell   *lc;
	int			idx = 0;

	/* Saved PlannerInfo join-search state (mirrors geqo_eval.c) */
	List	   *savelist;
	struct HTAB *savehash;
	List	  **savelevel;
	int			savecur;
	MemoryContext probe_ctx;
	MemoryContext old_ctx;

	if (!exactjoin_enabled ||
		levels_needed < exactjoin_min_rels ||
		levels_needed > 128 ||
		root->join_info_list != NIL)
	{
		return fallback_search(root, levels_needed, initial_rels);
	}

	n = list_length(initial_rels);
	if (n != levels_needed)
		return fallback_search(root, levels_needed, initial_rels);

	foreach(lc, initial_rels)
	{
		RelOptInfo *r = (RelOptInfo *) lfirst(lc);
		rels[idx] = r;
		base_cards[idx] = (r->rows > 1.0) ? r->rows : 1.0;
		idx++;
	}

	max_edges = (n * (n - 1)) / 2;
	edge_u = (uint32_t *) palloc(sizeof(uint32_t) * max_edges);
	edge_v = (uint32_t *) palloc(sizeof(uint32_t) * max_edges);
	edge_sels = (double *) palloc(sizeof(double) * max_edges);

	/*
	 * Probe pairwise join cardinalities in a throwaway MemoryContext so
	 * PlannerInfo stays completely clean before replaying the chosen plan.
	 */
	savelist = root->join_rel_list;
	savehash = root->join_rel_hash;
	savelevel = root->join_rel_level;
	savecur = root->join_cur_level;

	probe_ctx = AllocSetContextCreate(CurrentMemoryContext,
									  "ExactJoinProbe",
									  ALLOCSET_DEFAULT_SIZES);
	old_ctx = MemoryContextSwitchTo(probe_ctx);
	root->join_rel_list = NIL;
	root->join_rel_hash = NULL;
	root->join_rel_level = NULL;
	root->join_cur_level = 0;

	for (int i = 0; i < n; i++)
	{
		for (int j = i + 1; j < n; j++)
		{
			RelOptInfo *jrel;

			if (!have_relevant_joinclause(root, rels[i], rels[j]))
				continue;
			/* Re-reset probe list per pair so probe cost stays O(1) */
			root->join_rel_list = NIL;
			root->join_rel_hash = NULL;
			jrel = make_join_rel(root, rels[i], rels[j]);
			if (jrel != NULL)
			{
				double pair_rows = (jrel->rows > 1.0) ? jrel->rows : 1.0;
				double sel = pair_rows / (base_cards[i] * base_cards[j]);
				if (!(sel > 0.0) || sel != sel)
					sel = 1e-18;
				edge_u[m] = (uint32_t) i;
				edge_v[m] = (uint32_t) j;
				edge_sels[m] = sel;
				m++;
			}
		}
	}

	MemoryContextSwitchTo(old_ctx);
	root->join_rel_list = savelist;
	root->join_rel_hash = savehash;
	root->join_rel_level = savelevel;
	root->join_cur_level = savecur;
	MemoryContextDelete(probe_ctx);

	if (m < n - 1 || !is_graph_connected(n, m, edge_u, edge_v))
	{
		pfree(edge_u);
		pfree(edge_v);
		pfree(edge_sels);
		return fallback_search(root, levels_needed, initial_rels);
	}

	rc = exactjoin_solve_factorized((uint32_t) n,
									(uint32_t) m,
									edge_u,
									edge_v,
									base_cards,
									edge_sels,
									1.0,
									(uint64_t) exactjoin_timeout_ms,
									out_left,
									out_right,
									&solve_ms,
									&engine_id);

	pfree(edge_u);
	pfree(edge_v);
	pfree(edge_sels);

	if (exactjoin_log_stats)
	{
		elog(NOTICE,
			 "pg_exactjoin: n=%d m=%d rc=%d engine=%s solve_ms=%.3f",
			 n, m, rc, engine_name(engine_id), solve_ms);
	}

	if (rc != 0)
		return fallback_search(root, levels_needed, initial_rels);

	/*
	 * Replay the certified binary bushy tree through make_join_rel so
	 * PostgreSQL computes all physical paths (Hash/Merge/NestLoop/Gather).
	 */
	{
		RelOptInfo *nodes[256];
		List	   *orig_list = root->join_rel_list;
		struct HTAB *orig_hash = root->join_rel_hash;
		List	  **orig_level = root->join_rel_level;
		int			orig_cur = root->join_cur_level;

		for (int i = 0; i < n; i++)
			nodes[i] = rels[i];

		root->join_rel_level = NULL;
		root->join_cur_level = 0;

		for (int k = 0; k < n - 1; k++)
		{
			int l = out_left[k];
			int r = out_right[k];
			RelOptInfo *jrel;

			if (l < 0 || l >= n + k || r < 0 || r >= n + k)
			{
				root->join_rel_list = orig_list;
				root->join_rel_hash = orig_hash;
				root->join_rel_level = orig_level;
				root->join_cur_level = orig_cur;
				return fallback_search(root, levels_needed, initial_rels);
			}
			jrel = make_join_rel(root, nodes[l], nodes[r]);
			if (jrel == NULL)
			{
				root->join_rel_list = orig_list;
				root->join_rel_hash = orig_hash;
				root->join_rel_level = orig_level;
				root->join_cur_level = orig_cur;
				return fallback_search(root, levels_needed, initial_rels);
			}
			generate_useful_gather_paths(root, jrel, false);
			set_cheapest(jrel);
			nodes[n + k] = jrel;
		}
		return nodes[2 * n - 2];
	}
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

	DefineCustomIntVariable("exactjoin.timeout_ms",
							"Per-query timeout in milliseconds for exactjoin.",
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
