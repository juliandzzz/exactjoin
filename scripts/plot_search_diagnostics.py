"""Reconstruct root diagnostics without rerunning or re-timing the solver."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/tracks/data/vldb-ood"
FIGURES = DATA / "figures"


def root_metrics(case):
    """Return the greedy strict cap, its slack, the active span and matching budget."""
    bases = list(map(Fraction, case["base_cards"]))
    if len(case["edges"]) != len(case["edge_selectivities"]):
        raise ValueError("Missing or extra edge factors")
    edges = [
        (i, j, Fraction(f))
        for (i, j), f in zip(case["edges"], case["edge_selectivities"])
    ]
    n = len(bases)
    if n < 3 or len(edges) != n - 1 or Fraction(case.get("card_floor", 0)):
        raise ValueError("Expected a floor-free tree on at least three vertices")
    adj = [[] for _ in bases]
    for i, j, f in edges:
        charge = bases[i] * bases[j] * f
        adj[i].append((j, charge))
        adj[j].append((i, charge))
    parent = {0: None}
    order = [0]
    for i in order:
        for j, _ in adj[i]:
            if j not in parent:
                parent[j] = i
                order.append(j)
    if len(order) != n:
        raise ValueError("Disconnected query")
    cap, root = greedy_cost(bases, edges)
    slack = cap - root
    active = {i for i in order if any(w < slack for _, w in adj[i])}
    # A parent edge belongs to the span iff both sides contain active endpoints.
    counts = [int(i in active) for i in range(n)]
    span = int(bool(active))
    free, used = {}, {}
    for i in reversed(order):
        free[i], used[i] = {0: Fraction(0)}, {}
        for j, w in adj[i]:
            if parent[j] != i:
                continue
            span += 0 < counts[j] < len(active)
            counts[i] += counts[j]
            # Keep minimum cost by matching size and whether i is already matched.
            next_free, next_used = {}, {}
            for taken, left in enumerate((free[i], used[i])):
                for child_taken, right in enumerate((free[j], used[j])):
                    for a, x in left.items():
                        for b, y in right.items():
                            cost = x + y
                            if cost >= slack:
                                continue
                            out = next_used if taken else next_free
                            k = a + b
                            if k not in out or cost < out[k]:
                                out[k] = cost
                            if (
                                not taken
                                and not child_taken
                                and cost + w < slack
                                and (
                                    k + 1 not in next_used
                                    or cost + w < next_used[k + 1]
                                )
                            ):
                                next_used[k + 1] = cost + w
            free[i], used[i] = next_free, next_used
    return cap, slack, span, max(free[0].keys() | used[0].keys(), default=0)


def greedy_cost(bases, edges):
    # As in SupportBnB, the smaller slot survives and breaks equal-cardinality ties.
    cards = bases.copy()
    slots = list(range(len(cards)))
    total = Fraction(0)
    for _ in edges:
        value, i, j = min(
            (cards[a] * cards[b] * f, min(a, b), max(a, b))
            for u, v, f in edges
            if (a := slots[u]) != (b := slots[v])
        )
        slots = [i if s == j else s for s in slots]
        cards[i] = value
        total += value
    return total, cards[0]


def observations():
    for stem in ("ood-nr-trees", "ood-sweeps-topologies"):
        with gzip.open(DATA / f"{stem}-500ms.raw.json.gz") as stream:
            raw = json.load(stream)
        for suite, runs in raw.items():
            records = runs["exact-auto"].copy()
            with gzip.open(
                ROOT / "benchmarks/ood-blind" / f"{suite}.jsonl.gz"
            ) as inputs:
                for line in inputs:
                    (case,) = json.loads(line)["input"]["cases"]
                    run = records.pop(case["name"])
                    n = run["n"]
                    if (case["n"], case["m"]) != (n, run["m"]):
                        raise ValueError(case["name"])
                    if run["m"] != n - 1 or Fraction(case.get("card_floor", 0)):
                        continue
                    cap, _, core, h = root_metrics(case)
                    if run["optimal"] and cap < Fraction(run["value"]):
                        raise ValueError(f"Invalid incumbent for {case['name']}")
                    if run["status"] not in ("optimal", "timeout"):
                        raise ValueError(run["status"])
                    ms = run["complete_algorithm_ns"] / 1e6 if run["optimal"] else 500
                    timeout = not run["optimal"] or ms > 500
                    yield (
                        case["name"],
                        suite,
                        n,
                        core,
                        h,
                        500 if timeout else ms,
                        timeout,
                    )
            if records:
                raise ValueError(f"Unmatched rows in {suite}")


def draw_difficulty(plt, rows):
    import numpy as np
    from matplotlib.lines import Line2D

    groups = [
        ("ood-nr-trees", "NR", "#0072B2", "o"),
        ("ood-topologies", "Topologies", "#B34900", "^"),
        ("ood-sweeps", "Sweeps", "#00765A", "s"),
    ]
    fig, axes = plt.subplots(
        1, 3, figsize=(6.49, 2.85), sharey=True, layout="constrained"
    )
    panels = [
        ("(a) Relations $n$", [20, 40, 60, 80, 100]),
        ("(b) Active span $|K|$", [0, 20, 40, 60]),
        ("(c) Cherry budget $h_{\\mathrm{D}}$", [0, 10, 20, 30]),
    ]

    # Spearman correlation with average ranks for ties, including censored rows at the cap.
    def ranks(column):
        _, index, counts = np.unique(column, return_inverse=True, return_counts=True)
        return (np.cumsum(counts) - counts / 2)[index]

    def rho(batch, col):
        return np.corrcoef(
            ranks([r[col] for r in batch]), ranks([r[5] for r in batch])
        )[0, 1]

    for col, (ax, (title, ticks)) in enumerate(zip(axes, panels), 2):
        ax.axhline(500, color="0.55", ls=":", lw=0.7)
        labels = []
        for suite, label, color, marker in groups:
            batch = [r for r in rows if r[1] == suite]
            solved = [r for r in batch if not r[6]]
            ax.scatter(
                [r[col] for r in solved],
                [r[5] for r in solved],
                s=10,
                color=color,
                marker=marker,
                alpha=0.42,
                linewidths=0,
            )
            labels.append(f"{rho(batch, col):.2f}")
        # Coincident timeouts share one marker; do not jitter integer-valued parameters.
        for x in sorted({r[col] for r in rows if r[6]}):
            ax.plot(x, 500, marker="x", color="black", ms=4, mew=0.9)
        ax.set(
            yscale="log",
            ylim=(0.026, 940),
            xticks=ticks,
            title=title,
            xlabel=f"Pooled $\\rho$ = {rho(rows, col):.2f}\n" + "   /   ".join(labels),
        )
        ax.grid(axis="y", ls=":", lw=0.5, color="0.83")
        ax.set_axisbelow(True)
        ax.minorticks_off()
        ax.set_title(title, fontsize=10.2)
    axes[0].set_ylabel("Solver time (ms, log scale)")
    axes[0].set_yticks([0.1, 1, 10, 100, 500], ["0.1", "1", "10", "100", "500"])
    handles = [
        Line2D(
            [],
            [],
            ls="none",
            marker=m,
            color=c,
            ms=4,
            label=f"{label} ({sum(r[1] == s for r in rows)})",
        )
        for s, label, c, m in groups
    ]
    handles.append(
        Line2D(
            [],
            [],
            ls="none",
            marker="x",
            color="black",
            ms=4,
            label=f"Timeout ({sum(r[6] for r in rows)})",
        )
    )
    fig.legend(
        handles=handles,
        loc="outside upper center",
        ncols=4,
        frameon=False,
        handletextpad=0.12,
        columnspacing=1.1,
    )
    fig.savefig(FIGURES / "fig_difficulty.pdf")
    plt.close(fig)


def reuse_threshold(modes):
    """Continuous intersection and first strictly cheaper execution count (positive savings)."""
    ej, ge = modes["pg-exactjoin"], modes["pg-geqo"]
    diff = Fraction(str(ej["planning_ms"])) - Fraction(str(ge["planning_ms"]))
    saving = Fraction(str(ge["execution_ms"])) - Fraction(str(ej["execution_ms"]))
    if saving <= 0:
        raise ValueError("The amortization model requires positive execution savings")
    return float(diff / saving), max(1, diff // saving + 1)


def draw_reuse(plt, pg_rows):
    by_name = {r["query"]: r["modes"] for r in pg_rows}
    fig, axes = plt.subplots(1, 3, figsize=(6.49, 2.25), layout="constrained")
    for ax, (query, stop) in zip(
        axes, [("snowflake-n30", 10), ("tree-n26", 30), ("star-n20", 160)]
    ):
        modes = by_name[query]
        for key, label, color, style in [
            ("pg-exactjoin", "ExactJoin", "#0072B2", "-"),
            ("pg-geqo", "GEQO", "#B34900", "--"),
        ]:
            mode = modes[key]
            ax.plot(
                [1, stop],
                [mode["planning_ms"] + k * mode["execution_ms"] for k in (1, stop)],
                color=color,
                ls=style,
                lw=1.35,
                label=label,
            )
        ej, ge = modes["pg-exactjoin"], modes["pg-geqo"]
        crossing, first = reuse_threshold(modes)
        if crossing >= 1:
            ax.axvline(crossing, color="0.4", lw=0.65, ls=":")
            ax.plot(
                crossing,
                ej["planning_ms"] + crossing * ej["execution_ms"],
                "o",
                color="black",
                ms=3,
            )
        ax.text(
            0.04, 0.77, f"$k$ ≥ {first}", transform=ax.transAxes, va="top", fontsize=8,
            zorder=5, bbox=dict(facecolor="white", edgecolor="none", pad=1.0),
        )
        ax.set(
            title=query,
            xlim=(0, stop * 1.03),
            ylim=(0, 1.08 * (ge["planning_ms"] + stop * ge["execution_ms"])),
            xticks=[1, stop // 2, stop],
        )
        ax.grid(axis="y", ls=":", lw=0.5, color="0.8")
    axes[0].set_ylabel("Cumulative time (ms)")
    fig.supxlabel("Executions per plan ($k$)", fontsize=8)
    fig.legend(
        *axes[0].get_legend_handles_labels(),
        loc="outside upper center",
        ncols=2,
        frameon=False,
    )
    fig.savefig(FIGURES / "fig_reuse.pdf")
    plt.close(fig)


if __name__ == "__main__":
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from plot_vldb_ood import pub_rcparams

    plt.rcParams.update(pub_rcparams())
    FIGURES.mkdir(exist_ok=True)
    draw_difficulty(plt, list(observations()))
    draw_reuse(plt, json.loads((DATA / "pg17-end-to-end.json").read_text()))
