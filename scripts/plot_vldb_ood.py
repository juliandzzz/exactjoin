#!/usr/bin/env python3
"""Analyze OOD blind benchmark raw outputs and render Okabe-Ito CVD-safe PDF figures."""

import argparse
import gzip
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "docs/tracks/data/vldb-ood"

# Okabe–Ito hues, darkened where needed for contrast on white.
PALETTE = {
    "exact-auto": ("#0072B2", "-", "o", "ExactJoin (auto)"),
    "bushy-ikkbz": ("#00775A", "--", "s", "Bushy-IKKBZ"),
    "partition-tdsum": ("#A66D00", "-.", "^", "TDsum"),
    "dpccp": ("#D55E00", ":", "D", "DPccp"),
}


def sgm_ms(vals_ms, shift=1.0):
    if not vals_ms:
        return float("nan")
    return math.exp(sum(math.log(max(v, 0.0) + shift) for v in vals_ms) / len(vals_ms)) - shift


def load_raw(path: Path):
    with gzip.open(path, "rt", encoding="utf-8") as fh:
        return json.load(fh)


def summarize_group(suite_raw, case_filter, timeout_ms=500.0):
    out = {}
    for alg, cmap in suite_raw.items():
        subset = [r for name, r in cmap.items() if case_filter(name, r)]
        if not subset:
            continue
        solved = [
            r["complete_algorithm_ns"] / 1e6
            for r in subset
            if r["optimal"] and r["complete_algorithm_ns"] is not None and r["complete_algorithm_ns"] <= timeout_ms * 1e6
        ]
        penalized = [
            (r["complete_algorithm_ns"] / 1e6)
            if (r["optimal"] and r["complete_algorithm_ns"] is not None and r["complete_algorithm_ns"] <= timeout_ms * 1e6)
            else timeout_ms
            for r in subset
        ]
        solved.sort()
        p50 = solved[len(solved) // 2] if solved else float("nan")
        out[alg] = {
            "n": len(subset),
            "solved": len(solved),
            "rate": 100.0 * len(solved) / len(subset),
            "sgm_ms": sgm_ms(penalized, 1.0),
            "p50_ms": p50,
            "solved_times_ms": solved,
        }
    return out


def print_table(title, rows, algs):
    print(f"\n=== {title} ===")
    hdr = f"{'Group':<26} {'N':>4}"
    for a in algs:
        hdr += f" | {a[:12]:>12} (SGM)"
    print(hdr)
    print("-" * len(hdr))
    for label, stats in rows:
        n = next(iter(stats.values()))["n"]
        line = f"{label:<26} {n:>4}"
        for a in algs:
            st = stats[a]
            line += f" | {st['solved']:>3}/{st['n']:<3} ({st['sgm_ms']:>6.2f})"
        print(line)


def pub_rcparams():
    """True-scale publication rcParams matched to 11pt LaTeX (textwidth = 6.50 in)."""
    return {
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "Helvetica Neue", "Arial", "DejaVu Sans"],
        "mathtext.fontset": "stixsans",
        "font.size": 8.0,
        "axes.titlesize": 8.5,
        "axes.labelsize": 8.0,
        "xtick.labelsize": 7.2,
        "ytick.labelsize": 7.2,
        "legend.fontsize": 7.4,
        "axes.linewidth": 0.6,
        "xtick.major.width": 0.6,
        "ytick.major.width": 0.6,
        "xtick.major.size": 2.8,
        "ytick.major.size": 2.8,
        "xtick.minor.size": 1.6,
        "ytick.minor.size": 1.6,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    }


def plot_figures(nr_raw, st_raw, out_dir: Path, timeout_ms=500.0):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    out_dir.mkdir(parents=True, exist_ok=True)
    with plt.rc_context(pub_rcparams()):
        plot_survival(plt, nr_raw["ood-nr-trees"], st_raw, out_dir, timeout_ms)
        plot_nr_scaling(plt, nr_raw["ood-nr-trees"], out_dir, timeout_ms)
        plot_sweeps(plt, st_raw["ood-sweeps"], out_dir, timeout_ms)
        pg_rows = json.loads((DATA_DIR / "pg17-end-to-end.json").read_text(encoding="utf-8"))
        plot_pg17(plt, pg_rows, out_dir)


def plot_survival(plt, nr, structured, out_dir, timeout_ms):
    fig, axes = plt.subplots(1, 3, figsize=(6.50, 2.30), sharex=True, sharey=True, layout="constrained")
    panels = [("(a) OOD-NR", nr), ("(b) OOD-Topologies", structured["ood-topologies"]),
              ("(c) OOD-Sweeps", structured["ood-sweeps"])]
    left_ms = 0.01
    for ax, (title, raw) in zip(axes, panels):
        total = len(raw["exact-auto"])
        for alg, (color, ls, _mk, label) in PALETTE.items():
            times = summarize_group({alg: raw[alg]}, lambda _name, _row: True, timeout_ms)[alg]["solved_times_ms"]
            at_left = sum(t <= left_ms for t in times)
            primary = alg == "exact-auto"
            ax.step(
                [left_ms, *times[at_left:], timeout_ms],
                [100 * n / total for n in range(at_left, len(times) + 1)] + [100 * len(times) / total],
                where="post", color=color, linestyle=ls,
                linewidth=1.45 if primary else 1.05,
                zorder=4 if primary else 2, label=label,
            )
        ax.set_title(f"{title} ({total})", pad=4)
        ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)
    axes[0].set(xscale="log", xlim=(left_ms, timeout_ms), ylim=(-2, 104),
                xticks=[0.01, 0.1, 1, 10, 100], yticks=[0, 25, 50, 75, 100], ylabel="Queries certified (%)")
    axes[0].set_xticklabels(["0.01", "0.1", "1", "10", "100"])
    fig.supxlabel("Time budget (ms, log scale)", fontsize=8.0)
    save_comparison(plt, fig, axes[0], out_dir / "fig_ood_survival.pdf")


def plot_nr_scaling(plt, nr, out_dir, timeout_ms):
    # Separate x-axes with proportional width_ratios eliminate the 40% right dead zone on Unit floor (n<=60).
    fig, axes = plt.subplots(
        2, 2, figsize=(6.50, 3.25), sharex="col", sharey="row", layout="constrained",
        gridspec_kw={"width_ratios": [1.65, 1.0]},
    )
    specs = [
        ("(a) Unfloored (450 queries, $n=20$–$100$)", "ood-nr", 100, (17, 103), [20, 40, 60, 80, 100]),
        ("(b) Unit floor $F=1$ (125 queries, $n=20$–$60$)", "ood-nr-f1", 60, (17, 63), [20, 30, 40, 50, 60]),
    ]
    for col, (title, prefix, upper_n, xlim, xticks) in enumerate(specs):
        ns = list(range(20, upper_n + 1, 10))
        stats = [summarize_group(nr, lambda name, _row, n=n: name.startswith(f"{prefix}-n{n:03d}-"),
                                 timeout_ms) for n in ns]
        for row, metric in enumerate(["rate", "sgm_ms"]):
            ax = axes[row, col]
            for alg in PALETTE:
                plot_series(ax, ns, [stat[alg][metric] for stat in stats], alg)
            ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)
        axes[0, col].set_title(title, pad=4)
        axes[1, col].set(xlim=xlim, xticks=xticks)
    axes[0, 0].set(ylim=(-4, 105), yticks=[0, 25, 50, 75, 100], ylabel="Certified (%)")
    from matplotlib.ticker import NullFormatter
    axes[1, 0].set(yscale="log", ylabel="SGM (ms)")
    axes[1, 0].set_yticks([0.1, 1, 10, 100, 500], ["0.1", "1", "10", "100", "500"])
    axes[1, 0].yaxis.set_minor_formatter(NullFormatter())
    fig.supxlabel("Relations in query ($n$)", fontsize=8.0)
    save_comparison(plt, fig, axes[0, 0], out_dir / "fig_ood_nr_by_n.pdf")


def plot_sweeps(plt, raw, out_dir, timeout_ms):
    fig, axes = plt.subplots(1, 3, figsize=(6.50, 2.35), sharey=True, layout="constrained")
    sweeps = [
        ("(a) Expanding edges ($n=40$)", [0, 25, 50, 75, 100], "sweep-exp{:03d}-", "Expanding edges (%)"),
        ("(b) Pendant leaves ($n=40$)", [20, 40, 60, 80], "sweep-leaf{:03d}-", "Pendant leaves (%)"),
        ("(c) Cyclic cores ($n=20$)", [0, 1, 2, 4, 8, 16], "sweep-cyc{:02d}-", "Cyclomatic number ($\\mu$)"),
    ]
    from matplotlib.ticker import NullFormatter
    for ax, (title, xs, name_format, xlabel) in zip(axes, sweeps):
        stats = [summarize_group(raw, lambda name, _row, p=name_format.format(x): name.startswith(p),
                                 timeout_ms) for x in xs]
        use_ordinal = len(xs) == 6
        plot_xs = list(range(len(xs))) if use_ordinal else xs
        for alg in PALETTE:
            plot_series(ax, plot_xs, [stat[alg]["sgm_ms"] for stat in stats], alg)
        ax.set(title=title, xlabel=xlabel, yscale="log")
        ax.title.set_y(1.01)
        if use_ordinal:
            ax.set_xticks(plot_xs, [str(x) for x in xs])
        else:
            ax.set_xticks(xs)
        ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)
    axes[0].set_yticks([1, 10, 100, 500], ["1", "10", "100", "500"])
    axes[0].yaxis.set_minor_formatter(NullFormatter())
    axes[0].set_ylabel("SGM latency (ms)")
    save_comparison(plt, fig, axes[0], out_dir / "fig_ood_sweeps.pdf")


def plot_series(ax, xs, ys, alg):
    color, line, marker, label = PALETTE[alg]
    primary = alg == "exact-auto"
    ring = primary or alg == "partition-tdsum"
    ax.plot(xs, ys, color=color, linestyle=line, marker=marker, label=label,
            markersize=4.3 if ring else 3.0, markerfacecolor="none" if ring else color,
            markeredgewidth=0.9 if ring else 0.7,
            linewidth=1.35 if primary else 1.0, zorder=4 if primary else 2)


def save_comparison(plt, fig, ax, out_path):
    fig.legend(*ax.get_legend_handles_labels(), loc="outside upper center", ncols=4, frameon=False,
               columnspacing=1.2, handlelength=1.8, handletextpad=0.4)
    fig.savefig(out_path)
    plt.close(fig)


def plot_pg17(plt, rows, out_dir):
    """Clean 2x2 true-scale PG17 summary: (a) Tree planning, (b) Snowflake planning, (c) C_out, (d) execution."""
    from matplotlib.lines import Line2D
    from matplotlib.ticker import NullFormatter

    by_query = {row["query"]: row["modes"] for row in rows}
    styles = [
        ("pg-dp", "#D55E00", "--", "s", "PG-DP"),
        ("pg-geqo", "#555555", ":", "D", "PG-GEQO"),
        ("pg-exactjoin", "#0072B2", "-", "o", "pg_exactjoin"),
    ]
    fig, axes = plt.subplots(2, 2, figsize=(6.50, 4.05), layout="constrained")
    (ax_a, ax_b), (ax_c, ax_d) = axes

    # Top row: separate Tree and Snowflake planning scaling (only 3 unambiguous curves each)
    for ax, fam_prefix, fam_ns, title, xticks, show_ylabel in [
        (ax_a, "tree", [10, 14, 18, 22, 26], "(a) Planning time: Tree", [10, 14, 18, 22, 26], True),
        (ax_b, "snowflake", [12, 16, 20, 24, 30], "(b) Planning time: Snowflake", [12, 16, 20, 24, 30], False),
    ]:
        for key, color, ls, mk, _label in styles:
            ys = [by_query[f"{fam_prefix}-n{n:02d}"][key]["planning_ms"] for n in fam_ns]
            ax.plot(fam_ns, ys, color=color, linestyle=ls, marker=mk,
                    markersize=3.6, linewidth=1.35 if key == "pg-exactjoin" else 1.15,
                    zorder=4 if key == "pg-exactjoin" else 2)
        ax.set(yscale="log", xlabel="Relations ($n$)", title=title,
               xticks=xticks, ylim=(1.5, 7000), yticks=[2, 10, 50, 200, 1000, 5000])
        ax.set_yticklabels(["2", "10", "50", "200", "1k", "5k"])
        if show_ylabel:
            ax.set_ylabel("Planning time (ms)")
        ax.yaxis.set_minor_formatter(NullFormatter())
        ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)

    # Bottom row: Est. intermediate rows and measured execution time across 5 representative queries
    rep_queries = [
        ("Snow\n30", "snowflake-n30"),
        ("Tree\n26", "tree-n26"),
        ("Star\n20", "star-n20"),
        ("CW\n18", "cwing-n18"),
        ("CW\n22", "cwing-n22"),
    ]
    xs = list(range(len(rep_queries)))
    for ax, metric, title, ylabel, yticks, ylabels in [
        (ax_c, "est_join_rows", "(c) Est. intermediate rows", "Rows ($C_{\\mathrm{out}}$)",
         [300, 1000, 3000, 10000, 30000, 100000], ["300", "1k", "3k", "10k", "30k", "100k"]),
        (ax_d, "execution_ms", "(d) Measured execution time", "Time (ms)",
         [1, 2, 5, 10, 20, 50], ["1", "2", "5", "10", "20", "50"]),
    ]:
        for idx, (key, color, _ls, mk, _label) in enumerate(styles):
            off = (idx - 1) * 0.20
            for x, (_lbl, qname) in zip(xs, rep_queries):
                val = by_query[qname][key][metric]
                ax.plot(x + off, val, marker=mk, color=color, markersize=4.2,
                        zorder=4 if key == "pg-exactjoin" else 2)
        ax.set(yscale="log", ylabel=ylabel, title=title)
        ax.set_xticks(xs, [lbl for lbl, _ in rep_queries])
        ax.set_yticks(yticks, ylabels)
        ax.yaxis.set_minor_formatter(NullFormatter())
        ax.tick_params(axis="x", length=0)
        ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)

    handles = [
        Line2D([], [], color=c, linestyle=ls, marker=mk, markersize=4.0, linewidth=1.3, label=label)
        for _key, c, ls, mk, label in styles
    ]
    fig.legend(handles=handles, loc="outside upper center", ncols=3, frameon=False,
               columnspacing=1.6, handlelength=2.0, handletextpad=0.45)
    fig.savefig(out_dir / "fig_pg17_end2end.pdf")
    plt.close(fig)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nr-raw", type=Path, default=DATA_DIR / "ood-nr-trees-500ms.raw.json.gz")
    ap.add_argument("--st-raw", type=Path, default=DATA_DIR / "ood-sweeps-topologies-500ms.raw.json.gz")
    ap.add_argument("--fig-dir", type=Path, default=DATA_DIR / "figures")
    args = ap.parse_args()

    st_raw = load_raw(args.st_raw)
    algs = ["exact-auto", "bushy-ikkbz", "partition-tdsum", "dpccp"]

    # 1. Sweeps breakdown
    sweep_rows = []
    for p in (0, 25, 50, 75, 100):
        sweep_rows.append((f"exp={p}% (n=40)", summarize_group(st_raw["ood-sweeps"], lambda nm, r, p=p: nm.startswith(f"sweep-exp{p:03d}-"))))
    for l in (20, 40, 60, 80):
        sweep_rows.append((f"leaf={l}% (n=40)", summarize_group(st_raw["ood-sweeps"], lambda nm, r, l=l: nm.startswith(f"sweep-leaf{l:03d}-"))))
    for c in (0, 1, 2, 4, 8, 16):
        sweep_rows.append((f"cyc=+{c} (n=20)", summarize_group(st_raw["ood-sweeps"], lambda nm, r, c=c: nm.startswith(f"sweep-cyc{c:02d}-"))))
    print_table("OOD Controlled Parameter Sweeps (500 ms)", sweep_rows, algs)

    # 2. Topologies breakdown
    topo_prefixes = ["ood-prufer-", "ood-caterpillar-", "ood-spider-", "ood-snowflake-", "ood-cwing-", "ood-grid-", "ood-clique-"]
    topo_rows = [
        (p.replace("ood-", "").rstrip("-"), summarize_group(st_raw["ood-topologies"], lambda nm, r, p=p: nm.startswith(p)))
        for p in topo_prefixes
    ]
    print_table("OOD Diverse Topologies Breakdown (500 ms)", topo_rows, algs)

    # 3. NR trees breakdown (if finished)
    if args.nr_raw.exists():
        nr_raw = load_raw(args.nr_raw)
        nr_rows = []
        for n in (20, 30, 40, 50, 60, 70, 80, 90, 100):
            nr_rows.append((f"NR n={n:3d} (floor=0)", summarize_group(nr_raw["ood-nr-trees"], lambda nm, r, n=n: nm.startswith(f"ood-nr-n{n:03d}-"))))
        for n in (20, 30, 40, 50, 60):
            nr_rows.append((f"NR n={n:3d} (floor=1, PG)", summarize_group(nr_raw["ood-nr-trees"], lambda nm, r, n=n: nm.startswith(f"ood-nr-f1-n{n:03d}-"))))
        print_table("OOD Fresh-Seed Neumann-Radke Trees (500 ms)", nr_rows, algs)
        plot_figures(nr_raw, st_raw, args.fig_dir)


if __name__ == "__main__":
    main()
