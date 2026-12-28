#!/usr/bin/env python3
"""Render mechanism ablation and measured peak RSS from frozen benchmark records."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "docs" / "tracks" / "data" / "vldb-ood"
FIG_PATH = DATA_DIR / "figures" / "fig_ablation_and_rss.pdf"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-fig", type=Path, default=FIG_PATH)
    args = parser.parse_args()
    ablation = json.loads((DATA_DIR / "ablation-500ms.json").read_text(encoding="utf-8"))
    rss = json.loads((DATA_DIR / "peak-rss.json").read_text(encoding="utf-8"))

    with plt.rc_context({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "Helvetica Neue", "Arial", "DejaVu Sans"],
        "mathtext.fontset": "stixsans",
        "font.size": 8.0,
        "axes.titlesize": 8.5,
        "axes.labelsize": 8.0,
        "xtick.labelsize": 7.2,
        "ytick.labelsize": 7.2,
        "legend.fontsize": 7.2,
        "axes.linewidth": 0.6,
        "xtick.major.width": 0.6,
        "ytick.major.width": 0.6,
        "xtick.major.size": 2.8,
        "ytick.major.size": 2.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    }):
        fig = plt.figure(figsize=(6.50, 3.10), layout="constrained")
        grid = fig.add_gridspec(2, 3, width_ratios=[2.4, 1.45, 3.3], height_ratios=[1, 0.14])
        bars = fig.add_subplot(grid[0, 0])
        values = fig.add_subplot(grid[0, 1], sharey=bars)
        memory = fig.add_subplot(grid[0, 2])
        ablation_legend = fig.add_subplot(grid[1, :2])
        rss_legend = fig.add_subplot(grid[1, 2])
        ablation_legend.set_axis_off()
        rss_legend.set_axis_off()
        plot_ablation(bars, values, ablation_legend, ablation)
        plot_rss(memory, rss_legend, rss["cases"])
        args.out_fig.parent.mkdir(parents=True, exist_ok=True)
        # Never pass bbox_inches='tight': preserves exact 6.50 in print width for LaTeX!
        fig.savefig(args.out_fig)
        plt.close(fig)
    print(f"Saved {args.out_fig}")


def plot_ablation(ax, values, legend, data):
    nr_labels = [("bnb-none", "None"), ("bnb-abc", "+M1–M3"), ("bnb-abcdf", "+M4–M5"),
                 ("bnb-local", "+M6"), ("exact-auto", "ExactJoin")]
    topo_labels = [("bushy-ikkbz", "M1–M5"), ("bushy-ikkbz-cw", "+CW"), ("exact-auto", "ExactJoin")]
    groups = [
        ("unfloored_n20_100", "NR unfloored", "#0072B2", "", 0.26),
        ("floor1_n20_60", "NR floor = 1", "#B5D9EE", "////", -0.26),
        ("overall", "Topologies", "#00775A", "", 0),
    ]
    for group, _label, color, hatch, offset in groups:
        is_nr = group != "overall"
        labels = nr_labels if is_nr else topo_labels
        suite = "ood_nr_trees" if is_nr else "ood_topologies"
        ys = [9.5, 8.1, 6.7, 5.3, 3.9] if is_nr else [2.1, 1.05, 0]
        for y, (key, _config_label) in zip(ys, labels):
            stats = data[suite]["configs"][key]["groups"][group]
            ax.barh(y + offset, stats["solve_rate_pct"], height=0.47 if is_nr else 0.56,
                    color=color, hatch=hatch, edgecolor="#355569" if hatch else color, linewidth=0.5)
            sgm = stats["sgm_ms"]
            sgm_label = f"{sgm:.0f}" if sgm >= 100 else f"{sgm:.1f}"
            values.text(0, y + offset, f"{stats['solved']}/{stats['total']} ({sgm_label})",
                        va="center", fontsize=7.0)
    ax.set_yticks([9.5, 8.1, 6.7, 5.3, 3.9, 2.1, 1.05, 0],
                  [label for _, label in nr_labels + topo_labels])
    ax.set(xlim=(0, 100), ylim=(-0.6, 10.1), xticks=[0, 25, 50, 75, 100],
           xlabel="Queries certified (%)", title="(a) Ablation at 500 ms")
    ax.set_axisbelow(True)
    ax.grid(axis="x", alpha=0.25, linestyle=":", linewidth=0.5)
    for pane in (ax, values):
        pane.axhline(3.0, color="#A8A8A8", linewidth=0.5)
    values.set_axis_off()
    values.set_title("Solved (SGM, ms)", fontsize=7.2, loc="left")
    handles = [Patch(facecolor=color, edgecolor="#355569" if hatch else color,
                     hatch=hatch, linewidth=0.4, label=label)
               for _group, label, color, hatch, _offset in groups]
    legend.legend(handles=handles, loc="center", frameon=False, ncols=3,
                  fontsize=7.0, handlelength=1.0, columnspacing=0.7)


def plot_rss(ax, legend, rows):
    topology = [("tree-unfloored", "o", "Tree"), ("cyclic-wing", "s", "Cyclic wing")]
    algorithms = [
        ("exact-auto", "#0072B2", "-", "ExactJoin"),
        ("dpccp", "#D55E00", "--", "DPccp"),
        ("partition-tdsum", "#805600", "-.", "TDsum"),
    ]
    for family, marker, _label in topology:
        cases = sorted((row for row in rows if row["family"] == family), key=lambda row: row["n"])
        xs = [row["n"] for row in cases]
        for alg, color, line, _label in algorithms:
            results = [row["algorithms"][alg] for row in cases]
            ys = [result["peak_rss_mib"] for result in results]
            ax.plot(xs, ys, color=color, linestyle=line, linewidth=1.15)
            for x, y, result in zip(xs, ys, results):
                ax.plot(x, y, color=color, marker=marker, markersize=3.8,
                        markeredgewidth=0.8,
                        markerfacecolor=color if result["optimal"] else "white")
    from matplotlib.ticker import NullFormatter
    ax.set(yscale="log", xlabel="Relations in query ($n$)", ylabel="Peak RSS (MiB)",
           xticks=[20, 40, 60, 80, 100], title="(b) Peak RSS at 2 s")
    ax.set_yticks([10, 100, 1000], ["10", "100", "1,000"])
    ax.yaxis.set_minor_formatter(NullFormatter())
    ax.annotate(
        "TDsum stalls\n(2.6–2.8 MiB)",
        xy=(50, 2.65), xytext=(62, 16),
        fontsize=7.0, color="#805600", ha="left", va="center",
        bbox=dict(facecolor="white", edgecolor="none", pad=1.0, alpha=0.9),
        arrowprops=dict(arrowstyle="->", color="#805600", lw=0.7, shrinkA=1, shrinkB=3),
    )
    ax.grid(axis="y", alpha=0.25, linestyle=":", linewidth=0.5)
    algorithm_handles = [Line2D([], [], color=color, linestyle=line, linewidth=1.15, label=label)
                         for _key, color, line, label in algorithms]
    encoding_handles = [Line2D([], [], color="#333333", linestyle="none", marker=marker, markersize=3.8, label=label)
                        for _family, marker, label in topology]
    encoding_handles.append(Line2D([], [], color="#333333", linestyle="none", marker="o", markersize=3.8,
                                   markerfacecolor="white", label="Timeout"))
    handles = [handle for pair in zip(algorithm_handles, encoding_handles) for handle in pair]
    legend.legend(handles=handles, loc="center", ncols=3, frameon=False, fontsize=7.0,
                  columnspacing=0.7, handlelength=1.3, handletextpad=0.35)


if __name__ == "__main__":
    main()
