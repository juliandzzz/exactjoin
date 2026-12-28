import argparse
import gzip
import io
import json
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

from strong_bilinear import bounds as bilinear
from strong_fixed import proper as fixed_chart
from strong_projection import bounds as projected
from strong_shape import _cut_proper, _Support
from strong_shape import bounds as shapes
from strong_suffix import bounds as suffix
from strong_tree import hard_supports


def _shape_pruning(tree, mask, upper, global_fixed):
    root = tree.card(mask)

    def child_h(side):
        return tree.card(side) if side & (side - 1) else Fraction(0)

    feasible = {}
    for name in ("root", "shape"):
        cuts = []
        for left, right, e in tree.cuts(mask):
            lower = root + child_h(left) + child_h(right)
            if name == "shape":
                lower += (
                    global_fixed[bin(left).count("1")]
                    + global_fixed[bin(right).count("1")]
                )
            if lower < upper:
                leaf = next((s for s in (left, right) if not s & (s - 1)), 0)
                cuts.append((e, leaf.bit_length() - 1 if leaf else None))
        feasible[name] = {
            "count": len(cuts),
            "singleton": sum(v is not None for _, v in cuts),
            "forced_leaf": cuts[0][1] if len(cuts) == 1 else None,
        }
    return feasible


def rows():
    from strong_dual import allocation_certificate, greedy_allocation

    for name, depth, tree, mask, upper, proven in hard_supports():
        size = bin(mask).count("1")
        if depth == 0:
            global_fixed = fixed_chart(tree)
            global_exact = _cut_proper(_Support(tree, mask).cut_child_costs())
        values = {
            "root": tree.card(mask),
            "shape_global_fixed": tree.card(mask) + global_fixed[size],
            "shape_global": tree.card(mask) + global_exact[size],
        }
        values.update(projected(tree, mask))
        values.update(shapes(tree, mask))
        values.update(bilinear(tree, mask, upper=upper))
        values.update(suffix(tree, mask))
        dual = allocation_certificate(tree, mask)
        values.update(edge_sum=dual.edge_lambda, lp3=dual.lower)
        values["lp3_greedy"] = greedy_allocation(tree, mask)
        assert dual.edge_lambda <= values["lp3_greedy"] <= dual.lower
        values["lp3_root_cherry"] = dual.root_cherry_lower
        assert dual.edge_lambda_root_cherry == values["projection_pair"]
        assert dual.lower == dual.ceiling_upper
        assert all(v <= upper for v in values.values()), (name, depth)
        yield {
            "case": name,
            "depth": depth,
            "size": size,
            "mask": hex(mask),
            "denominator": "opt" if proven else "witness",
            "upper": str(upper),
            "bounds": {key: str(val) for key, val in values.items()},
            "admissible_cuts": _shape_pruning(tree, mask, upper, global_fixed),
            "lp3_windows": dual.windows,
            "lp3_pivots": dual.pivots,
        }


def main():
    parser = argparse.ArgumentParser(
        description="Exact rational bounds on 60 frozen witness supports"
    )
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with ExitStack() as streams:
        raw = streams.enter_context(args.output.open("wb"))
        zipped = streams.enter_context(
            gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0)
        )
        handle = streams.enter_context(io.TextIOWrapper(zipped, encoding="utf-8"))
        for row in rows():
            print(json.dumps(row, separators=(",", ":")), file=handle)


if __name__ == "__main__":
    main()
