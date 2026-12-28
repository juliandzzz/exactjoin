# /// script
# requires-python = ">=3.9"
# dependencies = ["polars==1.33.1"]
# ///
"""Validate ablation records and summarize capped as well as paired exact work."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path

import polars as pl
from bench_bnb_ablation import COUNTERS, FULL, WORKLOAD_SIZES, parse_mask

CASE_KEYS = ("workload", "case", "n")
SCHEMA = {
    "mask": pl.String,
    "max_probes": pl.Int64,
    "workload": pl.String,
    "case": pl.String,
    "n": pl.Int64,
    "status": pl.String,
    "opt_cost": pl.String,
    "initial_incumbent": pl.String,
    **dict.fromkeys(COUNTERS, pl.Int64),
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path, help="directory of completed per-mask files")
    parser.add_argument(
        "--reference", type=parse_mask, default=FULL, help="paired reference mask"
    )
    parser.add_argument(
        "--exact-reference",
        type=Path,
        help="optional higher-cap exact reference JSONL or JSONL.gz",
    )
    parser.add_argument(
        "--diagnostic",
        action="store_true",
        help="report conflicting feasible costs without treating them as exact work",
    )
    args = parser.parse_args()
    data = read_grid(args.grid, args.reference)
    validate_grid(data)
    disagreements = certificate_disagreements(data)
    if args.diagnostic:
        print(json.dumps({"contradictions": disagreements}, indent=2))
        return
    if disagreements:
        names = ", ".join(row["case"] for row in disagreements)
        raise ValueError(
            f"contradictory optimal costs on {len(disagreements)} cases: {names}"
        )
    rows = paired_summary(data, args.reference)
    legacy = validate_default(data)
    exact_reference = (
        compare_exact_reference(data, args.exact_reference)
        if args.exact_reference
        else None
    )
    print(
        json.dumps(
            {
                "reference": args.reference,
                "legacy": legacy,
                "exact_reference": exact_reference,
                "summary": rows,
            },
            indent=2,
        )
    )


def read_grid(path: Path, reference_mask: str) -> pl.LazyFrame:
    inputs = sorted(path.glob("*.jsonl.gz"))
    if not {f"{reference_mask}.jsonl.gz", "none.jsonl.gz"} <= {p.name for p in inputs}:
        raise ValueError(f"need complete {reference_mask} and none measurements")
    return pl.concat(pl.scan_ndjson(p, schema=SCHEMA) for p in inputs)


def validate_grid(data: pl.LazyFrame) -> None:
    caps = data.select(pl.col("max_probes").unique()).collect()["max_probes"].to_list()
    if len(caps) != 1 or caps[0] is None or caps[0] <= 0:
        raise ValueError(f"expected one positive probe cap, found {caps}")
    sizes = data.group_by("mask", "workload").agg(pl.len().alias("rows")).collect()
    observed = {
        mask: dict(zip(group["workload"], group["rows"]))
        for (mask,), group in sizes.partition_by("mask", as_dict=True).items()
    }
    if any(size != WORKLOAD_SIZES for size in observed.values()):
        raise ValueError(f"frozen workload sizes differ: {observed}")
    inconsistent = (
        data.group_by(CASE_KEYS)
        .agg(
            pl.len().alias("rows"),
            pl.col("mask").n_unique().alias("masks"),
        )
        .filter((pl.col("rows") != len(observed)) | (pl.col("masks") != len(observed)))
        .collect()
    )
    if inconsistent.height:
        raise ValueError(f"grid not paired:\n{inconsistent}")
    invalid = data.filter(
        pl.any_horizontal(pl.col(c).is_null() for c in (*CASE_KEYS, "mask", "status"))
        | (~pl.col("status").is_in(["optimal", "probe-limit"]))
        | ((pl.col("status") == "optimal") != pl.col("opt_cost").is_not_null())
        | (pl.col("probes") > caps[0])
        | ((pl.col("status") == "probe-limit") & (pl.col("probes") != caps[0]))
        | pl.any_horizontal(pl.col(c).is_null() | (pl.col(c) < 0) for c in COUNTERS)
    ).collect()
    if invalid.height:
        raise ValueError(f"invalid status/counter combinations:\n{invalid}")


def certificate_disagreements(data: pl.LazyFrame) -> list[dict]:
    """Rank contradictory feasible costs exactly, smallest first."""
    values = (
        data.filter(pl.col("status") == "optimal")
        .group_by("workload", "case", "opt_cost")
        .agg(pl.col("mask").unique().sort().alias("masks"))
        .with_columns(pl.len().over("workload", "case").alias("values"))
        .filter(pl.col("values") > 1)
        .sort("workload", "case")
        .collect()
        .partition_by("workload", "case", as_dict=True, maintain_order=True)
    )
    return [
        {
            "workload": workload,
            "case": case,
            "reported_costs": sorted(
                rows.select("opt_cost", "masks").to_dicts(),
                key=lambda row: Fraction(row["opt_cost"]),
            ),
        }
        for (workload, case), rows in values.items()
    ]


def paired_summary(data: pl.LazyFrame, reference_mask: str) -> list[dict]:
    fields = ("status", *COUNTERS)
    paired = data
    for reference, suffix in ((reference_mask, "full"), ("none", "base")):
        ref = data.filter(pl.col("mask") == reference).select(
            *CASE_KEYS, *(pl.col(c).alias(f"{c}_{suffix}") for c in fields)
        )
        paired = paired.join(ref, on=CASE_KEYS, validate="m:1")
    solved = pl.col("status") == "optimal"
    full_solved = pl.col("status_full") == "optimal"
    base_solved = pl.col("status_base") == "optimal"
    both = solved & full_solved
    triple = both & base_solved
    totals = [
        pl.len().alias("cases"),
        solved.sum().alias("solved"),
        full_solved.sum().alias("full_solved"),
        (solved & ~full_solved).sum().alias("extra"),
        (full_solved & ~solved).sum().alias("lost"),
        both.sum().alias("paired"),
        triple.sum().alias("triple"),
        *(
            pl.col(c).sum().alias(f"capped_{c}")
            for c in ("probes", "probes_full", "probes_base")
        ),
    ]
    for counter in COUNTERS:
        totals.extend(
            [
                *(
                    pl.col(c).filter(both).sum().alias(f"paired_{c}")
                    for c in (counter, f"{counter}_full")
                ),
                *(
                    pl.col(c).filter(triple).sum().alias(f"triple_{c}")
                    for c in (counter, f"{counter}_full", f"{counter}_base")
                ),
            ]
        )
    by_family = paired.group_by("mask", "workload").agg(totals)
    pooled = (
        paired.group_by("mask")
        .agg(totals)
        .with_columns(pl.lit("All").alias("workload"))
    )
    return (
        pl.concat([pooled.select(by_family.collect_schema().names()), by_family])
        .sort("workload", "mask")
        .collect()
        .to_dicts()
    )


def validate_default(data: pl.LazyFrame) -> dict:
    fields = ("status", "opt_cost", "initial_incumbent", *COUNTERS)
    full = data.filter(pl.col("mask") == FULL).select(*CASE_KEYS, *fields)
    legacy = data.filter(pl.col("mask") == "legacy").select(*CASE_KEYS, *fields)
    pair = full.join(legacy, on=CASE_KEYS, suffix="_legacy", validate="1:1")
    counts = (
        pair.select(
            pl.len().alias("shared"),
            pl.any_horizontal(
                ~pl.col(c).eq_missing(pl.col(f"{c}_legacy")) for c in fields
            )
            .sum()
            .alias("mismatches"),
        )
        .collect()
        .row(0, named=True)
    )
    if counts["mismatches"]:
        raise ValueError(f"same-binary no-mask default differs from all: {counts}")
    return counts


def compare_exact_reference(data: pl.LazyFrame, path: Path) -> dict:
    reference = pl.scan_ndjson(
        path,
        schema={"case": pl.String, "status": pl.String, "value": pl.String},
    )
    joined = data.join(reference, on="case", suffix="_ref", validate="m:1")
    shared = (pl.col("status") == "optimal") & (pl.col("status_ref") == "optimal")
    counts = (
        joined.select(
            pl.col("case").n_unique().alias("shared_ids"),
            pl.col("case").filter(shared).n_unique().alias("shared_exact_ids"),
            shared.sum().alias("shared_exact_mask_pairs"),
            (shared & pl.col("opt_cost").ne_missing(pl.col("value")))
            .sum()
            .alias("mismatches"),
        )
        .collect()
        .row(0, named=True)
    )
    if counts["shared_ids"] != sum(WORKLOAD_SIZES.values()) or counts["mismatches"]:
        raise ValueError(f"grid differs from exact reference: {counts}")
    return counts


if __name__ == "__main__":
    main()
