#![recursion_limit = "256"]

#[cfg(feature = "allocation-stats")]
mod allocator_stats;
mod bnb_config;
mod ec_solver;
pub mod ffi;
mod input;
mod robust;
mod search_modes;

// Each invocation compiles the same solver modules with primitive, native-width
// arithmetic. There is one runtime width choice per case, never per mask operation.
macro_rules! solver_modules {
    () => {
        mod best_first;
        mod bushy_ikkbz;
        mod cardinality;
        mod cherry_quotient;
        mod colored_chart;
        mod leaf_quotient;
        mod quotient_product;
        mod quotient_replay;
        #[cfg(test)]
        #[path = "oracle_tests/quotient.rs"]
        mod quotient_oracle_tests;
        mod cyclic_bounds;
        mod cyclic_wings;
        mod dpccp;
        mod excess_prefix;
        pub(super) mod execute;
        mod hcherry;
        mod model;
        mod mt_dp;
        mod partition_bu0;
        mod partition_td;
        mod startup_dual;
        mod strong_bounds;
        mod support_bnb;
        mod terminal;
        mod weighted_twin;
    };
}

#[path = "."]
mod native64 {
    pub(crate) type Word = u64;
    #[cfg(test)]
    macro_rules! wide_test {
        ($item:item) => {};
    }
    solver_modules!();
}

#[path = "."]
mod native128 {
    pub(crate) type Word = u128;
    #[cfg(test)]
    macro_rules! wide_test {
        ($item:item) => {
            $item
        };
    }
    solver_modules!();
    #[cfg(test)]
    mod oracle_tests;
}

use input::{InputCase, InputRoot};
use search_modes::{SupportStateMode, TieOrder};
use serde_json::{json, Value};
use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::time::Duration;

struct Options {
    input: String,
    case_name: Option<String>,
    algorithm: String,
    mt_eps: Option<String>,
    early_stop: bool,
    timeout: Option<Duration>,
    bushy_config: bnb_config::SupportBnbConfig,
    trace: bool,
    trace_limit: usize,
    tie_order: TieOrder,
    instrument: bool,
    phase_counters: bool,
    capture_pairs: bool,
    capture_supports: bool,
    support_state_mode: SupportStateMode,
}

fn usage() -> &'static str {
    "Usage: exactjoin --input PATH|- [--case NAME] [--algorithm NAME (default: exact-auto|all|...)] [--tie-order fifo|lifo|partition-ascending] [--trace-limit N (max 50000)] [--timeout-ms N] [--instrument] [--phase-counters]\n\
     floor-free factorized trees: --algorithm mt-exact | --algorithm mt-fptas [--mt-eps RATIONAL (default: 1/2, in (0,1])]\n\
     bushy-ikkbz: [--bnb-features all|none|SUBSET] [--max-probes N] [--excess-prefix] [--shape-bound] [--cherry-quotient] [--local-shape-bound | --local-shape-classes]\n\
     bushy-ikkbz, cyclic-bnb: [--cyclic-wings]\n\
     SUBSET: a=edge-bijection/cherry LB, b=single-cherry linearity, c=expanding kernel, d=active core, e=canonical spine, f=LinearizedDP seeding, g=bounded two-cherry search (e.g. adfg)"
}

fn parse_bushy_features(value: &str) -> Result<bnb_config::SupportBnbConfig, String> {
    let letters = match value {
        "all" => "abcdefg",
        "none" => "",
        "" => return Err("empty --bnb-features; use none to disable A–G".into()),
        letters => letters,
    };
    let mut enabled = [false; 7];
    for letter in letters.bytes() {
        if !(b'a'..=b'g').contains(&letter) {
            return Err(format!(
                "invalid --bnb-features {value:?}: use a subset of abcdefg, all, or none"
            ));
        }
        let flag = &mut enabled[usize::from(letter - b'a')];
        if *flag {
            return Err(format!("duplicate mechanism in --bnb-features {value:?}"));
        }
        *flag = true;
    }
    let [edge_bijection_cherry_lb, single_cherry_linearity, expanding_kernel, active_core_collapse, canonical_spine, lindp_seeding, two_cherry_search] =
        enabled;
    Ok(bnb_config::SupportBnbConfig {
        edge_bijection_cherry_lb,
        single_cherry_linearity,
        expanding_kernel,
        active_core_collapse,
        canonical_spine,
        lindp_seeding,
        two_cherry_search,
        ..bnb_config::BUSHY_IKKBZ
    })
}

fn parse_options(mut args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut input = None;
    let mut case_name = None;
    let mut algorithm = "exact-auto".to_string();
    let mut early_stop = true;
    let mut mt_eps = None;
    let mut timeout = None;
    let mut features = None;
    let mut max_probes = None;
    let mut excess_prefix = false;
    let mut shape_bound = false;
    let mut local_shape_bound = false;
    let mut shape_cherry_classes = false;
    let mut cherry_quotient = false;
    let mut cyclic_wings = false;
    let mut trace = false;
    let mut trace_limit = 0usize;
    let mut tie_order = TieOrder::Fifo;
    let mut instrument = false;
    let mut phase_counters = false;
    let mut capture_pairs = false;
    let mut capture_supports = false;
    let mut support_state_mode = SupportStateMode::HashMap;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--input" => {
                input = Some(
                    args.next()
                        .ok_or_else(|| "--input needs a path".to_string())?,
                )
            }
            "--case" => {
                case_name = Some(
                    args.next()
                        .ok_or_else(|| "--case needs a name".to_string())?,
                )
            }
            "--algorithm" => {
                algorithm = args
                    .next()
                    .ok_or_else(|| "--algorithm needs a value".to_string())?
            }
            "--mt-eps" => {
                mt_eps = Some(args.next().ok_or("--mt-eps needs a rational in (0,1]")?);
            }
            "--tie-order" => {
                tie_order = match args.next().as_deref() {
                    Some("fifo") => TieOrder::Fifo,
                    Some("lifo") => TieOrder::Lifo,
                    Some("partition-ascending") => TieOrder::PartitionAscending,
                    _ => {
                        return Err(
                            "--tie-order must be fifo, lifo, or partition-ascending".to_string()
                        )
                    }
                }
            }
            "--trace-limit" => {
                trace_limit = args
                    .next()
                    .ok_or_else(|| "--trace-limit needs a nonnegative integer".to_string())?
                    .parse::<usize>()
                    .map_err(|_| "--trace-limit needs a nonnegative integer".to_string())?;
                if trace_limit > 50_000 {
                    return Err("--trace-limit must not exceed 50000".to_string());
                }
            }
            "--early-stop" => {
                early_stop = match args.next().as_deref() {
                    Some("true") => true,
                    Some("false") => false,
                    _ => return Err("--early-stop must be true or false".to_string()),
                }
            }
            "--support-state" => {
                support_state_mode = match args.next().as_deref() {
                    Some("hashmap") => SupportStateMode::HashMap,
                    Some("dense") => SupportStateMode::Dense,
                    _ => return Err("--support-state must be hashmap or dense".to_string()),
                }
            }
            "--bnb-features" => {
                let value = args.next().ok_or("--bnb-features needs a selection")?;
                features = Some(parse_bushy_features(&value)?);
            }
            "--max-probes" => {
                let value = args
                    .next()
                    .ok_or("--max-probes needs a nonnegative integer")?;
                max_probes = Some(
                    value
                        .parse::<u64>()
                        .map_err(|_| "--max-probes needs a nonnegative integer")?,
                );
            }
            "--timeout-ms" => {
                let ms = args
                    .next()
                    .ok_or_else(|| "--timeout-ms needs a positive integer".to_string())?
                    .parse::<u64>()
                    .map_err(|_| "--timeout-ms needs a positive integer".to_string())?;
                timeout = Some(Duration::from_millis(ms));
            }
            "--shape-bound" => shape_bound = true,
            "--excess-prefix" => excess_prefix = true,
            "--cherry-quotient" => cherry_quotient = true,
            "--local-shape-bound" => local_shape_bound = true,
            "--local-shape-classes" => {
                local_shape_bound = true;
                shape_cherry_classes = true;
            }
            "--cyclic-wings" => cyclic_wings = true,
            "--trace" => trace = true,
            "--instrument" => instrument = true,
            "--phase-counters" => phase_counters = true,
            "--capture-pairs" => capture_pairs = true,
            "--capture-supports" => capture_supports = true,
            "--help" | "-h" => return Err(usage().to_string()),
            other => return Err(format!("unknown argument {other:?}\n{}", usage())),
        }
    }
    if mt_eps.is_some() && algorithm != "mt-fptas" {
        return Err("--mt-eps requires --algorithm mt-fptas".into());
    }
    if cyclic_wings && !matches!(algorithm.as_str(), "bushy-ikkbz" | "cyclic-bnb") {
        return Err("--cyclic-wings requires --algorithm bushy-ikkbz or cyclic-bnb".into());
    }
    if algorithm != "bushy-ikkbz" && cherry_quotient {
        return Err("--cherry-quotient requires --algorithm bushy-ikkbz".into());
    }
    if algorithm != "bushy-ikkbz" && excess_prefix {
        return Err("--excess-prefix requires --algorithm bushy-ikkbz".into());
    }
    if algorithm != "bushy-ikkbz" && local_shape_bound {
        return Err("--local-shape-bound requires --algorithm bushy-ikkbz".into());
    }
    if algorithm != "bushy-ikkbz" && shape_bound {
        return Err("--shape-bound requires --algorithm bushy-ikkbz".into());
    }
    if algorithm != "bushy-ikkbz" && (features.is_some() || max_probes.is_some()) {
        return Err("--bnb-features and --max-probes require --algorithm bushy-ikkbz".into());
    }
    let bushy_config = bnb_config::SupportBnbConfig {
        cyclic_wings,
        max_probes,
        excess_prefix,
        shape_bound,
        local_shape_bound,
        shape_cherry_classes,
        cherry_quotient,
        ..features.unwrap_or(bnb_config::BUSHY_IKKBZ)
    };
    Ok(Options {
        input: input.ok_or_else(|| usage().to_string())?,
        case_name,
        algorithm,
        mt_eps,
        early_stop,
        timeout,
        bushy_config,
        trace,
        trace_limit,
        tie_order,
        instrument,
        phase_counters,
        capture_pairs,
        capture_supports,
        support_state_mode,
    })
}

fn read_input(path: &str) -> Result<Vec<u8>, String> {
    if path == "-" {
        let mut bytes = Vec::new();
        io::stdin()
            .read_to_end(&mut bytes)
            .map_err(|err| format!("cannot read stdin: {err}"))?;
        Ok(bytes)
    } else {
        fs::read(path).map_err(|err| format!("cannot read input {path:?}: {err}"))
    }
}

enum NativeCase<'a> {
    Small(InputCase<'a, u64>),
    Wide(InputCase<'a, u128>),
}

enum Decoded<'a> {
    SmallKeys(InputRoot<'a, u64>),
    WideKeys(InputRoot<'a, u128>),
}

impl<'a> Decoded<'a> {
    fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        // Preserve the native u64 serde fast path. Explicit keys outside that
        // domain need a wide parse; genuinely invalid input still returns an error.
        if let Ok(root) = serde_json::from_slice(bytes) {
            Ok(Self::SmallKeys(root))
        } else {
            serde_json::from_slice(bytes)
                .map(Self::WideKeys)
                .map_err(|err| format!("invalid native workload JSON: {err}"))
        }
    }

    fn selected(self, name: Option<&str>) -> Result<Vec<NativeCase<'a>>, String> {
        let keep = |case_name: &str| name.is_none_or(|s| s == case_name);
        match self {
            Self::SmallKeys(root) => Ok(root
                .cases
                .into_iter()
                .filter(|c| keep(&c.name))
                .map(|c| {
                    if c.n <= u64::BITS as usize {
                        NativeCase::Small(c)
                    } else {
                        NativeCase::Wide(c.widen())
                    }
                })
                .collect()),
            Self::WideKeys(root) => root
                .cases
                .into_iter()
                .filter(|c| keep(&c.name))
                .map(|c| {
                    if c.n <= u64::BITS as usize {
                        c.narrow().map(NativeCase::Small)
                    } else {
                        Ok(NativeCase::Wide(c))
                    }
                })
                .collect(),
        }
    }
}

fn run_request(
    input_bytes: &[u8],
    options: &Options,
    input_parse_ns: u128,
) -> Result<Value, String> {
    let json_started = std::time::Instant::now();
    let decoded = Decoded::parse(input_bytes)?;
    let json_decode_ns = json_started.elapsed().as_nanos();
    let selected = decoded.selected(options.case_name.as_deref())?;
    if selected.is_empty() {
        return Err(match &options.case_name {
            Some(name) => format!("no workload case named {name:?}"),
            None => "input contains no workload cases".to_string(),
        });
    }
    if options.case_name.is_none()
        && selected.len() > 1
        && !matches!(
            options.algorithm.as_str(),
            "all"
                | "exact-auto"
                | "mt-exact"
                | "mt-fptas"
                | "dpccp"
                | "bf-bitmap-desc-size"
                | "partition-bu0"
                | "partition-td0"
                | "partition-tdsum"
                | "support-bnb"
                | "support-bnb-plain"
                | "bushy-ikkbz"
                | "cyclic-bnb"
                | "cyclic-bnb-local"
        )
    {
        return Err(
            "select one workload with --case unless using --algorithm all or bf-bitmap-desc-size"
                .to_string(),
        );
    }
    let mut outputs = Vec::<Value>::new();
    let prepare_started = std::time::Instant::now();
    for case in selected {
        outputs.extend(match case {
            NativeCase::Small(c) => native64::execute::run_case(c, options)?,
            NativeCase::Wide(c) => native128::execute::run_case(c, options)?,
        });
    }
    let total_ns = prepare_started.elapsed().as_nanos();
    let payload = json!({
        "format_version": 1,
        "input_parse_ns": input_parse_ns,
        "json_decode_ns": json_decode_ns,
        "prepare_and_run_wall_ns": total_ns,
        "results": outputs,
    });
    Ok(payload)
}

fn run() -> Result<Value, String> {
    let options = parse_options(env::args().skip(1))?;
    let parse_started = std::time::Instant::now();
    let input_bytes = read_input(&options.input)?;
    let input_parse_ns = parse_started.elapsed().as_nanos();
    run_request(&input_bytes, &options, input_parse_ns)
}

fn read_request_line(reader: &mut impl BufRead) -> Result<Option<(Vec<u8>, u128)>, String> {
    let mut first_byte = [0_u8; 1];
    let count = reader
        .read(&mut first_byte)
        .map_err(|err| format!("cannot read persistent stdin: {err}"))?;
    if count == 0 {
        return Ok(None);
    }

    // Exclude time waiting between requests; the external request timer includes it.
    let started = std::time::Instant::now();
    let mut line = Vec::with_capacity(4096);
    line.push(first_byte[0]);
    if first_byte[0] != b'\n' {
        reader
            .read_until(b'\n', &mut line)
            .map_err(|err| format!("cannot read persistent request: {err}"))?;
    }
    if line.last() == Some(&b'\n') {
        line.pop();
    }
    Ok(Some((line, started.elapsed().as_nanos())))
}

fn write_json_line(writer: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *writer, value)
        .map_err(|err| format!("cannot serialize persistent response: {err}"))?;
    writer
        .write_all(b"\n")
        .map_err(|err| format!("cannot write persistent response: {err}"))?;
    writer
        .flush()
        .map_err(|err| format!("cannot flush persistent response: {err}"))
}

fn run_persistent() -> Result<(), String> {
    let options = parse_options(env::args().skip(1))?;
    if options.input != "-" {
        return Err("persistent stdin requires --input -".to_string());
    }

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    write_json_line(
        &mut writer,
        &json!({"protocol": "qj-r169", "event": "ready", "format_version": 1}),
    )?;

    let mut request_index = 0_u64;
    while let Some((input_bytes, input_parse_ns)) = read_request_line(&mut reader)? {
        let response = match run_request(&input_bytes, &options, input_parse_ns) {
            Ok(payload) => json!({
                "protocol": "qj-r169",
                "event": "response",
                "request_index": request_index,
                "payload": payload,
            }),
            Err(error) => json!({
                "protocol": "qj-r169",
                "event": "response",
                "request_index": request_index,
                "error": error,
            }),
        };
        write_json_line(&mut writer, &response)?;
        request_index += 1;
    }
    Ok(())
}

pub fn cli_main() {
    if env::var("QJ_R169_PERSISTENT_STDIN").ok().as_deref() == Some("1") {
        if let Err(error) = run_persistent() {
            eprintln!("qj-r169-native: {error}");
            std::process::exit(2);
        }
        return;
    }
    match run() {
        Ok(output) => {
            println!(
                "{}",
                serde_json::to_string(&output).expect("JSON serialization")
            );
        }
        Err(error) => {
            if error.starts_with("Usage:") || error.starts_with("unknown argument") {
                eprintln!("{error}");
            } else {
                eprintln!("exactjoin: {error}");
            }
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod ablation_cli_tests {
    use super::parse_bushy_features;

    #[test]
    fn parses_only_the_requested_mechanisms() {
        let f = parse_bushy_features("fda").unwrap();
        assert!(f.edge_bijection_cherry_lb && f.active_core_collapse && f.lindp_seeding);
        assert!(!f.single_cherry_linearity && !f.expanding_kernel && !f.canonical_spine);
        let all = parse_bushy_features("all").unwrap();
        let none = parse_bushy_features("none").unwrap();
        let flags = |c: super::bnb_config::SupportBnbConfig| {
            [
                c.edge_bijection_cherry_lb,
                c.single_cherry_linearity,
                c.expanding_kernel,
                c.active_core_collapse,
                c.canonical_spine,
                c.lindp_seeding,
                c.two_cherry_search,
            ]
        };
        assert_eq!(flags(all), [true; 7]);
        assert_eq!(flags(none), [false; 7]);
        for invalid in ["", "aaf", "ah", "a,b"] {
            assert!(parse_bushy_features(invalid).is_err());
        }
    }

    #[test]
    fn shape_bound_requires_explicit_bushy_dispatch() {
        let parse = |args: &[&str]| super::parse_options(args.iter().map(|arg| (*arg).to_owned()));
        let default = parse(&["--input", "-", "--algorithm", "bushy-ikkbz"]).unwrap();
        assert!(!default.bushy_config.shape_bound);
        assert!(!default.bushy_config.cherry_quotient);
        let quotient = parse(&["--input", "-", "--algorithm", "bushy-ikkbz", "--cherry-quotient"]).unwrap();
        assert!(quotient.bushy_config.cherry_quotient);
        assert!(parse(&["--input", "-", "--cherry-quotient"]).is_err());
        assert!(!default.bushy_config.local_shape_bound);
        let local = parse(&["--input", "-", "--algorithm", "bushy-ikkbz", "--local-shape-bound"]).unwrap();
        assert!(local.bushy_config.local_shape_bound && !local.bushy_config.shape_cherry_classes);
        let classes = parse(&["--input", "-", "--algorithm", "bushy-ikkbz", "--local-shape-classes"]).unwrap();
        assert!(classes.bushy_config.local_shape_bound && classes.bushy_config.shape_cherry_classes);
        assert!(parse(&["--input", "-", "--local-shape-bound"]).is_err());
        for args in [
            &["--input", "-", "--shape-bound"][..],
            &["--algorithm", "dpccp", "--input", "-", "--shape-bound"][..],
        ] {
            assert_eq!(
                parse(args).err().unwrap(),
                "--shape-bound requires --algorithm bushy-ikkbz"
            );
        }
        assert!(parse(&["--help"])
            .err()
            .unwrap()
            .contains("[--shape-bound]"));
    }

    #[test]
    fn cyclic_wings_require_explicit_supported_dispatch() {
        let parse = |args: &[&str]| super::parse_options(args.iter().map(|arg| (*arg).to_owned()));
        for name in ["bushy-ikkbz", "cyclic-bnb"] {
            assert!(
                !parse(&["--input", "-", "--algorithm", name])
                    .unwrap()
                    .bushy_config
                    .cyclic_wings
            );
            assert!(
                parse(&["--input", "-", "--algorithm", name, "--cyclic-wings"])
                    .unwrap()
                    .bushy_config
                    .cyclic_wings
            );
        }
        for name in ["all", "dpccp", "support-bnb", "cyclic-bnb-local"] {
            assert_eq!(
                parse(&["--input", "-", "--algorithm", name, "--cyclic-wings"])
                    .err()
                    .unwrap(),
                "--cyclic-wings requires --algorithm bushy-ikkbz or cyclic-bnb"
            );
        }
    }
}

#[cfg(test)]
mod mask_dispatch_tests {
    fn decode_selected<'a>(
        bytes: &'a [u8],
        name: Option<&str>,
    ) -> Result<Vec<NativeCase<'a>>, String> {
        Decoded::parse(bytes)?.selected(name)
    }

    use super::*;

    #[test]
    fn selects_each_case_independently_even_after_a_wide_key() {
        let high = (1u128 << 64).to_string();
        let wire = json!({"cases":[
            {"name":"high", "n":65, "m":0, "edges":[], "cards":{(high):"7"}},
            {"name":"small", "n":64, "m":0, "edges":[], "cards":{"1":"9"}}
        ]})
        .to_string();
        let cases = decode_selected(wire.as_bytes(), None).unwrap();
        assert!(
            matches!(&cases[..], [NativeCase::Wide(c), NativeCase::Small(s)]
            if c.cards[&(1 << 64)] == "7" && s.cards[&1] == "9")
        );
        assert!(matches!(
            decode_selected(wire.as_bytes(), Some("small"))
                .unwrap()
                .as_slice(),
            [NativeCase::Small(_)]
        ));
    }

    #[test]
    fn mixed_width_batch_preserves_order_and_validates_both_plans() {
        let edges: Vec<_> = (1..65).map(|v| [0, v]).collect();
        let input = json!({"cases":[
            {"name":"small", "n":2, "m":1, "edges":[[0,1]], "cards":{"1":"1", "2":"1", "3":"5/2"}},
            {"name":"wide", "n":65, "m":64, "edges":edges,
             "base_cards":vec!["1";65], "edge_selectivities":vec!["1";64]}
        ]})
        .to_string();
        assert!(matches!(
            &decode_selected(input.as_bytes(), None).unwrap()[..],
            [NativeCase::Small(_), NativeCase::Wide(_)]
        ));
        let opts = parse_options(
            ["--input", "-", "--algorithm", "bushy-ikkbz"]
                .map(str::to_owned)
                .into_iter(),
        )
        .unwrap();
        let run = run_request(input.as_bytes(), &opts, 0).unwrap();
        let rows = run["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        for (row, (name, cost)) in rows.iter().zip([("small", "5/2"), ("wide", "64")]) {
            assert_eq!(row["case"], name);
            assert_eq!(row["value"], cost);
            assert_eq!(row["plan_valid"], true);
        }
    }

    #[test]
    fn exact_auto_routes_all_four_regimes_and_matches_dpccp() {
        let input = json!({"cases":[
            // 1. Explicit table (4-path)
            {
                "name": "tbl", "n": 4, "m": 3, "edges": [[0,1],[1,2],[2,3]],
                "cards": {"1":"1","2":"1","4":"1","8":"1","3":"1","6":"100","12":"1","7":"100","14":"100","15":"1"}
            },
            // 2. Factorized tree (7-vertex release obstruction)
            {
                "name": "tree", "n": 7, "m": 6,
                "edges": [[0,1],[1,2],[2,3],[3,4],[1,5],[2,6]],
                "base_cards": ["1","10000","10000","10000","1","1","1"],
                "edge_selectivities": ["1/10000","1/100","1/100","1/10000","1/2","1/4"],
                "cardinality_floor": "0"
            },
            // 3. Factorized cyclic with pendant wing (triangle + 2-leaf twig)
            {
                "name": "cwing", "n": 5, "m": 5,
                "edges": [[0,1],[1,2],[0,2],[0,3],[3,4]],
                "base_cards": ["10","10","10","100","100"],
                "edge_selectivities": ["1/10","1/10","1/10","1/50","1/50"],
                "cardinality_floor": "0"
            },
            // 4. Pure-core factorized cyclic (4-cycle, no pendant leaves)
            {
                "name": "ccore", "n": 4, "m": 4,
                "edges": [[0,1],[1,2],[2,3],[3,0]],
                "base_cards": ["10","20","30","40"],
                "edge_selectivities": ["1/5","1/10","1/4","1/8"],
                "cardinality_floor": "0"
            }
        ]})
        .to_string();

        let auto_opts = parse_options(
            ["--input", "-", "--algorithm", "exact-auto"]
                .map(str::to_owned)
                .into_iter(),
        )
        .unwrap();
        let dp_opts = parse_options(
            ["--input", "-", "--algorithm", "dpccp"]
                .map(str::to_owned)
                .into_iter(),
        )
        .unwrap();
        let auto_rows = run_request(input.as_bytes(), &auto_opts, 0).unwrap()["results"]
            .as_array()
            .unwrap()
            .clone();
        let dp_rows = run_request(input.as_bytes(), &dp_opts, 0).unwrap()["results"]
            .as_array()
            .unwrap()
            .clone();
        assert_eq!(auto_rows.len(), 4);
        assert_eq!(auto_rows[0]["dispatch_engine"], "bf-dense-table");
        assert_eq!(auto_rows[1]["dispatch_engine"], "tree-bnb-quotient");
        assert_eq!(auto_rows[1]["value"], "425/8");
        assert!(matches!(
            auto_rows[2]["dispatch_engine"].as_str(),
            Some("cyclic-wings" | "bf-dense-cyclic")
        ));
        assert_eq!(auto_rows[3]["dispatch_engine"], "bf-dense-cyclic");
        for (a, d) in auto_rows.iter().zip(dp_rows.iter()) {
            assert_eq!(a["algorithm"], "exact-auto");
            assert_eq!(a["plan_valid"], true);
            assert_eq!(a["value"], d["value"], "mismatch on case {}", a["case"]);
        }
    }
}
