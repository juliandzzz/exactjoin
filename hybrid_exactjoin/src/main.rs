//! One JSON request per line; exact quantities use integer/fraction strings.
use std::collections::HashMap;
use std::error::Error;
use std::io::{self, BufRead, Write};
use std::time::Instant;

use hybrid_exactjoin::{Mode, Policy, Query};
use num_rational::BigRational;
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    bases: Vec<String>,
    attrs: Vec<(usize, String)>,
    prices: Option<HashMap<usize, String>>,
    policy: Policy,
    mode: Mode,
    cap: Option<String>,
    #[serde(default)]
    compare: bool,
    budget_cap: Option<String>,
}

fn solve(req: Input) -> Result<Value, Box<dyn Error>> {
    let bases = req
        .bases
        .iter()
        .map(|b| b.parse())
        .collect::<Result<_, _>>()?;
    let attrs = req
        .attrs
        .iter()
        .map(|(e, f)| f.parse::<BigRational>().map(|x| (*e, x)))
        .collect::<Result<_, _>>()?;
    let prices = req
        .prices
        .map(|tab| {
            tab.into_iter()
                .map(|(s, c)| c.parse::<BigRational>().map(|v| (s, v)))
                .collect::<Result<_, _>>()
        })
        .transpose()?;
    let q = Query::new(bases, attrs, prices)?;
    let cap = req.cap.map(|x| x.parse::<BigRational>()).transpose()?;
    let start = Instant::now();
    let (result, stats) = hybrid_exactjoin::solve(&q, req.policy, req.mode, cap.as_ref());
    let ns = start.elapsed().as_nanos();
    let mut reply = json!({
        "cost": result.as_ref().map(|a|a.cost.to_string()),
        "tree": result.map(|a|a.tree),
        "stats": stats,
        "ns": ns,
    });
    if req.compare {
        for (key, mode) in [("binary", Mode::Binary), ("flat", Mode::Flat)] {
            reply[key] = json!(
                hybrid_exactjoin::solve(&q, req.policy, mode, None)
                    .0
                    .unwrap()
                    .cost
                    .to_string()
            );
        }
        reply["full"] = json!(q.full_atom().map(|v| v.to_string()));
    }
    if let Some(u) = req.budget_cap {
        reply["budgets"] = json!(q.budgets(&u.parse()?));
    }
    Ok(reply)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let result = run(serde_json::from_str(&line?)?)?;
        serde_json::to_writer(&mut stdout, &result)?;
        writeln!(stdout)?;
        stdout.flush()?;
    }
    Ok(())
}
#[derive(Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
enum Request {
    Solve(Input),
    Tariff {
        prices: Vec<String>,
        rows: Vec<usize>,
    },
}

fn run(req: Request) -> Result<Value, Box<dyn Error>> {
    match req {
        Request::Solve(input) => solve(input),
        Request::Tariff { prices, rows } => {
            let prices = prices
                .iter()
                .map(|p| p.parse())
                .collect::<Result<Vec<_>, _>>()?;
            Ok(json!(hybrid_exactjoin::tariff(&prices, &rows)?.to_string()))
        }
    }
}
