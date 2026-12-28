//! Streaming protocol regression on the disjoint-box K4 construction (t = 4).
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn k4_nested_atom_on_atom_and_strict_cap() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_hybrid_exactjoin"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut request: Value = serde_json::from_str(include_str!("k4.json")).unwrap();
    for policy in ["keep", "project"] {
        request["solve"]["policy"] = json!(policy);
        writeln!(input, "{request}").unwrap();
    }
    request["solve"]["cap"] = json!("362086813");
    writeln!(input, "{request}").unwrap();
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let replies: Vec<Value> = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(replies.len(), 3);
    for r in &replies[..2] {
        assert_eq!(r["cost"], "362086813");
        assert_eq!(r["binary"], "1342332933");
        assert_eq!(r["flat"], "456022726");
        assert_eq!(r["full"], "107374182401");
        let root = r["tree"].as_array().unwrap();
        assert_eq!(root.len(), 4);
        assert!(
            root.iter()
                .any(|b| b.as_array().is_some_and(|children| children.len() == 3))
        );
        let triples = r["budgets"].as_array().unwrap();
        assert_eq!(triples.len(), 2);
        for t in [[0, 1, 1], [0, 1, 2]] {
            assert!(triples.contains(&json!(t)));
        }
    }
    assert!(replies[2]["cost"].is_null() && replies[2]["tree"].is_null());
}
