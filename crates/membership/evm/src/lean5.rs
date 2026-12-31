// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The deployed membership contract's recorded graph as Lean data, `formal/LeanPCS/Spec/Membership/Data/Graph.lean`
//! (`LeanPCS.Spec.Evm.Graph`, which `LeanPCS.Spec.Evm.run` gives its meaning): the graph [`crate::v5z::contract`] compiles for the
//! membership circuit's index commitment at `2^22` rows, its nodes and words in [`crate::lean_evm`]'s mapping (the one
//! `lake exe evm-graph-diff` checks against the bytecode on revm), its claims, the seed's prefix (the transcript's name
//! and the circuit's IV), the resolved claim's lengths and the input's.
//!
//! `graph_lean_is_current` fails when the checked-in file is not what [`render`] writes now; `UPDATE_LEAN=1` rewrites
//! it.

use quotient::circuit::{LOG_ROWS, membership};
use quotient::statement::{KEY_BYTES, MSG_BYTES};
use quotient::v5z::NAME;
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::verifier::iv;

use crate::codegen::{CLAIM_BYTES, Ending};
use crate::lean_evm::{node, word};
use crate::v5z::{INPUT_LEN, deployed};

/// A node of [`crate::lean_evm`]'s text as a `LeanPCS.Spec.Evm.Node` term.
fn lean_node(text: &str) -> String {
    let t: Vec<&str> = text.split(' ').collect();
    match t[0] {
        "c" => format!(".const ⟨K.ofLane {}, K.ofLane {}, K.ofLane {}⟩", t[1], t[2], t[3]),
        "d" => format!(".calldata {} {}", t[1], t[2]),
        "+" => format!(".add {} {}", t[1], t[2]),
        "*" => format!(".mul {} {}", t[1], t[2]),
        "f" => format!(".frob {}", t[1]),
        "S" => ".shakeSeed".into(),
        "h" => format!(".hash {} {} {}", t[1], t[2], t[3]),
        "l" => format!(".low {}", t[1]),
        "w" => format!(".wide {} {}", t[1], t[2]),
        other => panic!("a membership graph's node {other}"),
    }
}

/// A word of [`crate::lean_evm`]'s text as a `LeanPCS.Spec.Evm.Word` term.
fn lean_word(text: &str) -> String {
    let (tag, rest) = text.split_at(1);
    match tag {
        "n" => format!(".node {rest}"),
        "d" => format!(".calldata {rest}"),
        "c" => format!(".const 0x{rest}"),
        other => panic!("a word {other}"),
    }
}

/// The Lean file.
pub fn render() -> String {
    let index = Index::new(&HalfCircuit::of(&membership())).commitment();
    let recorded = deployed(LOG_ROWS, &index);
    let Ending::Statement(claims) = &recorded.ending else {
        unreachable!("the deployed contract returns its claims' statement")
    };
    let chunks: Vec<Vec<String>> = recorded
        .graph
        .nodes
        .chunks(256)
        .map(|c| c.iter().map(|n| lean_node(&node(n))).collect())
        .collect();
    let mut out = String::from("module\n\npublic import LeanPCS.Spec.Evm.Graph\n\n");
    out.push_str(&format!(
        "/-!\n# Membership: the deployed contract's graph (generated)\n\nWritten by `crates/membership/evm/src/lean5.rs` \
         (`render`; checked by `graph_lean_is_current`, `UPDATE_LEAN=1`\nrewrites it): the graph \
         `crates/membership/evm/src/v5z.rs` compiles for the membership circuit's index commitment\nat `2^{LOG_ROWS}` \
         rows (`quotient::v5z::verifier::reduce` on the recorder), {} nodes, {} values required nonzero, {}\nPCS \
         claims.\n-/\n\n",
        recorded.graph.nodes.len(),
        recorded.graph.nonzero.len(),
        claims.len()
    ));
    out.push_str("@[expose] public section\n\nnamespace LeanPCS.Spec.Membership.Data\n\nopen Spec.Field Spec.Evm\n\n");
    for (i, chunk) in chunks.iter().enumerate() {
        out.push_str(&format!(
            "/-- The graph's nodes `{}` to `{}`. -/\ndef graphNodes{i} : List Node := [\n  {}]\n\n",
            256 * i,
            256 * i + chunk.len() - 1,
            chunk.join(",\n  ")
        ));
    }
    let all: Vec<String> = (0..chunks.len()).map(|i| format!("graphNodes{i}")).collect();
    let o = &recorded.outputs;
    let w = |k: usize| lean_word(&word(&o[k]));
    let claim_terms: Vec<String> = claims
        .iter()
        .map(|c| {
            let point: Vec<String> = c.point.iter().map(|&k| w(k)).collect();
            format!(
                "⟨{}, {}, [{}], {}⟩",
                w(c.root[0]),
                w(c.root[1]),
                point.join(", "),
                w(c.value)
            )
        })
        .collect();
    let nonzero: Vec<String> = recorded.graph.nonzero.iter().map(u32::to_string).collect();
    let seed: Vec<String> = [NAME, &iv(&index)[..]]
        .concat()
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect();
    out.push_str(&format!(
        "/-- **The deployed contract's graph**. -/\ndef graph : Graph where\n  nodes := ({}).toArray\n  kernels := #[]\n  \
         zero := []\n  nonzero := [{}]\n  given := (0, 0)\n  claims := [\n    {}]\n  seedPrefix := [{}]\n  seedLen := \
         {CLAIM_BYTES}\n  keyLen := {KEY_BYTES}\n  msgLen := {MSG_BYTES}\n  inputLen := {INPUT_LEN}\n\n\
         end LeanPCS.Spec.Membership.Data\n\nend\n",
        all.join(" ++ "),
        nonzero.join(", "),
        claim_terms.join(",\n    "),
        seed.join(", ")
    ));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph_path() -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../formal/LeanPCS/Spec/Membership/Data/Graph.lean")
    }

    /// The checked-in Lean graph is the deployed contract's (`UPDATE_LEAN=1` rewrites it).
    #[test]
    fn graph_lean_is_current() {
        let rendered = render();
        let path = graph_path();
        if std::env::var_os("UPDATE_LEAN").is_some() {
            std::fs::write(&path, &rendered).expect("the Lean graph written");
            return;
        }
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            current == rendered,
            "{} is stale: run `UPDATE_LEAN=1 cargo test --release -p evm graph_lean_is_current`",
            path.display()
        );
    }
}
