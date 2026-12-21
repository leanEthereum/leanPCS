// Part of this repository: v5c's (v5z's) counterpart of the earlier contract's `lean.rs` (removed; its helpers `nat`, `base`,
// `list` moved here). MIT OR Apache-2.0; see AGENTS.md.
//! The v5c contract's recorded graph as a Lean term (`formal/Evm5/Evm5/Graph.lean`), as the earlier contract's was
//! written to `formal/Implementation/Graph.lean` (now frozen: its generator left with that contract).
//!
//! The graph is what [`crate::v5z::contract`] compiles: `quotient::v5z::verifier::reduce` run on the recorder, with
//! the outputs the fields of the three PCS claims it checks declared. [`render`] writes it, with the constants the
//! reduction reads (the transcript's name, `τ` of `rows_vanishing(h)`, v5z's pins' points and Lagrange weights,
//! `γ = point(2^h)`, `Y³`, the limb coordinates and their scale), as Lean definitions; the test
//! `graph5_lean_is_current` fails when the checked-in file is not what [`render`] writes now (run it with
//! `UPDATE_LEAN=1` to rewrite the file).
//!
//! **Stale since 2026-12-19** (`docs/night/eipfaithful.md`): the deployed contract is now v5d, the PIOP contract of a
//! leanPCS proof frame (the transcript `membership-v5d`, its label the resolved claim, the circuit's commitment a
//! constant of the code, `pcs_statement` of its claims returned), which `formal/Evm5` (v5c, claims declared in a
//! frame of PCS claims, the commitment in storage) does not state. [`render`] keeps writing the graph in `Evm5`'s form
//! (the commitment's constants as its storage words, the input's offsets as v5c's calldata's), and
//! `graph5_lean_is_current` is ignored until `formal/` is ported.

use std::fmt::Write;

use primitives::field::{F64, F192};
use quotient::domain::point;
use quotient::v5z::NAME;
use quotient::v5z::circuit::{pins, rows_vanishing};
use quotient::v5z::verifier::{limb_coordinates, y3};

use quotient::circuit::LOG_ROWS;
use quotient::opening::Commitment;

use crate::codegen::{Ending, Word};
use crate::record::Node;
use crate::v5z::{Recorded, deployed};

/// An element of `E` as a Lean numeral: its limbs `c0 + 2^64 c1 + 2^128 c2`, in hexadecimal.
fn nat(x: F192) -> String {
    let wide = (x.c2 as u128) << 64 | x.c1 as u128;
    if wide == 0 {
        format!("0x{:x}", x.c0)
    } else {
        format!("0x{wide:x}{:016x}", x.c0)
    }
}

/// An element of `K` as a Lean numeral, in hexadecimal.
fn base(x: F64) -> String {
    format!("0x{:x}", x.0)
}

/// A Lean list of `items`, each shown by `show`.
fn list<T>(items: impl IntoIterator<Item = T>, show: impl Fn(T) -> String) -> String {
    let items: Vec<String> = items.into_iter().map(show).collect();
    format!("[{}]", items.join(", "))
}

/// An output word as `formal/Evm5` states it.
enum Lw {
    Node(u32),
    Calldata(usize),
    StoredRoot,
    StoredOod,
}

/// The outputs and claims as `formal/Evm5` states them: on the previous PCS (PCS claim version 1, 32-byte roots, so
/// one word a root: `W`'s at calldata 64, `T`'s at 96), as the Lean's `Statement5` frames its claims. The graph's
/// nodes do not depend on the PCS; leanPCS's 40-byte roots add a second output word a claim (the top 8 bytes at
/// calldata 96 and 136) and move `T`'s root to calldata 104, which this drops and moves back. Each claim is
/// `(root, answer, point, value)`, indices into the returned outputs.
#[allow(clippy::type_complexity)]
fn previous_pcs(
    outputs: &[Word],
    claims: &[evm_link::LeanClaimWords],
) -> (Vec<Lw>, Vec<(usize, usize, Vec<usize>, usize)>) {
    let dropped: Vec<usize> = claims
        .iter()
        .filter(|c| c.root[1] != c.ood)
        .map(|c| {
            assert!(
                matches!(outputs[c.root[1]], Word::Calldata(_)),
                "a root's tail is read from calldata"
            );
            c.root[1]
        })
        .collect();
    let at = |i: usize| i - dropped.iter().filter(|&&d| d < i).count();
    let kept = outputs
        .iter()
        .enumerate()
        .filter(|(i, _)| !dropped.contains(i))
        .map(|(_, w)| match *w {
            // v5d's input: the claim's 34 bytes before the statement; `W`'s root at 98, `T`'s at 138.
            Word::Calldata(138) => Lw::Calldata(96),
            Word::Calldata(o) => Lw::Calldata(o - 34),
            Word::Node(k) => Lw::Node(k),
            Word::Index(0, _) => Lw::StoredRoot,
            Word::Index(..) => Lw::StoredOod,
        })
        .collect();
    let claims = claims
        .iter()
        .map(|c| {
            (
                at(c.root[0]),
                at(c.ood),
                c.point.iter().map(|&x| at(x)).collect(),
                at(c.value),
            )
        })
        .collect();
    (kept, claims)
}

/// The Lean file: the graph's nodes, the values it requires nonzero, the words the contract writes and how the
/// three calls split them, and the constants.
pub fn render() -> String {
    let Recorded {
        graph,
        outputs,
        ending,
        inputs,
    } = deployed(
        LOG_ROWS,
        &Commitment {
            root: [0xa5; 40],
            ood: F192::new(1, 2, 3),
        },
    );
    let Ending::Statement(claims) = ending else {
        unreachable!("the deployed contract returns its claims' statement")
    };
    let (outputs, claims) = previous_pcs(&outputs, &claims);
    let mut out = String::new();
    // Writing to a `String` does not fail.
    macro_rules! ln {
        ($($arg:tt)*) => { writeln!(out, $($arg)*).unwrap() };
    }
    let numbered = |items: Vec<String>| -> String {
        let n = items.len();
        let lines: Vec<String> = items
            .into_iter()
            .enumerate()
            .map(|(i, text)| format!("  {text}{}\n", if i + 1 < n { "," } else { "" }))
            .collect();
        lines.concat()
    };
    ln!("-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.");
    ln!(
        "-- Generated by `crates/membership/evm/src/lean5.rs` (`render`) from the graph `crates/membership/evm/src/v5z.rs` compiles for"
    );
    ln!(
        "-- the deployed v5c contract (`deployed({LOG_ROWS})`). Do not edit: `UPDATE_LEAN=1 cargo test -p evm graph5_lean_is_current`"
    );
    ln!("-- rewrites it, and the test fails while it is stale.");
    ln!("import Implementation.Node");
    ln!();
    ln!("/-!");
    ln!("# The deployed v5c contract's graph");
    ln!();
    ln!(
        "`quotient::v5z::verifier::reduce` run on `crates/membership/evm/src/record.rs`'s recorder, at `2^{LOG_ROWS}` rows: {} nodes,",
        graph.nodes.len()
    );
    ln!(
        "{} values required nonzero, {} output words, {} PCS claims checked declared, {inputs} scalars of the proof read.",
        graph.nonzero.len(),
        outputs.len(),
        claims.len()
    );
    ln!("-/");
    ln!();
    ln!("namespace Evm5.Emitted");
    ln!();
    ln!("open Implementation Implementation.Node");
    ln!();
    ln!("/-- The rows: `2^logRows`. -/");
    ln!("def logRows : Nat := {LOG_ROWS}");
    ln!();
    ln!("/-- The scalars of the proof the graph reads. -/");
    ln!("def inputs : Nat := {inputs}");
    ln!();
    ln!("/-- The nodes, in the order recorded: node `i` reads only nodes below `i`. -/");
    ln!("def nodes : List Node := [");
    let nodes = graph.nodes.iter().map(|node| match *node {
        Node::Const([c0, c1, c2]) => format!("const {}", nat(F192::new(c0, c1, c2))),
        Node::Statement(k) => format!("statement {k}"),
        Node::Root(k) => format!("root {k}"),
        Node::Input(i) => format!("input {i}"),
        Node::Add(a, b) => format!("add {a} {b}"),
        Node::Mul(a, b) => format!("mul {a} {b}"),
        Node::Frobenius(a) => format!("frob {a}"),
        Node::Seed => "seed".to_string(),
        Node::Hash(state, scalars, k) => format!("hash {state} {}", list(&scalars[..k as usize], |x| x.to_string())),
        Node::Low(a) => format!("low {a}"),
    });
    out.push_str(&numbered(nodes.collect()));
    ln!("]");
    ln!();
    ln!("/-- The values the contract requires nonzero, in the order checked. -/");
    ln!("def nonzero : List Nat := {}", list(&graph.nonzero, |x| x.to_string()));
    ln!();
    ln!("/-- The words the contract writes, each once: the fields of the claims it checks declared. -/");
    ln!("def outputs : List Word := [");
    let words = outputs.iter().map(|word| match word {
        Lw::Node(id) => format!("Word.node {id}"),
        Lw::Calldata(offset) => format!("Word.calldata {offset}"),
        Lw::StoredRoot => "Word.storedRoot".to_string(),
        Lw::StoredOod => "Word.storedOod".to_string(),
    });
    out.push_str(&numbered(words.collect()));
    ln!("]");
    ln!();
    ln!(
        "/-- Each PCS claim, in order: the output words of its root, its out-of-domain answer, its point, its value. -/"
    );
    ln!(
        "def claims : List (Nat × Nat × List Nat × Nat) := {}",
        list(&claims, |c| format!(
            "({}, {}, {}, {})",
            c.0,
            c.1,
            list(&c.2, |x| x.to_string()),
            c.3
        ))
    );
    ln!();
    ln!("/-- The transcript's name (`quotient::v5z::NAME`), the label's first bytes. -/");
    ln!("def name : List Nat := {}", list(NAME, |b| format!("0x{b:02x}")));
    ln!();
    let h = LOG_ROWS + 1;
    ln!("/-- `quotient::v5z::circuit::rows_vanishing({h})`. -/");
    ln!("def tau : List Nat := {}", list(rows_vanishing(h), base));
    ln!();
    let (points, weights) = pins();
    ln!("/-- `quotient::v5z::circuit::pins()`: the pinned cells' points `p_k`. -/");
    ln!("def pinPoints : List Nat := {}", list(points.iter(), |&x| base(x)));
    ln!();
    ln!("/-- `quotient::v5z::circuit::pins()`: their Lagrange weights `1 / Π_(j ≠ k) (p_k + p_j)`. -/");
    ln!("def pinWeights : List Nat := {}", list(weights.iter(), |&x| base(x)));
    ln!();
    ln!("/-- `γ = point(2^{h})`, the label offset of the `ṽ` cells. -/");
    ln!("def gamma : Nat := {}", base(point(1 << h)));
    ln!();
    ln!("/-- `quotient::v5z::verifier::y3()`: `Y³ = Y + 1`. -/");
    ln!("def y3 : Nat := {}", nat(y3()));
    ln!();
    let ([e0, e1], scale) = limb_coordinates();
    ln!(
        "/-- `quotient::v5z::verifier::limb_coordinates()`: `Y² / (1 + Y²)`, `Y / (1 + Y)`, `1 / ((1 + Y) (1 + Y²))`. -/"
    );
    ln!("def e0 : Nat := {}", nat(e0));
    ln!("def e1 : Nat := {}", nat(e1));
    ln!("def scale : Nat := {}", nat(scale));
    ln!();
    ln!("end Evm5.Emitted");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph_path() -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../formal/Evm5/Evm5/Graph.lean")
    }

    /// The checked-in Lean graph is the deployed v5c contract's graph in the form `formal/Evm5` states (the previous
    /// PCS's claims, 32-byte roots: [`previous_pcs`]): `UPDATE_LEAN=1` rewrites it.
    #[test]
    #[ignore = "stale since 2026-12-19: v5d (docs/night/eipfaithful.md) is not what formal/Evm5 states"]
    fn graph5_lean_is_current() {
        let rendered = render();
        let path = graph_path();
        if std::env::var_os("UPDATE_LEAN").is_some() {
            std::fs::create_dir_all(path.parent().unwrap()).expect("the Lean directory");
            std::fs::write(&path, &rendered).expect("the Lean graph written");
            return;
        }
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            current == rendered,
            "{} is stale: run `UPDATE_LEAN=1 cargo test -p evm graph5_lean_is_current`",
            path.display()
        );
    }
}
