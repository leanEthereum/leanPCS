// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The ML-DSA-87 circuit for OpenSSL's key, for its Lean transcription (`formal/Spec/Mldsa/Circuit`): this writes
//! `formal/Spec/Mldsa/Circuit/Data.lean`, the public key, the expanded key and what the Rust's circuit is, which
//! `lake exe mldsa-circuit-check` checks the Lean's `build Data.key` against (and evaluates the pole condition on),
//! and `formal/Spec/Mldsa/Circuit/Index.lean`, the circuit's index commitment ([`setup`]'s: the root and the
//! out-of-domain answer, a constant of the PIOP contract's code), which `lake exe mldsa-soundness-check` checks the
//! Lean's leanPCS commitment of the Lean's padded wiring against (`Security.Mldsa.deployedIndexCheck`).
//!
//! **The data.** The expanded key (`ExpandedKey`: `t̂[i][s]` for `i < 8, s < 256`, then `Â[i][j][s]` for `i < 8,
//! j < 7, s < 256`, in that order, each value in `[0, q)` as three big-endian bytes, in hexadecimal); OpenSSL's public
//! key (the vector file's `pk`, in hexadecimal), which `mldsa-soundness-check` expands to the key; the rows count,
//! the rows used, the inputs' count, the packing rows; `half::peel`'s counts on the padded wiring
//! (`HalfCircuit::of`); and four digests: of the rows, the inputs, the wiring and the padded wiring, each as
//! `Spec.Membership.sigmaDigest` (the Keccak-256 of the Keccak-256 digests of runs of `2^12` items, each item's words
//! four little-endian bytes): a row is three words, its sources `X, Y, C` coded as [`src_code`] (`0, 1, 2` the
//! constants `0, 1, 3`, `3 + r` row `r`, `2^32 − 1` a free cell), an input one word (its row), a cell one word (its
//! successor).
//!
//! `mldsa_circuit_data_is_current` fails when a checked-in file differs from what this writes; `LEAN_WRITE=1` writes
//! them.

use std::fmt::Write as _;

use mldsa_circuit::circuit::{build, setup};
use mldsa_circuit::vectors::{field, hex, openssl};
use primitives::hash::hash;
use quotient::circuit::{Circuit, Src};
use quotient::half::peel;
use quotient::v5z::circuit::HalfCircuit;

const OUT: &str = "../../../formal/Spec/Mldsa/Circuit/Data.lean";
const INDEX_OUT: &str = "../../../formal/Spec/Mldsa/Circuit/Index.lean";

/// The generated module's head.
const HEADER: &str = r#"module

public import Spec.Mldsa.Circuit.Verify

/-!
# ML-DSA-87's circuit: OpenSSL's key and the Rust's circuit (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): OpenSSL 3.6.2's ML-DSA-87 key expanded (`ExpandedKey::of`,
`crates/mldsa/circuit/tests/vectors/openssl_mldsa87.txt`), its public key (`pkHex`, which `mldsa-soundness-check`
expands to the key), and what the Rust's circuit for it is (`circuit::build`, `2^23` rows): its counts, `half::peel`'s
counts on its padded wiring, and the digests of its rows, inputs, wiring and padded wiring, which
`lake exe mldsa-circuit-check` checks the Lean's `build key` against (`Test/MldsaCircuit.lean` says how they are
computed).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit.Data

"#;

/// The index file's head.
const INDEX_HEADER: &str = r#"module

public import Spec.Membership.Index

/-!
# ML-DSA-87's circuit: the deployed index commitment (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): the commitment of the wiring table of the circuit for OpenSSL's key
(`circuit::setup`, `2^23` rows, `2^25` words), its 40-byte root and its out-of-domain answer, a constant of the PIOP
contract's code. `lake exe mldsa-soundness-check` checks it is leanPCS's commitment with Keccak-f[1600] of the Lean's
index words (`Security.Mldsa.deployedIndexCheck`).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit.Data

open Spec.Field

"#;

/// Bytes as a Lean list literal.
fn bytes(b: &[u8]) -> String {
    let items: Vec<String> = b.iter().map(|x| format!("0x{x:02x}")).collect();
    format!("[{}]", items.join(", "))
}

/// A source as one word: the constants `0, 1, 3` as `0, 1, 2`, row `r` as `3 + r`, a free cell as `2^32 − 1`.
fn src_code(s: Src) -> u32 {
    match s {
        Src::Zero => 0,
        Src::One => 1,
        Src::Three => 2,
        Src::Row(r) => 3 + r,
        Src::Free => u32::MAX,
    }
}

/// The Keccak-256 of the Keccak-256 digests of the runs of `2^12` items, each item's words four little-endian bytes.
fn digest(items: &[Vec<u32>]) -> [u8; 32] {
    let runs: Vec<u8> = items
        .chunks(1 << 12)
        .flat_map(|run| hash(&run.iter().flatten().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()))
        .collect();
    hash(&runs)
}

/// A long hexadecimal string as a Lean string literal, `100` digits a line (string gaps).
fn lean_string(hex: &str) -> String {
    let lines: Vec<&str> = hex
        .as_bytes()
        .chunks(100)
        .map(|c| std::str::from_utf8(c).unwrap())
        .collect();
    format!("\"{}\"", lines.join("\\\n  "))
}

/// Values below `2^24` as three big-endian bytes each, in hexadecimal.
fn values_hex(values: impl Iterator<Item = i64>) -> String {
    values
        .map(|x| {
            assert!((0..1 << 24).contains(&x));
            format!("{x:06x}")
        })
        .collect()
}

/// The two files' texts: `Data.lean`'s and `Index.lean`'s.
fn render() -> (String, String) {
    let (key, _, [w, _]) = openssl();
    let (mut circuit, _) = build(&key, &w);
    let Circuit {
        log_rows,
        used_rows,
        rows,
        inputs,
        sigma,
        packing,
    } = &circuit;
    let half = HalfCircuit::of(&circuit);
    let p = peel(&half.sigma);
    assert!(p.complete(), "the pole condition");
    let row_words: Vec<Vec<u32>> = rows
        .iter()
        .map(|r| vec![src_code(r.x), src_code(r.y), src_code(r.c)])
        .collect();
    let words = |v: &[u32]| v.iter().map(|&x| vec![x]).collect::<Vec<_>>();
    let mut out = String::new();
    out += HEADER;
    let t_hat = values_hex(key.t_hat.iter().flatten().copied());
    let a_hat = values_hex(key.a_hat.iter().flatten().flatten().copied());
    writeln!(
        out,
        "/-- `t̂[i][s]` (`i < 8`, `s < 256`), three big-endian bytes each. -/"
    )
    .unwrap();
    writeln!(out, "def tHatHex : String :=\n  {}\n", lean_string(&t_hat)).unwrap();
    writeln!(
        out,
        "/-- `Â[i][j][s]` (`i < 8`, `j < 7`, `s < 256`), three big-endian bytes each. -/"
    )
    .unwrap();
    writeln!(out, "def aHatHex : String :=\n  {}\n", lean_string(&a_hat)).unwrap();
    writeln!(
        out,
        "/-- OpenSSL's public key (the vector file's `pk`, `2592` bytes), in hexadecimal. -/"
    )
    .unwrap();
    writeln!(out, "def pkHex : String :=\n  {}\n", lean_string(&hex(&field("pk")))).unwrap();
    let nat = |name: &str, doc: &str, v: usize| format!("/-- {doc} -/\ndef {name} : Nat := {v}\n\n");
    let st = |name: &str, doc: &str, v: &str| format!("/-- {doc} -/\ndef {name} : String :=\n  \"{v}\"\n\n");
    out += &nat("logRows", "The circuit's rows, as a power of two.", *log_rows);
    out += &nat("rows", "The circuit's rows.", rows.len());
    out += &nat("usedRows", "The rows the circuit uses (`used_rows`).", *used_rows);
    out += &nat("inputs", "The input rows (bits).", inputs.len());
    out += &nat("packingStart", "The first packing row.", packing.0);
    out += &nat("packingLen", "The packing rows.", packing.1);
    out += &nat("peelTerms", "`half::peel`'s terms on the padded wiring.", p.terms);
    out += &nat("peelResolved", "`half::peel`'s resolved terms.", p.resolved);
    out += &nat(
        "peelDoubles",
        "`half::peel`'s terms resolved at a double pole.",
        p.at_double_poles,
    );
    out += &st("rowsDigest", "The rows' digest.", &hex(&digest(&row_words)));
    out += &st("inputsDigest", "The inputs' digest.", &hex(&digest(&words(inputs))));
    out += &st("sigmaDigest", "The wiring's digest.", &hex(&digest(&words(sigma))));
    out += &st(
        "paddedSigmaDigest",
        "The padded wiring's digest.",
        &hex(&digest(&words(&half.sigma))),
    );
    out += "end Spec.Mldsa.Circuit.Data\n\nend\n";
    let (_, _, commitment) = setup(&mut circuit);
    let mut index = String::from(INDEX_HEADER);
    writeln!(
        index,
        "/-- The index commitment's root. -/\ndef indexRoot : Bytes :=\n  {}\n",
        bytes(&commitment.root)
    )
    .unwrap();
    let ood = commitment.ood;
    writeln!(
        index,
        "/-- The index commitment's out-of-domain answer. -/\ndef indexOod : E :=\n  E.ofLimbs (K.ofLane 0x{:016x}) \
         (K.ofLane 0x{:016x}) (K.ofLane 0x{:016x})\n",
        ood.c0, ood.c1, ood.c2
    )
    .unwrap();
    index += "/-- **The deployed index commitment** (`circuit::setup`'s, of `build(&key, _)` for OpenSSL's key). -/\n\
              def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot, indexOod⟩\n\n\
              end Spec.Mldsa.Circuit.Data\n\nend\n";
    (out, index)
}

#[test]
fn mldsa_circuit_data_is_current() {
    let (data, index) = render();
    for (file, text) in [(OUT, data), (INDEX_OUT, index)] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
        if std::env::var_os("LEAN_WRITE").is_some() {
            std::fs::write(&path, &text).expect("write the data");
        }
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(current == text, "{file} is stale: run this test with LEAN_WRITE=1");
    }
}
