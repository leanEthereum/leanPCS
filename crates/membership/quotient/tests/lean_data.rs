// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The membership specification's generated data, `formal/Spec/Membership/Data/{Circuit,Index,Layout}.lean`: the
//! deployed circuit's padded wiring as its digest ([`sigma_digest`]) and its rows used, the index commitment (the
//! wiring table's root and out-of-domain answer, a constant of the contract's code), and the pruned layouts' lanes
//! (`layout::w_lane_shapes`, `layout::t_lane_shapes`) at `2^22` rows. The Lean computes each of them itself
//! (`Spec.Membership.{paddedSigma, indexCommitment, wLayout, tLayout}`) and checks it equal to these (the lanes by
//! `decide`, the wiring and the commitment by `lake exe membership-data-check`).
//!
//! `membership_lean_data_is_current` fails when a checked-in file is not what the Rust writes now;
//! `cargo test --release -p quotient --test lean_data -- --ignored write_membership_lean_data` rewrites them.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use pcs_claim::lean_pcs::LaneShape;
use primitives::hash::hash;
use quotient::circuit::{LOG_ROWS, membership};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::layout::{t_lane_shapes, w_lane_shapes};

fn data_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../formal/Spec/Membership/Data")
}

/// The wiring's digest (`Spec.Membership.sigmaDigest`): the Keccak-256 of the Keccak-256 digests of its runs of `2^12`
/// cells, each cell's successor four little-endian bytes.
fn sigma_digest(sigma: &[u32]) -> [u8; 32] {
    let runs: Vec<u8> = sigma
        .chunks(1 << 12)
        .flat_map(|run| hash(&run.iter().flat_map(|s| s.to_le_bytes()).collect::<Vec<u8>>()))
        .collect();
    hash(&runs)
}

fn bytes(b: &[u8]) -> String {
    let items: Vec<String> = b.iter().map(|x| format!("0x{x:02x}")).collect();
    format!("[{}]", items.join(", "))
}

fn shape(s: &LaneShape) -> String {
    match *s {
        LaneShape::Zero => ".zero".into(),
        LaneShape::Dense => ".dense".into(),
        LaneShape::Sparse {
            log_period,
            offset,
            len,
        } => format!("(.sparse {log_period} {offset} {len})"),
    }
}

/// A layout's 64 lanes as Lean, the lanes a commitment leaves out (trailing zero) shown as zero.
fn lanes(shapes: &[LaneShape]) -> String {
    let mut all: Vec<String> = shapes.iter().map(shape).collect();
    all.resize(64, ".zero".into());
    let rows: Vec<String> = all.chunks(8).map(|c| c.join(", ")).collect();
    format!("[{}]", rows.join(",\n    "))
}

const HEADER: &str = "module\n\n";

/// The three files' paths and texts.
fn lean_files() -> Vec<(PathBuf, String)> {
    let circuit = HalfCircuit::of(&membership());
    assert_eq!(circuit.log_rows, LOG_ROWS);
    let index = Index::new(&circuit);
    let commitment = index.commitment();
    let m = LOG_ROWS + 2;

    let mut c = String::from(HEADER);
    c.push_str("public import Spec.Membership.Half\n\n");
    c.push_str(
        "/-!\n# Membership: the circuit's data (generated)\n\nWritten by `crates/membership/quotient/tests/lean_data.rs` \
         (`write_membership_lean_data`; checked by\n`membership_lean_data_is_current`): the rows the deployed circuit \
         (`circuit::membership`, `2^22` rows) uses, and\nthe digest of its padded wiring (`half::padded_sigma`), \
         which `lake exe membership-data-check` checks the Lean's\n`paddedSigma (membership logRows)` against.\n-/\n\n",
    );
    c.push_str("@[expose] public section\n\nnamespace Spec.Membership.Data\n\n");
    writeln!(
        c,
        "/-- The rows the deployed circuit uses. -/\ndef circuitUsedRows : Nat := {}\n",
        circuit.used_rows
    )
    .unwrap();
    writeln!(
        c,
        "/-- `sigmaDigest` of the deployed circuit's padded wiring. -/\ndef circuitDigest : Bytes :=\n  {}\n",
        bytes(&sigma_digest(&circuit.sigma))
    )
    .unwrap();
    c.push_str(
        "/-- The deployed circuit's padded wiring, as the Lean builds it; a function of `()`: a compiled \
         constant would be\nevaluated when every program importing this module starts. -/\n\
         def circuitSigma (_ : Unit) : Array Nat := paddedSigma (membership logRows)\n\n\
         end Spec.Membership.Data\n\nend\n",
    );

    let mut i = String::from(HEADER);
    i.push_str("public import Spec.Membership.Index\n\n");
    i.push_str(
        "/-!\n# Membership: the deployed index commitment (generated)\n\nWritten by \
         `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by\n\
         `membership_lean_data_is_current`): the commitment of the membership circuit's wiring table (`2^22` rows), \
         its\n40-byte root and its out-of-domain answer, a constant of the deployed contract's code.\n-/\n\n",
    );
    i.push_str("@[expose] public section\n\nnamespace Spec.Membership.Data\n\nopen LeanVM.Parameters\n\n");
    writeln!(
        i,
        "/-- The index commitment's root. -/\ndef indexRoot : Bytes :=\n  {}\n",
        bytes(&commitment.root)
    )
    .unwrap();
    let ood = commitment.ood;
    writeln!(
        i,
        "/-- The index commitment's out-of-domain answer. -/\ndef indexOod : E :=\n  E.ofLimbs (K.ofLane 0x{:016x}) \
         (K.ofLane 0x{:016x}) (K.ofLane 0x{:016x})\n",
        ood.c0, ood.c1, ood.c2
    )
    .unwrap();
    i.push_str(
        "/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/\n\
         def indexCommitment : LeanPcs.Commitment := ⟨LeanPcs.digestOfBytes indexRoot, indexOod⟩\n\n\
         end Spec.Membership.Data\n\nend\n",
    );

    let mut l = String::from(HEADER);
    l.push_str("public import Spec.Membership.Layout\n\n");
    l.push_str(
        "/-!\n# Membership: the pruned layouts' lanes (generated)\n\nWritten by \
         `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by\n\
         `membership_lean_data_is_current`): the shapes of `W`'s and `T`'s 64 lanes at `2^22` rows \
         (`layout::w_lane_shapes`,\n`layout::t_lane_shapes`; `W`'s last lane, which its commitment leaves out, \
         zero). The Lean's own layouts are\nthese (`wLayout_eq`, `tLayout_eq`, by `decide`).\n-/\n\n",
    );
    l.push_str("@[expose] public section\n\nnamespace Spec.Membership.Data\n\n");
    writeln!(
        l,
        "/-- `W`'s lanes, `2^{}` words. -/\ndef wLayout : MaskedLayout :=\n  ⟨{}, {}⟩\n",
        m + 2,
        m + 2,
        lanes(&w_lane_shapes(m + 2))
    )
    .unwrap();
    writeln!(
        l,
        "/-- `T`'s lanes, `2^{}` words. -/\ndef tLayout : MaskedLayout :=\n  ⟨{}, {}⟩\n",
        m + 4,
        m + 4,
        lanes(&t_lane_shapes(m))
    )
    .unwrap();
    l.push_str(
        "end Spec.Membership.Data\n\nnamespace Spec.Membership\n\n/-- The Lean's `W` layout is the deployed one. -/\n\
         theorem wLayout_eq : wLayout = Data.wLayout := by decide\n\n/-- The Lean's `T` layout is the deployed one. \
         -/\ntheorem tLayout_eq : tLayout = Data.tLayout := by decide\n\n/--\ninfo: 'Spec.Membership.wLayout_eq' depends \
         on axioms: [propext]\n-/\n#guard_msgs in #print axioms wLayout_eq\n\n/--\ninfo: \
         'Spec.Membership.tLayout_eq' depends on axioms: [propext]\n-/\n#guard_msgs in #print axioms tLayout_eq\n\n\
         end Spec.Membership\n\nend\n",
    );

    let dir = data_dir();
    vec![
        (dir.join("Circuit.lean"), c),
        (dir.join("Index.lean"), i),
        (dir.join("Layout.lean"), l),
    ]
}

/// The checked-in Lean data are the Rust's: the deployed circuit's wiring and rows, its index commitment, the pruned
/// layouts' lanes.
#[test]
fn membership_lean_data_is_current() {
    for (path, text) in lean_files() {
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            current == text,
            "{} is stale: run `cargo test --release -p quotient --test lean_data -- --ignored write_membership_lean_data`",
            path.display()
        );
    }
}

/// Rewrites the Lean data files.
#[test]
#[ignore = "writes formal/Spec/Membership/Data"]
fn write_membership_lean_data() {
    for (path, text) in lean_files() {
        std::fs::write(&path, text).expect("the Lean data file is written");
    }
}
