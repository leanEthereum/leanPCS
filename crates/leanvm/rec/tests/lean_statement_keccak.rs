// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's instances as `formal/Spec/Pi2` states them (`Spec.Pi2.Instance`), and the real proofs its differential runner
//! replays (`lake exe pi2-differential`), for π1-rec4 (`leanvm_rec::PI1`) in both row widths: D8t's rows of 8 (the fold
//! values) and S32's rows of 32 (the block fold).
//!
//! - `pi2_data_lean_is_current`: the checked-in `formal/Spec/Pi2/Data/{D8tCircuit,S32Circuit,Setup}.lean` are what
//!   [`render_circuits`] and [`render_setup`] write now: each instance's adapted circuit (`pi2::adapt`: its formulas,
//!   pairs, reads, public terms, `κ`'s nonzero entries, the hashes of `σ` and `κ` its digest takes), its setup
//!   commitment (`prover::Setup::new`), π1's contract IV and π1's calls. The instances: the reference shape (128
//!   signatures, `SetupRoots::REFERENCE`, the deployment) and the benchmark's (8 signatures, `keccak8_rec4`'s own setup
//!   roots). Compiled on synthetic streams (the circuit does not depend on the stream: checked on two).
//! - `pi2_vectors_lean_is_current`: `formal/Proofs/all/Test/Pi2Vectors/<vector>_<rows>.txt`, π2's real proof of the
//!   committed π1 proofs `keccak8_rec4` and `keccak128_rec4` in both widths: the IV, the circuit's digest, the
//!   resolved claim, the transcript, the claims the contract encodes, the statement it returns (checked on the contract).
//!
//! `UPDATE_LEAN=1` rewrites the files.
//! `cargo test --release -p leanvm_rec --test lean_statement_keccak -- --ignored --nocapture --test-threads 1`

mod support;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_statement::transcript::Iv;
use support::{deep, hex};

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use std::fmt::Write;

use leanvm_rec::PI1;
use leanvm_rec::REFERENCE;
use leanvm_rec::circuit::compile::{Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2, pi2_within};
use leanvm_rec::circuit::spec::CallWord;
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::circuit::{Circuit, Coeff, Formula, Lin, Read};
use leanvm_rec::pi2::contract::{self, Instance, record_verifier};
use leanvm_rec::pi2::prover::{Setup, prove, public_scalars};
use leanvm_rec::pi2::verifier::{Spec, statement, verify};
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::Checks;
use leanvm_univariate::contract::{Recorded, SetupRoots, contract_iv, record_verifier_with};
use primitives::field::F192;

fn formal(path: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../formal").join(path)
}

/// The generated data's namespace.
const DATA: &str = "Spec.Pi2.Data";

const REGENERATE: &str =
    "UPDATE_LEAN=1 cargo test --release -p leanvm_rec --test lean_statement_keccak -- --ignored --test-threads 1";

/// Writes `text` at `path` with `UPDATE_LEAN`, else checks that the file holds it.
fn current(path: std::path::PathBuf, text: &str) {
    if std::env::var_os("UPDATE_LEAN").is_some() {
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, text).expect("the file written");
        return;
    }
    let checked_in = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(checked_in == text, "{} is stale: run `{REGENERATE}`", path.display());
}

/// One of the instances: π1's recorded verifier at a shape and setup roots.
struct Shape {
    /// The Lean names' suffix (`""` for the reference, `"8"` for 8 signatures).
    suffix: &'static str,
    recorded: Recorded,
}

fn shapes() -> Vec<Shape> {
    let reference = record_verifier_with(&REFERENCE, PI1, &SetupRoots::REFERENCE);
    assert_eq!(
        reference.iv(&PROGRAM_IV),
        contract_iv(&REFERENCE, PI1, &PROGRAM_IV, &SetupRoots::REFERENCE)
    );
    let v = vectors::committed("keccak8_rec4");
    let bench = record_verifier_with(&v.shape, vectors::variant_of(&v.config), &vectors::setup_roots(&v));
    vec![
        Shape {
            suffix: "",
            recorded: reference,
        },
        Shape {
            suffix: "8",
            recorded: bench,
        },
    ]
}

/// The adapted circuit, π1's calls and contract IV, and the setup's commitment, of an instance.
struct Made {
    circuit: Circuit,
    calls: Vec<Vec<CallWord>>,
    pi1_iv: Iv,
    setup_root: [u8; 40],
    setup_ood: F192,
}

fn compile_on(recorded: &Recorded, log_width: u8, seed: usize) -> (Circuit, Vec<Vec<CallWord>>, Iv) {
    let stream: Vec<u8> = (0..recorded.stream_len)
        .map(|i| (i * (37 + 2 * seed) + 11 + seed) as u8)
        .collect();
    let c = pi2(
        recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: [3 + seed as u8; 32],
            stream: &stream,
        },
        log_width,
    );
    (adapt::adapt(&c.finished.circuit), c.finished.circuit.calls.clone(), c.pi1_iv)
}

fn make(recorded: &Recorded, log_width: u8) -> Made {
    let (circuit, calls, pi1_iv) = compile_on(recorded, log_width, 0);
    let (other, other_calls, other_iv) = compile_on(recorded, log_width, 1);
    assert_eq!(circuit.digest(), other.digest(), "the circuit does not depend on the stream");
    assert_eq!(calls, other_calls, "π1's calls do not depend on the stream");
    assert_eq!(pi1_iv, other_iv, "π1's contract IV does not depend on the stream");
    assert_eq!(pi1_iv, recorded.iv(&PROGRAM_IV));
    let setup = Setup::new(&circuit);
    Made {
        circuit,
        calls,
        pi1_iv,
        setup_root: setup.root(),
        setup_ood: setup.ood(),
    }
}

fn bytes_text(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

fn k_text(x: u64) -> String {
    format!(".ofLane 0x{x:x}")
}

fn e_text(v: [u64; 3]) -> String {
    format!("⟨{}, {}, {}⟩", k_text(v[0]), k_text(v[1]), k_text(v[2]))
}

fn coeff_text(c: &Coeff) -> String {
    format!("⟨{}, {}⟩", e_text(c.value), c.gamma)
}

fn lin_text(l: &Lin) -> String {
    let terms: Vec<String> = l
        .terms
        .iter()
        .map(|(c, cell)| format!("({}, {cell})", coeff_text(c)))
        .collect();
    let constant = match &l.constant {
        None => "none".to_string(),
        Some(c) => format!("some {}", coeff_text(c)),
    };
    format!("⟨[{}], {constant}⟩", terms.join(", "))
}

fn formula_text(f: &Formula) -> String {
    let products: Vec<String> = f
        .products
        .iter()
        .map(|(c, a, b)| format!("({}, {}, {})", coeff_text(c), lin_text(a), lin_text(b)))
        .collect();
    format!("⟨{}, [{}]⟩", lin_text(&f.lin), products.join(", "))
}

fn read_text(r: &Read) -> String {
    match r {
        Read::Integer(b) => format!(".integer {b}"),
        Read::Root => ".root".to_string(),
        Read::Scalar => ".scalar".to_string(),
        Read::Hash => ".hash".to_string(),
    }
}

fn call_word_text(w: &CallWord) -> String {
    match *w {
        CallWord::Const(bytes) => format!(".const {}", bytes_text(&bytes)),
        CallWord::Root(i) => format!(".root {i}"),
        CallWord::RootTail(i) => format!(".rootTail {i}"),
        CallWord::Element(i) => format!(".element {i}"),
        CallWord::Pair { element, coordinate } => format!(".pair {element} {coordinate}"),
        CallWord::Side(_) | CallWord::SidePair { .. } | CallWord::SideRoot(_) | CallWord::SideRootTail(_) => {
            panic!("no hybrid cut here")
        }
    }
}

/// `σ`'s and `κ`'s hashes as the digest takes them (`Circuit::digest`).
fn column_hashes(c: &Circuit) -> ([u8; 32], [u8; 32]) {
    let sigma: Vec<u8> = c.sigma.iter().flat_map(|s| s.to_le_bytes()).collect();
    let kappa: Vec<u8> = c.kappa.iter().flat_map(|k| k.0.to_le_bytes()).collect();
    (primitives::hash::hash(&sigma), primitives::hash::hash(&kappa))
}

fn header(w: &mut String, title: &str, imports: &[&str], ns: &str) {
    writeln!(w, "module").unwrap();
    writeln!(w).unwrap();
    for i in imports {
        writeln!(w, "public import {i}").unwrap();
    }
    writeln!(w).unwrap();
    writeln!(w, "/-!").unwrap();
    writeln!(w, "# π2: {title} (generated)").unwrap();
    writeln!(w).unwrap();
    writeln!(
        w,
        "Written by `crates/leanvm/rec/tests/lean_statement_keccak.rs` (`{}`, which fails while it is",
        if ns == DATA { "pi2_data_lean_is_current" } else { "pi2_vectors_lean_is_current" }
    )
    .unwrap();
    writeln!(w, "stale; `UPDATE_LEAN=1` rewrites it). Do not edit.").unwrap();
    writeln!(w, "-/").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "@[expose] public section").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "namespace {ns}").unwrap();
    writeln!(w).unwrap();
}

fn footer(w: &mut String, ns: &str) {
    writeln!(w, "end {ns}").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "end").unwrap();
}

/// The circuits of one width, at each shape.
fn render_circuits(rows: &str, made: &[(&Shape, Made)]) -> String {
    let mut out = String::new();
    let w = &mut out;
    header(
        w,
        &format!("{rows}'s circuits"),
        &["Spec.Pi2.Compile", "Spec.Pi2.Data.Setup", "Spec.Pi1.Data.Graph", "Spec.Pi1.Data.Graph8"],
        DATA,
    );
    writeln!(w, "open Spec.Field").unwrap();
    writeln!(w).unwrap();
    for (shape, m) in made {
        let at = if shape.suffix.is_empty() {
            "the reference shape (128 signatures, `SetupRoots::REFERENCE`)"
        } else {
            "8 signatures (`keccak8_rec4`'s setup roots)"
        };
        // `σ` (`2^logN` tags) is not written out: the compiler's on π1's recorded graph, whose hash is `sigmaHash`.
        let width = if rows == "D8t" { ".eight" } else { ".thirtyTwo" };
        let (graph, iv) = if shape.suffix.is_empty() { ("graph", "pi1Iv") } else { ("graph8", "pi1Iv8") };
        let sigma = format!("(compileLayout {width} Pi1.Data.{graph} {iv}).sigma");
        let name = format!("{}Circuit{}", rows.to_lowercase(), shape.suffix);
        circuit_def(w, rows, &name, at, &m.circuit, Some(&sigma));
    }
    footer(w, DATA);
    out
}

/// One circuit's Lean definition; `σ` by the Lean expression `sigma`, or left empty (a circuit only a verifier reads).
fn circuit_def(w: &mut String, rows: &str, name: &str, at: &str, c: &Circuit, sigma: Option<&str>) {
    {
        let spec = Spec::of(c);
        let (sigma_hash, kappa_hash) = column_hashes(c);
        // A circuit with `σ` is a function of `()`: a compiled constant would be evaluated when a program starts.
        let (lazy, unit) = match sigma {
            Some(_) => (
                " A function of `()`: a compiled constant would be evaluated when every program importing this module \
                 starts.",
                " (_ : Unit)",
            ),
            None => ("", ""),
        };
        writeln!(
            w,
            "/-- {rows}'s circuit at {at}: `2^{}` positions, rows of `2^{}`, {} formulas, {} pairs ({} pull-less) in {} groups, {} reads, {} public terms.{lazy} -/",
            c.log_n,
            c.log_row,
            c.formulas.len(),
            c.pairs.len(),
            spec.pull_less.len(),
            spec.groups.len(),
            c.reads.len(),
            c.public.len()
        )
        .unwrap();
        writeln!(w, "def {name}{unit} : Circuit where").unwrap();
        writeln!(w, "  logN := {}", c.log_n).unwrap();
        writeln!(w, "  logRow := {}", c.log_row).unwrap();
        let formulas: Vec<String> = c.formulas.iter().map(|f| format!("    {}", formula_text(f))).collect();
        writeln!(w, "  formulas := #[\n{}]", formulas.join(",\n")).unwrap();
        let pairs: Vec<String> = c
            .pairs
            .iter()
            .map(|p| {
                format!(
                    "    ⟨{}, {}, {}, {}, {}⟩",
                    p.first_row, p.log_rows, p.role, p.formula, p.pulls
                )
            })
            .collect();
        writeln!(w, "  pairs := #[\n{}]", pairs.join(",\n")).unwrap();
        writeln!(
            w,
            "  reads := [{}]",
            c.reads.iter().map(read_text).collect::<Vec<_>>().join(", ")
        )
        .unwrap();
        let terms: Vec<String> = c
            .public
            .iter()
            .map(|t| format!("    ⟨{}, {}⟩", t.tag, lin_text(&t.value)))
            .collect();
        writeln!(w, "  publicTerms := [\n{}]", terms.join(",\n")).unwrap();
        let kappa: Vec<String> = (c.kappa.iter().enumerate())
            .filter(|(_, k)| k.0 != 0)
            .map(|(i, k)| format!("({i}, {})", k_text(k.0)))
            .collect();
        writeln!(w, "  kappa := [{}]", kappa.join(", ")).unwrap();
        writeln!(w, "  sigmaHash := {}", bytes_text(&sigma_hash)).unwrap();
        writeln!(w, "  kappaHash := {}", bytes_text(&kappa_hash)).unwrap();
        if let Some(sigma) = sigma {
            writeln!(w, "  sigma := {sigma}").unwrap();
        }
        writeln!(w).unwrap();
    }
}

/// The instances' setup commitments, π1's contract IVs and calls.
fn render_setup(made: &[(&str, &Shape, Made)]) -> String {
    let mut out = String::new();
    let w = &mut out;
    header(w, "the instances' constants", &["Spec.Pi2.Layout"], DATA);
    writeln!(w, "open Spec.Field").unwrap();
    writeln!(w).unwrap();
    let mut ivs: Vec<(&str, Iv)> = Vec::new();
    for (rows, shape, m) in made {
        let name = format!("setup{rows}{}", if *rows == "S32" && !shape.suffix.is_empty() { "_8" } else { shape.suffix });
        writeln!(
            w,
            "/-- {rows}'s setup commitment (of `σ`, `prover::Setup::new`){}. -/",
            if shape.suffix.is_empty() { "" } else { " at 8 signatures" }
        )
        .unwrap();
        writeln!(
            w,
            "def {name} : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes {}, {}⟩",
            bytes_text(&m.setup_root),
            e_text([m.setup_ood.c0, m.setup_ood.c1, m.setup_ood.c2])
        )
        .unwrap();
        writeln!(w).unwrap();
        let calls_name = format!("calls{rows}{}", if *rows == "S32" && !shape.suffix.is_empty() { "_8" } else { shape.suffix });
        writeln!(w, "/-- π1's claims {rows}'s contract encodes (`spec::Circuit::calls`). -/").unwrap();
        let calls: Vec<String> = m
            .calls
            .iter()
            .map(|c| format!("[{}]", c.iter().map(call_word_text).collect::<Vec<_>>().join(", ")))
            .collect();
        writeln!(
            w,
            "def {calls_name} : List (List Layout.CallWord) := [{}]",
            calls.join(",\n  ")
        )
        .unwrap();
        writeln!(w).unwrap();
        match ivs.iter().find(|(s, _)| *s == shape.suffix) {
            Some((_, iv)) => assert_eq!(*iv, m.pi1_iv, "π1's contract IV is the width's too"),
            None => ivs.push((shape.suffix, m.pi1_iv)),
        }
    }
    for (suffix, iv) in ivs {
        writeln!(
            w,
            "/-- π1's contract IV (`Recorded::iv(PROGRAM_IV)`){}. -/",
            if suffix.is_empty() { "" } else { " at 8 signatures" }
        )
        .unwrap();
        writeln!(w, "def pi1Iv{suffix} : Bytes := {}", bytes_text(&iv)).unwrap();
        writeln!(w).unwrap();
    }
    footer(w, DATA);
    out
}

/// The Lean data of π2's instances: `UPDATE_LEAN=1` rewrites it.
#[test]
#[ignore = "compiles π2's circuit eight times (2^24 and 2^23 positions) and commits four setups"]
fn pi2_data_lean_is_current() {
    let (d8t, s32, setup) = deep(|| {
        let shapes = Box::leak(Box::new(shapes()));
        let made = |log_width: u8| -> Vec<(&Shape, Made)> {
            shapes.iter().map(|s| (s, make(&s.recorded, log_width))).collect()
        };
        let d8t = made(LOG_WIDTH);
        let s32 = made(S32_LOG_WIDTH);
        let d8t_text = render_circuits("D8t", &d8t);
        let s32_text = render_circuits("S32", &s32);
        let all: Vec<(&str, &Shape, Made)> = (d8t.into_iter().map(|(s, m)| ("D8t", s, m)))
            .chain(s32.into_iter().map(|(s, m)| ("S32", s, m)))
            .collect();
        (d8t_text, s32_text, render_setup(&all))
    });
    current(formal("Spec/Pi2/Data/D8tCircuit.lean"), &d8t);
    current(formal("Spec/Pi2/Data/S32Circuit.lean"), &s32);
    current(formal("Spec/Pi2/Data/Setup.lean"), &setup);
}

/// π2's real proof of a committed π1 proof in one width, as the differential runner reads it.
fn vector_text(name: &str, log_width: u8, drop_one: bool) -> (String, Option<String>) {
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded = record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &stream,
    };
    let mut c = pi2(&recorded, &inputs, log_width);
    if drop_one {
        // Compiled within one position fewer than it uses: the last hashed claim dropped, encoded by the contract.
        let used = c.finished.stats.positions_used;
        drop(c);
        c = pi2_within(&recorded, &inputs, used - 1, log_width);
        assert_eq!(c.finished.circuit.hashed, [0, 1], "the last claim dropped first");
    }
    let circuit = adapt::adapt(&c.finished.circuit);
    let witness = adapt::witness(&c.finished.witness);
    let (public_input, values) = adapt::public_values(&c.public);
    circuit
        .check(&witness, &public_scalars(&public_input, &values), F192::new(3, 5, 7))
        .expect("the adapted circuit holds");
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let calls = c.finished.circuit.calls.clone();
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &c.pi1_iv, &calls);
    let claim = contract::claim_of(&public_input);
    let proved = prove(&circuit, &spec, &setup, &inst.iv, &claim, &values, &witness);
    let pi2_stream = proved.stream.clone();
    let (reduced, _) = verify(&spec, &inst.iv, &claim, &pi2_stream, Checks::Enforce).expect("π2's proof verifies");
    let recorded2 = record_verifier(&spec);
    let claims = contract::expected_claims(&inst, &recorded2, &reduced, &pi2_stream);
    let expected = statement(&spec, &pi2_stream, &claims);
    let input = contract::calldata(&claim, &pi2_stream);
    assert_eq!(contract::run(&inst, &recorded2, &input), Some(expected), "the contract returns the statement");
    let mut out = String::new();
    let w = &mut out;
    let rows = if log_width == LOG_WIDTH { "d8t" } else { "s32" };
    let name = if drop_one { format!("{name}_dropped") } else { name.to_string() };
    writeln!(w, "vector {name}").unwrap();
    writeln!(w, "rows {rows}").unwrap();
    writeln!(w, "digest {}", hex(&circuit.digest())).unwrap();
    writeln!(w, "iv {}", hex(&inst.iv)).unwrap();
    writeln!(w, "claim {}", hex(&claim)).unwrap();
    writeln!(w, "stream {}", hex(&pi2_stream)).unwrap();
    for c in &claims {
        writeln!(w, "encoded {}", hex(&c.encode())).unwrap();
    }
    writeln!(w, "statement {}", hex(&expected)).unwrap();
    // The dropped claim's instance, as test data (`Test/Pi2Dropped.lean`).
    let instance = drop_one.then(|| {
        let mut t = String::new();
        let w = &mut t;
        header(w, "the reference shape with a claim dropped, D8t (test data)", &["Spec.Pi2.Verifier"], TEST);
        writeln!(w, "open Spec.Field Spec.Pi2").unwrap();
        writeln!(w).unwrap();
        circuit_def(w, "D8t", "circuit", "128 signatures, `F`'s claim encoded by the contract", &circuit, None);
        writeln!(
            w,
            "def dropped : Instance := ⟨circuit, ⟨Spec.LeanPcs.digestOfBytes {}, {}⟩, {},\n  [{}]⟩",
            bytes_text(&setup.root()),
            e_text([setup.ood().c0, setup.ood().c1, setup.ood().c2]),
            bytes_text(&c.pi1_iv),
            calls
                .iter()
                .map(|c| format!("[{}]", c.iter().map(call_word_text).collect::<Vec<_>>().join(", ")))
                .collect::<Vec<_>>()
                .join(",\n   ")
        )
        .unwrap();
        writeln!(w).unwrap();
        footer(w, TEST);
        t
    });
    (out, instance)
}

/// The test data's namespace.
const TEST: &str = "Pi2Test.Dropped";

/// π2's real proofs the differential runner replays: `UPDATE_LEAN=1` rewrites them.
#[test]
#[ignore = "proves π2 on the committed π1 proofs at 8 and 128 signatures, in both widths"]
fn pi2_vectors_lean_is_current() {
    for name in ["keccak8_rec4", leanvm_rec::PI1_VECTOR_128] {
        for log_width in [LOG_WIDTH, S32_LOG_WIDTH] {
            let (text, _) = deep(move || vector_text(name, log_width, false));
            let rows = if log_width == LOG_WIDTH { "d8t" } else { "s32" };
            current(formal(&format!("Proofs/all/Test/Pi2Vectors/{name}_{rows}.txt")), &text);
        }
    }
    // The reference proof with `F`'s claim encoded by the contract (`pi2_real.rs`'s `dropped_claim_end_to_end`): the
    // stream then carries π1's roots and elements, and the contract encodes a claim of π1's calls.
    let name = leanvm_rec::PI1_VECTOR_128;
    let (text, instance) = deep(move || vector_text(name, LOG_WIDTH, true));
    current(formal(&format!("Proofs/all/Test/Pi2Vectors/{name}_dropped_d8t.txt")), &text);
    current(formal("Proofs/all/Test/Pi2Dropped.lean"), &instance.expect("the instance"));
}
