// Part of this repository. The recording, compilation, measurement and parity follow
// crates/leanvm/univariate/src/contract.rs (itself after crates/membership/evm/src/quotient.rs, now v5z.rs). MIT OR
// Apache-2.0; see AGENTS.md.
//! π2's verifier as a contract: [`super::verifier::reduce`] recorded on `leanvm_statement`'s symbol, compiled to
//! straight-line EVM code (`leanvm_statement::evm::codegen`, `crates/evm_link`): the PIOP contract of a leanPCS proof
//! frame (`docs/frame.md`), run on revm with `FIELD_MUL` in EIP-8141's pure context, as the mock
//! `LEANPCS_VERIFIER` runs it (`leanvm_statement::evm::machine`).
//!
//! **Calldata** (no selector: the verifier is the only entry; `docs/frame.md`): what the EIP
//! draft's `LEANPCS_VERIFIER` passes a PIOP contract, the proof frame's resolved claim `k ‖ m ‖ key ‖ msg` (66 bytes:
//! `k = 32`, `m = 32`, the key this contract's address then 12 zero bytes, the message π1's public input), then the transcript, the
//! stream: the hashes `h40("leanPCS-claim", c)` of π1's claims hashed in π2's circuit (40 bytes each), `W`'s commitment
//! (root, out-of-domain answer), `Q`'s, the values at `t` (the `2^r` fold values, `σ(t)`). The seed hashes the whole
//! resolved claim before any challenge. The contract **returns the statement** (40 bytes): the EIP draft's
//! `pcs_statement` of π1's three claims (their hashes as the stream carries them; a claim the circuit does not hash, the
//! compiler's fallback, encoded and hashed by the contract) and π2's three (`verifier::statement`), each a leanPCS
//! claim (`crates/pcs_claim`'s `lean_pcs`):
//! `W` at `(ρ, …, ρ^{2^{r-1}}, w_r, …, w_{m-1})`, the setup (`σ`, its commitment a constant of the code) at
//! `(w_0, …, w_{m-1})`, `Q` at `(u_0, …, u_{m-1}, z_0, z_1, y_0, y_1)` (`verifier::Reduced::claims`; each past its
//! table's zero coordinates, `verifier::stack_vars`).
//!
//! Every root is a commitment's 40 bytes as they are (two words: its first 32 bytes, then a word whose top 8 bytes are
//! its last 8): π2's `W` and `Q` in calldata as its stream carries them, the setup's a constant; the out-of-domain
//! answers are calldata's elements (after their roots) or a constant (the setup's).

use leanvm_statement::transcript::Iv;
use std::sync::{Arc, Mutex, OnceLock};

use evm_link::LeanClaim as Fields;
use evm_link::frame::FrameTxGas;
use leanvm_statement::evm::codegen::{CALLS, Claim, Contract, Ending, Entry, MEASURE, Word, compile};
use leanvm_statement::evm::deploy::phases;
pub use leanvm_statement::evm::deploy::{PhaseGas, sample_stream};
use leanvm_statement::evm::machine::{Chain, VERIFIER, element_word, transaction_gas};
use leanvm_statement::evm::record::{Graph, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{Checks, PAYLOAD_BYTES};
use pcs_claim::lean_pcs::PcsClaim;
use pcs_claim::lean_pcs::Root as Hash;
use primitives::field::F192;

use super::circuit::{Circuit, Read};
use super::verifier::{CLAIM_BYTES, KEY_BYTES, Pi2Stack, Reduced, Spec, reduce_with, verify};
use crate::circuit::spec::CallWord;

/// What the contract is built for: the circuit's verifier, its IV, the setup's commitment, and π1's calls. Built by
/// [`Instance::new`] from the validated circuit, which derives the IV.
pub struct Instance<'a> {
    pub spec: &'a Spec,
    pub iv: Iv,
    pub setup_root: Hash,
    pub setup_ood: F192,
    pub pi1: &'a [Vec<CallWord>],
}

impl<'a> Instance<'a> {
    /// The instance of `circuit`, its verifier `spec` (`Spec::of(circuit)`, which validated it), the setup's commitment
    /// (of `circuit`'s `σ`, `κ`: `prover::Setup::new(circuit)`'s `root()` and `ood()`), π1's contract IV (the circuit
    /// compiler's, `Compiled::pi1_iv`, derived from π1's recorded verifier) and π1's calls (the circuit's,
    /// `spec::Circuit::calls`). The IV is `prover::iv` of them.
    pub fn new(
        circuit: &Circuit,
        spec: &'a Spec,
        setup_root: Hash,
        setup_ood: F192,
        pi1_iv: &Iv,
        pi1: &'a [Vec<CallWord>],
    ) -> Self {
        assert!(
            spec.log_n == circuit.log_n
                && spec.log_row == circuit.log_row
                && spec.pairs.len() == circuit.pairs.len()
                && spec.ports == circuit.public.len()
                && spec.reads == circuit.reads
                && spec.kappa == super::verifier::kappa_terms(circuit),
            "the spec is the circuit's"
        );
        Self {
            spec,
            iv: super::prover::iv(pi1_iv, &circuit.digest(), &setup_root, setup_ood, circuit.log_n),
            setup_root,
            setup_ood,
            pi1,
        }
    }
}

/// The verifier, recorded.
pub struct Recorded {
    pub graph: Graph,
    pub reduced: Reduced<Sym>,
    pub stream_len: usize,
    /// Where each root starts in the stream: π1's, then `W`'s and `Q`'s.
    pub roots_at: Vec<usize>,
    pub reads: Vec<(&'static str, u32)>,
}

pub fn record_verifier(spec: &Spec) -> Recorded {
    let ((reduced, stream_len, roots_at, reads), graph) = record(|| {
        let mut recorder = Recorder::new();
        let statement = Recorder::statement();
        let reduced = reduce_with(spec, statement, &mut recorder, |side, base| side.record(base))
            .expect("a recorder rejects nothing");
        (
            reduced,
            recorder.cursor as usize,
            recorder.roots.iter().map(|&r| r as usize).collect(),
            recorder.reads,
        )
    });
    Recorded {
        graph,
        reduced,
        stream_len,
        roots_at,
        reads,
    }
}

/// The public scalars' indices of the reads: each root's first half, each element.
pub(crate) fn read_indices(spec: &Spec) -> (Vec<usize>, Vec<usize>) {
    let (mut roots, mut elements, mut at) = (vec![], vec![], 4);
    for r in &spec.reads {
        match r {
            Read::Root => roots.push(at),
            Read::Scalar => elements.push(at),
            Read::Integer(_) | Read::Hash => {}
        }
        at += r.scalars();
    }
    (roots, elements)
}

/// The claims' fields, in order (π1's the circuit does not hash, then π2's three), for any word type.
fn claim_words<T: Copy, W: Clone>(
    inst: &Instance,
    reduced: &Reduced<T>,
    roots_at: &[usize],
    stream: impl Fn(usize) -> W,
    constant: impl Fn([u8; 32]) -> W,
    scalar: impl Fn(T) -> W,
) -> Vec<Fields<W>> {
    let (_, elements) = read_indices(inst.spec);
    let roots = inst.spec.reads.iter().filter(|r| **r == Read::Root).count();
    // A hybrid cut's side scalars: side scalar `i` is the public scalar `side_base + i`; a side root's stream offset.
    let (side_base, side_roots) = match &inst.spec.side {
        None => (0, std::collections::BTreeMap::new()),
        Some(side) => {
            let own = &inst.spec.reads[..inst.spec.reads.len() - side.reads.len()];
            let base = 4 + own.iter().map(|r| r.scalars()).sum::<usize>();
            let mut at = own.iter().map(|r| r.bytes()).sum::<usize>();
            let mut scalar = 0u32;
            let mut roots = std::collections::BTreeMap::new();
            for r in &side.reads {
                if *r == Read::Root {
                    roots.insert(scalar, at);
                }
                scalar += r.scalars() as u32;
                at += r.bytes();
            }
            (base, roots)
        }
    };
    let word = |w: &CallWord| match *w {
        CallWord::Const(bytes) => constant(bytes),
        CallWord::Root(i) => stream(roots_at[i as usize]),
        CallWord::RootTail(i) => stream(roots_at[i as usize] + 32),
        CallWord::Element(i) => scalar(reduced.public[elements[i as usize]]),
        CallWord::Pair { element, coordinate } => {
            scalar(reduced.pair_points[elements[element as usize]][coordinate as usize])
        }
        CallWord::Side(i) => scalar(reduced.public[side_base + i as usize]),
        CallWord::SidePair { side, coordinate } => {
            scalar(reduced.pair_points[side_base + side as usize][coordinate as usize])
        }
        CallWord::SideRoot(i) => stream(side_roots[&i]),
        CallWord::SideRootTail(i) => stream(side_roots[&i] + 32),
    };
    let mut out: Vec<Fields<W>> = inst
        .pi1
        .iter()
        .map(|c| {
            assert!(
                c.len() >= 4,
                "a claim's root (two words), out-of-domain answer, point and value"
            );
            let point = c[3..c.len() - 1].iter().map(word).collect();
            Fields {
                root: [word(&c[0]), word(&c[1])],
                ood: word(&c[2]),
                point,
                value: word(&c[c.len() - 1]),
            }
        })
        .collect();
    let [w_ood, q_ood] = reduced.oods;
    let setup_root = [
        constant(inst.setup_root[..32].try_into().expect("32 bytes")),
        constant(crate::circuit::spec::root_tail(&inst.setup_root)),
    ];
    // W, the setup (its point `w_0 … w_{m-1}`, whose `w_r …` are W's), then Q.
    for (stack, (point, value)) in reduced.claims() {
        let (root, ood) = match stack {
            Pi2Stack::Witness => ([stream(roots_at[roots]), stream(roots_at[roots] + 32)], scalar(w_ood)),
            Pi2Stack::Setup => (setup_root.clone(), constant(element_word(inst.setup_ood.into()))),
            Pi2Stack::Quotient => (
                [stream(roots_at[roots + 1]), stream(roots_at[roots + 1] + 32)],
                scalar(q_ood),
            ),
        };
        let point = point.iter().map(|&x| scalar(x)).collect();
        out.push(Fields {
            root,
            ood,
            point,
            value: scalar(*value),
        });
    }
    out
}

/// The claims the contract encodes, as its words.
pub fn calls(inst: &Instance, recorded: &Recorded) -> Vec<Claim> {
    claim_words(
        inst,
        &recorded.reduced,
        &recorded.roots_at,
        Word::Stream,
        Word::Const,
        |s: Sym| Word::Node(s.0),
    )
}

/// The claims the Rust verifier's reduction of `stream` gives, as words: what the contract must write.
fn expected_calls(inst: &Instance, recorded: &Recorded, reduced: &Reduced<E>, stream: &[u8]) -> Vec<Fields<[u8; 32]>> {
    claim_words(
        inst,
        reduced,
        &recorded.roots_at,
        |at| std::array::from_fn(|i| stream.get(at + i).copied().unwrap_or(0)),
        |b| b,
        element_word,
    )
}

/// The claims the Rust verifier's reduction of `stream` gives, as PCS claims: what the transaction must declare, in
/// order, and the block's openings prove.
pub fn expected_claims(inst: &Instance, recorded: &Recorded, reduced: &Reduced<E>, stream: &[u8]) -> Vec<PcsClaim> {
    expected_calls(inst, recorded, reduced, stream)
        .iter()
        .map(PcsClaim::of_words)
        .collect()
}

/// A leanPCS claim from its words in order (the root's two, out-of-domain answer, point, value; elements with their top
/// 64 bits zero).
pub fn claim_of_words(words: &[[u8; 32]]) -> PcsClaim {
    let n = words.len() - 4;
    PcsClaim::of_words(&Fields {
        root: [words[0], words[1]],
        ood: words[2],
        point: words[3..3 + n].to_vec(),
        value: words[3 + n],
    })
}

fn entry(inst: &Instance, recorded: &Recorded, measure: bool) -> Entry {
    Entry {
        name: inst.spec.name(),
        iv: inst.iv,
        stream_len: recorded.stream_len,
        measure,
        claim_key: Some(KEY_BYTES as u8),
        // A hybrid verifier's contract is built for size (EIP-170); D8t's and S32's as before.
        compact: inst.spec.side.is_some(),
        compact_statement: inst.spec.side.is_some(),
    }
}

/// How many of π1's claims hashes the transcript starts with (`Read::Hash`: those π2's circuit computes), which the
/// statement hashes first.
fn given_hashes(spec: &Spec) -> usize {
    let hashes = spec.reads.iter().take_while(|r| **r == Read::Hash).count();
    assert_eq!(
        spec.reads.iter().filter(|r| **r == Read::Hash).count(),
        hashes,
        "the hashes are read first"
    );
    hashes
}

/// The PIOP contract of π2's leanPCS proof frame: it reverts unless its input is π2's resolved claim and a transcript
/// of the stream's length, and returns the statement (40 bytes): the EIP draft's `pcs_statement` of the claim hashes
/// the transcript starts with (`given_hashes`) and of the claims it encodes ([`calls`]: π1's the circuit does not
/// hash, then π2's three), each packed from its fields' words and hashed (`evm_link::Item::Statement`).
pub fn compile_verifier(inst: &Instance, recorded: &Recorded, measure: bool) -> Contract {
    let ending = Ending::Statement {
        given: given_hashes(inst.spec),
        claims: calls(inst, recorded),
    };
    compile(&recorded.graph, &[], &ending, &entry(inst, recorded, measure))
}

/// Calldata verifying a proof: the proof frame's resolved claim (`verifier::resolved_claim`, 66 bytes), then the
/// transcript (the stream). No selector: the verifier is the contract's only entry (`docs/recursion.md`).
pub fn calldata(claim: &[u8], stream: &[u8]) -> Vec<u8> {
    assert_eq!(claim.len(), CLAIM_BYTES, "π2's resolved claim");
    [claim, stream].concat()
}

/// Where π2's calldata holds the stream.
pub const STREAM_AT: usize = CLAIM_BYTES;

/// The proof frame's key in the tests' machine: the PIOP contract's address (`leanvm_statement::evm::machine::VERIFIER`)
/// first, then zeros up to [`KEY_BYTES`] (none while the key is the address alone).
pub const PIOP: [u8; KEY_BYTES] = {
    let mut key = [0u8; KEY_BYTES];
    let address = VERIFIER.0.0;
    let mut i = 0;
    while i < address.len() {
        key[i] = address[i];
        i += 1;
    }
    key
};

/// The resolved claim of the tests' proof frames: [`PIOP`]'s, message `public_input`.
pub fn claim_of(public_input: &[u8; 32]) -> [u8; CLAIM_BYTES] {
    super::verifier::resolved_claim(&PIOP, public_input)
}

/// The words the parity build returns ([`parity`]): the Rust verifier's claims on the same calldata, then every value
/// it required to be zero, then nonzero.
fn expected_return(inst: &Instance, recorded: &Recorded, claim: &[u8], stream: &[u8]) -> Vec<[u8; 32]> {
    let (reduced, checks) = verify(inst.spec, &inst.iv, claim, stream, Checks::collect()).expect("the stream's length");
    let Checks::Collect { zero, nonzero } = checks else {
        unreachable!("collected")
    };
    let mut out: Vec<[u8; 32]> = expected_calls(inst, recorded, &reduced, stream)
        .iter()
        .flat_map(Fields::words)
        .collect();
    out.extend(zero.iter().chain(&nonzero).map(|&x| element_word(x)));
    out
}

fn compare(output: &[u8], expected: &[[u8; 32]]) {
    assert_eq!(output.len(), 32 * expected.len(), "words returned");
    for (k, (got, want)) in output.chunks(32).zip(expected).enumerate() {
        assert_eq!(got, &want[..], "word {k}");
    }
}

/// The contract, built to return the claims it encodes and every value it checks, against the Rust verifier on the
/// same calldata (the resolved claim `claim`, then `stream`): word for word. Returns the words compared.
pub fn parity(inst: &Instance, recorded: &Recorded, claim: &[u8], stream: &[u8]) -> usize {
    let checks = recorded.graph.zero.iter().chain(&recorded.graph.nonzero);
    let outputs: Vec<Word> = (calls(inst, recorded).iter().flat_map(Claim::words))
        .chain(checks.map(|&(id, _)| Word::Node(id)))
        .collect();
    let contract = compile(&recorded.graph, &outputs, &Ending::Return, &entry(inst, recorded, true));
    let mut chain = Chain::default();
    chain.install(VERIFIER, &contract.code);
    let outcome = chain.execute_pure(VERIFIER, &calldata(claim, stream), AMPLE);
    let expected = expected_return(inst, recorded, claim, stream);
    compare(&outcome.output.expect("the measuring build does not revert"), &expected);
    expected.len()
}

/// A verifying contract compiled, and the IV of its instance.
type CachedCode = (&'static [u8], Iv, Vec<Vec<CallWord>>, Arc<Vec<u8>>);

/// Gas enough for any run of the PIOP (the frame's limit is the transaction's to set).
pub const AMPLE: u64 = 30_000_000;

/// The tests' chain: the verifying contract installed at [`PIOP`]. The contract is compiled once per instance (the
/// last one asked for).
pub fn chain(inst: &Instance, recorded: &Recorded) -> Chain {
    // The contract is a function of the instance: its IV (π1's IV, the circuit's digest, the setup), π1's calls and its
    // verifier's fold (its transcript's name).
    static CODE: OnceLock<Mutex<Option<CachedCode>>> = OnceLock::new();
    let code = {
        let mut cache = CODE.get_or_init(Default::default).lock().expect("the cached contract");
        match &*cache {
            Some((name, iv, pi1, code))
                if *name == inst.spec.name() && *iv == inst.iv && pi1.as_slice() == inst.pi1 =>
            {
                code.clone()
            }
            _ => {
                let code = Arc::new(compile_verifier(inst, recorded, false).code);
                *cache = Some((inst.spec.name(), inst.iv, inst.pi1.to_vec(), code.clone()));
                code
            }
        }
    };
    let mut chain = Chain::default();
    chain.install(VERIFIER, &code);
    chain
}

/// The statement the verifying contract returns on `input` (the resolved claim, then the transcript) in EIP-8141's
/// pure context, as `LEANPCS_VERIFIER` runs it, or `None` if it reverts (or returns anything but 40 bytes).
pub fn run(inst: &Instance, recorded: &Recorded, input: &[u8]) -> Option<[u8; PAYLOAD_BYTES]> {
    chain(inst, recorded)
        .execute_pure(VERIFIER, input, AMPLE)
        .output
        .and_then(|o| o.try_into().ok())
}

/// The leanPCS proof frame's `data` of a PIOP input (`claim || transcript`) and a statement: `claim || statement ||
/// transcript` (`evm_link::frame::proof_frame`).
pub fn frame(input: &[u8], statement: &[u8; PAYLOAD_BYTES]) -> Vec<u8> {
    [&input[..STREAM_AT], statement, &input[STREAM_AT..]].concat()
}

/// `LEANPCS_VERIFIER` (the mock machine's, `evm_link::machine::Chain::leanpcs_verifier`) on a proof frame's `data`
/// with ample gas: whether the PIOP returns exactly the frame's statement.
pub fn verifies(inst: &Instance, recorded: &Recorded, data: &[u8]) -> bool {
    chain(inst, recorded).leanpcs_verifier(data, AMPLE).accepted
}

/// Whether the proof frame of `input` whose statement is that of `block` (the claims the block's openings prove, in
/// order: π1's three, then π2's three; `pcs_claim::lean_pcs::pcs_statement`) is accepted by `LEANPCS_VERIFIER`: the
/// block then proves its dependency, the statement, by `block`'s openings (`pcs_claim::lean_pcs::block_proves`, which
/// the tests check of the openings).
pub fn accepts(inst: &Instance, recorded: &Recorded, input: &[u8], block: &[PcsClaim]) -> bool {
    verifies(
        inst,
        recorded,
        &frame(input, &pcs_claim::lean_pcs::pcs_statement(block)),
    )
}

/// The gas a proof frame of `data` needs (its `limits.execution`: `COLD_ACCOUNT_ACCESS` and the PIOP's execution),
/// and whether `LEANPCS_VERIFIER` accepts it with exactly that gas.
pub fn frame_execution(inst: &Instance, recorded: &Recorded, data: &[u8]) -> (bool, u64) {
    let chain = chain(inst, recorded);
    let execution = chain.proof_frame_execution(data).expect("a proof frame");
    (chain.leanpcs_verifier(data, execution).accepted, execution)
}

/// A proof frame's gas (EIP-8141, EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the per-frame costs): its
/// data at EIP-8141's rates, its `limits.execution` `execution`, and `PCS_GAS` (`evm_link::frame::proof_frame_gas`).
pub fn transaction_of(data: &[u8], execution: u64) -> FrameTxGas {
    evm_link::frame::proof_frame_gas(data, execution)
}

/// What a proof frame costs.
#[derive(Clone, Debug)]
pub struct GasReport {
    pub stream_bytes: usize,
    /// The sample proof frame's data (`claim || statement || transcript`).
    pub frame: Vec<u8>,
    /// The PIOP's execution in the pure context.
    pub execution: u64,
    pub phases: Vec<PhaseGas>,
    /// The claims the statement hashes: the given hashes, then those the contract encodes.
    pub given: usize,
    pub claims: usize,
    pub pcs_words: usize,
    pub code_bytes: usize,
    pub field_muls: usize,
    pub xors: usize,
    pub hashes: usize,
    pub hashed_bytes: usize,
    pub checks: usize,
    pub memory_words: usize,
    /// The verifying contract's deployment: its code bytes, the execution, and the creation transaction's gas without
    /// its base (EIP-7976's floor).
    pub deployment: (usize, u64, u64),
}

impl GasReport {
    /// The proof frame's gas (EIP-8141, EIP-7976's floor, `PCS_GAS`; without `FRAME_TX_INTRINSIC_COST` and the
    /// per-frame costs): the sample frame's data (the zero bytes of the sample transcript), its `limits.execution`
    /// (`COLD_ACCOUNT_ACCESS` and the PIOP's execution).
    pub fn transaction(&self) -> FrameTxGas {
        transaction_of(&self.frame, evm_link::frame::COLD_ACCOUNT_ACCESS + self.execution)
    }

    /// The report's table, as text.
    pub fn table(&self, name: &str) -> String {
        let mut s = String::new();
        let line = |s: &mut String, t: String| {
            s.push_str(&t);
            s.push('\n');
        };
        line(&mut s, format!("== {name}"));
        line(
            &mut s,
            format!(
                "proof frame {} B (claim {STREAM_AT}, statement 40, transcript {} B); code {} B; {} FIELD_MUL, {} XOR, {} \
                 transcript hashes ({} B), {} checks, memory {} words",
                self.frame.len(),
                self.stream_bytes,
                self.code_bytes,
                self.field_muls,
                self.xors,
                self.hashes,
                self.hashed_bytes,
                self.checks,
                self.memory_words
            ),
        );
        line(
            &mut s,
            format!(
                "PIOP execution: {}; the statement of {} claims ({} hashes given, {} encoded, {} words written for them)",
                self.execution,
                self.given + self.claims,
                self.given,
                self.claims,
                self.pcs_words
            ),
        );
        for p in &self.phases {
            line(&mut s, format!("   {:>7}  {}", p.gas, p.phase));
        }
        line(
            &mut s,
            format!(
                "   deployment: {} B of code, {} execution, {} tx (EIP-7976 floor, no base)",
                self.deployment.0, self.deployment.1, self.deployment.2
            ),
        );
        let t = self.transaction();
        line(
            &mut s,
            format!(
                "proof frame (EIP-8141, EIP-7976 floor, PCS_GAS; sample transcript): standard {} / floor {}, paid {}",
                t.standard, t.floor, t.total
            ),
        );
        s
    }
}

/// Measure the contract: run its measuring build on a sample input, and check the phases against the total; and deploy
/// the verifying build.
pub fn measure(inst: &Instance, recorded: &Recorded) -> GasReport {
    let contract = compile_verifier(inst, recorded, true);
    let stream = sample_stream(recorded.stream_len, 0x6A5);
    let data = calldata(&claim_of(&[0x5a; 32]), &stream);
    assert_eq!(data.len(), contract.calldata_len);
    let calls = calls(inst, recorded);
    // The measuring build never reverts.
    let mut chain = Chain::default();
    chain.install(VERIFIER, &contract.code);
    let outcome = chain.execute_pure(VERIFIER, &data, AMPLE);
    let statement: [u8; PAYLOAD_BYTES] = outcome
        .output
        .as_deref()
        .and_then(|o| o.try_into().ok())
        .expect("the measuring run returns a statement");
    let mut phases = phases(&outcome.gas_by_pc, &contract.phase_of, CALLS);
    let total: u64 = phases.iter().map(|p| p.gas).sum();
    assert_eq!(total, outcome.execution, "the instructions' gas is the execution's");
    let measured = phases.iter().find(|p| p.phase == MEASURE).map_or(0, |p| p.gas);
    assert_eq!(measured, contract.checks as u64, "one JUMPDEST a check");
    phases.retain(|p| p.phase != MEASURE);
    phases.sort_by_key(|p| std::cmp::Reverse(p.gas));
    GasReport {
        stream_bytes: stream.len(),
        frame: frame(&data, &statement),
        execution: outcome.execution - measured,
        phases,
        given: given_hashes(inst.spec),
        claims: calls.len(),
        pcs_words: calls.iter().map(|c| c.words().len()).sum(),
        code_bytes: contract.code.len(),
        field_muls: contract.field_muls,
        xors: contract.xors,
        hashes: contract.hashes,
        hashed_bytes: contract.hashed_bytes,
        checks: contract.checks,
        memory_words: contract.memory_words,
        deployment: deployment(&compile_verifier(inst, recorded, false)),
    }
}

/// `contract` deployed by a transaction (no constructor arguments): its code bytes, the deployment's execution, and
/// its transaction gas with EIP-7976's floor, without the base.
fn deployment(contract: &Contract) -> (usize, u64, u64) {
    let init = evm_link::creation_code(&contract.code);
    let mut chain = Chain::default();
    let (address, outcome) = chain.deploy(&init);
    let address = address.expect("the contract deploys");
    assert_eq!(chain.code(address), contract.code);
    (
        contract.code.len(),
        outcome.execution,
        transaction_gas(&init, outcome.execution) - 21_000,
    )
}
