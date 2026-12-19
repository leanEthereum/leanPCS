// Part of this repository. The recording, compilation, measurement and parity follow
// crates/leanvm/univariate/src/contract.rs (itself after crates/membership/evm/src/quotient.rs, now v5z.rs). MIT OR
// Apache-2.0; see AGENTS.md.
//! π2's verifier as a contract: [`super::verifier::reduce`] recorded on `leanvm_statement`'s symbol, compiled to
//! straight-line EVM code (`leanvm_statement::evm::codegen`, `crates/evm_link`), run on revm with `FIELD_MUL` and
//! EIP-8141's frame introspection over a frame of PCS claims (`leanvm_statement::evm::machine`).
//!
//! **Calldata** (no selector: the verifier is the only entry; π2v10, `docs/night/eipfaithful.md`): what the EIP
//! draft's `LEANPCS_VERIFIER` passes a PIOP contract, the proof frame's resolved claim `k ‖ m ‖ key ‖ msg` (54 bytes:
//! `k = 20`, `m = 32`, the key this contract's address, the message π1's public input), then the transcript, the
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

use std::sync::{Arc, Mutex, OnceLock};

use evm_link::LeanClaim as Fields;
use pcs_claim::lean_pcs::Root as Hash;
use leanvm_statement::evm::codegen::{CALLS, Claim, Contract, Ending, Entry, MEASURE, Word, compile};
pub use leanvm_statement::evm::deploy::{PhaseGas, sample_stream};
use leanvm_statement::evm::deploy::{phases, sample_calldata_gas, sample_tx_gas};
use leanvm_statement::evm::machine::{
    Chain, FrameTxGas, Outcome, PcsFrame, call, element_word, frame_tx_gas, transaction_gas,
};
use leanvm_statement::evm::record::{Graph, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{Checks, PAYLOAD_BYTES};
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

use super::circuit::{Circuit, Read};
use super::verifier::{CLAIM_BYTES, KEY_BYTES, NAME, Pi2Stack, Reduced, Spec, reduce, verify};
use crate::circuit::spec::CallWord;

/// What the contract is built for: the circuit's verifier, its IV, the setup's commitment, and π1's calls. Built by
/// [`Instance::new`] from the validated circuit, which derives the IV.
pub struct Instance<'a> {
    pub spec: &'a Spec,
    pub iv: [u8; 32],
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
        pi1_iv: &[u8; 32],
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
        let reduced = reduce(spec, statement, &mut recorder).expect("a recorder rejects nothing");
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
fn read_indices(spec: &Spec) -> (Vec<usize>, Vec<usize>) {
    let (mut roots, mut elements, mut at) = (vec![], vec![], 4);
    for r in &spec.reads {
        match r {
            Read::Root => roots.push(at),
            Read::Scalar | Read::Narrow => elements.push(at),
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
    let word = |w: &CallWord| match *w {
        CallWord::Const(bytes) => constant(bytes),
        CallWord::Root(i) => stream(roots_at[i as usize]),
        CallWord::RootTail(i) => stream(roots_at[i as usize] + 32),
        CallWord::Element(i) => scalar(reduced.public[elements[i as usize]]),
        CallWord::Pair { element, coordinate } => scalar(reduced.pair_points[elements[element as usize]][coordinate as usize]),
    };
    let frame = 0;
    let mut out: Vec<Fields<W>> = inst
        .pi1
        .iter()
        .map(|c| {
            assert!(c.len() >= 4, "a claim's root (two words), out-of-domain answer, point and value");
            let point = c[3..c.len() - 1].iter().map(word).collect();
            Fields { root: [word(&c[0]), word(&c[1])], ood: word(&c[2]), point, value: word(&c[c.len() - 1]), frame }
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
            Pi2Stack::Quotient => ([stream(roots_at[roots + 1]), stream(roots_at[roots + 1] + 32)], scalar(q_ood)),
        };
        let point = point.iter().map(|&x| scalar(x)).collect();
        out.push(Fields { root, ood, point, value: scalar(*value), frame });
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
pub fn expected_calls(inst: &Instance, recorded: &Recorded, reduced: &Reduced<E>, stream: &[u8]) -> Vec<Fields<[u8; 32]>> {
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
    expected_calls(inst, recorded, reduced, stream).iter().map(PcsClaim::of_words).collect()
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
        frame: 0,
    })
}

fn entry(inst: &Instance, recorded: &Recorded, measure: bool) -> Entry {
    Entry {
        name: NAME,
        iv: inst.iv,
        stream_len: recorded.stream_len,
        measure,
        frame: Vec::new(),
        claim_key: Some(KEY_BYTES as u8),
    }
}

/// The contract: it reverts unless the proof verifies, and returns the claims it encodes' fields (π1's the circuit does
/// not hash, then π2's three). Interim (π2v10's phase A): the statement is computed from them by [`run`]; phase B
/// returns the statement itself.
pub fn compile_verifier(inst: &Instance, recorded: &Recorded, measure: bool) -> Contract {
    let outputs: Vec<Word> = calls(inst, recorded).iter().flat_map(Claim::words).collect();
    compile(&recorded.graph, &outputs, &Ending::Return, &entry(inst, recorded, measure))
}

/// Calldata verifying a proof: the proof frame's resolved claim (`verifier::resolved_claim`, 54 bytes), then the
/// transcript (the stream). No selector: the verifier is the contract's only entry (`docs/leanvm/rec/SPEC-REC.md` §12).
pub fn calldata(claim: &[u8], stream: &[u8]) -> Vec<u8> {
    assert_eq!(claim.len(), CLAIM_BYTES, "π2's resolved claim");
    [claim, stream].concat()
}

/// Where π2's calldata holds the stream.
pub const STREAM_AT: usize = CLAIM_BYTES;

/// The PIOP contract's address in the tests' machine (`leanvm_statement::evm::machine::VERIFIER`): the key of the
/// resolved claims the tests make.
pub const PIOP: [u8; KEY_BYTES] = leanvm_statement::evm::machine::VERIFIER.0.0;

/// The resolved claim of the tests' proof frames: [`PIOP`]'s, message `public_input`.
pub fn claim_of(public_input: &[u8; 32]) -> [u8; CLAIM_BYTES] {
    super::verifier::resolved_claim(&PIOP, public_input)
}

/// The words the parity build returns ([`parity`]): the Rust verifier's claims on the same calldata, then every value
/// it required to be zero, then nonzero.
fn expected_return(inst: &Instance, recorded: &Recorded, claim: &[u8], stream: &[u8]) -> Vec<[u8; 32]> {
    let (reduced, checks) = verify(inst.spec, &inst.iv, claim, stream, Checks::collect()).expect("the stream's length");
    let Checks::Collect { zero, nonzero } = checks else { unreachable!("collected") };
    let mut out: Vec<[u8; 32]> = expected_calls(inst, recorded, &reduced, stream).iter().flat_map(Fields::words).collect();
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
    let outcome = call(&contract.code, &[], &calldata(claim, stream), &PcsFrame::default());
    let expected = expected_return(inst, recorded, claim, stream);
    compare(&outcome.output.expect("the measuring build does not revert"), &expected);
    expected.len()
}

/// A verifying contract compiled, and the IV of its instance.
type CachedCode = ([u8; 32], Vec<Vec<CallWord>>, Arc<Vec<u8>>);

/// The verifying contract's call on `calldata`. The contract is compiled once per instance (the last one asked for).
fn verifying_call(inst: &Instance, recorded: &Recorded, calldata: &[u8]) -> Outcome {
    // The contract is a function of the instance: its IV (π1's IV, the circuit's digest, the setup) and π1's calls.
    static CODE: OnceLock<Mutex<Option<CachedCode>>> = OnceLock::new();
    let code = {
        let mut cache = CODE.get_or_init(Default::default).lock().expect("the cached contract");
        match &*cache {
            Some((iv, pi1, code)) if *iv == inst.iv && pi1.as_slice() == inst.pi1 => code.clone(),
            _ => {
                let code = Arc::new(compile_verifier(inst, recorded, false).code);
                *cache = Some((inst.iv, inst.pi1.to_vec(), code.clone()));
                code
            }
        }
    };
    call(&code, &[], calldata, &PcsFrame::default())
}

/// The statement of the verifying contract's output (interim: the claims' fields it returns, hashed here with the
/// stream's claim hashes), or `None` if it reverted.
fn statement_of(inst: &Instance, calldata: &[u8], outcome: &Outcome) -> Option<[u8; PAYLOAD_BYTES]> {
    let output = outcome.output.as_ref()?;
    let words: Vec<[u8; 32]> = output.chunks(32).map(|w| w.try_into().expect("32 bytes")).collect();
    let mut claims = Vec::new();
    let mut at = 0;
    let shapes: Vec<usize> = inst.pi1.iter().map(|c| c.len()).chain(
        stack_points(inst.spec).into_iter().map(|n| n + 4),
    ).collect();
    for len in shapes {
        claims.push(claim_of_words(&words[at..at + len]));
        at += len;
    }
    Some(super::verifier::statement(inst.spec, &calldata[STREAM_AT..], &claims))
}

/// π2's three claims' numbers of variables: `W`'s, the setup's, `Q`'s.
fn stack_points(spec: &Spec) -> [usize; 3] {
    let [wv, qv, sv] = super::verifier::stack_vars(spec.log_n);
    [wv, sv, qv]
}

/// The verifying contract on `calldata`: the statement it returns, or `None` if it reverts.
pub fn run(inst: &Instance, recorded: &Recorded, calldata: &[u8]) -> Option<[u8; PAYLOAD_BYTES]> {
    let outcome = verifying_call(inst, recorded, calldata);
    statement_of(inst, calldata, &outcome)
}

/// Whether the verifying contract on `calldata` returns the statement of `block`, the claims the block's openings
/// prove, in order (π1's three, then π2's three): the EIP draft's `LEANPCS_VERIFIER` compares the PIOP's output with
/// the proof's statement, and the block proves the statement true (`statement::pcs_statement` of claims that hold).
pub fn accepts(inst: &Instance, recorded: &Recorded, calldata: &[u8], block: &[PcsClaim]) -> bool {
    let encoded: Vec<Vec<u8>> = block.iter().map(PcsClaim::encode).collect();
    run(inst, recorded, calldata) == Some(crate::statement::pcs_statement(&encoded))
}

/// The verifying contract's execution gas on `calldata`, and the statement it returns (`None` if it reverts).
pub fn verifying_execution(inst: &Instance, recorded: &Recorded, calldata: &[u8]) -> (Option<[u8; PAYLOAD_BYTES]>, u64) {
    let outcome = verifying_call(inst, recorded, calldata);
    (statement_of(inst, calldata, &outcome), outcome.execution)
}

/// A verifying call's frame-transaction gas (EIP-8141, EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the
/// per-frame costs): the proof frame's data (its resolved claim's 54 bytes as `calldata` has them, the 40-byte
/// statement, the transcript), `execution` and the PCS gas. Interim (phase A): the core's proof-frame gas in phase B.
pub fn transaction_of(calldata: &[u8], execution: u64) -> FrameTxGas {
    let data = [&calldata[..STREAM_AT], &[0x5a; PAYLOAD_BYTES][..], &calldata[STREAM_AT..]].concat();
    frame_tx_gas(&data, execution, &[], true)
}

/// What a verifying call costs.
#[derive(Clone, Debug)]
pub struct GasReport {
    pub calldata_bytes: usize,
    pub calldata_zero_bytes: usize,
    pub stream_bytes: usize,
    /// Without the claims' frame and PCS gas.
    pub execution: u64,
    pub phases: Vec<PhaseGas>,
    pub claims: usize,
    /// Its frames of PCS claims: π1's hashed claims' list (whose payload it reads), then the list of those it encodes.
    pub frames: usize,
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
    /// The frame transaction's gas (EIP-8141, EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the per-frame
    /// costs), this sample calldata's zero bytes and the execution; with `claims`, its `self.frames` frames of PCS
    /// claims (`1 + 40` bytes each, their payloads counted nonzero) and the flat PCS gas.
    pub fn transaction(&self, claims: bool) -> FrameTxGas {
        let frames = if claims { self.frames } else { 0 };
        sample_tx_gas(self.calldata_bytes, self.calldata_zero_bytes, self.execution, frames)
    }

    pub fn calldata_gas(&self) -> u64 {
        sample_calldata_gas(self.calldata_bytes, self.calldata_zero_bytes)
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
                "calldata {} B ({} zero, stream {} B), calldata gas {}; code {} B; {} FIELD_MUL, {} XOR, {} hashes ({} B), {} checks, memory {} words",
                self.calldata_bytes,
                self.calldata_zero_bytes,
                self.stream_bytes,
                self.calldata_gas(),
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
                "execution: {}; {} frames of PCS claims, {} claims encoded, {} words written for them",
                self.execution, self.frames, self.claims, self.pcs_words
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
        let (alone, with) = (self.transaction(false), self.transaction(true));
        line(
            &mut s,
            format!(
                "frame transaction (EIP-8141, EIP-7976 floor; sample calldata): standard {} / floor {}; with the frame of \
                 PCS claims and pcs_gas: standard {} / floor {}, paid {}",
                alone.standard, alone.floor, with.standard, with.floor, with.total
            ),
        );
        s
    }
}

/// Measure the contract: run its measuring build on sample calldata with every claim declared, and check the phases
/// against the total; and deploy the verifying build.
pub fn measure(inst: &Instance, recorded: &Recorded) -> GasReport {
    let contract = compile_verifier(inst, recorded, true);
    let stream = sample_stream(recorded.stream_len, 0x6A5);
    let data = calldata(&claim_of(&[0x5a; 32]), &stream);
    assert_eq!(data.len(), contract.calldata_len);
    let calls = calls(inst, recorded);
    // The measuring build never reverts.
    let outcome = call(&contract.code, &[], &data, &PcsFrame::default());
    assert!(outcome.output.is_some(), "the measuring run returns");
    let mut phases = phases(&outcome.gas_by_pc, &contract.phase_of, CALLS);
    let total: u64 = phases.iter().map(|p| p.gas).sum();
    assert_eq!(total, outcome.execution, "the instructions' gas is the execution's");
    let measured = phases.iter().find(|p| p.phase == MEASURE).map_or(0, |p| p.gas);
    assert_eq!(measured, contract.checks as u64, "one JUMPDEST a check (each frame's and its list's included)");
    phases.retain(|p| p.phase != MEASURE);
    phases.sort_by_key(|p| std::cmp::Reverse(p.gas));
    GasReport {
        calldata_bytes: data.len(),
        calldata_zero_bytes: data.iter().filter(|&&b| b == 0).count(),
        stream_bytes: stream.len(),
        execution: outcome.execution - measured,
        phases,
        claims: calls.len(),
        frames: 0,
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
    let init = evm_link::creation_code(&contract.code, &[], None);
    let mut chain = Chain::default();
    let (address, outcome) = chain.deploy(&init);
    let address = address.expect("the contract deploys");
    assert_eq!(chain.code(address), contract.code);
    (contract.code.len(), outcome.execution, transaction_gas(&init, outcome.execution) - 21_000)
}
