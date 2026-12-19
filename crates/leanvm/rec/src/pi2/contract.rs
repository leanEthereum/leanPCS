// Part of this repository. The recording, compilation, measurement and parity follow
// crates/leanvm/univariate/src/contract.rs (itself after crates/membership/evm/src/quotient.rs, now v5z.rs). MIT OR
// Apache-2.0; see AGENTS.md.
//! π2's verifier as a contract: [`super::verifier::reduce`] recorded on `leanvm_statement`'s symbol, compiled to
//! straight-line EVM code (`leanvm_statement::evm::codegen`, `crates/evm_link`), run on revm with `FIELD_MUL` and
//! EIP-8141's frame introspection over a frame of PCS claims (`leanvm_statement::evm::machine`).
//!
//! **Calldata** (no selector: the verifier is the only entry): π1's public input (32 bytes, which the seed hashes), then
//! the stream: `W`'s commitment (root, out-of-domain answer), `Q`'s, the values at `t` (the `2^r` fold values, `σ(t)`).
//! Then the index `i` of the transaction's first frame of PCS claims for this proof (one byte, the last); the proof's
//! claims are in **two frames, `i` and `i + 1`** (since 2026-12-19, `docs/night/listhash.md`), so that one transaction
//! may carry several proofs, each naming its own pair of frames. Each frame must be exactly `PCS_SCHEME` and one 40-byte
//! payload (`evm_link::pcs_frame_check`, its length `1 + 40`), `K320` of its list of claims.
//! **Claims**, each a leanPCS claim (`crates/pcs_claim`'s `lean_pcs`, `docs/PCS_CLAIM.md`):
//! - frame `i`: the list of π1's three claims, whose `K320` the contract reads into the seed and π2's circuit computes
//!   from π1's run (`docs/leanvm/rec/SPEC-REC.md` §2.4.6);
//! - frame `i + 1`: the list of π2's three claims, which the contract packs and hashes (`evm_link::declared_lean_claims`):
//!   `W` at `(ρ, …, ρ^{2^{r-1}}, w_r, …, w_{m-1})`, the setup (`σ`, its commitment a constant of the code) at
//!   `(w_0, …, w_{m-1})`, `Q` at `(u_0, …, u_{m-1}, z_0, z_1, y_0, y_1)` (`verifier::Reduced::claims`; each past its
//!   table's zero coordinates, `verifier::stack_vars`).
//!
//! A shape whose circuit hashes fewer of π1's claims (the compiler's fallback, the last dropped first) has frame `i`'s
//! list the claims it hashes and frame `i + 1`'s the others, then π2's three; one hashing none has one frame, `i`, of
//! all six.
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
    Chain, FrameTxGas, Outcome, PCS_FRAME, PcsFrame, call, element_word, frame_tx_gas, transaction_gas,
};
use leanvm_statement::evm::record::{Graph, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{Checks, PAYLOAD_BYTES};
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

use super::circuit::{Circuit, Read};
use super::verifier::{NAME, Pi2Stack, Reduced, Spec, reduce, verify};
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
        // `pi1` are π1's claims the circuit does not hash; the payload of the frame it reads (if any) is its hashed
        // claims' list's.
        let read = frame_payloads(spec);
        assert!(read.iter().all(|&f| f == 0) && read.len() <= 1, "the verifier reads frame 0's payload, or none: {read:?}");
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
            Read::Integer(_) | Read::Frame(_) => {}
        }
        at += r.scalars();
    }
    (roots, elements)
}

/// The frames whose payload the verifier reads as public words (`Read::Frame`: frame 0, `K320` of the list of π1's
/// claims hashed in the circuit; none if it hashes none), in order: what the seed hashes after the public input.
pub fn frame_payloads(spec: &Spec) -> Vec<u8> {
    spec.reads
        .iter()
        .filter_map(|r| match r {
            Read::Frame(p) => Some(*p),
            _ => None,
        })
        .collect()
}

/// The frame whose list the claims the contract encodes ([`calls`]) are, counted from the one calldata names: the next
/// (1) when the circuit hashes π1's claims (frame 0 the list of those), else that one (0).
pub fn claims_frame(inst: &Instance) -> usize {
    frame_payloads(inst.spec).len()
}

/// The frames of PCS claims the transaction carries for a proof: 2, or 1 when the circuit hashes none of π1's claims.
pub fn frames(inst: &Instance) -> usize {
    claims_frame(inst) + 1
}

/// The claims' fields, in order (π1's the circuit does not hash, then π2's three), each in the list of frame
/// [`claims_frame`], for any word type.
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
    let frame = claims_frame(inst);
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

/// The claims as the contract's words (each in the list of frame [`claims_frame`]).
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

/// The frames of PCS claims declaring `claims`, π1's then π2's, in order: when the circuit hashes π1's claims, frame 0
/// the list of those (the claims but the last `inst.pi1.len() + 3`), its payload public data the contract reads, and
/// frame 1 the list of the others; else one frame of them all.
pub fn block(inst: &Instance, claims: &[PcsClaim]) -> PcsFrame {
    let encoded = |cs: &[PcsClaim]| cs.iter().map(PcsClaim::encode).collect::<Vec<_>>();
    if claims_frame(inst) == 0 {
        return PcsFrame::k320(encoded(claims));
    }
    let hashed = claims.len().saturating_sub(inst.pi1.len() + super::verifier::CLAIMS);
    let mut frame = PcsFrame::lists([encoded(&claims[..hashed]), encoded(&claims[hashed..])]);
    frame.read = vec![0];
    frame
}

fn entry(inst: &Instance, recorded: &Recorded, measure: bool) -> Entry {
    Entry {
        name: NAME,
        iv: inst.iv,
        stream_len: recorded.stream_len,
        measure,
        frame: frame_payloads(inst.spec),
    }
}

/// The contract: it reverts unless its transaction declares every claim, and returns the word 1.
pub fn compile_verifier(inst: &Instance, recorded: &Recorded, measure: bool) -> Contract {
    let ending = Ending::Claims(calls(inst, recorded));
    compile(&recorded.graph, &[], &ending, &entry(inst, recorded, measure))
}

/// Calldata verifying a proof: π1's public input, the stream, then the index of the transaction's first frame of PCS
/// claims for it ([`PCS_FRAME`]; the next frame is its second, [`frames`]). No selector: the verifier is the contract's only entry (`docs/leanvm/rec/SPEC-REC.md` §12).
pub fn calldata(public_input: &[u8; 32], stream: &[u8]) -> Vec<u8> {
    [public_input, stream, &[PCS_FRAME]].concat()
}

/// Where π2's calldata holds the stream.
pub const STREAM_AT: usize = 32;

/// The words the parity build returns ([`parity`]): the Rust verifier's claims on the same calldata, then every value
/// it required to be zero, then nonzero; `frame` the words its frame payloads hold ([`frame_payloads`], in order).
fn expected_return(
    inst: &Instance,
    recorded: &Recorded,
    public_input: &[u8; 32],
    frame: &[[u8; PAYLOAD_BYTES]],
    stream: &[u8],
) -> Vec<[u8; 32]> {
    let (reduced, checks) =
        verify(inst.spec, &inst.iv, public_input, frame, stream, Checks::collect()).expect("the stream's length");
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

/// A sample list for the frame the verifier reads ([`frame_payloads`]): a measurement's or a parity's on a sample
/// stream, which no list of π1's claims is (empty if it reads none).
pub fn sample_hashed(inst: &Instance) -> Vec<Vec<u8>> {
    if frame_payloads(inst.spec).is_empty() { vec![] } else { vec![vec![0x33; 8], vec![0x34; 8]] }
}

/// Frames whose first ([`frame_payloads`]) declares the list `hashed` (encoded claims, in order; its payload public
/// data), the last any list; one frame of any list if the verifier reads none.
pub fn frame_declaring(inst: &Instance, hashed: &[Vec<u8>]) -> PcsFrame {
    if frame_payloads(inst.spec).is_empty() {
        assert!(hashed.is_empty(), "no list read");
        return PcsFrame::k320([vec![0x5a; 8]]);
    }
    let mut frame = PcsFrame::lists([hashed.to_vec(), vec![vec![0x5a; 8]]]);
    frame.read = vec![0];
    frame
}

/// The contract, built to return the claims it would check declared and every value it checks, against the Rust verifier
/// on the same calldata: word for word. `hashed` is the list the frame the verifier reads declares ([`frame_payloads`];
/// any bytes). Returns the words compared.
pub fn parity(
    inst: &Instance,
    recorded: &Recorded,
    public_input: &[u8; 32],
    hashed: &[Vec<u8>],
    stream: &[u8],
) -> usize {
    let checks = recorded.graph.zero.iter().chain(&recorded.graph.nonzero);
    let outputs: Vec<Word> = (calls(inst, recorded).iter().flat_map(Claim::words))
        .chain(checks.map(|&(id, _)| Word::Node(id)))
        .collect();
    let contract = compile(&recorded.graph, &outputs, &Ending::Return, &entry(inst, recorded, true));
    let outcome = call(
        &contract.code,
        &[],
        &calldata(public_input, stream),
        &frame_declaring(inst, hashed),
    );
    let frame: Vec<[u8; PAYLOAD_BYTES]> =
        frame_payloads(inst.spec).iter().map(|_| pcs_claim::lean_pcs::k320(&hashed.concat())).collect();
    let expected = expected_return(inst, recorded, public_input, &frame, stream);
    compare(&outcome.output.expect("the measuring build does not revert"), &expected);
    expected.len()
}

/// A verifying contract compiled, and the IV of its instance.
type CachedCode = ([u8; 32], Vec<Vec<CallWord>>, Arc<Vec<u8>>);

/// The verifying contract's call on `calldata`, its frames of PCS claims declaring exactly `claims`, in order
/// ([`block`]; the payload of the frame [`frame_payloads`] reads public data). The contract is compiled once per
/// instance (the last one asked for).
fn verifying_call(inst: &Instance, recorded: &Recorded, calldata: &[u8], claims: &[PcsClaim]) -> Outcome {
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
    call(&code, &[], calldata, &block(inst, claims))
}

/// The verifying contract on `calldata`, its frames of PCS claims declaring exactly `claims`, in order ([`block`]):
/// whether it returned the word 1, and the claims it checked (those it encodes).
pub fn run(inst: &Instance, recorded: &Recorded, calldata: &[u8], claims: &[PcsClaim]) -> (bool, Vec<Vec<u8>>) {
    let outcome = verifying_call(inst, recorded, calldata, claims);
    (outcome.attests(), outcome.claims)
}

/// The verifying contract's execution gas on `calldata` (without the claims' frame and PCS gas), and whether it
/// accepted.
pub fn verifying_execution(inst: &Instance, recorded: &Recorded, calldata: &[u8], claims: &[PcsClaim]) -> (bool, u64) {
    let outcome = verifying_call(inst, recorded, calldata, claims);
    (outcome.attests(), outcome.execution)
}

/// A verifying call's frame-transaction gas (EIP-8141, EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the
/// per-frame costs): its `calldata` and `execution`, and its frames of PCS claims declaring `claims` ([`block`]; or
/// none), with the flat PCS gas.
pub fn transaction_of(inst: &Instance, calldata: &[u8], execution: u64, claims: &[PcsClaim]) -> FrameTxGas {
    let data = if claims.is_empty() { Vec::new() } else { block(inst, claims).data() };
    frame_tx_gas(calldata, execution, &data, !claims.is_empty())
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
    let data = calldata(&[0x5a; 32], &stream);
    assert_eq!(data.len(), contract.calldata_len);
    let calls = calls(inst, recorded);
    // The measuring build never reverts: frames of sample lists will do (its gas is the same).
    let outcome = call(&contract.code, &[], &data, &frame_declaring(inst, &sample_hashed(inst)));
    assert!(outcome.attests(), "the measuring run returns 1");
    assert_eq!(outcome.claims.len(), calls.len(), "the list of the claims it encodes, split back");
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
        frames: frames(inst),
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
