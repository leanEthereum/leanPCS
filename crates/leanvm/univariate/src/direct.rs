// Part of this repository. The contract's build, parity and measurement follow this crate's own π1 contract before
// the deep clean (commit 06bd70033, `src/contract.rs`) and crates/leanvm/rec/src/pi2/contract.rs. MIT OR Apache-2.0;
// see AGENTS.md.
//! **π1 on chain** (prototype p1 of the recursion's prover-time / gas frontier, `docs/pareto.md`): π1-rec4's verifier
//! is itself the PIOP contract of a leanPCS proof frame (`docs/frame.md`), with no π2. The frame's transcript is π1's
//! stream; the contract runs π1's verifier (`verifier::reduce`, recorded by [`crate::contract::record_verifier_with`]
//! and compiled to EVM code by `leanvm_statement::evm::codegen`, its ring weight and transcript in loops:
//! `Entry::compact`) on `claim ‖ transcript`, reverts unless every check of the recorded graph holds (the row counts'
//! range, Flock's terminal, the batch's terminal, the ring switch, every `Checks` value), and returns the EIP draft's
//! `pcs_statement` of π1's three claims (`C1`, `C2`, `F`), which it encodes and hashes itself (`Ending::Statement`, no
//! given hashes).
//!
//! **The seed** absorbs the whole resolved claim before the first challenge (`docs/frame.md` §2): it is the chain's
//! seed of [`NAME`] (16 bytes), π1's IV (`contract::contract_iv`: the program, `F`'s commitment, the shape, the
//! variant: the same as π1-rec4's) and the resolved claim `k ‖ m ‖ key ‖ msg` ([`resolved_claim`], 66 bytes: `k = 32`,
//! `m = 32`, the key this contract's address then 12 zero bytes, the message π1's 32-byte public input). Past the seed
//! the proof is π1-rec4's (the same rounds, the same stream layout), its prover `prover::prove::prove_seeded` with this
//! seed ([`prove`]). π1-rec4 itself (inside π2) is unchanged.
//!
//! **Not deployable as built**: the contract is 69,546 B, over EIP-170's 24,576 B (and EIP-3860's 49,152 B of
//! initcode); it cannot be split (the pure context halts every call), so it needs a larger code-size limit (EIP-7907)
//! or a hand-written looped verifier (`docs/pareto.md`).
//!
//! **Calldata**: the resolved claim, then the stream (`8,720` bytes at 8 signatures). The contract reverts on input of
//! another length, on value, on claim lengths other than `32, 32`, and on a nonempty `piop_key` (as π2's does).
//!
//! **Soundness.** Past the seed the rounds are π1-rec4's, so are their errors (`docs/pi1.md` §8): the rounds 159.99
//! bits at 8 signatures; the contract runs π1's recorded graph, so its figure is the Lean's 155.63 bits by the recorded
//! graph (`Security.Pi1.ksBound` + `hazardBound`; 155.98 for π1's verifier itself), for π1-rec4's seed: this seed's
//! change is argued here, outside the Lean. The seed is one
//! chain call as π1-rec4's (16 + 40 + 66 bytes, under the rate): it hashes the public input as π1-rec4's does, and the
//! claim's lengths and key besides, so it only binds more; its name keeps it apart from π1-rec4's, π2's and
//! membership's transcripts. The statement is the frame's (`docs/frame.md` §4: `h40`, 160.0 bits). The contract is the
//! Rust verifier ([`OnChain::parity`]: the claims' words and every value it checks, word for word, on the real proof).
//! Unlike the recursion, no circuit computes π1's Fiat–Shamir at the fixed Keccak-f\[1600\]: the chain runs on
//! `KECCAKF1600` as every PIOP's here, in the random-permutation model, so π1's bound is the statement's without the
//! recursion's reduction and its unbounded terms.

use evm_link::LeanClaim as Fields;
use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::{CALLS, Claim, Contract, Ending, Entry, MEASURE, Word, compile};
use leanvm_statement::evm::deploy::{PhaseGas, phases, sample_stream};
use leanvm_statement::evm::machine::{Chain, VERIFIER, element_word};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{ChainChannel, Checks, Iv, PAYLOAD_BYTES, chain_seed, statement_words};
use pcs_claim::lean_pcs::PcsClaim;

use crate::contract::{Recorded, SetupRoots, calls, expected_claims, expected_words};
use crate::prover::flock::FlockWitness;
use crate::prover::prove::{Config, Proof, Report, prove_seeded, verify_reduced};
use crate::prover::setup::SetupCommitment;
use crate::prover::trace::Trace;
use crate::verifier::{Reduced, reduce};

/// The transcript's 16-byte name: π1 as its own proof frame's PIOP (its seed hashes the resolved claim), so that no
/// π1-rec4 proof (whose seed hashes the public input alone, under `contract::NAME`) is one of these, nor the reverse.
pub const NAME: [u8; 16] = *b"leanVM-direct-v1";

/// The proof frame's key: the PIOP contract's 20-byte address, then an empty `piop_key` (12 zero bytes; `k = 32`).
pub const KEY_BYTES: usize = 32;
/// The proof frame's message: π1's public input.
pub const MSG_BYTES: usize = 32;
/// The resolved claim's bytes, `k ‖ m ‖ key ‖ msg`.
pub const CLAIM_BYTES: usize = 2 + KEY_BYTES + MSG_BYTES;
/// The PIOP contract's address, the key's first bytes.
pub const PIOP_BYTES: usize = 20;
/// Where the message starts in the resolved claim.
pub const MSG_AT: usize = 2 + KEY_BYTES;
/// Where the contract's input holds the stream.
pub const STREAM_AT: usize = CLAIM_BYTES;

/// The resolved claim (EIP-8141's `resolve_claim` output): `32 ‖ 32 ‖ key ‖ public_input`.
pub fn resolved_claim(key: &[u8; KEY_BYTES], public_input: &[u8; MSG_BYTES]) -> [u8; CLAIM_BYTES] {
    let mut out = [0u8; CLAIM_BYTES];
    out[0] = KEY_BYTES as u8;
    out[1] = MSG_BYTES as u8;
    out[2..MSG_AT].copy_from_slice(key);
    out[MSG_AT..].copy_from_slice(public_input);
    out
}

/// The message (π1's public input) of a resolved claim, if it is this PIOP's: `k = 32`, `m = 32`, [`CLAIM_BYTES`]
/// bytes, an empty `piop_key`.
pub fn public_input_of(claim: &[u8]) -> Result<[u8; MSG_BYTES], VerifierError> {
    match claim {
        [k, m, ..]
            if claim.len() == CLAIM_BYTES
                && *k as usize == KEY_BYTES
                && *m as usize == MSG_BYTES
                && claim[2 + PIOP_BYTES..MSG_AT].iter().all(|&b| b == 0) =>
        {
            Ok(claim[MSG_AT..].try_into().expect("32 bytes"))
        }
        _ => Err(VerifierError::RecClaim),
    }
}

/// The transcript's seed: the chain's seed of [`NAME`], π1's IV (`contract::contract_iv`) and the resolved claim.
pub fn seed(pi1_iv: &Iv, claim: &[u8]) -> Iv {
    chain_seed(&[&NAME, pi1_iv, claim])
}

/// The proof frame's key in the tests' machine: its PIOP address (`machine::VERIFIER`, 20 nonzero bytes), then zeros.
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
pub fn claim_of(public_input: &[u8; MSG_BYTES]) -> [u8; CLAIM_BYTES] {
    resolved_claim(&PIOP, public_input)
}

/// π1's proof for the proof frame of `key` (π1-rec4's prover, [`seed`]'s seed), with its three openings.
pub fn prove(
    trace: &Trace,
    flock: FlockWitness,
    program_iv: &[u8; 32],
    config: Config,
    f: Option<&SetupCommitment>,
    key: &[u8; KEY_BYTES],
    on_stream: impl FnOnce(&[u8]),
) -> Result<(Proof, Report), String> {
    let seed = |pi1_iv: &Iv, public: &[u8; 32]| seed(pi1_iv, &resolved_claim(key, public));
    prove_seeded(trace, flock, program_iv, config, f, seed, true, on_stream)
}

/// The Rust verifier, the contract's in Rust: `claim` the resolved claim (rejected unless this PIOP's), `stream` the
/// transcript, read whole; `checks` what it does with the values it requires zero or nonzero.
pub fn rust_verifier(
    recorded: &Recorded,
    program_iv: &[u8; 32],
    claim: &[u8],
    stream: &[u8],
    checks: Checks,
) -> Result<(Reduced<E>, Checks), VerifierError> {
    let public = public_input_of(claim)?;
    let mut channel = ChainChannel::new(seed(&recorded.iv(program_iv), claim), stream, checks);
    let reduced = reduce(&recorded.shape, statement_words(&public), &mut channel, recorded.variant)?;
    channel.finish()?;
    Ok((reduced, channel.checks))
}

/// The statement the Rust verifier returns: `pcs_statement` of the three claims it leaves, or its rejection (a
/// check failed, a length).
pub fn statement(
    recorded: &Recorded,
    program_iv: &[u8; 32],
    claim: &[u8],
    stream: &[u8],
) -> Result<[u8; PAYLOAD_BYTES], VerifierError> {
    let (reduced, _) = rust_verifier(recorded, program_iv, claim, stream, Checks::Enforce)?;
    Ok(pcs_claim::lean_pcs::pcs_statement(&expected_claims(recorded, &reduced, stream)))
}

/// A proof verified: the Rust verifier on the stream (every check enforced) and each opening by leanPCS's reference
/// verifier, its claim the verifier's (on the stream's `C1`, `C2` and the contract's `F`).
pub fn verify(recorded: &Recorded, program_iv: &[u8; 32], claim: &[u8], proof: &Proof) -> Result<(), String> {
    let (reduced, checks) =
        rust_verifier(recorded, program_iv, claim, &proof.stream, Checks::collect()).map_err(|e| format!("{e:?}"))?;
    let Checks::Collect { zero, nonzero } = checks else {
        unreachable!("collected")
    };
    verify_reduced(&reduced, &zero, &nonzero, &recorded.roots, proof)
}

fn entry(recorded: &Recorded, program_iv: &[u8; 32], measure: bool) -> Entry {
    Entry {
        name: &NAME,
        iv: recorded.iv(program_iv),
        stream_len: recorded.stream_len,
        measure,
        claim_key: Some(KEY_BYTES as u8),
        compact: true,
        compact_statement: false,
    }
}

/// The PIOP contract: π1's recorded verifier, returning `pcs_statement` of its three claims, each encoded and hashed
/// by the contract (no given hashes).
pub fn compile_verifier(recorded: &Recorded, program_iv: &[u8; 32], measure: bool) -> Contract {
    let ending = Ending::Statement {
        given: 0,
        claims: calls(recorded),
    };
    compile(&recorded.graph, &[], &ending, &entry(recorded, program_iv, measure))
}

/// The contract's input: the resolved claim, then the transcript.
pub fn calldata(claim: &[u8], stream: &[u8]) -> Vec<u8> {
    assert_eq!(claim.len(), CLAIM_BYTES, "the resolved claim");
    [claim, stream].concat()
}

/// The proof frame's `data` of a PIOP input and a statement: `claim ‖ statement ‖ transcript`.
pub fn frame(input: &[u8], statement: &[u8; PAYLOAD_BYTES]) -> Vec<u8> {
    [&input[..STREAM_AT], statement, &input[STREAM_AT..]].concat()
}

/// Gas enough for any run of the PIOP.
pub const AMPLE: u64 = 30_000_000;

/// The contract built for one shape, setup and program, installed at [`PIOP`] in the tests' machine.
pub struct OnChain {
    pub recorded: Recorded,
    pub program_iv: [u8; 32],
    pub code: Vec<u8>,
}

impl OnChain {
    pub fn new(recorded: Recorded, program_iv: [u8; 32]) -> Self {
        let code = compile_verifier(&recorded, &program_iv, false).code;
        Self {
            recorded,
            program_iv,
            code,
        }
    }

    pub fn chain(&self) -> Chain {
        let mut chain = Chain::default();
        chain.install(VERIFIER, &self.code);
        chain
    }

    /// The statement the contract returns on `input` (the resolved claim, then the transcript) in EIP-8141's pure
    /// context, or `None` if it reverts (or returns anything but 40 bytes).
    pub fn run(&self, input: &[u8]) -> Option<[u8; PAYLOAD_BYTES]> {
        self.chain()
            .execute_pure(VERIFIER, input, AMPLE)
            .output
            .and_then(|o| o.try_into().ok())
    }

    /// `LEANPCS_VERIFIER` (the mock machine's) on a proof frame's `data`, with ample gas.
    pub fn verifies(&self, data: &[u8]) -> bool {
        self.chain().leanpcs_verifier(data, AMPLE).accepted
    }

    /// The frame's `limits.execution` (`COLD_ACCOUNT_ACCESS` and the PIOP's execution), and whether
    /// `LEANPCS_VERIFIER` accepts it with exactly that gas.
    pub fn frame_execution(&self, data: &[u8]) -> (bool, u64) {
        let chain = self.chain();
        let execution = chain.proof_frame_execution(data).expect("a proof frame");
        (chain.leanpcs_verifier(data, execution).accepted, execution)
    }

    /// The contract built to return the words of the claims it encodes and every value it checks, against the Rust
    /// verifier on the same input: word for word. Returns the words compared.
    pub fn parity(&self, claim: &[u8], stream: &[u8]) -> usize {
        let recorded = &self.recorded;
        let checks = recorded.graph.zero.iter().chain(&recorded.graph.nonzero);
        let outputs: Vec<Word> = (calls(recorded).iter().flat_map(Claim::words))
            .chain(checks.map(|&(id, _)| Word::Node(id)))
            .collect();
        let contract = compile(
            &recorded.graph,
            &outputs,
            &Ending::Return,
            &entry(recorded, &self.program_iv, true),
        );
        let mut chain = Chain::default();
        chain.install(VERIFIER, &contract.code);
        let output = chain
            .execute_pure(VERIFIER, &calldata(claim, stream), AMPLE)
            .output
            .expect("the measuring build does not revert");
        let (reduced, checks) =
            rust_verifier(recorded, &self.program_iv, claim, stream, Checks::collect()).expect("the stream's length");
        let Checks::Collect { zero, nonzero } = checks else {
            unreachable!("collected")
        };
        let mut expected: Vec<[u8; 32]> = expected_words(recorded, &reduced, stream)
            .iter()
            .flat_map(Fields::words)
            .collect();
        expected.extend(zero.iter().chain(&nonzero).map(|&x| element_word(x)));
        assert_eq!(output.len(), 32 * expected.len(), "words returned");
        for (k, (got, want)) in output.chunks(32).zip(&expected).enumerate() {
            assert_eq!(got, &want[..], "word {k}");
        }
        expected.len()
    }

    /// The contract's gas by phase on a sample input (its measuring build, which runs the whole code: the gas does not
    /// depend on the stream's values), and what it is made of.
    pub fn measure(&self) -> GasReport {
        let contract = compile_verifier(&self.recorded, &self.program_iv, true);
        let stream = sample_stream(self.recorded.stream_len, 0x6A5);
        let data = calldata(&claim_of(&[0x5a; 32]), &stream);
        assert_eq!(data.len(), contract.calldata_len);
        let mut chain = Chain::default();
        chain.install(VERIFIER, &contract.code);
        let outcome = chain.execute_pure(VERIFIER, &data, AMPLE);
        assert_eq!(
            outcome.output.as_ref().map(Vec::len),
            Some(PAYLOAD_BYTES),
            "the measuring run returns a statement"
        );
        let mut code_by_phase: Vec<(&'static str, usize)> = Vec::new();
        for &phase in &contract.phase_of {
            match code_by_phase.iter_mut().find(|p| p.0 == phase) {
                Some(p) => p.1 += 1,
                None => code_by_phase.push((phase, 1)),
            }
        }
        let mut phases = phases(&outcome.gas_by_pc, &contract.phase_of, CALLS);
        let total: u64 = phases.iter().map(|p| p.gas).sum();
        assert_eq!(total, outcome.execution, "the instructions' gas is the execution's");
        let measured = phases.iter().find(|p| p.phase == MEASURE).map_or(0, |p| p.gas);
        assert_eq!(measured, contract.checks as u64, "one JUMPDEST a check");
        phases.retain(|p| p.phase != MEASURE);
        phases.sort_by_key(|p| std::cmp::Reverse(p.gas));
        GasReport {
            execution: outcome.execution - measured,
            phases,
            code_bytes: contract.code.len(),
            field_muls: contract.field_muls,
            xors: contract.xors,
            hashes: contract.hashes,
            hashed_bytes: contract.hashed_bytes,
            checks: contract.checks,
            memory_words: contract.memory_words,
            reads: self.recorded.reads.clone(),
            code_by_phase,
        }
    }
}

/// What a run of the contract costs, by phase.
#[derive(Clone, Debug)]
pub struct GasReport {
    /// The PIOP's execution in the pure context.
    pub execution: u64,
    pub phases: Vec<PhaseGas>,
    pub code_bytes: usize,
    pub field_muls: usize,
    pub xors: usize,
    pub hashes: usize,
    pub hashed_bytes: usize,
    pub checks: usize,
    pub memory_words: usize,
    /// The stream's bytes by what reads them.
    pub reads: Vec<(&'static str, u32)>,
    /// The code's bytes by the phase they compute.
    pub code_by_phase: Vec<(&'static str, usize)>,
}

impl GasReport {
    pub fn table(&self) -> String {
        let mut s = format!(
            "PIOP execution {} ({} B of code; {} FIELD_MUL, {} XOR, {} chain hashes of {} B, {} checks, memory {} words)\n",
            self.execution,
            self.code_bytes,
            self.field_muls,
            self.xors,
            self.hashes,
            self.hashed_bytes,
            self.checks,
            self.memory_words
        );
        for p in &self.phases {
            let bytes = self.code_by_phase.iter().find(|c| c.0 == p.phase).map_or(0, |c| c.1);
            s.push_str(&format!("   {:>7} gas {:>7} B  {}\n", p.gas, bytes, p.phase));
        }
        s
    }
}

/// The setup roots a trace's contract binds, its `F` made once ([`SetupCommitment`]).
pub fn setup_of(trace: &Trace) -> (SetupCommitment, SetupRoots) {
    let f = SetupCommitment::new(&trace.shape(), &crate::prover::columns::setup_polys(trace));
    let roots = f.roots();
    (f, roots)
}

/// The PIOP's input for a real proof's stream, and the statement the block's openings prove (`pcs_statement` of the
/// proof's three claims, as its openings' claims).
pub fn honest(proof: &Proof, public_input: &[u8; 32]) -> (Vec<u8>, Vec<PcsClaim>) {
    (
        calldata(&claim_of(public_input), &proof.stream),
        proof.openings.iter().map(|o| o.claim()).collect(),
    )
}
