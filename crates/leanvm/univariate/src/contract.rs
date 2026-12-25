// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π1's verifier recorded (`leanvm_statement::evm::record`), the graph π2's circuit is compiled from
//! (`crates/leanvm/rec`), with what it binds and returns: the transcript's IV, the stream's layout and the PCS claims.
//!
//! **Input**: the public input (four 64-bit words, each big-endian: `(cell0.c0, cell0.c1, cell1.c0, cell1.c1)`;
//! leanVM's 32-byte digest has its words little-endian, so a caller reverses each word's 8 bytes), then the stream:
//! the six row counts, `C1`'s commitment (its root, its out-of-domain answer), Flock's messages, `C2`'s commitment,
//! the values at `t`, the batching sumcheck (docs/pi1.md). The verifier is built for one shape class (the heights),
//! which the transcript's IV binds with the setup commitment.
//!
//! **Claims**: one per commitment, each a leanPCS claim (`crates/pcs_claim`'s `lean_pcs`, `docs/pcs.md`): the stack in
//! its `n` variables, committed as `(root, ood)`, at the batch's point. `C1`'s and `C2`'s roots are the stream's 40
//! bytes as they are (the prover sends a root's bytes, `KeccakWriter::send_root`), their out-of-domain answers the
//! stream's elements after them; the setup commitment `F` is a constant ([`SetupRoots`]). π1 has no EVM contract of its
//! own: π2's circuit runs this verifier and π2's contract returns π1's claims in its statement.

use evm_link::LeanClaim as Fields;
use leanvm_statement::evm::codegen::{Claim, Word};
pub use leanvm_statement::evm::deploy::sample_stream;
use leanvm_statement::evm::machine::element_word;
use leanvm_statement::evm::record::{Graph, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{Checks, Iv, KeccakChannel, ROOT_BYTES, chain_seed, keccak_seed, statement_words};

use crate::claims::Commitment;
use crate::verifier::{Reduced, Shape, Variant, reduce};

/// The transcript's 16-byte name, the seed's first bytes: its version is π1's Fiat–Shamir version (`v3`: the SHAKE256
/// chain with a 40-byte state, `leanvm_statement::transcript::chain_rate`), so that a proof of one version is not one
/// of another.
pub const NAME: [u8; 16] = *b"leanVM-univar-v3";

/// The setup commitment the contract's IV binds, a constant of the code (docs/pi1.md): `F`'s root and
/// out-of-domain answer, from the program and the shape (`prover::setup::shape_roots`). [`SetupRoots::REFERENCE`]'s
/// is the reference shape's (128 signatures, `leanvm_statement::shapes::reference`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetupRoots {
    pub f: [u8; ROOT_BYTES],
    /// `F`'s out-of-domain answer (`crates/pcs_claim`).
    pub f_ood: E,
}

const fn digit(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        _ => c - b'a' + 10,
    }
}

const fn hex40(text: &[u8; 80]) -> [u8; ROOT_BYTES] {
    let mut out = [0u8; ROOT_BYTES];
    let mut i = 0;
    while i < ROOT_BYTES {
        out[i] = digit(text[2 * i]) << 4 | digit(text[2 * i + 1]);
        i += 1;
    }
    out
}

impl SetupRoots {
    pub const REFERENCE: Self = Self {
        f: hex40(b"b01dc755a4b1ba3b177db874509b8c4fc5c8c084459a0d5f1abc82acab74f81192340d4ddee57ec5"),
        f_ood: E::new(REFERENCE_F_OOD[0], REFERENCE_F_OOD[1], REFERENCE_F_OOD[2]),
    };
}

/// [`SetupRoots::REFERENCE`]'s out-of-domain answer, limb 0 first (`tests/prove_real.rs` checks it against the
/// reference trace's `F`).
const REFERENCE_F_OOD: [u64; 3] = [0x845b_30b5_e198_82e0, 0x3818_d587_28a0_0396, 0x217a_0c36_e329_71d3];

/// The shape's bytes: `log_memory`, `log_bytecode`, then the six heights.
pub fn shape_bytes(shape: &Shape) -> [u8; 8] {
    let heights = shape.heights();
    let mut bytes = [0u8; 8];
    bytes[0] = shape.log_memory as u8;
    bytes[1] = shape.log_bytecode as u8;
    for (k, &h) in heights.iter().enumerate() {
        bytes[2 + k] = h as u8;
    }
    bytes
}

/// π1-rec4's Fiat–Shamir shape's code in the IV.
pub const FS_SHAPE_CODE: u8 = 4;

/// The bytes the IV's preimage ends with: the tag `"keccak-vm"`, Flock's skip and the Fiat–Shamir shape's code
/// ([`FS_SHAPE_CODE`]).
pub fn variant_bytes(variant: Variant) -> Vec<u8> {
    let mut out = b"keccak-vm".to_vec();
    out.extend([variant.skip as u8, FS_SHAPE_CODE]);
    out
}

/// The IV the transcript's seed hashes (docs/pi1.md): SHAKE256-320 of a tag, the program's IV, the setup
/// commitment ([`SetupRoots`]: `F`'s root and its out-of-domain answer, as a claim encodes them), the shape and
/// [`variant_bytes`]. The seed then adds the public input. A constant of the code: it costs no gas.
pub fn contract_iv(shape: &Shape, variant: Variant, program_iv: &[u8; 32], roots: &SetupRoots) -> Iv {
    let mut data = b"leanVM-univar-iv".to_vec();
    data.extend_from_slice(program_iv);
    data.extend_from_slice(&roots.f);
    data.extend_from_slice(&element_word(roots.f_ood)[8..]);
    data.extend_from_slice(&shape_bytes(shape));
    data.extend_from_slice(&variant_bytes(variant));
    chain_seed(&data)
}

/// The verifier for one shape, recorded.
pub struct Recorded {
    pub shape: Shape,
    /// Flock's variant it was recorded for: the IV binds it ([`contract_iv`]).
    pub variant: Variant,
    pub roots: SetupRoots,
    pub graph: Graph,
    pub reduced: Reduced<Sym>,
    pub stream_len: usize,
    pub roots_at: [usize; 2],
    pub reads: Vec<(&'static str, u32)>,
}

impl Recorded {
    /// The contract's IV for the program's `program_iv` ([`contract_iv`] of the shape, the variant and the root it
    /// was recorded with).
    pub fn iv(&self, program_iv: &[u8; 32]) -> Iv {
        contract_iv(&self.shape, self.variant, program_iv, &self.roots)
    }
}

pub fn record_verifier(shape: &Shape, variant: Variant) -> Recorded {
    record_verifier_with(shape, variant, &SetupRoots::REFERENCE)
}

/// [`record_verifier`] for a contract that binds `setup` (another shape's `F`, say): the graph is the same, the
/// roots are the code's constants.
pub fn record_verifier_with(shape: &Shape, variant: Variant, setup: &SetupRoots) -> Recorded {
    let ((reduced, stream_len, roots, reads), graph) = record(|| {
        let mut recorder = Recorder::new();
        let words = Recorder::statement();
        let reduced = reduce(shape, words, &mut recorder, variant).expect("a recorder rejects nothing");
        (
            reduced,
            recorder.cursor as usize,
            recorder.roots.clone(),
            recorder.reads,
        )
    });
    assert_eq!(roots.len(), 2, "two commitments in the stream");
    Recorded {
        shape: *shape,
        variant,
        roots: *setup,
        graph,
        reduced,
        stream_len,
        roots_at: [roots[0] as usize, roots[1] as usize],
        reads,
    }
}

fn scalar(sym: Sym) -> Word {
    Word::Node(sym.0)
}

/// The point claims the verifier leaves, in order: each commitment's root and out-of-domain answer
/// (the stream's for `C1` and `C2`, the code's constants for `F`), the point and the value, in any word type.
fn claims_with<T: Copy, W>(
    recorded: &Recorded,
    reduced: &Reduced<T>,
    stream: impl Fn(usize) -> W,
    constant: impl Fn([u8; 32]) -> W,
    scalar: impl Fn(T) -> W + Copy,
) -> Vec<Fields<W>> {
    // A root's two words: its first 32 bytes, then a word whose top 8 bytes are its last 8 (`evm_link::LeanClaim`).
    let f = &recorded.roots.f;
    let mut f_tail = [0u8; 32];
    f_tail[..ROOT_BYTES - 32].copy_from_slice(&f[32..]);
    let f_root: [[u8; 32]; 2] = [f[..32].try_into().expect("32 bytes"), f_tail];
    reduced
        .openings
        .iter()
        .map(|(commitment, opening)| {
            let (root, ood) = match commitment {
                Commitment::C1 => {
                    let at = recorded.roots_at[0];
                    ([stream(at), stream(at + 32)], scalar(reduced.oods[0]))
                }
                Commitment::C2 => {
                    let at = recorded.roots_at[1];
                    ([stream(at), stream(at + 32)], scalar(reduced.oods[1]))
                }
                Commitment::Setup => (f_root.map(&constant), constant(element_word(recorded.roots.f_ood))),
            };
            let point = opening.point.iter().map(|&x| scalar(x)).collect();
            Fields {
                root,
                ood,
                point,
                value: scalar(opening.value),
            }
        })
        .collect()
}

/// The claims, as words of the recorded graph (the stream's, the constants', the nodes').
pub fn calls(recorded: &Recorded) -> Vec<Claim> {
    claims_with(recorded, &recorded.reduced, Word::Stream, Word::Const, scalar)
}

/// The verifier's input: the public input, then the stream.
pub fn calldata(public_words: &[u8; 32], stream: &[u8]) -> Vec<u8> {
    [public_words, &stream[..]].concat()
}

/// The Rust verifier on the input, binding `setup` in its IV: the claims, and the values it requires to be zero, then
/// nonzero.
pub fn rust_verifier_with(
    shape: &Shape,
    iv: &[u8; 32],
    setup: &SetupRoots,
    public_words: &[u8; 32],
    stream: &[u8],
    variant: Variant,
) -> Result<(Reduced<E>, Vec<E>, Vec<E>), leanvm_statement::VerifierError> {
    let seed = keccak_seed(&NAME, &contract_iv(shape, variant, iv, setup), public_words);
    let mut channel = KeccakChannel::new(seed, stream, Checks::collect());
    let reduced = reduce(shape, statement_words(public_words), &mut channel, variant)?;
    channel.finish()?;
    let Checks::Collect { zero, nonzero } = channel.checks else {
        unreachable!()
    };
    Ok((reduced, zero, nonzero))
}

/// The claims, as words, for the Rust verifier's reduction of `stream`.
fn expected_words(reduced: &Reduced<E>, recorded: &Recorded, stream: &[u8]) -> Vec<Fields<[u8; 32]>> {
    // The stream's word at `at`, as `CALLDATALOAD` reads it (zeros past the stream's end).
    let root = |at: usize| -> [u8; 32] { std::array::from_fn(|i| stream.get(at + i).copied().unwrap_or(0)) };
    claims_with(recorded, reduced, root, |b| b, element_word)
}

/// The PCS claims a proof's stream gives (the Rust verifier's reduction of it), in order: what π2's statement commits
/// to, and what the block's openings must prove.
pub fn expected_claims(recorded: &Recorded, reduced: &Reduced<E>, stream: &[u8]) -> Vec<pcs_claim::lean_pcs::PcsClaim> {
    expected_words(reduced, recorded, stream)
        .iter()
        .map(pcs_claim::lean_pcs::PcsClaim::of_words)
        .collect()
}
