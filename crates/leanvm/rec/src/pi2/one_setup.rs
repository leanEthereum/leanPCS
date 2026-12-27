// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! **One setup commitment** (the prototypes p3 and p6 of `docs/pareto.md`): π1's setup `F` and π2's setup are both
//! fixed tables, committed as ONE leanPCS commitment `G`, two aligned blocks of one stack (`F`'s stack, zero-padded,
//! then π2's setup's words: the quotient π2's `σ`'s `B` coefficients in p3, the sumcheck π2's `σ` table in p6,
//! `crate::pi2z`; [`GSetup`]), made once per circuit; its root and out-of-domain answer are constants of the contract
//! (and of π2's IV, [`iv`]). The proof frame then proves five claims, not six: π1's `C1` and `C2` (hashed in π2's
//! circuit, as in 2.a and 2.b), `G`'s, π2's `W`, and `Q` (p3) or the sumcheck π2's helper `H` (p6). The line from
//! `F`'s claim to the setup's is the same in both ([`prove_line`], [`line_reduce`]).
//!
//! - π2's circuit hashes `C1`'s and `C2`'s claims only (`compile::pi2_traced_hashing(.., &[0, 1], ..)`): `F`'s claim
//!   (its point, a prefix of π1's batch point, as the paired batch's challenges, and its value) is public data of π2,
//!   in π2's stream and bound by π2's ports (`docs/recursion.md` §5's dropped-claim path).
//! - After π2's stream ([`super::verifier::reduce`], unchanged), the two claims on `G`, `F`'s at `a = (p_F, 0)` and the
//!   setup's at `b = (t's digits, 1)` (each padded with zeros to the block's variables, the last coordinate the
//!   block), are reduced to one by the line `ℓ(s) = a + s (a + b)`: the prover sends the restriction `ĝ(ℓ(s))` of `G`'s
//!   multilinear, a polynomial of degree `≤ n` (`n` `G`'s variables) whose values at `s = 0` and `1` are the two claims'
//!   values, so its coefficients `c_2 … c_n` alone (`c_0 = v_F`, `c_1 = v_σ + c_0 + Σ_{k≥2} c_k`); the verifier draws
//!   `s*` on π2's chain after them, and the one claim on `G` is `G(ℓ(s*)) = Σ_k c_k s*^k` ([`line_reduce`]).
//! - Soundness: `G` is a fixed table (the setup hypothesis: `G` is the honest commitment of `F`'s and `σ`'s tables),
//!   so if either claim is false the true restriction `ĝ_true ≠` the sent polynomial (they differ at `0` or `1`), and
//!   the claim on `G` holds only if `s*` is a root of their difference: `n/|E|`.
//! - The transcript keeps π2's name (`leanvm-rec-pi2v12-block` in S32) and is told apart by its IV, whose tag is
//!   [`IV_TAG`] and which binds `G`'s commitment in place of the setup's.
//!
//! π1 is unchanged (its IV binds `F`'s root as before); π1's prover opens `C1` and `C2` alone
//! (`leanvm_univariate::prover::prove::prove_streaming_opening`).

use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::{Claim, Contract, Ending, Entry, Word, compile};
use leanvm_statement::evm::machine::{Chain, VERIFIER, element_word};
use leanvm_statement::evm::record::{Graph, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::scalar::Scalar;
use leanvm_statement::transcript::{ChainChannel, Channel, Checks, Iv, PAYLOAD_BYTES, statement_words};
use pcs_claim::Oracle;
use pcs_claim::lean_pcs::{PcsClaim, Root as Hash};
use primitives::field::{F64, F192, Weights8, dot_base};

use evm_link::LeanClaim as Fields;

use super::circuit::Read;
use super::contract::{AMPLE, read_indices};
use super::prover::{Openings, Proved, Setup};
use super::verifier::{KEY_BYTES, Limbs, Reduced, Spec, public_input_of, reduce, seed, stack_vars};
use crate::circuit::spec::{CallWord, root_tail};

/// π2's IV's tag with one setup commitment (2.a's and 2.b's is `leanvm-rec-iv-v7`): the transcript of a proof with
/// one setup commitment is not that of a proof with two.
pub const IV_TAG: &[u8] = b"leanvm-rec-iv-v7-one-setup";

/// π1's claims π2's circuit hashes: `C1`'s and `C2`'s (`F`'s is reduced with the setup's to `G`'s).
pub const HASHED: [usize; 2] = [0, 1];

/// `PI2_SETUP=one`: one setup commitment (this module); unset or `two`: π1's `F` and π2's setup apart (2.a, 2.b).
pub fn from_env() -> bool {
    match std::env::var("PI2_SETUP").as_deref() {
        Err(_) | Ok("two") => false,
        Ok("one") => true,
        Ok(other) => panic!("PI2_SETUP={other}: one or two"),
    }
}

/// π2's IV with one setup commitment: as `prover::iv`, with [`IV_TAG`] and `G`'s commitment.
pub fn iv(pi1_iv: &Iv, circuit_digest: &[u8; 32], g_root: &Hash, g_ood: F192, log_n: usize) -> Iv {
    leanvm_statement::transcript::chain_seed(&[
        IV_TAG,
        pi1_iv,
        g_root,
        &pcs_claim::element_bytes(g_ood),
        circuit_digest,
        &[log_n as u8],
    ])
}

/// `G`'s variables: one more than its blocks', each block `F`'s stack or `σ`'s, the larger (`2^23` and `2^23` in S32
/// at 8 signatures: `G` at 24 variables).
pub fn g_vars(f_vars: usize, sigma_vars: usize) -> usize {
    f_vars.max(sigma_vars) + 1
}

/// π2's setup as `G`'s second block: the quotient π2's (`prover::Setup`, `σ`'s `B` coefficients) or the sumcheck π2's
/// (`pi2z::prover::Setup`, `σ`'s table: p6), its words adopted by `G`'s stack ([`GSetup::new`]).
pub trait SetupStack {
    /// `σ`'s words, the block.
    fn sigma_words(&self) -> &[F64];
    /// The whole stack they are in (`G`'s, once adopted).
    fn stack_words(&self) -> &[F64];
    /// `stack` (`G`'s words) holds `σ`'s words from `at` on, and replaces them.
    fn adopt(&mut self, stack: Vec<F64>, at: usize);
}

impl SetupStack for Setup {
    fn sigma_words(&self) -> &[F64] {
        self.words()
    }

    fn stack_words(&self) -> &[F64] {
        Setup::stack_words(self)
    }

    fn adopt(&mut self, stack: Vec<F64>, at: usize) {
        Setup::adopt(self, stack, at)
    }
}

/// `G` committed: `F`'s stack (π1's setup, zero-padded to the block) then π2's setup's words (the quotient π2's `σ`'s
/// `B` coefficients, p3; the sumcheck π2's `σ` table, p6: [`SetupStack`]), its tree kept and its codeword not (as
/// π2's setup). Its words are π2's setup's stack (`prover::Setup::adopt`, `pi2z::prover::Setup`'s): one copy of `σ`'s
/// words, and no commitment of `σ` alone.
pub struct GSetup {
    oracle: Oracle,
    /// `F`'s commitment (π1's IV binds it), which `F`'s call must name.
    f_root: Hash,
    f_ood: F192,
}

impl GSetup {
    /// `F`'s commitment and stack's words (`2^{f_vars}`); π2's setup, [`Setup::uncommitted`], whose words (`σ`'s) are
    /// then `G`'s second block ([`Setup::adopt`]).
    pub fn new(f_root: Hash, f_ood: F192, f_words: &[F64], setup: &mut impl SetupStack) -> Self {
        let sigma_words = setup.sigma_words();
        let block = f_words.len().max(sigma_words.len()).next_power_of_two();
        let mut words = vec![F64::ZERO; 2 * block];
        words[..f_words.len()].copy_from_slice(f_words);
        words[block..block + sigma_words.len()].copy_from_slice(sigma_words);
        let vars = (2 * block).trailing_zeros() as usize;
        let (oracle, words) = pcs_claim::lean_pcs::commit_leading(words, vars, false).into_parts();
        setup.adopt(words, block);
        Self { oracle, f_root, f_ood }
    }

    pub fn vars(&self) -> usize {
        self.oracle.n
    }

    pub fn root(&self) -> Hash {
        self.oracle.root
    }

    pub fn ood(&self) -> F192 {
        self.oracle.ood
    }

    /// `G`'s words: `setup`'s stack (the one [`GSetup::new`] was made with).
    pub fn words<'s>(&self, setup: &'s impl SetupStack) -> &'s [F64] {
        let words = setup.stack_words();
        assert_eq!(words.len(), 1 << self.vars(), "G's words, the setup's stack");
        words
    }

    pub fn open(&self, setup: &impl SetupStack, claim: &PcsClaim) -> pcs_claim::lean_pcs::Proof {
        self.oracle.open(self.words(setup), claim)
    }

    /// The PCS claim on `G` at `(point, value)`.
    pub fn claim(&self, (point, value): &(Vec<E>, E)) -> PcsClaim {
        assert_eq!(point.len(), self.vars(), "a point of G's stack");
        PcsClaim {
            n: self.vars() as u8,
            root: self.root(),
            ood: self.ood(),
            point: point.iter().map(|&x| x.into()).collect(),
            value: (*value).into(),
        }
    }
}

/// `a` and `b` of the line, from `F`'s and the setup's points: each padded with zeros to `vars - 1`, then the block
/// coordinate (`0` for `F`, `1` for `σ`).
pub(crate) fn line_ends<S: Scalar>(f_point: &[S], sigma_point: &[S], vars: usize) -> (Vec<S>, Vec<S>) {
    assert!(
        f_point.len() < vars && sigma_point.len() < vars,
        "the claims' points fit G's blocks"
    );
    let end = |p: &[S], block: S| {
        let mut x = p.to_vec();
        x.resize(vars - 1, S::zero());
        x.push(block);
        x
    };
    (end(f_point, S::zero()), end(sigma_point, S::one()))
}

/// The verifier's line reduction (the module's doc): reads `c_2 … c_vars`, draws `s*`, and returns `G`'s claim.
pub fn line_reduce<S: Scalar, C: Channel<S>>(
    f: &(Vec<S>, S),
    sigma: &(Vec<S>, S),
    vars: usize,
    channel: &mut C,
) -> Result<(Vec<S>, S), VerifierError> {
    let (a, b) = line_ends(&f.0, &sigma.0, vars);
    let sent = channel.next_scalars(vars - 1)?;
    let c0 = f.1;
    let c1 = sent.iter().fold(sigma.1 + c0, |acc, &c| acc + c);
    let s = channel.sample();
    let value = std::iter::once(c0)
        .chain(std::iter::once(c1))
        .chain(sent)
        .rev()
        .fold(S::zero(), |acc, c| acc * s + c);
    let point = a.iter().zip(&b).map(|(&x, &y)| x + s * (x + y)).collect();
    Ok((point, value))
}

/// An element's 32-byte word (`machine::element_word`: `c2, c1, c0` big-endian in bytes `8..32`) as `E`.
fn word_element(w: &[u8; 32]) -> E {
    let limb = |at: usize| u64::from_be_bytes(w[at..at + 8].try_into().expect("8 bytes"));
    E::new(limb(24), limb(16), limb(8))
}

/// `F`'s claim, its point and value, from its call's words (`CallWord`s: the paired batch's coordinates and an element,
/// π2's public data; constants) and π2's reduction.
pub fn f_claim<S: Scalar>(spec: &Spec, call: &[CallWord], reduced: &Reduced<S>) -> (Vec<S>, S) {
    let (_, elements) = read_indices(spec);
    let word = |w: &CallWord| match *w {
        CallWord::Const(bytes) => S::constant(word_element(&bytes)),
        CallWord::Element(i) => reduced.public[elements[i as usize]],
        CallWord::Pair { element, coordinate } => reduced.pair_points[elements[element as usize]][coordinate as usize],
        CallWord::Root(_) | CallWord::RootTail(_) => panic!("a root in F's point or value"),
        CallWord::Side(_) | CallWord::SidePair { .. } | CallWord::SideRoot(_) | CallWord::SideRootTail(_) => {
            panic!("no hybrid cut with one setup")
        }
    };
    assert!(
        call.len() >= 4,
        "a claim's root (two words), out-of-domain answer, point and value"
    );
    (
        call[3..call.len() - 1].iter().map(word).collect(),
        word(&call[call.len() - 1]),
    )
}

/// What the verifier leaves: π2's reduction (its `W`'s and `Q`'s claims; its setup's is reduced into `G`'s) and `G`'s
/// claim.
#[derive(Clone, Debug)]
pub struct ReducedOne<S> {
    pub reduced: Reduced<S>,
    pub g: (Vec<S>, S),
}

/// π2's verifier ([`reduce`]), then the line reduction of `F`'s claim (`f_call`, the circuit's one encoded call) and
/// the setup's to `G`'s (`g_vars` variables).
pub fn reduce_one<S: Limbs, C: Channel<S>>(
    spec: &Spec,
    f_call: &[CallWord],
    g_vars: usize,
    statement: [S; 4],
    channel: &mut C,
) -> Result<ReducedOne<S>, VerifierError> {
    let reduced = reduce(spec, statement, channel)?;
    let f = f_claim(spec, f_call, &reduced);
    let g = line_reduce(&f, &reduced.setup, g_vars, channel)?;
    Ok(ReducedOne { reduced, g })
}

/// What the contract is built for: π2's verifier, the IV ([`iv`]), `G`'s commitment and `F`'s call.
pub struct Instance<'a> {
    pub spec: &'a Spec,
    pub iv: Iv,
    pub g_root: Hash,
    pub g_ood: F192,
    pub g_vars: usize,
    pub f_call: &'a [CallWord],
}

impl<'a> Instance<'a> {
    /// The instance of `circuit` (its verifier `spec`, π1's contract IV, its calls: exactly `F`'s, its claims hashed
    /// [`HASHED`]) and `g`.
    pub fn new(
        circuit: &super::circuit::Circuit,
        spec: &'a Spec,
        g: &GSetup,
        pi1_iv: &Iv,
        calls: &'a [Vec<CallWord>],
    ) -> Self {
        Self::with_iv(
            spec,
            g,
            iv(pi1_iv, &circuit.digest(), &g.root(), g.ood(), circuit.log_n),
            calls,
        )
    }

    /// [`Instance::new`] with its IV given ([`iv`] of the circuit's digest, which takes a while to hash: a prover's
    /// per-circuit setup has it).
    pub fn with_iv(spec: &'a Spec, g: &GSetup, iv: Iv, calls: &'a [Vec<CallWord>]) -> Self {
        assert_eq!(calls.len(), 1, "F's call, encoded");
        // The call is `F`'s: its root and out-of-domain answer are constants, `F`'s commitment (which π1's IV binds and
        // `G`'s first block commits), the words `f_claim` skips. `C1`'s and `C2`'s roots are stream words.
        assert_eq!(
            calls[0][..3],
            [
                CallWord::Const(g.f_root[..32].try_into().expect("32 bytes")),
                CallWord::Const(root_tail(&g.f_root)),
                CallWord::Const(element_word(g.f_ood.into())),
            ],
            "the encoded call is F's claim"
        );
        assert_eq!(
            spec.reads.iter().filter(|r| **r == Read::Hash).count(),
            HASHED.len(),
            "π2's circuit hashes C1's and C2's claims"
        );
        Self {
            spec,
            iv,
            g_root: g.root(),
            g_ood: g.ood(),
            g_vars: g.vars(),
            f_call: &calls[0],
        }
    }
}

/// The verifier on `E` with the chain (the contract's in Rust): as `verifier::verify`, with the line reduction.
pub fn verify(
    inst: &Instance,
    claim: &[u8],
    stream: &[u8],
    checks: Checks,
) -> Result<(ReducedOne<E>, Checks), VerifierError> {
    let public_input = public_input_of(claim)?;
    let mut channel = ChainChannel::new(seed(inst.spec, &inst.iv, claim), stream, checks);
    let reduced = reduce_one(
        inst.spec,
        inst.f_call,
        inst.g_vars,
        statement_words(&public_input),
        &mut channel,
    )?;
    channel.finish()?;
    Ok((reduced, channel.checks))
}

/// The verifier, recorded.
pub struct RecordedOne {
    pub graph: Graph,
    pub reduced: ReducedOne<Sym>,
    pub stream_len: usize,
    pub roots_at: Vec<usize>,
}

pub fn record_verifier(inst: &Instance) -> RecordedOne {
    let ((reduced, stream_len, roots_at), graph) = record(|| {
        let mut recorder = Recorder::new();
        let statement = Recorder::statement();
        let reduced = reduce_one(inst.spec, inst.f_call, inst.g_vars, statement, &mut recorder)
            .expect("a recorder rejects nothing");
        (
            reduced,
            recorder.cursor as usize,
            recorder.roots.iter().map(|&r| r as usize).collect(),
        )
    });
    RecordedOne {
        graph,
        reduced,
        stream_len,
        roots_at,
    }
}

/// The claims' fields in the statement's order after π1's two hashes: `G`'s, `W`'s, `Q`'s.
fn claim_words<T: Copy, W: Clone>(
    inst: &Instance,
    reduced: &ReducedOne<T>,
    roots_at: &[usize],
    stream: impl Fn(usize) -> W,
    constant: impl Fn([u8; 32]) -> W,
    scalar: impl Fn(T) -> W,
) -> Vec<Fields<W>> {
    let roots = inst.spec.reads.iter().filter(|r| **r == Read::Root).count();
    let fields = |root: [W; 2], ood: W, (point, value): &(Vec<T>, T)| Fields {
        root,
        ood,
        point: point.iter().map(|&x| scalar(x)).collect(),
        value: scalar(*value),
    };
    let [w_ood, q_ood] = reduced.reduced.oods;
    let g = fields(
        [
            constant(inst.g_root[..32].try_into().expect("32 bytes")),
            constant(root_tail(&inst.g_root)),
        ],
        constant(element_word(inst.g_ood.into())),
        &reduced.g,
    );
    let w = fields(
        [stream(roots_at[roots]), stream(roots_at[roots] + 32)],
        scalar(w_ood),
        &reduced.reduced.witness,
    );
    let q = fields(
        [stream(roots_at[roots + 1]), stream(roots_at[roots + 1] + 32)],
        scalar(q_ood),
        &reduced.reduced.quotient,
    );
    vec![g, w, q]
}

/// The claims the contract encodes, as its words.
pub fn calls(inst: &Instance, recorded: &RecordedOne) -> Vec<Claim> {
    claim_words(
        inst,
        &recorded.reduced,
        &recorded.roots_at,
        Word::Stream,
        Word::Const,
        |s: Sym| Word::Node(s.0),
    )
}

/// The claims the Rust verifier's reduction gives, as PCS claims: `G`'s, `W`'s, `Q`'s.
pub fn expected_claims(
    inst: &Instance,
    recorded: &RecordedOne,
    reduced: &ReducedOne<E>,
    stream: &[u8],
) -> Vec<PcsClaim> {
    expected_fields(inst, recorded, reduced, stream)
        .iter()
        .map(PcsClaim::of_words)
        .collect()
}

fn expected_fields(
    inst: &Instance,
    recorded: &RecordedOne,
    reduced: &ReducedOne<E>,
    stream: &[u8],
) -> Vec<Fields<[u8; 32]>> {
    claim_words(
        inst,
        reduced,
        &recorded.roots_at,
        |at| std::array::from_fn(|i| stream.get(at + i).copied().unwrap_or(0)),
        |b| b,
        element_word,
    )
}

fn entry(inst: &Instance, recorded: &RecordedOne, measure: bool) -> Entry {
    Entry {
        name: inst.spec.name(),
        iv: inst.iv,
        stream_len: recorded.stream_len,
        measure,
        claim_key: Some(KEY_BYTES as u8),
        compact: false,
        compact_statement: false,
    }
}

/// The PIOP contract: it returns `pcs_statement` of the two claim hashes the transcript starts with (`C1`'s, `C2`'s)
/// and of `G`'s, `W`'s and `Q`'s claims.
pub fn compile_verifier(inst: &Instance, recorded: &RecordedOne, measure: bool) -> Contract {
    let given = inst.spec.reads.iter().take_while(|r| **r == Read::Hash).count();
    assert_eq!(given, HASHED.len(), "C1's and C2's claim hashes first");
    let ending = Ending::Statement {
        given,
        claims: calls(inst, recorded),
    };
    compile(&recorded.graph, &[], &ending, &entry(inst, recorded, measure))
}

/// The tests' chain, the contract installed at the PIOP's address.
pub fn chain(code: &[u8]) -> Chain {
    let mut chain = Chain::default();
    chain.install(VERIFIER, code);
    chain
}

/// The statement the contract (`code`) returns on `input` in the pure context, or `None` if it reverts.
pub fn run(code: &[u8], input: &[u8]) -> Option<[u8; PAYLOAD_BYTES]> {
    chain(code)
        .execute_pure(VERIFIER, input, AMPLE)
        .output
        .and_then(|o| o.try_into().ok())
}

/// The contract, built to return its claims' words and every value it checks, against the Rust verifier word for
/// word on `claim ‖ stream`. Returns the words compared.
pub fn parity(inst: &Instance, recorded: &RecordedOne, claim: &[u8], stream: &[u8]) -> usize {
    let checks = recorded.graph.zero.iter().chain(&recorded.graph.nonzero);
    let outputs: Vec<Word> = (calls(inst, recorded).iter().flat_map(Claim::words))
        .chain(checks.map(|&(id, _)| Word::Node(id)))
        .collect();
    let contract = compile(&recorded.graph, &outputs, &Ending::Return, &entry(inst, recorded, true));
    let outcome = chain(&contract.code).execute_pure(VERIFIER, &[claim, stream].concat(), AMPLE);
    let (reduced, checks) = verify(inst, claim, stream, Checks::collect()).expect("the stream's length");
    let Checks::Collect { zero, nonzero } = checks else {
        unreachable!("collected")
    };
    let mut expected: Vec<[u8; 32]> = expected_fields(inst, recorded, &reduced, stream)
        .iter()
        .flat_map(Fields::words)
        .collect();
    expected.extend(zero.iter().chain(&nonzero).map(|&x| element_word(x)));
    let output = outcome.output.expect("the measuring build does not revert");
    assert_eq!(output.len(), 32 * expected.len(), "words returned");
    for (k, (got, want)) in output.chunks(32).zip(&expected).enumerate() {
        assert_eq!(got, &want[..], "word {k}");
    }
    expected.len()
}

// ---------------------------------------------------------------------------------------------------------------------
// The prover.

/// The low variables of [`line_coefficients`]' inner products (the weights' tables, `vars + 1` of `2^LOW` elements,
/// L2-resident).
const LOW: usize = 10;

/// `Π_j (ℓ_j if bit j of i else 1 + ℓ_j)` for every `i < 2^k`, `ℓ_j(s) = a_j + s d_j`, as coefficient lists in `s`
/// (`k + 1` each).
fn eq_line_table(a: &[F192], d: &[F192]) -> Vec<Vec<F192>> {
    let mut table = vec![vec![F192::ONE]];
    for (&aj, &dj) in a.iter().zip(d) {
        let times = |p: &[F192], c: F192| -> Vec<F192> {
            let mut out = vec![F192::ZERO; p.len() + 1];
            for (m, &x) in p.iter().enumerate() {
                out[m] += c * x;
                out[m + 1] += dj * x;
            }
            out
        };
        let zeros: Vec<Vec<F192>> = table.iter().map(|p| times(p, F192::ONE + aj)).collect();
        let ones: Vec<Vec<F192>> = table.iter().map(|p| times(p, aj)).collect();
        table = zeros.into_iter().chain(ones).collect();
    }
    table
}

/// `p · q` for coefficient lists, added into `acc`.
fn mul_add(acc: &mut [F192], p: &[F192], q: &[F192]) {
    for (i, &x) in p.iter().enumerate() {
        for (j, &y) in q.iter().enumerate() {
            acc[i + j] += x * y;
        }
    }
}

/// The restriction of `words`' multilinear (`2^n` words, coordinate `j` bit `j` of the index) to the line
/// `ℓ(s) = a + s (a + b)`: its `n + 1` coefficients in `s`. The low [`LOW`] variables by inner products of each row
/// with the coefficients of their `eq` weights in `s` (`dot_base`), the high ones as two tables of products whose
/// polynomials multiply the rows' (about `(LOW + 1) 2^n` base-field products).
pub fn line_coefficients(words: &[F64], a: &[F192], b: &[F192]) -> Vec<F192> {
    let n = a.len();
    assert!(n >= 3 && b.len() == n && words.len() == 1 << n);
    let d: Vec<F192> = a.iter().zip(b).map(|(&x, &y)| x + y).collect();
    let low = n.min(LOW);
    let high = n - low;
    let (h1, h2) = (high / 2, high - high / 2);
    let low_table = eq_line_table(&a[..low], &d[..low]);
    // The low weights' coefficient `m`, packed eight at a time.
    let weights: Vec<Vec<Weights8>> = (0..=low)
        .map(|m| {
            let column: Vec<F192> = low_table.iter().map(|p| p[m]).collect();
            column.as_chunks::<8>().0.iter().map(Weights8::new).collect()
        })
        .collect();
    let t1 = eq_line_table(&a[low..low + h1], &d[low..low + h1]);
    let t2 = eq_line_table(&a[low + h1..], &d[low + h1..]);
    let row = 1usize << low;
    parallel::map_reduce(
        1 << h2,
        || vec![F192::ZERO; n + 1],
        |k2| {
            let mut inner = vec![F192::ZERO; low + h1 + 1];
            for (k1, p1) in t1.iter().enumerate() {
                let at = ((k2 << h1) + k1) * row;
                let words = &words[at..at + row];
                let g: Vec<F192> = weights.iter().map(|w| dot_base(w, words).reduce()).collect();
                mul_add(&mut inner, p1, &g);
            }
            let mut out = vec![F192::ZERO; n + 1];
            mul_add(&mut out, &t2[k2], &inner);
            out
        },
        |mut x, y| {
            x.iter_mut().zip(y).for_each(|(u, v)| *u += v);
            x
        },
    )
}

/// The prover's line: π2's proof `proved` (its stream through `ρ`) extended by the coefficients `c_2 … c_n` of `G`'s
/// restriction to the line through `F`'s claim and the setup's, on π2's chain resumed at its stream's end; `s*` drawn
/// on it, and `G`'s claim, the verifier's own (`line_reduce`).
pub fn extend(mut proved: Proved, inst: &Instance, g: &GSetup, setup: &Setup) -> (Proved, ReducedOne<E>) {
    let f = f_claim(inst.spec, inst.f_call, &proved.reduced);
    let g_claim = prove_line(&mut proved.chain, g.words(setup), &f, &proved.reduced.setup, g.vars(), true);
    proved.stream.clone_from(&proved.chain.stream);
    let reduced = ReducedOne {
        reduced: proved.reduced.clone(),
        g: g_claim,
    };
    (proved, reduced)
}

/// The prover's line on `G` (`G`'s words `words`, `vars` variables) from `F`'s claim `f` to the setup's claim `setup`,
/// on π2's chain `writer`: `ĝ`'s coefficients past the first two sent, `s` drawn; `G`'s claim at the line's `s`. With
/// `check`, `ĝ(0)` and `ĝ(1)` asserted the two claims' values (debug builds). Both π2s' (`pi2::one_setup::extend`, p3;
/// `pi2z::prover::prove_line`, p6).
pub fn prove_line(
    writer: &mut leanvm_statement::transcript::ChainWriter,
    words: &[F64],
    f: &(Vec<E>, E),
    setup: &(Vec<E>, E),
    vars: usize,
    check: bool,
) -> (Vec<E>, E) {
    let (a, b) = line_ends(&f.0, &setup.0, vars);
    let to = |x: &[E]| -> Vec<F192> { x.iter().map(|&y| F192::from(y)).collect() };
    let (a, b) = (to(&a), to(&b));
    let c = line_coefficients(words, &a, &b);
    debug_assert!(!check || E::from(c[0]) == f.1, "ĝ(0) is F's claim's value");
    debug_assert!(
        !check || E::from(c.iter().fold(F192::ZERO, |acc, &x| acc + x)) == setup.1,
        "ĝ(1) is the setup's"
    );
    c[2..].iter().for_each(|&x| writer.send(E::from(x)));
    let s = F192::from(writer.sample());
    let point = a.iter().zip(&b).map(|(&x, &y)| E::from(x + s * (x + y))).collect();
    let value = c.iter().rev().fold(F192::ZERO, |acc, &k| acc * s + k);
    (point, E::from(value))
}

/// The claims of a proof in the statement's order after π1's two: `G`'s, `W`'s, `Q`'s.
pub fn claims(log_n: usize, reduced: &ReducedOne<E>, roots: &[Hash; 2], g: &GSetup) -> Vec<PcsClaim> {
    let [wv, qv, _] = stack_vars(log_n);
    let [w_ood, q_ood] = reduced.reduced.oods.map(F192::from);
    let pcs = |vars: usize, root: &Hash, ood: F192, (point, value): &(Vec<E>, E)| {
        assert_eq!(point.len(), vars, "a point of the whole stack");
        PcsClaim {
            n: vars as u8,
            root: *root,
            ood,
            point: point.iter().map(|&x| x.into()).collect(),
            value: (*value).into(),
        }
    };
    vec![
        g.claim(&reduced.g),
        pcs(wv, &roots[0], w_ood, &reduced.reduced.witness),
        pcs(qv, &roots[1], q_ood, &reduced.reduced.quotient),
    ]
}

/// The openings, one a claim, in [`claims`]' order: `G`'s, `W`'s, `Q`'s (π2's setup is not opened).
pub fn open(proved: Proved, reduced: &ReducedOne<E>, setup: &Setup, g: &GSetup) -> ([Hash; 2], Openings) {
    let m = setup.sigma_on_v.len().trailing_zeros() as usize;
    let all = claims(m, reduced, &proved.roots, g);
    let Proved {
        roots,
        witness,
        quotient,
        ..
    } = proved;
    let pg = g.open(setup, &all[0]);
    let pw = witness.open_once(&all[1], setup);
    let pq = quotient.open_once(&all[2], setup);
    (
        roots,
        Openings {
            proofs: vec![pg, pw, pq],
        },
    )
}

/// What the block's openings prove of the three claims ([`claims`]): each with `pcs_claim::verify_claim`.
pub fn verify_openings(claims: &[PcsClaim], openings: &Openings) -> Result<(), ::leanvm_verifier::VerifierError> {
    if claims.len() != openings.proofs.len() {
        return Err(::leanvm_verifier::VerifierError::ProofNotConsumed);
    }
    for (claim, proof) in claims.iter().zip(&openings.proofs) {
        pcs_claim::lean_pcs::verify_claim(claim, proof)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn element(i: u64) -> F192 {
        let x = i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        F192::new(x ^ 0x1234, x.rotate_left(17) ^ 7, x.rotate_left(41) ^ 99)
    }

    /// The line's coefficients are the multilinear's restriction: at several `s`, `Σ c_k s^k = f(a + s (a + b))`.
    #[test]
    fn line_coefficients_restrict_the_multilinear() {
        for n in [3usize, 5, 10, 11, 13, 16] {
            let words: Vec<F64> = (0..1u64 << n)
                .map(|i| F64(i.wrapping_mul(0xd1b5_4a32_d192_ed03) ^ n as u64))
                .collect();
            let a: Vec<F192> = (0..n as u64).map(|j| element(3 * j + 1)).collect();
            let b: Vec<F192> = (0..n as u64).map(|j| element(5 * j + 2)).collect();
            let c = line_coefficients(&words, &a, &b);
            assert_eq!(c.len(), n + 1);
            for s in [F192::ZERO, F192::ONE, element(77), element(78)] {
                let point: Vec<F192> = a.iter().zip(&b).map(|(&x, &y)| x + s * (x + y)).collect();
                let at = c.iter().rev().fold(F192::ZERO, |acc, &x| acc * s + x);
                assert_eq!(at, primitives::multilinear::mle_eval(&words, &point), "n = {n}");
            }
        }
    }

    /// The verifier's reduction on `E` agrees with the prover's coefficients: the claim it leaves holds.
    #[test]
    fn line_reduce_leaves_a_true_claim() {
        let n = 12usize;
        let words: Vec<F64> = (0..1u64 << n)
            .map(|i| F64(i.wrapping_mul(0x2545_f491_4f6c_dd1d) + 3))
            .collect();
        let fp: Vec<E> = (0..7u64).map(|j| E::from(element(j + 40))).collect();
        let sp: Vec<E> = (0..11u64).map(|j| E::from(element(j + 90))).collect();
        let (a, b) = line_ends(&fp, &sp, n);
        let to = |x: &[E]| -> Vec<F192> { x.iter().map(|&y| F192::from(y)).collect() };
        let c = line_coefficients(&words, &to(&a), &to(&b));
        let f = (fp, E::from(c[0]));
        let sigma = (sp, E::from(c.iter().fold(F192::ZERO, |acc, &x| acc + x)));
        let mut writer = leanvm_statement::transcript::ChainWriter::new([7; 40]);
        for &x in &c[2..] {
            writer.send(E::from(x));
        }
        let mut channel = ChainChannel::new([7; 40], &writer.stream, Checks::Enforce);
        let (point, value) = line_reduce(&f, &sigma, n, &mut channel).expect("read");
        channel.finish().expect("read whole");
        assert_eq!(
            primitives::multilinear::mle_eval(&words, &to(&point)),
            F192::from(value)
        );
        // A false value on either end leaves a false claim.
        for bad in [0, 1] {
            let (mut f2, mut s2) = (f.clone(), sigma.clone());
            if bad == 0 {
                f2.1 += E::new(1, 0, 0);
            } else {
                s2.1 += E::new(1, 0, 0);
            }
            let mut channel = ChainChannel::new([7; 40], &writer.stream, Checks::Enforce);
            let (point, value) = line_reduce(&f2, &s2, n, &mut channel).expect("read");
            assert_ne!(
                primitives::multilinear::mle_eval(&words, &to(&point)),
                F192::from(value)
            );
        }
    }
}

#[cfg(test)]
mod timing {
    use super::*;

    /// `line_coefficients` at 24 variables, timed (`--ignored`), against one `mle_eval_par` and the dots alone.
    #[test]
    #[ignore]
    fn line_coefficients_time() {
        pcs_claim::threads_from_env();
        parallel::init();
        let n = 24usize;
        let words: Vec<F64> = parallel::map_collect(1 << n, |i| F64((i as u64).wrapping_mul(0xd1b5_4a32_d192_ed03)));
        let a: Vec<F192> = (0..n as u64).map(|j| F192::new(j + 3, j * 7 + 1, 99)).collect();
        let b: Vec<F192> = (0..n as u64).map(|j| F192::new(j + 5, j * 3 + 2, 77)).collect();
        for _ in 0..3 {
            let t = std::time::Instant::now();
            let c = line_coefficients(&words, &a, &b);
            let line = t.elapsed().as_secs_f64();
            let t = std::time::Instant::now();
            let v = primitives::multilinear::mle_eval_par(&words, &a);
            let mle = t.elapsed().as_secs_f64();
            assert_eq!(c[0], v);
            let w: Vec<Weights8> = primitives::multilinear::packed_eq(&a[..10]);
            let t = std::time::Instant::now();
            let x = parallel::map_reduce(
                1 << 14,
                || F192::ZERO,
                |r| {
                    let mut acc = F192::ZERO;
                    for _ in 0..11 {
                        acc += dot_base(&w, &words[r << 10..(r + 1) << 10]).reduce();
                    }
                    acc
                },
                |x, y| x + y,
            );
            let dots = t.elapsed().as_secs_f64();
            let t = std::time::Instant::now();
            let mut acc = vec![F192::ZERO; 25];
            let p: Vec<F192> = (0..8).map(|i| F192::new(i, 3, 5)).collect();
            let q: Vec<F192> = (0..11).map(|i| F192::new(i, 7, 5)).collect();
            for _ in 0..1 << 14 {
                mul_add(&mut acc, &p, &q);
            }
            let products = t.elapsed().as_secs_f64();
            println!(
                "line {line:.4} s, mle_eval_par {mle:.4} s, 11 dots a row {dots:.4} s, 2^14 products 8x11 serial {products:.4} s {:?}",
                x.c0 ^ acc[3].c0
            );
        }
    }
}
