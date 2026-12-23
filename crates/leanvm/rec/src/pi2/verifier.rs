// Part of this repository. The reduction's shape (one quotient identity at `t`, claims on the tables that hold the
// polynomials, the Cantor digits and the extension's coordinates) follows crates/membership/quotient/src/protocol.rs (`reduce`,
// adapted there from leanVM's `flock::quotient`, branch PCS-openings-aggregation, commit 651453c6); the transcript is
// crates/leanvm_statement's Keccak-256 chain (`KeccakChannel`). MIT OR Apache-2.0; see AGENTS.md.
//! π2's verifier, generic over the scalar (`leanvm_statement::scalar::Scalar`): on `E` with the Keccak-256 chain it is
//! the contract's verifier in Rust ([`verify`]); on the recorder's symbol it is the graph the contract is compiled from
//! (`pi2::contract`). See `docs/recursion.md` for the protocol (the linear copy argument with
//! virtual pushes).
//!
//! The stream: the public data ([`Read`]s), `W`'s commitment (its root, its out-of-domain answer), then `α, γ`; `Q`'s
//! commitment, then `t`; the row's `2^r` fold values `a_k` and `σ(t)`, then `ρ` (`docs/recursion.md`: the setup
//! commits `σ` alone; `κ`, public and sparse, zero in D8t's circuits, is the verifier's own sum `κ(t) = w_m Σ_i κ_i /
//! (t + ω_i)`, a pair of one position each). In rows of 32 (S32) a sumcheck replaces what follows `t`
//! ([`Fold::Sumcheck`], `reduce_sumcheck`, `docs/recursion.md`). The copy argument is linear:
//! on `V_m`, `h = w / (α + x) + (P_v + κ) / (α + σ)` (`P_v` every position's push: its pair's formula of its row, a
//! port's fingerprint at a hole, its own pull at a forward), and `Σ_V h = c(α) = Σ_J F_J / (α + τ_J)` over the ports of
//! nonzero value. At `t` the verifier computes, as fractions with one inversion at the end:
//!
//! 1. the digits `w_l = w_l(t)`, `w_{l+1} = w_l^2 + w_l`, `l ≤ m`;
//! 2. the row's cells `v_c = w(t + ω_c) = Σ_k a_k eq(k, (w_l + ω_{c >> l})_{l<r})`;
//! 3. every pair's indicator `I_p(t) = w_m / (Ẑ_s(t) + Ẑ_s(c_p))`, the indicators of a group (pairs of one role and
//!    formula) summed as one fraction `N_g / D_g`;
//! 4. the pushes `P_v(t) = v_0 + w_m A / B`, `A / B = Σ_g (N_g / D_g)(E_g(v_{c ⊕ k_g}) + v_0)` over every group (the
//!    ports' too: their fingerprints are their pushes), accumulated as one fraction;
//! 5. the public side `c(α) = C_n / C_d = Σ_J F_J / (α + ω_{τ_J})`;
//! 6. the claim on `Q` (`docs/recursion.md`): `Q`'s sixteen slots of `2^m` are `slot = b_0 + 2 b_1 + 4 limb`
//!    ([`QUOTIENT_SLOTS`]): `H = x h'` at `(0, 0)`, `q`'s two digits at `(1, 0)` and `(0, 1)`, a zero slot `G` at
//!    `(1, 1)`, for limbs 0..2; limb code 3 zero. `h' = h + c(α) L_0` (`L_0 = Z_V / x`, the Lagrange polynomial of `0`)
//!    sums to zero on `V_m`; the identity `Z_V q = h D + w (α + σ) + (P_v + κ)(α + x)` (`D = (α + x)(α + σ)`) reads
//!    `c_h h'(t) + w_m q(t) = R = c(α) (w_m / t) c_h + v_0 (α + σ(t)) + (P_v(t) + κ(t))(α + t)` (`c_h = D(t)`), which,
//!    times `t`, is the claim at `(u, z_0, z_1, y_0, y_1)` whose slot ratios are `a = z_0 / (1 + z_0) = t w_m / c_h` and
//!    `b = z_1 / (1 + z_1) = a w_m`: `H + a q_0 + b q_1 = t h' + a q`, and `G` weighs `a b`, which carries `t² w_m³`.
//!    With `H` one slot (degree below `N`) the identity at `x = 0` forces `H(0) = 0`, so `h'` has degree below `N - 1`
//!    and `Σ_V h' = 0`, that is `Σ_V h = c(α)`: no claim reads the sum;
//! 7. one inversion of `w_m · Y_1 Y_2 · B C_d · c_h` (nonzero required; `Y_1 = c_h + t w_m`, `Y_2 = c_h + t w_m²`),
//!    and the digits' inverses down from `1/w_m`: `1/w_l = (1 + w_l) / w_{l+1}`;
//!
//! and leaves three claims (the sumcheck four: `W` twice), each a point of a commitment's whole stack (its coordinates
//! past the table's zero: [`stack_vars`]): `W` at `(ρ, ρ², …, ρ^{2^{r-1}}, w_r, …, w_{m-1})`, value `Σ_k eq(ρ⃗, k)
//! a_k`; the setup (`σ`) at `(w_0, …, w_{m-1})`, value `σ(t)`; `Q` at `(u_0, …, u_{m-1}, z_0, z_1, y_0, y_1)`, `u_l =
//! w_l / (1 + w_l)`, the identity's value.

use leanvm_statement::VerifierError;
use leanvm_statement::field::E;
use leanvm_statement::scalar::{Scalar, enter};
use leanvm_statement::transcript::{
    Channel, Checks, KeccakChannel, PAYLOAD_BYTES, PAYLOAD_WORDS, keccak256, statement_words,
};
use primitives::field::{F64, F192};
use quotient::domain::point;

use super::circuit::{Circuit, Coeff, Formula, Lin, Read, coset_constants, pair_constants, vanishing};

/// The transcript's name (π2v10, `docs/frame.md`: the EIP draft's proof frame): the seed hashes the name,
/// the IV and the frame's resolved claim ([`resolved_claim`]: `k ‖ m ‖ key ‖ msg`, the key the PIOP contract's
/// address, the message π1's public input); the stream starts with the hashes `h40("leanPCS-claim", c)` of π1's claims
/// hashed in π2's circuit (`Read::Hash`), and the verifier returns the statement ([`statement`]) of those and of π2's
/// own claims. One name for every row width with the fold values (D8t's 8, the tests' 16): the IV binds the width, as
/// it hashes the circuit's digest (`Circuit::digest`, `log_n` and `log_row` first) with the setup's commitment
/// (`prover::iv`).
pub const NAME: &[u8] = b"leanvm-rec-pi2v10";

/// The transcript's name with the sumcheck fold ([`Fold::Sumcheck`], S32's): its stream after `t` is not the fold
/// values', and the name keeps the two apart (the IV binds the circuit, and the tests run both folds on one circuit).
pub const NAME_SUMCHECK: &[u8] = b"leanvm-rec-pi2v10-sumcheck";

/// The transcript's name with the block fold ([`Fold::Block`]).
pub const NAME_BLOCK: &[u8] = b"leanvm-rec-pi2v10-block";

/// How the verifier learns the row's cells at `t`: [`Spec::of`] takes the fold values in rows of 8 (D8t, benchmark 2.a)
/// and the sumcheck in rows of 32 (S32, benchmark 2.b).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fold {
    /// The `2^r` fold values `a_k` (π2v10), bound by one claim on `W` at `(ρ, …, ρ^{2^{r-1}}, w_r, …)`.
    Values,
    /// A sumcheck over the fold values' cube (`docs/recursion.md`): the identity reads the row's cells only through
    /// one quadratic form `Θ(v)` (its pushes and `v_0`), which is `Σ_{k_1, k_2} M(k_1, k_2) a_{k_1} a_{k_2} + Σ_k
    /// L(k) a_k + Θ_0` in the fold values `a_k = ĝ(k)` (`ĝ` the multilinear `W`'s claims evaluate at `(·, w_r, …)`).
    /// The stream after `t`: `2r` rounds of a degree-2 sumcheck over `(k_1, k_2) ∈ {0,1}^{2r}` (three coefficients
    /// the first round, whose sum is `Θ`, two the others), then `ĝ(r_1) / eq(0, r_1)` and `ĝ(r_2) / eq(0, r_2)`:
    /// `4r + 3` values (23 at `r = 5`, against `2^r + 1 = 33`). `σ(t)` is not sent: the last round's check is affine
    /// in it, and the verifier solves it for `σ(t)`, which the setup's claim then asserts. `W` has two claims, at
    /// `(r_1, w_r, …)` and `(r_2, w_r, …)`.
    Sumcheck,
    /// The one-round block fold (`notes/x6h-wild.md`; an option, `PI2_FOLD=block`): for a circuit whose formulas
    /// multiply only cells of one half of the row ([`Spec::block_diagonal`]; the halves are the cosets `t + V_{r-1}`
    /// and `t + β_{r-1} + V_{r-1}`, whose cells are the multilinear `b(X) = ĝ(·, X)` at `X = w_{r-1}` and
    /// `w_{r-1} + 1`). `Θ` is then `P(0) + P(1)` for the cubic `P(μ) = X p_0 + Y A(p, q)` at `q` the row's cells made
    /// of `b(w_{r-1} + μ)` (both halves of the same `2^{r-1}` values), `p = (1 + μ) q` on the first half and `μ q` on
    /// the second, the constants weighed `1 + μ`. The stream after `t`: `P`'s four coefficients, a challenge `x`, the
    /// `2^{r-1}` values `b(w_{r-1} + x)`, then `ρ`: `2^{r-1} + 4` values (20 at `r = 5`). `σ(t)` is solved for as with
    /// the sumcheck. `W` has one claim, at `(ρ, …, ρ^{2^{r-2}}, w_{r-1} + x, w_r, …)`.
    Block,
}

/// The proof frame's key: the PIOP contract's 20-byte address, then its `piop_key`, 12 zero bytes (none: the
/// contract's constants are its code; the EIP draft's `k = 32`). The one constant to change for another key length.
pub const KEY_BYTES: usize = 32;
/// The proof frame's message: π1's public input.
pub const MSG_BYTES: usize = 32;
/// The resolved claim's bytes, `k ‖ m ‖ key ‖ msg`.
pub const CLAIM_BYTES: usize = 2 + KEY_BYTES + MSG_BYTES;
/// The PIOP contract's address, the key's first bytes; the rest is its `piop_key`, which must be empty (zero bytes).
pub const PIOP_BYTES: usize = 20;
/// Where the message starts in the resolved claim.
pub const MSG_AT: usize = 2 + KEY_BYTES;

/// The resolved claim of a π2 proof frame (EIP-8141's `resolve_claim` output): `k = 32 ‖ m = 32 ‖ key ‖
/// public_input` (the key the PIOP's address then 12 zero bytes).
pub fn resolved_claim(piop: &[u8; KEY_BYTES], public_input: &[u8; MSG_BYTES]) -> [u8; CLAIM_BYTES] {
    let mut out = [0u8; CLAIM_BYTES];
    out[0] = KEY_BYTES as u8;
    out[1] = MSG_BYTES as u8;
    out[2..MSG_AT].copy_from_slice(piop);
    out[MSG_AT..].copy_from_slice(public_input);
    out
}

/// The message (π1's public input) of a resolved claim, if it is π2's: `k = 32`, `m = 32`, [`CLAIM_BYTES`] bytes, an
/// empty `piop_key` (the key's 12 bytes after the address zero).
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

/// The smallest stack leanPCS takes (its tables start at `2^16` words). Every stack is at least this, whatever the
/// circuit's size. (Until 2026-12-22 circuits of `2^20` positions or more committed no stack below `2^24`, PCS claim
/// version 1's certified ladder, which leanPCS does not have. No D8t circuit is in `2^20 … 2^23`, so their proofs are
/// unchanged; S32's, at `2^23`, commit `W` and the setup at 23 variables: `docs/recursion.md`.)
const MIN_LOG_STACK: usize = pcs_claim::lean_pcs::MIN_VARIABLES;

/// The variables of π2's three committed stacks at `2^log_n` positions: `W` (its `2^m` words), `Q` (sixteen slots of
/// `2^m`, [`QUOTIENT_SLOTS`]) and the setup (`σ`: `2^m` words), each at least the smallest stack.
pub fn stack_vars(log_n: usize) -> [usize; 3] {
    [
        log_n.max(MIN_LOG_STACK),
        (log_n + 4).max(MIN_LOG_STACK),
        log_n.max(MIN_LOG_STACK),
    ]
}

/// `Q`'s sixteen slots of `2^m` words: slot `b_0 + 2 b_1 + 4 limb` (`docs/recursion.md`). For limbs 0, 1, 2:
/// `H = x h'` (one digit) at `(0, 0)`, `q`'s two digits at `(1, 0)` and `(0, 1)` (slots `4 l + 1`, `4 l + 2`:
/// contiguous), a zero slot `G` at `(1, 1)`; limb code 3 (slots 12 … 15) zero.
pub const QUOTIENT_SLOTS: usize = 16;

/// The slot of `H`'s limb `l`, of `q`'s limb `l` digit 0 (digit 1 the next).
pub fn h_slot(l: usize) -> usize {
    4 * l
}
pub fn q_slot(l: usize) -> usize {
    1 + 4 * l
}
/// The zero slots: `G`'s three limbs, then limb code 3.
pub const EMPTY_SLOTS: [usize; 7] = [3, 7, 11, 12, 13, 14, 15];

/// π2's claims: `W`'s, the setup's, `Q`'s.
pub const CLAIMS: usize = 3;

/// A pair as the verifier needs it: its block size `s` and `Z_{U_s}(c_p)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SpecPair {
    pub log_rows: usize,
    /// `Ẑ_s(c_p)`, the block's normalised vanishing polynomial ([`Spec::c`]) at the coset's base.
    pub z: F64,
}

/// The pairs of one role and one formula (pulling, or all pull-less): the sum of their indicators multiplies the
/// formula's value, and is one fraction `N_g / D_g` (`D_g` the product of the pairs' denominators).
#[derive(Clone, Debug)]
pub struct Group {
    pub role: usize,
    pub formula: Formula,
    pub pulls: bool,
    pub pairs: Vec<usize>,
}

/// A port of nonzero value, a term `F_J / (α + ω_tag)` of the public side `c(α)`: its outside tag, and its value `F_J`
/// on the public scalars.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortTerm {
    pub tag: u32,
    pub value: Lin,
}

/// What the verifier is built from: the circuit's shape, its pairs grouped by (role, formula), the ports.
#[derive(Clone, Debug)]
pub struct Spec {
    pub log_n: usize,
    pub log_row: usize,
    pub pairs: Vec<SpecPair>,
    pub groups: Vec<Group>,
    /// The pull-less pairs (the ports').
    pub pull_less: Vec<usize>,
    /// The normalised vanishing polynomials `Ẑ_s = Z_{U_s} / Π_{j ≤ s} e_j` (linear coefficient 1):
    /// `Ẑ_s(x) = Ẑ_{s-1}(x) + c_s Ẑ_{s-1}(x)^2`, `c_s = Π_{j < s} e_j / e_s`; this is `c_1, …`. Then
    /// `I_p(x) = Z_V(x) / (Ẑ_s(x) + Ẑ_s(c_p))`.
    pub c: Vec<F64>,
    pub reads: Vec<Read>,
    /// The ports of nonzero value (in the order of the circuit's public terms): the public side's terms. The ports of
    /// value zero (π1's zero checks and their padding) are in none: their pushes must be zero.
    pub port_terms: Vec<PortTerm>,
    /// The setup's constants `κ_i ≠ 0` (public, not committed; none in D8t's circuits, whose constants are the
    /// `one` region's formulas), each the pair of its one position: `κ(t) = w_m Σ_i κ_i / (t + ω_i)`.
    pub kappa: Vec<(SpecPair, F64)>,
    /// The circuit's public terms (ports), all of them.
    pub ports: usize,
    pub max_gamma: usize,
    /// In rows of 32 or more: the groups' formulas as sums of shared atoms ([`SumPlan`]), else `None`.
    pub sums: Option<SumPlan>,
    /// How the verifier learns the row's cells at `t` ([`Fold`]; [`Spec::with_fold`]).
    pub fold: Fold,
    /// With [`Fold::Sumcheck`]: each group's pairs as runs of one block whose roles are a coset of a subspace, their
    /// indicators summed by that subspace's polynomial ([`IndicatorRun`]); else every pair its own run.
    pub runs: Vec<Vec<IndicatorRun>>,
}

/// Pairs of one group in one block whose roles are a coset `k + R` of a subspace `R` of the row: their indicators'
/// sum `Σ_{ρ ∈ R} w_m / (X + γ(ρ))` (`X = Ẑ_s(t) + Ẑ_s(c_k)`, `γ = Ẑ_s` on the row's points, `F_2`-linear and injective
/// there) is `w_m c_R / Z_R(X)`, `Z_R` the subspace polynomial of `γ(R)` (`Z_{j+1}(x) = Z_j(x) (Z_j(x) + Z_j(g_j))`)
/// and `c_R = Π_j Z_j(g_j)` its linear coefficient: the same value as the pairs' fractions, with `2 dim R` products
/// for `2^{dim R}` pairs. In rows of 32 a glue region's units share a formula relative to their role, so its pairs come
/// in such runs (`docs/recursion.md`).
#[derive(Clone, Debug, PartialEq)]
pub struct IndicatorRun {
    /// The run's first pair (its coset's base `c_k`, its block size `s`).
    pub pair: usize,
    /// `Z_j(g_j)` for the subspace's basis `g_j = γ(b_j)`, in order (none: one pair).
    pub steps: Vec<F64>,
}

/// The groups' formulas (relative to their role, [`Spec::of`]) as sums of shared atoms, in rows of 32 or more
/// (`docs/recursion.md`): atoms `0 .. 2^r` the row's cells, then the products of two cells the formulas read, then
/// sums of two earlier atoms, chosen greedily (the pair of atoms the most groups' sums hold, while one is held by two):
/// S32's θ and slice rows of a role share their column sums, so the contract computes each once. The values are the
/// formulas' (`formula`): the sums only reassociate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumPlan {
    pub products: Vec<(usize, usize)>,
    pub pairs: Vec<(usize, usize)>,
    /// Per group: its formula's constant (in `K`) and atoms, or `None` (a formula not of this shape: `formula`).
    pub groups: Vec<Option<(F64, Vec<usize>)>>,
}

impl SumPlan {
    fn new(groups: &[Group], width: usize) -> Self {
        let mut products: Vec<(usize, usize)> = Vec::new();
        let mut product_at: std::collections::BTreeMap<(usize, usize), usize> = Default::default();
        let single = |l: &Lin| -> Option<usize> {
            match (&l.terms[..], l.constant) {
                ([(c, cell)], None) if c.is_one() => Some(*cell as usize),
                _ => None,
            }
        };
        let mut sets: Vec<Option<(F64, Vec<usize>)>> = groups
            .iter()
            .map(|g| {
                let f = &g.formula;
                if g.role != 0 || !f.is_base() || !f.lin.terms.iter().all(|(c, _)| c.is_one()) {
                    return None;
                }
                let mut atoms: Vec<usize> = f.lin.terms.iter().map(|&(_, cell)| cell as usize).collect();
                for (c, a, b) in &f.products {
                    let (Some(a), Some(b)) = (single(a), single(b)) else {
                        return None;
                    };
                    if !c.is_one() {
                        return None;
                    }
                    let key = (a.min(b), a.max(b));
                    let at = *product_at.entry(key).or_insert_with(|| {
                        products.push(key);
                        width + products.len() - 1
                    });
                    atoms.push(at);
                }
                // A repeated atom cancels (characteristic 2).
                atoms.sort_unstable();
                let mut kept: Vec<usize> = Vec::with_capacity(atoms.len());
                for a in atoms {
                    if kept.last() == Some(&a) {
                        kept.pop();
                    } else {
                        kept.push(a);
                    }
                }
                Some((f.lin.constant.map_or(F64::ZERO, |c| F64(c.value[0])), kept))
            })
            .collect();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        let mut next = width + products.len();
        loop {
            let mut count: std::collections::HashMap<(usize, usize), u32> = Default::default();
            for (_, set) in sets.iter().flatten() {
                for (i, &a) in set.iter().enumerate() {
                    for &b in &set[i + 1..] {
                        *count.entry((a, b)).or_default() += 1;
                    }
                }
            }
            let Some((&(a, b), &n)) = count.iter().max_by(|x, y| x.1.cmp(y.1).then(y.0.cmp(x.0))) else {
                break;
            };
            if n < 2 {
                break;
            }
            pairs.push((a, b));
            for (_, set) in sets.iter_mut().flatten() {
                if set.binary_search(&a).is_ok() && set.binary_search(&b).is_ok() {
                    set.retain(|&x| x != a && x != b);
                    set.push(next);
                    set.sort_unstable();
                }
            }
            next += 1;
        }
        Self {
            products,
            pairs,
            groups: sets,
        }
    }
}

/// `f` with every cell `c` it reads made `c ^ role` (the cell the verifier reads at a position of role `role`).
fn shifted(f: &Formula, role: usize) -> Formula {
    let lin = |l: &Lin| Lin {
        terms: l.terms.iter().map(|&(c, cell)| (c, cell ^ role as u16)).collect(),
        constant: l.constant,
    };
    Formula {
        lin: lin(&f.lin),
        products: f.products.iter().map(|(c, a, b)| (*c, lin(a), lin(b))).collect(),
    }
}

/// The setup's constants `κ_i ≠ 0` of `circuit` as [`Spec::kappa`] has them, each the pair of its one position.
pub fn kappa_terms(circuit: &Circuit) -> Vec<(SpecPair, F64)> {
    let (m, r) = (circuit.log_n, circuit.log_row);
    let e = coset_constants(r, m - r);
    circuit
        .kappa
        .iter()
        .enumerate()
        .filter(|&(_, &k)| k != F64::ZERO)
        .map(|(i, &k)| {
            let pair = super::circuit::Pair {
                first_row: i >> r,
                log_rows: 0,
                role: i & ((1 << r) - 1),
                formula: 0,
                pulls: true,
            };
            let (z, norm) = pair_constants(&pair, r, &e);
            (
                SpecPair {
                    log_rows: 0,
                    z: z * norm.inv(),
                },
                k,
            )
        })
        .collect()
}

/// The subspaces of `F_2^r` (as sets of their points, each with a basis), largest first.
fn subspaces(r: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    // Every basis in reduced echelon form: distinct leading bits, each vector's other leading bits clear.
    let mut out: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    for leads in 0usize..1 << r {
        let lead: Vec<usize> = (0..r).filter(|&b| leads >> b & 1 == 1).collect();
        // Each basis vector `1 << l` plus free bits below `l` that are not leading bits.
        let free: Vec<Vec<usize>> = lead
            .iter()
            .map(|&l| (0..l).filter(|&b| leads >> b & 1 == 0).collect())
            .collect();
        let choices: usize = free.iter().map(|f| f.len()).sum();
        for mut pick in 0usize..1 << choices {
            let basis: Vec<usize> = lead
                .iter()
                .zip(&free)
                .map(|(&l, f)| {
                    let mut v = 1 << l;
                    for &b in f {
                        if pick & 1 == 1 {
                            v |= 1 << b;
                        }
                        pick >>= 1;
                    }
                    v
                })
                .collect();
            let mut points = vec![0usize];
            for &b in &basis {
                let more: Vec<usize> = points.iter().map(|&x| x ^ b).collect();
                points.extend(more);
            }
            out.push((points, basis));
        }
    }
    out.sort_by_key(|(points, _)| std::cmp::Reverse(points.len()));
    out
}

/// Each group's pairs as runs ([`IndicatorRun`]): the pairs of one block, their roles split greedily into the largest
/// cosets of subspaces they hold.
fn indicator_runs(circuit: &Circuit, spec: &Spec) -> Vec<Vec<IndicatorRun>> {
    let (m, r) = (circuit.log_n, circuit.log_row);
    let e = coset_constants(r, m - r);
    let all = subspaces(r);
    spec.groups
        .iter()
        .map(|g| {
            let mut blocks: std::collections::BTreeMap<(usize, usize), Vec<usize>> = Default::default();
            for &p in &g.pairs {
                let pair = &circuit.pairs[p];
                blocks.entry((pair.first_row, pair.log_rows)).or_default().push(p);
            }
            let mut runs = Vec::new();
            for ((_, s), pairs) in blocks {
                let norm = e[..s].iter().fold(F64::ONE, |acc, &x| acc * x);
                let gamma = |role: usize| vanishing(point(role), &e, s) * norm.inv();
                let mut left: std::collections::BTreeMap<usize, usize> =
                    pairs.iter().map(|&p| (circuit.pairs[p].role, p)).collect();
                while let Some((&first, _)) = left.iter().next() {
                    // The largest coset `k + R` in what is left, `k` its least role.
                    let (k, basis) = all
                        .iter()
                        .find_map(|(points, basis)| {
                            left.keys()
                                .find(|&&k| points.iter().all(|&x| left.contains_key(&(k ^ x))))
                                .map(|&k| (k, basis.clone()))
                        })
                        .unwrap_or((first, Vec::new()));
                    let mut points = vec![0usize];
                    for &b in &basis {
                        let more: Vec<usize> = points.iter().map(|&x| x ^ b).collect();
                        points.extend(more);
                    }
                    let pair = left[&k];
                    for x in points {
                        left.remove(&(k ^ x));
                    }
                    // `κ_j = Z_j(g_{j+1})`, `Z_0(x) = x`, `Z_{j+1}(x) = Z_j(x) (Z_j(x) + κ_j)`.
                    let mut steps: Vec<F64> = Vec::new();
                    for &b in &basis {
                        let z = steps.iter().fold(gamma(b), |z, &kappa| z * (z + kappa));
                        assert_ne!(z, F64::ZERO, "γ is injective on the row");
                        steps.push(z);
                    }
                    runs.push(IndicatorRun { pair, steps });
                }
            }
            runs
        })
        .collect()
}

/// `Ẑ_s`'s recursion constants `c_1 … c_count`.
fn normalised_constants(e: &[F64]) -> Vec<F64> {
    let mut norm = F64::ONE;
    e.iter()
        .map(|&x| {
            let c = norm * x.inv();
            norm *= x;
            c
        })
        .collect()
}

/// Whether a linear form is zero (a port of value zero: a zero check, its padding).
fn is_zero(l: &Lin) -> bool {
    l.terms.is_empty() && l.constant.is_none_or(|c| c.field() == F192::ZERO)
}

impl Spec {
    /// The verifier of `circuit`, which must be valid ([`Circuit::validate`]: no formula reads a
    /// hole, `κ` only at expression slots).
    pub fn of(circuit: &Circuit) -> Self {
        circuit
            .validate()
            .unwrap_or_else(|e| panic!("the circuit is not valid: {e}"));
        let (m, r) = (circuit.log_n, circuit.log_row);
        let e = coset_constants(r, m - r);
        let pairs: Vec<SpecPair> = circuit
            .pairs
            .iter()
            .map(|p| {
                let (z, norm) = pair_constants(p, r, &e);
                SpecPair {
                    log_rows: p.log_rows,
                    z: z * norm.inv(),
                }
            })
            .collect();
        let mut groups: Vec<Group> = Vec::new();
        // In rows of 32 or more (S32, `docs/recursion.md`), pairs are grouped by their formula **relative to their
        // role** (every cell `c` read as `c ^ role`, the cell the verifier reads it at), role 0: a group's value
        // `E_g(y_(c ^ role))` depends on that alone, so the four units of a region in rows of 32 (roles `8u + k`, cells
        // `8u + k'`: relative cells `k ^ k'`), and the cell-free formulas of every role, are one group each. The identity
        // is the same sum over pairs (`P_v = w + Σ_p I_p (E_p + w)`), grouped otherwise; it keeps S32's contract within
        // EIP-170. In rows of 8 the groups are by role and formula as before, so D8t's verifier and contract are
        // unchanged.
        let relative = r >= 5;
        for (index, p) in circuit.pairs.iter().enumerate() {
            let (role, formula) = if relative {
                (0, shifted(&circuit.formulas[p.formula], p.role))
            } else {
                (p.role, circuit.formulas[p.formula].clone())
            };
            match groups
                .iter_mut()
                .find(|g| g.role == role && g.pulls == p.pulls && g.formula == formula)
            {
                Some(g) => g.pairs.push(index),
                None => groups.push(Group {
                    role,
                    formula,
                    pulls: p.pulls,
                    pairs: vec![index],
                }),
            }
        }
        let sums = relative.then(|| SumPlan::new(&groups, 1 << r));
        let port_terms: Vec<PortTerm> = circuit
            .public
            .iter()
            .filter(|t| !is_zero(&t.value))
            .map(|t| PortTerm {
                tag: t.tag,
                value: t.value.clone(),
            })
            .collect();
        Self {
            log_n: m,
            log_row: r,
            pairs,
            groups,
            pull_less: (0..circuit.pairs.len()).filter(|&p| !circuit.pairs[p].pulls).collect(),
            c: normalised_constants(&e),
            reads: circuit.reads.clone(),
            port_terms,
            kappa: kappa_terms(circuit),
            ports: circuit.public.len(),
            max_gamma: circuit.max_gamma(),
            sums,
            fold: Fold::Values,
            runs: Vec::new(),
        }
        .with_fold(
            circuit,
            match relative {
                false => Fold::Values,
                true if crate::circuit::compile::block_fold_from_env() => Fold::Block,
                true => Fold::Sumcheck,
            },
        )
    }

    /// Whether every product the formulas read is of two cells of one half of the row (`0 .. 2^{r-1}` or the rest):
    /// what [`Fold::Block`] needs.
    pub fn block_diagonal(&self) -> bool {
        let top = 1usize << (self.log_row - 1);
        let same = |a: usize, b: usize| a & top == b & top;
        let planned = |gi: usize| self.sums.as_ref().is_some_and(|plan| plan.groups[gi].is_some());
        self.sums
            .as_ref()
            .is_none_or(|plan| plan.products.iter().all(|&(a, b)| same(a, b)))
            && self.groups.iter().enumerate().all(|(gi, g)| {
                planned(gi)
                    || g.formula.products.iter().all(|(_, a, b)| {
                        let cells = || a.terms.iter().chain(&b.terms).map(|&(_, c)| c as usize);
                        cells().all(|c| same(c, cells().next().expect("a product reads a cell")))
                    })
            })
    }

    /// The verifier with `fold` ([`Fold`]; the tests run both on rows of 16): with the sumcheck, its groups' indicators
    /// by runs ([`IndicatorRun`]). In rows of 32 or more, the sumcheck only.
    pub fn with_fold(mut self, circuit: &Circuit, fold: Fold) -> Self {
        assert!(
            fold != Fold::Values || self.sums.is_none(),
            "rows of 32 or more take the sumcheck or the block fold"
        );
        assert!(
            fold != Fold::Block || self.block_diagonal(),
            "the block fold: a product of cells of both halves of the row"
        );
        self.fold = fold;
        self.runs = match fold {
            Fold::Values => Vec::new(),
            Fold::Sumcheck | Fold::Block => indicator_runs(circuit, &self),
        };
        self
    }

    /// The transcript's name: π2v10's, or [`NAME_SUMCHECK`].
    pub fn name(&self) -> &'static [u8] {
        match self.fold {
            Fold::Values => NAME,
            Fold::Sumcheck => NAME_SUMCHECK,
            Fold::Block => NAME_BLOCK,
        }
    }

    /// π2's claims: `W`'s, the setup's, `Q`'s, and with the sumcheck `W`'s second.
    pub fn claims(&self) -> usize {
        match self.fold {
            Fold::Values | Fold::Block => CLAIMS,
            Fold::Sumcheck => CLAIMS + 1,
        }
    }

    /// Scalars the proof sends after the roots: the `2^r` fold values and `σ(t)`; with the sumcheck, `σ(t)`, the
    /// rounds' `4r + 1` coefficients and the two scaled evaluations.
    pub fn values(&self) -> usize {
        match self.fold {
            Fold::Values => (1 << self.log_row) + 1,
            Fold::Sumcheck => 4 * self.log_row + 3,
            Fold::Block => (1 << (self.log_row - 1)) + 4,
        }
    }

    /// The largest block size.
    pub fn max_log_rows(&self) -> usize {
        self.pairs.iter().map(|p| p.log_rows).max().unwrap_or(0)
    }
}

/// What [`reduce`] leaves: the public scalars, `W`'s and `Q`'s commitments, and the claims (three; four with the sumcheck
/// fold), each a point of its commitment's whole stack and a value.
#[derive(Clone, Debug)]
pub struct Reduced<S> {
    pub public: Vec<S>,
    /// `transcript::pair_point` of every public scalar: the coordinates of π1's paired batch, which its calls
    /// take (`CallWord::Pair`); a contract computes only those its calls read.
    pub pair_points: Vec<[S; 2]>,
    pub roots: [[S; 2]; 2],
    /// `W`'s and `Q`'s out-of-domain answers (`crates/pcs_claim`), read after their roots.
    pub oods: [S; 2],
    pub witness: (Vec<S>, S),
    /// `Q`'s identity, which also gives `Σ_V h = c(α)` (`docs/recursion.md`).
    pub quotient: (Vec<S>, S),
    /// The setup's `σ(t)`.
    pub setup: (Vec<S>, S),
    /// With the sumcheck fold, `W`'s second claim (at `(r_2, w_r, …)`); the first is [`Reduced::witness`].
    pub witness2: Option<(Vec<S>, S)>,
}

/// π2's three committed stacks, which its claims are on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pi2Stack {
    /// `W`, the witness.
    Witness,
    /// The setup (`σ`): its commitment is the contract's constant.
    Setup,
    /// `Q`, the quotient.
    Quotient,
}

impl<S> Reduced<S> {
    /// The claims in the contract's order, each with its stack: `W`, the setup, `Q`, then (sumcheck fold) `W`'s second.
    pub fn claims(&self) -> Vec<(Pi2Stack, &(Vec<S>, S))> {
        let mut out = vec![
            (Pi2Stack::Witness, &self.witness),
            (Pi2Stack::Setup, &self.setup),
            (Pi2Stack::Quotient, &self.quotient),
        ];
        if let Some(second) = &self.witness2 {
            out.push((Pi2Stack::Witness, second));
        }
        out
    }
}

fn base<S: Scalar>(x: F64) -> S {
    S::constant(E::new(x.0, 0, 0))
}

fn ext<S: Scalar>(x: F192) -> S {
    S::constant(x.into())
}

fn coeff<S: Scalar>(c: &Coeff, gammas: &[S]) -> S {
    let value = ext::<S>(c.field());
    if c.gamma == 0 {
        value
    } else {
        value * gammas[c.gamma as usize]
    }
}

fn lin<S: Scalar>(l: &Lin, cell: &dyn Fn(usize) -> S, gammas: &[S]) -> S {
    let constant = l.constant.map_or(S::zero(), |c| coeff(&c, gammas));
    l.terms.iter().fold(constant, |acc, (c, cell_index)| {
        let v = cell(*cell_index as usize);
        acc + if c.is_one() { v } else { coeff(c, gammas) * v }
    })
}

/// A formula on `S`, its cells given.
pub fn formula<S: Scalar>(f: &Formula, cell: &dyn Fn(usize) -> S, gammas: &[S]) -> S {
    f.products.iter().fold(lin(&f.lin, cell, gammas), |acc, (c, a, b)| {
        let p = lin(a, cell, gammas) * lin(b, cell, gammas);
        acc + if c.is_one() { p } else { coeff(c, gammas) * p }
    })
}

/// What the verifier needs of a scalar beyond `Scalar`: its limbs above the lowest, `x >> 64 = c_1 + c_2 Y` and
/// `x >> 128 = c_2` for `x = c_0 + c_1 Y + c_2 Y²`. On the recorder's symbol they are `Node::Bits(x, 64, 64)` and
/// `Node::Bits(x, 128, 64)`: one `SHR` each in the contract (a 64-bit field takes no mask).
pub trait Limbs: Scalar {
    fn shifted(self) -> [Self; 2];
}

impl Limbs for E {
    fn shifted(self) -> [Self; 2] {
        [E::new(self.c1, self.c2, 0), E::new(self.c2, 0, 0)]
    }
}

impl Limbs for leanvm_statement::evm::record::Sym {
    fn shifted(self) -> [Self; 2] {
        [self.bits(64, 64), self.bits(128, 64)]
    }
}

/// `x^(2^64)`: `(c_0, c_1, c_2) ↦ (c_0, c_2, c_1 + c_2)` (`Y^(2^64) = Y²`), that is `x + (Y + Y²)(x >> 64) + (1 + Y²)(x >> 128)`.
pub fn frobenius<S: Limbs>(x: S) -> S {
    let [u, v] = x.shifted();
    let (y, y2) = (F192::Y, F192::Y * F192::Y);
    x + ext::<S>(y + y2) * u + ext::<S>(F192::ONE + y2) * v
}

/// `x^-1` for a nonzero `x`, by its norm to `K`: `m = x^(2^64) x^(2^128)` makes `N = x m` the norm, in `K`, whose
/// inverse is `N^(2^64 - 2)` by Itoh–Tsujii (`t_k = N^(2^k - 1)`, the chain `1, 2, 3, 6, 7, …, 62, 63`: 63 squarings, 10
/// products); then `x^-1 = m N^-1`. Two Frobenius maps and 76 products (crates/membership/quotient's `scalar::inverse`).
pub fn inverse<S: Limbs>(x: S) -> S {
    let f = frobenius(x);
    let m = f * frobenius(f);
    let norm = x * m;
    let (mut t, mut k) = (norm, 1usize);
    for bit in (0..5).rev() {
        let mut s = t;
        for _ in 0..k {
            s = s.square();
        }
        t = s * t;
        k *= 2;
        if (63 >> bit) & 1 == 1 {
            t = t.square() * norm;
            k += 1;
        }
    }
    debug_assert_eq!(k, 63);
    m * t.square()
}

/// The two coordinates of the extension over `K` and the scale of their weights `(1, Y, Y², Y³)`.
pub fn extension() -> ([F192; 2], F192) {
    quotient::scalar::extension()
}

/// The verifier: the public data and the proof read from `channel`, down to the claims. `statement` is the
/// public input's four words. It rejects only a challenge at which a denominator vanishes.
pub fn reduce<S: Limbs, C: Channel<S>>(
    spec: &Spec,
    statement: [S; 4],
    channel: &mut C,
) -> Result<Reduced<S>, VerifierError> {
    let (m, r) = (spec.log_n, spec.log_row);
    let one = S::one();
    let mut public = statement.to_vec();
    for read in &spec.reads {
        match *read {
            Read::Integer(bytes) => public.push(channel.next_integer(bytes as usize)?),
            Read::Root => public.extend(channel.next_root()?),
            Read::Scalar => public.push(channel.next_scalar()?),
            Read::Narrow => public.push(channel.next_narrow()?),
            Read::Hash => {
                for _ in 0..PAYLOAD_WORDS {
                    public.push(channel.next_integer(8)?);
                }
            }
        }
    }
    // Each commitment: its root, then its out-of-domain answer, which binds the root to one polynomial before the
    // challenges (docs/pcs.md).
    let witness_root = channel.next_root()?;
    let witness_ood = channel.next_scalar()?;
    let [alpha, gamma] = [(); 2].map(|_| channel.sample());
    let quotient_root = channel.next_root()?;
    let quotient_ood = channel.next_scalar()?;
    let t = channel.sample();
    if spec.fold != Fold::Values {
        let head = Head {
            public,
            roots: [witness_root, quotient_root],
            oods: [witness_ood, quotient_ood],
            alpha,
            gamma,
            t,
        };
        return match spec.fold {
            Fold::Sumcheck => reduce_sumcheck(spec, head, channel),
            _ => reduce_block(spec, head, channel),
        };
    }
    let a = channel.next_scalars(1 << r)?;
    let sigma_t = channel.next_scalar()?;
    let rho = channel.sample();

    let w = digits(t, m);

    // The row's cells: fold the top variable first, each fold splitting by the next bit of `c`. Siblings `2k`, `2k + 1`
    // fold at `z` and `z + 1` (`ω_{2k+1} = ω_{2k} + β_0`, `β_0 = 1`): the odd one is the even one plus the difference
    // `p_j + p_{j+half}`, no product (`docs/recursion.md`, lever 3a): `r 2^(r-1)` products, not `r 2^r`.
    let cells = {
        let _phase = enter("pi2: the row's cells (fold)");
        let mut layer: Vec<Vec<S>> = vec![a.clone()];
        for l in (0..r).rev() {
            let half = 1 << l;
            let mut next: Vec<Vec<S>> = Vec::with_capacity(2 * layer.len());
            for (k, parent) in layer.iter().enumerate() {
                let z = w[l] + base::<S>(point(2 * k));
                let d: Vec<S> = (0..half).map(|j| parent[j] + parent[j + half]).collect();
                let even: Vec<S> = (0..half).map(|j| parent[j] + z * d[j]).collect();
                let odd: Vec<S> = (0..half).map(|j| even[j] + d[j]).collect();
                next.push(even);
                next.push(odd);
            }
            layer = next;
        }
        layer.into_iter().map(|v| v[0]).collect::<Vec<S>>()
    };
    let v0 = cells[0];
    let zt = block_vanishing(spec, t);

    // Each group's indicators, summed: `Σ_p 1/d_p = N_g / D_g`, by `N ← N d + D`, `D ← D d`. `Z_V(t) = w_m`
    // multiplies every indicator: it is factored out.
    let fraction = |dens: &mut dyn Iterator<Item = S>| -> (S, S) {
        let first = dens.next().expect("a denominator");
        dens.fold((one, first), |(n, d), x| (n * x + d, d * x))
    };
    let groups: Vec<(S, S)> = {
        let _phase = enter("pi2: indicators (denominators)");
        spec.groups
            .iter()
            .map(|g| {
                fraction(
                    &mut g
                        .pairs
                        .iter()
                        .map(|&p| zt[spec.pairs[p].log_rows] + base::<S>(spec.pairs[p].z)),
                )
            })
            .collect()
    };
    let gammas = leanvm_statement::scalar::powers(gamma, spec.max_gamma + 1);
    let (c_num, c_den) = public_side(spec, &public, alpha, &gammas);

    // The pushes `A / B = Σ_g (N_g / D_g)(E_g + v_0)` over every group, one fraction: a group of one pair adds `X / d`
    // (3 products), a larger one its `N_g X / D_g` (4). `P_v(t) = v_0 + w_m A / B`.
    let (num, den) = {
        let _phase = enter("pi2: push formulas");
        let mut acc: (Option<S>, Option<S>) = (None, None);
        for (group, &(numerator, denominator)) in spec.groups.iter().zip(&groups) {
            let value = formula(&group.formula, &|c| cells[c ^ group.role], &gammas) + v0;
            let term = if group.pairs.len() == 1 {
                value
            } else {
                numerator * value
            };
            acc = match acc {
                (Some(a), Some(b)) => (Some(a * denominator + b * term), Some(b * denominator)),
                _ => (Some(term), Some(denominator)),
            };
        }
        // `κ(t)`, as the pushes' share of one-position pairs: `κ_i / (t + ω_i)` (`Ẑ_0(t) = t`), `w_m` factored out.
        for &(pair, k) in &spec.kappa {
            let (value, denominator) = (base::<S>(k), zt[0] + base::<S>(pair.z));
            acc = match acc {
                (Some(a), Some(b)) => (Some(a * denominator + b * value), Some(b * denominator)),
                _ => (Some(value), Some(denominator)),
            };
        }
        (acc.0.unwrap_or(S::zero()), acc.1.unwrap_or(one))
    };

    let _phase = enter("pi2: identity and claims");
    // The identity at `t` (`docs/recursion.md`): `c_h h'(t) + w_m q(t) = R`, `R = c(α) (w_m / t) c_h + v_0 (α +
    // σ(t)) + (P_v(t) + κ(t))(α + t)`, `c_h = (α + t)(α + σ(t))`. Times `t B C_d`: `R t B C_d = num_1 = w_m c_h C_n B +
    // t C_d (B (v_0 (α + σ(t)) + (v_0 + κ(t))(α + t)) + w_m A (α + t))`. A slot's weighted value at the position
    // coordinates `u` is `(t / w_m)` times its polynomial's value at `t` (`Π_{l < m} (1 + w_l)^{-1}` telescopes); the
    // limbs' `(y_0, y_1)` weigh limb `l` by `scale Y^l`. The claim at `(u, z_0, z_1, y_0, y_1)`, slot ratios `a = t w_m
    // / c_h`, `b = a w_m` (`z_0 = t w_m / Y_1`, `z_1 = t w_m² / Y_2`, `Y_1 = c_h + t w_m`, `Y_2 = c_h + t w_m²`, so `1 +
    // z_0 = c_h / Y_1`, `1 + z_1 = c_h / Y_2`): `H + a q_0 + b q_1 = t h' + a q = (t / c_h) R`; its value `scale t² c_h R
    // / (w_m Y_1 Y_2) = scale t c_h num_1 / (w_m Y_1 Y_2 B C_d)`.
    let quotient = quotient_claim(channel, &w, alpha, t, sigma_t, den, c_den, |z, a_t, a_s, c_h| {
        z * c_h * c_num * den + t * c_den * (den * (v0 * a_s + v0 * a_t) + z * num * a_t)
    })?;
    let [wv, _, sv] = stack_vars(m);

    let mut rhos = vec![rho];
    for l in 1..r {
        rhos.push(rhos[l - 1].square());
    }
    let mut fold = a;
    for l in (0..r).rev() {
        let half = 1 << l;
        for j in 0..half {
            fold[j] = fold[j] + rhos[l] * (fold[j] + fold[j + half]);
        }
        fold.truncate(half);
    }
    let witness_point = padded([&rhos[..], &w[r..m]].concat(), wv);
    // The setup, `σ`: at `t`'s digits, `σ(t)`.
    let setup_point = padded(w[..m].to_vec(), sv);
    let pair_points = public
        .iter()
        .map(|&x| leanvm_statement::transcript::pair_point(x))
        .collect();
    Ok(Reduced {
        pair_points,
        public,
        roots: [witness_root, quotient_root],
        oods: [witness_ood, quotient_ood],
        witness: (witness_point, fold[0]),
        quotient,
        setup: (setup_point, sigma_t),
        witness2: None,
    })
}

/// A point padded with zeros to a stack's variables.
fn padded<S: Scalar>(mut point: Vec<S>, vars: usize) -> Vec<S> {
    point.resize(vars, S::zero());
    point
}

/// `t`'s digits `w_0 = t`, `w_{l+1} = w_l^2 + w_l`, up to `w_m`.
fn digits<S: Scalar>(t: S, m: usize) -> Vec<S> {
    let _phase = enter("pi2: digits");
    let mut w = vec![t];
    for l in 0..m {
        let x = w[l];
        w.push(x.square() + x);
    }
    w
}

/// `Ẑ_s(t)` for every block size.
fn block_vanishing<S: Limbs>(spec: &Spec, t: S) -> Vec<S> {
    let _phase = enter("pi2: indicators (block vanishing polynomials)");
    let mut zt = vec![t];
    for s in 1..=spec.max_log_rows() {
        let z = zt[s - 1];
        zt.push(z + base::<S>(spec.c[s - 1]) * z.square());
    }
    zt
}

/// The public side `c(α) = C_n / C_d = Σ_J F_J / (α + ω_{τ_J})`: `N ← N d + D F`, `D ← D d`.
fn public_side<S: Limbs>(spec: &Spec, public: &[S], alpha: S, gammas: &[S]) -> (S, S) {
    let _phase = enter("pi2: public side (ports)");
    let mut terms = spec.port_terms.iter().map(|j| {
        (
            lin(&j.value, &|c| public[c], gammas),
            alpha + base::<S>(point(j.tag as usize)),
        )
    });
    match terms.next() {
        None => (S::zero(), S::one()),
        Some((f, d)) => terms.fold((f, d), |(n, d), (f, x)| (n * x + d * f, d * x)),
    }
}

/// The identity at `t` as the claim on `Q` (its point and value; `docs/recursion.md`): `num_1` given `w_m`,
/// `α + t`, `α + σ(t)` and `c_h`, then one inversion, of `w_m`, `Y_1`, `Y_2`, `B`, `C_d` and `c_h` (nonzero: `1 + z_0`,
/// `1 + z_1` are not zero, so the claim binds `H(t)`), and the digits' inverses down from it.
#[allow(clippy::too_many_arguments)]
fn quotient_claim<S: Limbs, C: Channel<S>>(
    channel: &mut C,
    w: &[S],
    alpha: S,
    t: S,
    sigma_t: S,
    den: S,
    c_den: S,
    num1: impl FnOnce(S, S, S, S) -> S,
) -> Result<(Vec<S>, S), VerifierError> {
    let m = w.len() - 1;
    let one = S::one();
    let z = w[m];
    let a_t = alpha + t;
    let a_s = alpha + sigma_t;
    let c_h = a_t * a_s;
    let tz = t * z;
    let y1 = c_h + tz;
    let y2 = c_h + tz * z;
    let num1 = num1(z, a_t, a_s, c_h);
    let p1 = z * y1;
    let p2 = p1 * y2;
    let p3 = p2 * den;
    let p4 = p3 * c_den;
    let all = p4 * c_h;
    channel.require_nonzero(all, VerifierError::RecDegenerate)?;
    let inv_all = {
        let _phase = enter("pi2: the inversion");
        inverse(all)
    };
    let inv_p4 = inv_all * c_h;
    let inv_p3 = inv_p4 * c_den;
    let inv_p2 = inv_p3 * den;
    let inv_y2 = inv_p2 * p1;
    let inv_p1 = inv_p2 * y2;
    let inv_y1 = inv_p1 * z;
    let inv_z = inv_p1 * y1;
    // `1/w_l = (1 + w_l) / w_{l+1}` (as `w_{l+1} = w_l (1 + w_l)`), down from `1/w_m`.
    let mut w_invs = vec![S::zero(); m + 1];
    w_invs[m] = inv_z;
    for l in (0..m).rev() {
        w_invs[l] = (one + w[l]) * w_invs[l + 1];
    }
    let ([ey0, ey1], escale) = extension();
    let (y0, y1c, scale) = (ext::<S>(ey0), ext::<S>(ey1), ext::<S>(escale));
    let z0 = tz * inv_y1;
    let z1 = tz * z * inv_y2;
    let quotient_value = scale * t * c_h * num1 * inv_p4;
    // `1/(1 + w_l) = 1/w_l + 1/w_{l+1}`.
    let u: Vec<S> = (0..m).map(|l| one + w_invs[l] + w_invs[l + 1]).collect();
    let [_, qv, _] = stack_vars(m);
    Ok((padded([&u[..], &[z0, z1, y0, y1c]].concat(), qv), quotient_value))
}

/// What [`reduce`] has read and drawn up to `t`.
struct Head<S> {
    public: Vec<S>,
    roots: [[S; 2]; 2],
    oods: [S; 2],
    alpha: S,
    gamma: S,
    t: S,
}

/// The quantities at `t` that read no cell: `t`'s digits, `Ẑ_s(t)`, each group's indicators as one fraction (by runs,
/// [`IndicatorRun`]: a numerator `None` is one), `γ`'s powers, the public side `c(α) = C_n / C_d`.
pub struct AtT<S> {
    pub w: Vec<S>,
    pub zt: Vec<S>,
    pub groups: Vec<(Option<S>, S)>,
    pub gammas: Vec<S>,
    pub c_num: S,
    pub c_den: S,
}

/// [`AtT`] (the sumcheck fold's: its groups' indicators by runs).
pub fn at_t<S: Limbs>(spec: &Spec, public: &[S], alpha: S, gamma: S, t: S) -> AtT<S> {
    let w = digits(t, spec.log_n);
    let zt = block_vanishing(spec, t);
    // A run's fraction: `(c_R, Z_R(X))`, `X` its first pair's denominator; a group's, its runs' summed: `N ← N d + D n`,
    // `D ← D d`.
    let groups: Vec<(Option<S>, S)> = {
        let _phase = enter("pi2: indicators (denominators)");
        spec.runs
            .iter()
            .map(|runs| {
                let mut acc: Option<(Option<S>, S)> = None;
                for run in runs {
                    let pair = &spec.pairs[run.pair];
                    let x = zt[pair.log_rows] + base::<S>(pair.z);
                    let d = run.steps.iter().fold(x, |z, &kappa| z * (z + base::<S>(kappa)));
                    let c = run.steps.iter().fold(F64::ONE, |acc, &kappa| acc * kappa);
                    let n = (c != F64::ONE).then(|| base::<S>(c));
                    acc = Some(match acc {
                        None => (n, d),
                        Some((an, ad)) => {
                            let left = match an {
                                None => d,
                                Some(an) => an * d,
                            };
                            let right = match n {
                                None => ad,
                                Some(n) => n * ad,
                            };
                            (Some(left + right), ad * d)
                        }
                    });
                }
                acc.expect("a group has a pair")
            })
            .collect()
    };
    let gammas = leanvm_statement::scalar::powers(gamma, spec.max_gamma + 1);
    let (c_num, c_den) = public_side(spec, public, alpha, &gammas);
    AtT {
        w,
        zt,
        groups,
        gammas,
        c_num,
        c_den,
    }
}

/// A formula's value in the sumcheck's last round: its linear part at `p`, its products bilinear in `(p, q)` (`a`'s
/// cells at `p`, `b`'s at `q`), its constants one. With `u` the row's cells, `(a(u) + a_c)(b(u) + b_c)` is
/// `a(u) b(u) + b_c a(u) + a_c b(u) + a_c b_c`, so a product is `(a(p) + a_c)(b(q) + b_c) + a_c (b(p) + b(q))`.
pub fn formula_bilinear<S: Scalar>(f: &Formula, p: &dyn Fn(usize) -> S, q: &dyn Fn(usize) -> S, gammas: &[S]) -> S {
    f.products.iter().fold(lin(&f.lin, p, gammas), |acc, (c, a, b)| {
        let mut x = lin(a, p, gammas) * lin(b, q, gammas);
        if let Some(ac) = &a.constant {
            let b_bare = Lin {
                terms: b.terms.clone(),
                constant: None,
            };
            x += coeff(ac, gammas) * (lin(&b_bare, p, gammas) + lin(&b_bare, q, gammas));
        }
        acc + if c.is_one() { x } else { coeff(c, gammas) * x }
    })
}

/// The pushes' fraction `A / B = Σ_g (N_g / D_g)(E_g + v_0)` (and `κ`'s), every group's formula evaluated by
/// [`formula_bilinear`] at `(p, q)` (the shared atoms of [`SumPlan`] likewise: a cell `p_c`, a product `p_a q_b`), `v_0`
/// as `p_0`. At `p = q = u` it is the identity's `A / B` at the row's cells `u`; `B` reads no cell.
pub fn pushes_bilinear<S: Limbs>(spec: &Spec, at: &AtT<S>, p: &[S], q: &[S]) -> (S, S) {
    pushes_weighted(spec, at, p, q, None)
}

/// A formula's value as [`formula_bilinear`]'s with its constant terms weighed `k`: for a product
/// `(a(u) + a_c)(b(u) + b_c)`, `a(p) b(q) + b_c a(p) + a_c b(p) + k a_c b_c`.
fn formula_weighted<S: Scalar>(f: &Formula, p: &dyn Fn(usize) -> S, q: &dyn Fn(usize) -> S, gammas: &[S], k: S) -> S {
    let bare = |l: &Lin| Lin {
        terms: l.terms.clone(),
        constant: None,
    };
    let constant = |l: &Lin| l.constant.map(|c| coeff(&c, gammas));
    let mut acc = lin(&bare(&f.lin), p, gammas);
    if let Some(c) = constant(&f.lin) {
        acc += k * c;
    }
    for (c, a, b) in &f.products {
        let (a_bare, b_bare) = (bare(a), bare(b));
        let a_p = lin(&a_bare, p, gammas);
        let mut x = a_p * lin(&b_bare, q, gammas);
        if let Some(bc) = constant(b) {
            x += bc * a_p;
        }
        if let Some(ac) = constant(a) {
            x += ac * lin(&b_bare, p, gammas);
            if let Some(bc) = constant(b) {
                x += k * ac * bc;
            }
        }
        acc += if c.is_one() { x } else { coeff(c, gammas) * x };
    }
    acc
}

/// [`pushes_bilinear`] with the formulas' constant terms (and `κ`'s) weighed `konst` (`None`: one), which the block
/// fold's last check takes ([`Fold::Block`]).
pub fn pushes_weighted<S: Limbs>(spec: &Spec, at: &AtT<S>, p: &[S], q: &[S], konst: Option<S>) -> (S, S) {
    let _phase = enter("pi2: push formulas");
    let one = S::one();
    let v0 = p[0];
    let mut acc: (Option<S>, Option<S>) = (None, None);
    let atoms: Vec<S> = match &spec.sums {
        None => Vec::new(),
        Some(plan) => {
            let mut atoms = p.to_vec();
            for &(a, b) in &plan.products {
                atoms.push(p[a] * q[b]);
            }
            for &(a, b) in &plan.pairs {
                let x = atoms[a] + atoms[b];
                atoms.push(x);
            }
            atoms
        }
    };
    for (gi, (group, &(numerator, denominator))) in spec.groups.iter().zip(&at.groups).enumerate() {
        let planned = spec.sums.as_ref().and_then(|plan| plan.groups[gi].as_ref());
        let e = match (planned, konst) {
            (Some((constant, set)), None) => set.iter().fold(base::<S>(*constant), |acc, &a| acc + atoms[a]),
            (Some((constant, set)), Some(k)) => {
                let sum = set.iter().fold(S::zero(), |acc, &a| acc + atoms[a]);
                if *constant == F64::ZERO {
                    sum
                } else if *constant == F64::ONE {
                    sum + k
                } else {
                    sum + k * base::<S>(*constant)
                }
            }
            (None, None) => formula_bilinear(
                &group.formula,
                &|c| p[c ^ group.role],
                &|c| q[c ^ group.role],
                &at.gammas,
            ),
            (None, Some(k)) => formula_weighted(
                &group.formula,
                &|c| p[c ^ group.role],
                &|c| q[c ^ group.role],
                &at.gammas,
                k,
            ),
        };
        let value = e + v0;
        let term = match numerator {
            None => value,
            Some(n) => n * value,
        };
        acc = match acc {
            (Some(a), Some(b)) => (Some(a * denominator + b * term), Some(b * denominator)),
            _ => (Some(term), Some(denominator)),
        };
    }
    for &(pair, k) in &spec.kappa {
        let (value, denominator) = (base::<S>(k), at.zt[0] + base::<S>(pair.z));
        let value = konst.map_or(value, |weight| weight * value);
        acc = match acc {
            (Some(a), Some(b)) => (Some(a * denominator + b * value), Some(b * denominator)),
            _ => (Some(value), Some(denominator)),
        };
    }
    (acc.0.unwrap_or(S::zero()), acc.1.unwrap_or(one))
}

/// The row's cells of the block fold ([`Fold::Block`]): both halves made of the same `2^{r-1}` values `b` (the fold
/// values of a half's coset), each by [`reduce`]'s folds below the top variable (the first half's subtree, then the
/// second's).
pub fn block_cells<S: Scalar>(w: &[S], b: &[S]) -> Vec<S> {
    let _phase = enter("pi2: the row's cells (fold)");
    let r = b.len().trailing_zeros() as usize + 1;
    let mut layer: Vec<Vec<S>> = vec![b.to_vec(), b.to_vec()];
    for l in (0..r - 1).rev() {
        let half = 1 << l;
        let mut next: Vec<Vec<S>> = Vec::with_capacity(2 * layer.len());
        for (k, parent) in layer.iter().enumerate() {
            let z = w[l] + base::<S>(point(2 * k));
            let d: Vec<S> = (0..half).map(|j| parent[j] + parent[j + half]).collect();
            let even: Vec<S> = (0..half).map(|j| parent[j] + z * d[j]).collect();
            let odd: Vec<S> = (0..half).map(|j| even[j] + d[j]).collect();
            next.push(even);
            next.push(odd);
        }
        layer = next;
    }
    layer.into_iter().map(|v| v[0]).collect()
}

/// The block fold's atoms at `μ = x` from the row's virtual cells `u` ([`block_cells`]): `p = (1 + x) u` on the first
/// half and `x u` on the second, `q = u`, the constants' weight `1 + x`.
pub fn block_atoms<S: Scalar>(u: &[S], x: S) -> (Vec<S>, S) {
    let (l0, half) = (S::one() + x, u.len() / 2);
    let p = u
        .iter()
        .enumerate()
        .map(|(c, &v)| if c < half { l0 * v } else { x * v })
        .collect();
    (p, l0)
}

/// The block fold's reduction after `t` ([`Fold::Block`], `notes/x6h-wild.md`).
fn reduce_block<S: Limbs, C: Channel<S>>(
    spec: &Spec,
    head: Head<S>,
    channel: &mut C,
) -> Result<Reduced<S>, VerifierError> {
    let (m, r) = (spec.log_n, spec.log_row);
    let Head {
        public,
        roots,
        oods,
        alpha,
        gamma,
        t,
    } = head;
    // `P`'s coefficients: `Θ = P(0) + P(1) = c_1 + c_2 + c_3`.
    let c = channel.next_scalars(4)?;
    let theta = c[1] + c[2] + c[3];
    let x = channel.sample();
    let last = c[0] + x * (c[1] + x * (c[2] + x * c[3]));
    // `b(w_{r-1} + x)`, then the challenge that folds it into `W`'s claim.
    let b = channel.next_scalars(1 << (r - 1))?;
    let rho = channel.sample();

    let at = at_t(spec, &public, alpha, gamma, t);
    let w = &at.w;
    let u = block_cells(w, &b);
    let (p, konst) = block_atoms(&u, x);
    let (num, den) = pushes_weighted(spec, &at, &p, &u, Some(konst));
    let _phase = enter("pi2: identity and claims");
    // The last check, `P(x) = X p_0 + Y A(p, q)`, `X = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`, is affine in
    // `σ(t)`: solved for it, as the sumcheck fold's ([`reduce_sumcheck`]), and the setup's claim asserts the solution.
    let z_m = at.w[at.w.len() - 1];
    let y_coefficient = t * at.c_den * z_m * (alpha + t);
    let solve = t * at.c_den * den * p[0];
    channel.require_nonzero(solve, VerifierError::RecDegenerate)?;
    let sigma_t = t + (last + y_coefficient * num) * {
        let _phase = enter("pi2: σ(t)'s inversion");
        inverse(solve)
    };
    let quotient = quotient_claim(channel, w, alpha, t, sigma_t, den, at.c_den, |z, _, _, c_h| {
        z * c_h * at.c_num * den + theta
    })?;
    let [wv, _, sv] = stack_vars(m);
    let mut rhos = vec![rho];
    for l in 1..r - 1 {
        rhos.push(rhos[l - 1].square());
    }
    let mut fold = b;
    for l in (0..r - 1).rev() {
        let half = 1 << l;
        for j in 0..half {
            fold[j] = fold[j] + rhos[l] * (fold[j] + fold[j + half]);
        }
        fold.truncate(half);
    }
    let witness_point = padded([&rhos[..], &[w[r - 1] + x], &w[r..m]].concat(), wv);
    let setup_point = padded(w[..m].to_vec(), sv);
    let pair_points = public
        .iter()
        .map(|&x| leanvm_statement::transcript::pair_point(x))
        .collect();
    Ok(Reduced {
        pair_points,
        public,
        roots,
        oods,
        witness: (witness_point, fold[0]),
        quotient,
        setup: (setup_point, sigma_t),
        witness2: None,
    })
}

/// The identity's coefficients of `v_0` and `A` (`docs/recursion.md`): `num_1 = w_m c_h C_n B + Θ`, `Θ = X v_0 +
/// Y A`, `X = t C_d B ((α + σ(t)) + (α + t))`, `Y = t C_d w_m (α + t)`.
pub fn theta_coefficients<S: Scalar>(at: &AtT<S>, alpha: S, t: S, sigma_t: S, den: S) -> (S, S) {
    let z = at.w[at.w.len() - 1];
    let (a_t, a_s) = (alpha + t, alpha + sigma_t);
    (t * at.c_den * den * (a_s + a_t), t * at.c_den * z * a_t)
}

/// `p_c = root · eq(y(c), ρ)` for the row's cells `c < 2^r`, `y_l(c) = w_l + ω_{c >> l}` (the fold values' cube
/// coordinates of cell `c`): `Π_l (1 + y_l(c) + ρ_l)`, by levels from the top, the odd child its even sibling plus its
/// parent (`ω_{2k+1} = ω_{2k} + 1`): `2^r - 1` products.
pub fn eq_cells<S: Scalar>(w: &[S], rho: &[S], root: S) -> Vec<S> {
    let r = rho.len();
    let one = S::one();
    let mut layer = vec![root];
    for l in (0..r).rev() {
        let mut next = Vec::with_capacity(2 * layer.len());
        for (k, &parent) in layer.iter().enumerate() {
            let f = one + w[l] + rho[l] + base::<S>(point(2 * k));
            let even = parent * f;
            next.push(even);
            next.push(even + parent);
        }
        layer = next;
    }
    layer
}

/// The sumcheck fold's reduction after `t` ([`Fold::Sumcheck`], `docs/recursion.md`).
fn reduce_sumcheck<S: Limbs, C: Channel<S>>(
    spec: &Spec,
    head: Head<S>,
    channel: &mut C,
) -> Result<Reduced<S>, VerifierError> {
    let (m, r) = (spec.log_n, spec.log_row);
    let one = S::one();
    let Head {
        public,
        roots,
        oods,
        alpha,
        gamma,
        t,
    } = head;
    // The sumcheck over `x = k_1 + 2^r k_2`, its top bit first: round `i` binds bit `2r - 1 - i`. The first round's three
    // coefficients sum to `Θ` (`p(0) + p(1) = c_1 + c_2`); the others' `c_1` is the previous round's value plus `c_2`.
    let vars = 2 * r;
    let (theta, point_x, last) = {
        let _phase = enter("pi2: sumcheck");
        let first = channel.next_scalars(3)?;
        let theta = first[1] + first[2];
        let mut coefficients = (first[0], first[1], first[2]);
        let mut sum = theta;
        let mut point_x = vec![S::zero(); vars];
        for round in 0..vars {
            if round > 0 {
                let c0 = channel.next_scalar()?;
                let c2 = channel.next_scalar()?;
                coefficients = (c0, sum + c2, c2);
            }
            let x = channel.sample();
            point_x[vars - 1 - round] = x;
            let (c0, c1, c2) = coefficients;
            sum = c0 + x * (c1 + x * c2);
        }
        (theta, point_x, sum)
    };
    // `ĝ(r_1) / eq(0, r_1)`, `ĝ(r_2) / eq(0, r_2)`.
    let g1 = channel.next_scalar()?;
    let g2 = channel.next_scalar()?;
    let (r1, r2) = point_x.split_at(r);

    let at = at_t(spec, &public, alpha, gamma, t);
    let w = &at.w;
    let (p, q) = {
        let _phase = enter("pi2: the row's cells (eq)");
        (eq_cells(w, r1, g1), eq_cells(w, r2, g2))
    };
    let (num, den) = pushes_bilinear(spec, &at, &p, &q);
    let _phase = enter("pi2: identity and claims");
    // The last round: `F(r_1, r_2) = eq(0, r_1) eq(0, r_2) (X p_0 + Y A(p, q))`, `p, q` scaled by `g_1, g_2`, with
    // `X = t C_d B (σ(t) + t)` and `Y = t C_d w_m (α + t)` ([`theta_coefficients`]; `(α + σ) + (α + t)` in
    // characteristic 2). The check is affine in `σ(t)`: the verifier solves it,
    // `σ(t) = t + (F(r) + e_1 e_2 Y A) / (e_1 e_2 t C_d B p_0)`, and the setup's claim asserts the solution. A prover
    // whose last round would not check for the true `σ(t)` makes that claim false (`σ` is the setup's fixed table).
    let e1 = r1.iter().fold(one, |acc, &x| acc * (one + x));
    let e2 = r2.iter().fold(one, |acc, &x| acc * (one + x));
    let e12 = e1 * e2;
    let z_m = at.w[at.w.len() - 1];
    let y_coefficient = t * at.c_den * z_m * (alpha + t);
    let solve = e12 * t * at.c_den * den * p[0];
    channel.require_nonzero(solve, VerifierError::RecDegenerate)?;
    let sigma_t = t + (last + e12 * y_coefficient * num) * {
        let _phase = enter("pi2: σ(t)'s inversion");
        inverse(solve)
    };

    // The identity at `t`, as [`reduce`]'s with `Θ` for the cells' share.
    let quotient = quotient_claim(channel, w, alpha, t, sigma_t, den, at.c_den, |z, _, _, c_h| {
        z * c_h * at.c_num * den + theta
    })?;
    let [wv, _, sv] = stack_vars(m);
    let witness_point = |rho: &[S]| padded([rho, &w[r..m]].concat(), wv);
    let setup_point = padded(w[..m].to_vec(), sv);
    let pair_points = public
        .iter()
        .map(|&x| leanvm_statement::transcript::pair_point(x))
        .collect();
    Ok(Reduced {
        pair_points,
        public,
        roots,
        oods,
        witness: (witness_point(r1), g1 * e1),
        quotient,
        setup: (setup_point, sigma_t),
        witness2: Some((witness_point(r2), g2 * e2)),
    })
}

/// The transcript's seed: the Keccak-256 of the name, the IV and the proof frame's resolved claim (π1's public input
/// its message), so that the claim is absorbed before any challenge, as the EIP draft requires of a PIOP.
pub fn seed(spec: &Spec, iv: &[u8; 32], claim: &[u8]) -> [u8; 32] {
    keccak256(&[spec.name(), iv, claim].concat())
}

/// The verifier on `E` with the Keccak-256 chain, the contract's in Rust: `claim` is the proof frame's resolved claim
/// ([`resolved_claim`]; rejected unless π2's), `stream` the transcript, which must be read whole; `checks` what it
/// does with the identities it requires (enforced, or collected for a comparison with the contract), returned as they
/// end. The statement it returns with the claims: [`statement`].
pub fn verify(
    spec: &Spec,
    iv: &[u8; 32],
    claim: &[u8],
    stream: &[u8],
    checks: Checks,
) -> Result<(Reduced<E>, Checks), VerifierError> {
    let public_input = public_input_of(claim)?;
    let mut channel = KeccakChannel::new(seed(spec, iv, claim), stream, checks);
    let reduced = reduce(spec, statement_words(&public_input), &mut channel)?;
    channel.finish()?;
    Ok((reduced, channel.checks))
}

/// The hashes of π1's claims hashed in π2's circuit, as the stream carries them (its first `Read::Hash`es).
pub fn claim_hashes(spec: &Spec, stream: &[u8]) -> Vec<[u8; PAYLOAD_BYTES]> {
    let hashes = spec.reads.iter().take_while(|r| **r == Read::Hash).count();
    assert_eq!(
        spec.reads.iter().filter(|r| **r == Read::Hash).count(),
        hashes,
        "the hashes are read first"
    );
    (0..hashes)
        .map(|k| {
            stream[PAYLOAD_BYTES * k..PAYLOAD_BYTES * (k + 1)]
                .try_into()
                .expect("40 bytes")
        })
        .collect()
}

/// The statement π2's PIOP returns (the EIP draft's `pcs_statement`): `h40("leanPCS-statement", …)` of π1's claims'
/// hashes, as the stream carries those hashed in the circuit ([`claim_hashes`]), then of `claims`' (π1's others, which
/// the contract encodes, then π2's three: `contract::expected_claims`), in order.
pub fn statement(spec: &Spec, stream: &[u8], claims: &[pcs_claim::lean_pcs::PcsClaim]) -> [u8; PAYLOAD_BYTES] {
    let hashes: Vec<[u8; PAYLOAD_BYTES]> = claim_hashes(spec, stream)
        .into_iter()
        .chain(claims.iter().map(|c| crate::statement::claim_hash(&c.encode())))
        .collect();
    crate::statement::statement_of_hashes(&hashes)
}

/// A claim of [`Reduced`] in the prover's field: its point and value.
pub fn claim((point, value): &(Vec<E>, E)) -> (Vec<F192>, F192) {
    (point.iter().map(|&x| x.into()).collect(), (*value).into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use quotient::domain::{beta, chain};

    #[test]
    fn inverse_inverts() {
        let mut x = E::new(0x1234_5678_9abc_def1, 0x0fed_cba9_8765_4321, 0x5555_aaaa_3333_cccc);
        for _ in 0..8 {
            assert_eq!(inverse(x) * x, E::new(1, 0, 0));
            x = x * x + E::new(3, 1, 4);
        }
    }

    /// What the claim on `Q` takes of `H = x h'` (`docs/recursion.md`): for any `h` of degree below `N`, its top
    /// novel coefficient is `Σ_V h`, and `quotient::poly::mul_x` (`x h` without its coefficient `N`) is `x (h + Σ_V h ·
    /// L_0)`, `L_0 = Z_V / x` the Lagrange polynomial of `0` (`Z_V = w_m`, monic, its linear coefficient one), so that
    /// `h' = h + Σ_V h · L_0` sums to zero on `V_m` and `h(t) = H(t) / t + Σ_V h · w_m(t) / t`.
    #[test]
    fn the_sum_is_the_top_coefficient_and_mul_x_drops_it_at_zero() {
        let m = 6;
        let n = 1usize << m;
        let h: Vec<F64> = (0..n as u64)
            .map(|i| F64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1234))
            .collect();
        let sum = h.iter().fold(F64::ZERO, |acc, &x| acc + x);
        let mut coefficients = h.clone();
        quotient::ntt::coefficients(&mut coefficients, F64::ZERO);
        assert_eq!(coefficients[n - 1], sum, "Σ_V h is h's top novel coefficient");
        let mut big = coefficients.clone();
        let mut hh = vec![F64::ZERO; n];
        let top = quotient::poly::mul_x(&coefficients, &mut hh);
        assert_eq!(top, sum);
        // `H` on `V_m` and off it: `H(x) = x (h(x) + Σ h · w_m(x) / x) = x h(x) + Σ h · w_m(x)`.
        big.resize(2 * n, F64::ZERO);
        let mut hh_big = hh.clone();
        hh_big.resize(2 * n, F64::ZERO);
        let offset = beta()[m + 1];
        let (mut hv, mut hhv) = (big, hh_big);
        quotient::ntt::values(&mut hv, offset);
        quotient::ntt::values(&mut hhv, offset);
        for i in (0..2 * n).step_by(5) {
            let x = offset + point(i);
            let zv = chain(x, m + 1)[m];
            assert_eq!(hhv[i], x * hv[i] + sum * zv, "x h' = x h + Σ h · Z_V at {i}");
        }
    }
}
