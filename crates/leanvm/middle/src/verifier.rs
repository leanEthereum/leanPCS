// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The verifier runs on field elements to check a stream. The same operations on symbolic scalars give the graph
//! that π2 compiles.
//!
//! The roots and bytecode claim precede the first two wide draws. Six bus rounds fold the χ claim. The verifier
//! reads two left factors, then processes one cubic round per row variable, the five-product cover of each table of
//! `B` after its row variables and one quadratic round per slot variable. The three final values give one claim on
//! each stack in commitment order.

use crate::bus::{Draws, bus};
use crate::setup::{C1, Layout};
use leanvm_statement::VerifierError;
use leanvm_statement::field::E;
use leanvm_statement::multilinear::{dot, eq_kernel, extend, poly_eval};
use leanvm_statement::scalar::Scalar;
use leanvm_statement::transcript::{ChainChannel, Channel, Checks, STATE_BYTES, chain_seed, root_halves};
use packed_chi::{cover, factors, psi, raw_terminal, round_constants, terminal};
use pcs_claim::lean_pcs::{PcsClaim, verify_claim};
use primitives::field::F192;
use std::array::from_fn;

/// Each fold of size `n` sends `Σ_(k < n) ψ^k(t_(k + n))`.
pub use packed_chi::FOLDS;

/// The verifier asserts that `root` opens to `value` at `point`.
#[derive(Clone, Debug)]
pub struct Claim<S> {
    pub root: [S; 2],
    pub point: Vec<S>,
    pub value: S,
}

impl Claim<E> {
    /// The PCS encoding uses the root bytes in stream order.
    pub fn pcs(&self) -> PcsClaim {
        let [head, tail] = self.root;
        let words = [head.c1, head.c0, tail.c2, tail.c1, tail.c0];
        PcsClaim {
            n: self.point.len() as u8,
            root: from_fn(|i| words[i / 8].to_be_bytes()[i % 8]),
            point: self.point.iter().map(|&x| F192::from(x)).collect(),
            value: F192::from(self.value),
        }
    }
}

/// The stream and the openings of the claims on `C1`, `C2` and `F`.
#[derive(Clone, Debug)]
pub struct Proof {
    pub stream: Vec<u8>,
    pub openings: [Vec<u8>; 3],
}

/// The verifier derives the chain seed from the setup IV and public input. It consumes the whole stream and returns
/// claims on the three stacks.
pub fn claims(
    layout: &Layout,
    iv: &[u8; STATE_BYTES],
    public_input: &[u8; 32],
    stream: &[u8],
) -> Result<[PcsClaim; 3], VerifierError> {
    let input = from_fn(|k| {
        E::new(
            u64::from_be_bytes(public_input[8 * k..][..8].try_into().expect("8 bytes")),
            0,
            0,
        )
    });
    let mut channel = ChainChannel::new(seed(iv, public_input), stream, Checks::Enforce);
    let claims = verify(layout, input, &mut channel)?;
    channel.finish()?;
    Ok(claims.map(|claim| claim.pcs()))
}

/// The verifier with the openings of its three claims.
pub fn accepts(layout: &Layout, iv: &[u8; STATE_BYTES], public_input: &[u8; 32], proof: &Proof) -> bool {
    claims(layout, iv, public_input, &proof.stream).is_ok_and(|claims| {
        claims
            .iter()
            .zip(&proof.openings)
            .all(|(claim, opening)| verify_claim(claim, opening).is_ok())
    })
}

/// The chain's name, which its seed hashes first.
pub const NAME: &[u8] = b"leanVM-middle-v1";

/// The name, setup IV and public input determine the chain seed.
pub fn seed(iv: &[u8; STATE_BYTES], public_input: &[u8; 32]) -> [u8; STATE_BYTES] {
    chain_seed(&[NAME, iv, public_input])
}

/// The verifier of the middle proof of `layout`'s circuit, with the public input's words `input` (`P_0 … P_3`), on a
/// chain from [`seed`]. Leaves one claim on each of `C1`, `C2` and `F`, in this order.
pub fn verify<S: Scalar, C: Channel<S>>(
    layout: &Layout,
    input: [S; 4],
    channel: &mut C,
) -> Result<[Claim<S>; 3], VerifierError> {
    let first = channel.next_root()?;
    let bytecode_point = channel.next_scalars(layout.bytecode.vars)?;
    let bytecode_value = channel.next_scalar()?;
    let [alpha, zeta, gamma, u, v] = channel.sample_wide(5).try_into().expect("five challenges");
    let second = channel.next_root()?;
    let [t, eta] = channel.sample_wide(2).try_into().expect("two challenges");
    let ports: Vec<S> = input
        .into_iter()
        .chain(bytecode_point.iter().copied())
        .chain([bytecode_value])
        .collect();
    let mut bus = bus(
        layout,
        &ports,
        Draws {
            alpha,
            zeta,
            gamma,
            t,
            eta,
        },
    );

    // The bus rounds on the low bits of the pair index, each with a fold of the packed χ claim `ν`.
    let (mut nu, mut delta) = (round_constants(layout.packs, u, v), S::zero());
    let (mut rb, mut lambdas) = (Vec::with_capacity(FOLDS.len()), Vec::with_capacity(FOLDS.len()));
    for n in FOLDS {
        let [c0, c2, message] = channel.next_scalars(3)?.try_into().expect("three scalars");
        let [r, lambda] = channel.sample_wide(2).try_into().expect("two challenges");
        delta = poly_eval(&[c0, delta + c2, c2], r);
        nu += psi(message, n) + lambda * message;
        rb.push(r);
        lambdas.push(lambda);
    }
    let a = channel.next_scalars(2)?;
    let rho = channel.sample();
    let form = bus.combine(&rb, &a, rho, layout.bytecode, &bytecode_point);
    let rho2 = rho.square();
    let mut target =
        nu + rho * a[0] + rho2 * a[1] + rho2 * rho * delta + rho2.square() * bytecode_value + form.constant;

    // The joint sumcheck folds the rows, checks the cover of each table after its rows and folds the slots. From the
    // first cover on, `slots` holds the weights of `C1` on the variables left.
    let (packs, factors) = (layout.packs, factors(&lambdas));
    let mut r = Vec::with_capacity(layout.rows() + layout.slots());
    let mut slots: Vec<S> = Vec::new();
    let tables = packs.tables();
    for _ in 0..layout.rows() {
        target = round(channel, target, 3, &mut r)?;
        let x = r[r.len() - 1];
        slots = slots.chunks(2).map(|w| w[0] + x * (w[0] + w[1])).collect();
        let Some(&table) = tables.iter().find(|t| t.row_vars() == r.len()) else {
            continue;
        };
        let even: [S; 3] = channel.next_scalars(3)?.try_into().expect("three values");
        let xi = channel.sample();
        if slots.is_empty() {
            slots = vec![S::zero(); 1 << (layout.rows() + layout.slots() - r.len())];
            slots[packs.b_words() >> r.len()] = raw_terminal(packs, u, v, &factors, &r);
        }
        let weights = terminal(table, u, v, &factors, &r);
        let columns = &mut slots[table.start >> r.len()..][..5];
        columns.iter_mut().zip(weights.linear).for_each(|(w, x)| *w += x);
        target += cover(columns, &weights.product, &even, xi);
    }
    for _ in 0..layout.slots() {
        target = round(channel, target, 2, &mut r)?;
    }
    let values: [S; 3] = channel.next_scalars(3)?.try_into().expect("three values");
    let mut stack_weights = bus.weights(&form, &r);
    stack_weights[C1] += dot(&slots, &eq_kernel(&r[layout.rows()..]));
    let total = S::sum((0..3).map(|g| stack_weights[g] * extend(values[g], &r[layout.stacks[g]..])));
    channel.require_zero(target + total, VerifierError::StackBatchTerminal)?;
    let roots = [first, second, root_halves(&layout.fixed).map(S::constant)];
    Ok(from_fn(|g| Claim {
        root: roots[g],
        point: r[..layout.stacks[g]].to_vec(),
        value: values[g],
    }))
}

/// Each round reads `c_0` and the coefficients from `c_2` onward. The target determines `c_1` through `p(0) + p(1)`.
/// The challenge extends `point` and gives the next target.
fn round<S: Scalar, C: Channel<S>>(
    channel: &mut C,
    target: S,
    degree: usize,
    point: &mut Vec<S>,
) -> Result<S, VerifierError> {
    let sent = channel.next_scalars(degree)?;
    let x = channel.sample();
    point.push(x);
    let linear = target + S::sum(sent[1..].iter().copied());
    let coefficients: Vec<S> = [sent[0], linear].into_iter().chain(sent[1..].iter().copied()).collect();
    Ok(poly_eval(&coefficients, x))
}
