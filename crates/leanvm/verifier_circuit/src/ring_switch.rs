// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 6a633f64, crates/verifier/src/ring_switch.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! Ring switching combines the 64 slice claims into one claim on the committed column.

use crate::builder::Val;
use crate::class::OneHot;
use crate::multilinear::poly_eval;
use crate::transcript::Transcript;
use leanvm_verifier::E;
use leanvm_verifier::layout::K_BITS;

/// The two challenge rows `f_p` and `g_b` each have this width.
const RING_MAP_WIDTH: usize = 8;

/// `value^(2^(8 p))`.
fn frobenius_8(value: Val, p: usize) -> Val {
    (0..RING_MAP_WIDTH * p).fold(value, |v, _| v.square())
}

/// The inner stage `Psi(v) = sum_b g_b v^(2^b)`.
fn ring_psi(value: Val, g: &[Val]) -> Val {
    let mut psi = Val::ZERO;
    let mut power = value;
    for &g_b in g {
        psi += g_b * power;
        power = power.square();
    }
    psi
}

/// `T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p))`, with `z_p = x^(2^(64 - 8p))` in K.
fn ring_target(s: &[Val], f: &[Val], g: &[Val]) -> Val {
    let images: Vec<Val> = s.iter().map(|&value| ring_psi(value, g)).collect();
    let mut target = Val::ZERO;
    let mut z = E::GEN;
    for p in (0..RING_MAP_WIDTH).rev() {
        z = (0..RING_MAP_WIDTH).fold(z, |v, _| v.square());
        target += f[p] * frobenius_8(poly_eval(&images, Val::from(z)), p);
    }
    target
}

/// The Frobenius sum `Phi(v) = sum_k c_k v^(2^k)` for `k < 64` has coefficients `c_(8p+b) = f_p g_b^(2^(8p))`.
fn ring_coefficients(f: &[Val], g: &[Val]) -> Vec<Val> {
    let mut coefficients = Vec::with_capacity(K_BITS);
    let mut powers = g.to_vec();
    for &f_p in f {
        coefficients.extend(powers.iter().map(|&g_b| f_p * g_b));
        powers.iter_mut().for_each(|g_b| *g_b = frobenius_8(*g_b, 1));
    }
    coefficients
}

/// Evaluates `W(u) = Phi(eq(r, u))` at `r_prime` as `sum_k c_k prod_n (1 + r_n^(2^k) + r'_n)`.
fn ring_weight(r: &[Val], r_prime: &[Val], coefficients: &[Val]) -> Val {
    assert_eq!(r.len(), r_prime.len());
    let mut total = Val::ZERO;
    let mut frobenius = r.to_vec();
    for &c in coefficients {
        let mut product = c;
        for (value, &challenge) in frobenius.iter_mut().zip(r_prime) {
            product *= Val::ONE + *value + challenge;
            *value = value.square();
        }
        total += product;
    }
    total
}

/// The q_keccak window `[x[..h], x[h..h + slots]]` of the stack point `x` at the class's height `h`, with the step
/// part zero padded to the largest height.
fn window(x: &[Val], height: &OneHot, slots: usize) -> Vec<Val> {
    let step = (height.mask().into_iter().zip(x)).map(|(active, &coordinate)| active * coordinate);
    let slot = (0..slots).map(|i| {
        let candidates: Vec<Val> = (height.low..=height.high()).map(|h| x[h + i]).collect();
        height.select(&candidates)
    });
    step.chain(slot).collect()
}

/// Returns the target and weight of the dense claim `sum_u W(u) qkeccak(u) = target` for the 64 slices `s[i] = z(i,
/// point)`. `point` is the step part at the largest KECCAK height, zero past `height`, then the slot part. The weight
/// reads the q_keccak window of a stack point at the class's height.
pub fn ring_switch(
    point: Vec<Val>,
    s: &[Val],
    transcript: &mut Transcript,
    height: &OneHot,
) -> (Val, impl Fn(&[Val]) -> Val + use<>) {
    let challenges = transcript.samples(2 * RING_MAP_WIDTH);
    let (f, g) = challenges.split_at(RING_MAP_WIDTH);
    let coefficients = ring_coefficients(f, g);
    let target = ring_target(s, f, g);
    let height = height.clone();
    (target, move |x: &[Val]| {
        let slots = point.len() - height.high();
        ring_weight(&point, &window(x, &height, slots), &coefficients)
    })
}
