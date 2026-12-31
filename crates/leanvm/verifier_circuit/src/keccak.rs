// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 6a633f64, crates/verifier/src/keccak.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! A GKR reduction over `depth` Keccak rounds reduces the output claim to one opening of the committed states.

use crate::builder::Val;
use crate::class::OneHot;
use crate::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval, poly_eval};
use crate::transcript::{Transcript, sumcheck, switched_sumcheck};
use keccak256::{PI as KECCAK_PI, RC as KECCAK_RC, RHO as KECCAK_RHO};
use leanvm_verifier::keccak::{
    BITS, EMBED_BITS, INPUT_WORDS, KeccakShape, LOCAL_BITS, OUTPUT_WORDS, PACK, POINT_OFFSET, PRODUCT_BITS, RMFE_EMBED,
    RMFE_PROJECT, STATE_LANES, Window, Y_INV, along, input_word_windows, output_word_windows,
};
use leanvm_verifier::layout::{K_BITS, QKECCAK_SLOTS, QKECCAK_SPARE};
use leanvm_verifier::{E, K};
use std::array::from_fn;

const PACK_BITS: usize = PACK.trailing_zeros() as usize;

fn pack_bits(shape: KeccakShape) -> usize {
    shape.log_steps - PACK_BITS
}

fn log2_ceil(value: usize) -> usize {
    (usize::BITS - value.saturating_sub(1).leading_zeros()) as usize
}

/// Weights for each bit position `64 lane + z` are dense or represented by the transpose of theta, rho and pi acting
/// on `lanes[l] z[k]`. Here `z` is the equality table of `point`.
enum Weights {
    Dense(Vec<Val>),
    Transposed {
        lanes: Vec<Val>,
        point: Vec<Val>,
        z: Vec<Val>,
    },
}

/// The transpose's `sum_l scale[l] weights[64 l + k]` as `sum (c, shift) c z[k + shift]`. Bit `k` of lane `l` is bit
/// `k + RHO[l]` of lane `PI[l]`, plus theta's columns `x + 1` and `x + 4` at `x = l mod 5`, the latter one bit along.
fn shifts(lanes: &[Val], scale: &[Val]) -> Vec<(Val, usize)> {
    let columns: [Val; 5] = from_fn(|x| (0..5).map(|y| scale[x + 5 * y]).sum());
    (0..STATE_LANES)
        .flat_map(|l| {
            let (lane, x) = (lanes[KECCAK_PI[l]], l % 5);
            [
                (lane * (scale[l] + columns[(x + 4) % 5]), KECCAK_RHO[l] as usize),
                (lane * columns[(x + 1) % 5], KECCAK_RHO[l] as usize + 1),
            ]
        })
        .collect()
}

/// Computes `sum_k eq(a, k) eq(b, k + shift mod 64)` by summing over carries, low bit first. Each
/// `factors[j][k_j][o_j]` equals `eq(a_j, k_j) eq(b_j, o_j)`.
fn correlation(factors: &[[[Val; 2]; 2]], shift: usize) -> Val {
    let mut carries = [Val::ONE, Val::ZERO];
    for (j, factor) in factors.iter().enumerate() {
        let s = shift >> j & 1;
        let mut next = [Val::ZERO; 2];
        for (c, &weight) in carries.iter().enumerate() {
            for k in 0..2 {
                next[(k + s + c) / 2] += weight * factor[k][k ^ s ^ c];
            }
        }
        carries = next;
    }
    carries[0] + carries[1]
}

impl Weights {
    /// `sum_l scale[l] weights[64 l + k]` for each bit `k`.
    fn row(&self, scale: &[Val]) -> [Val; 64] {
        match self {
            Self::Dense(weights) => from_fn(|k| weights.chunks(64).zip(scale).map(|(lane, &s)| s * lane[k]).sum()),
            Self::Transposed { lanes, z, .. } => {
                let shifts = shifts(lanes, scale);
                from_fn(|k| shifts.iter().map(|&(c, shift)| c * z[(k + shift) % 64]).sum())
            }
        }
    }

    /// `sum_j eq(local, j) weights[j]`, with `eq_lane` and `eq_z` the eq tables of `local[6..]` and `local[..6]`.
    fn at(&self, local: &[Val], eq_lane: &[Val], eq_z: &[Val]) -> Val {
        match self {
            Self::Dense(_) => dot(eq_z, &self.row(eq_lane)),
            Self::Transposed { lanes, point, .. } => {
                let eq = |p: Val, bit: usize| if bit == 1 { p } else { Val::ONE + p };
                let factors: Vec<[[Val; 2]; 2]> = (local[..6].iter().zip(point))
                    .map(|(&a, &b)| [0, 1].map(|k| [0, 1].map(|o| eq(a, k) * eq(b, o))))
                    .collect();
                let mut correlations = [None; 64];
                (shifts(lanes, eq_lane).into_iter())
                    .map(|(c, shift)| c * *correlations[shift].get_or_insert_with(|| correlation(&factors, shift)))
                    .sum()
            }
        }
    }

    /// The weights of lane 0.
    fn lane_0(&self) -> [Val; 64] {
        self.row(&from_fn::<_, STATE_LANES, _>(|l| {
            Val::from(E::new(u64::from(l == 0), 0, 0))
        }))
    }
}

struct Claim {
    value: Val,
    mu: Vec<Val>,
    point: Vec<Val>,
    weights: Weights,
}

/// Evaluating each unit vector's embedding at `s` gives the instance weights.
fn instance_weights(s: Val) -> Vec<Val> {
    let mut powers = [Val::ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    (RMFE_EMBED.iter())
        .map(|&e| (0..EMBED_BITS).filter(|b| e >> b & 1 == 1).map(|b| powers[b]).sum())
        .collect()
}

/// A layer's point `s = (t^2 + t + POINT_OFFSET) / y` from its challenge `t`.
fn layer_point(t: Val) -> Val {
    (t.square() + t + Val::from(POINT_OFFSET)) * Val::from(Y_INV)
}

/// The selectors of the rounds over the step coordinates from `from` at the largest height, then over `tail` more
/// coordinates. A step coordinate past `height` is inactive.
fn active_rounds(height: &OneHot, from: usize, tail: usize) -> Vec<Val> {
    [&height.mask()[from..], &vec![Val::ONE; tail]].concat()
}

/// A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
/// `height` is the one-hot of the KECCAK table's log height and `shape` the shape at its largest value.
fn verify_layer(transcript: &mut Transcript, height: &OneHot, shape: KeccakShape, step: usize, claim: &Claim) -> Claim {
    // The product polynomial gives the weighted sum of the packs' unprojected chi.
    let product = transcript.next_scalars(PRODUCT_BITS);
    let projected = (0..PRODUCT_BITS)
        .map(|c| {
            let functional = (0..PACK)
                .filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1)
                .map(|i| claim.mu[i])
                .sum::<Val>();
            functional * product[c]
        })
        .sum::<Val>();
    let segments = eq_kernel(&claim.point[pack_bits(shape)..]);
    let lane_0 = claim.weights.lane_0();
    let mut iota = Val::ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(shape.segments()) {
        let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
        iota += weight
            * (0..64)
                .filter(|z| constant >> z & 1 == 1)
                .map(|z| lane_0[z])
                .sum::<Val>();
    }
    (projected + iota * claim.mu.iter().sum::<Val>()).assert_eq(claim.value);

    // At the challenge a pack has one field element and the polynomial evaluation gives the sumcheck claim.
    let s = layer_point(transcript.sample());
    let mu = instance_weights(s);
    let kappa = mu.iter().sum::<Val>();
    let value = poly_eval(&product, s);

    // The first sumcheck fixes the pack and segment. The pack coordinates past the height are inactive.
    let rounds: Vec<_> = (active_rounds(height, PACK_BITS, log2_ceil(shape.segments())).into_iter())
        .zip(claim.point.iter().copied().map(Some))
        .collect();
    let (point, value) = switched_sumcheck(transcript, value, 3, &rounds);

    // The second sumcheck fixes the bit position with the weights as a multilinear factor.
    let (local, value) = sumcheck(transcript, value, 4, &[None; LOCAL_BITS]);
    let t = transcript.next_scalars(3);
    let (eq_z, eq_lane) = (eq_kernel(&local[..6]), eq_kernel(&local[6..]));
    let at_local = claim.weights.at(&local, &eq_lane, &eq_z);
    (at_local * (kappa * t[0] + (kappa + t[1]) * t[2])).assert_eq(value);

    // The linear map carries the claim on the state before chi to the round's input.
    let beta = transcript.sample();
    let lane_weights: [Val; STATE_LANES] = from_fn(|lane| {
        let shifted = |k| eq_lane[along(64 * lane, k) / 64];
        eq_lane[lane] + beta * (shifted(4) + beta * shifted(3))
    });
    Claim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu,
        point,
        weights: Weights::Transposed {
            lanes: lane_weights.to_vec(),
            point: local[..6].to_vec(),
            z: eq_z,
        },
    }
}

/// The weight a claim puts on each slice at the slot point whose eq table is `slots`.
fn slot_row(shape: KeccakShape, claim: &Claim, first: usize, count: usize, slots: &[Val]) -> [Val; 64] {
    let segments = eq_kernel(&claim.point[pack_bits(shape)..]);
    let scale: Vec<Val> = (0..STATE_LANES)
        .map(|lane| {
            (0..count)
                .map(|segment| segments[segment] * slots[STATE_LANES * (first + segment) + lane])
                .sum()
        })
        .collect();
    claim.weights.row(&scale)
}

/// Each window contributes its word weight times `x^z` for bit `z`, at position `64 slot + bit`.
fn weights_of(windows: fn(usize) -> &'static [Window], words: &[Val], len: usize) -> Vec<Val> {
    let mut weights = vec![Val::ZERO; len];
    for (w, &weight) in words.iter().enumerate() {
        for win in windows(w) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * Val::from(E::from(K(1 << (win.to + z))));
            }
        }
    }
    weights
}

/// The bit weights of a claim combining the output words by `words`.
pub fn output_weights(words: &[Val]) -> Vec<Val> {
    weights_of(output_word_windows, &words[..words.len().min(OUTPUT_WORDS)], BITS)
}

/// The weight a claim combining the input words by `rho` puts on each slice at the slot point whose eq table is
/// `slots`.
fn input_slice_weights(rho: &[Val], slots: &[Val]) -> [Val; 64] {
    let weights = weights_of(
        input_word_windows,
        &rho[..rho.len().min(INPUT_WORDS)],
        64 * (QKECCAK_SLOTS + QKECCAK_SPARE),
    );
    from_fn(|z| weights.chunks(64).zip(slots).map(|(w, &s)| s * w[z]).sum())
}

/// The reduction takes a claim on each segment's output at `instance` through `depth` layers to one opening of the
/// committed states. It returns the opening's point and its 64 slices. `height` is the one-hot of the KECCAK table's
/// log height, `shape` the shape at its largest value, and the instance and the step part of the point have that
/// length, zero past the height.
pub fn verify_keccak(
    transcript: &mut Transcript,
    height: &OneHot,
    shape: KeccakShape,
    instance: &[Val],
    (output, output_value): (&[Val], Val),
    (inputs, input_value): (&[Val], Val),
) -> (Vec<Val>, Vec<Val>) {
    assert!(
        instance.len() == shape.log_steps
            && output.len() == BITS
            && inputs.len() <= INPUT_WORDS
            && shape.log_steps >= PACK_BITS
            && height.high() == shape.log_steps
    );
    let segment = transcript.samples(log2_ceil(shape.segments()));
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    let committed = transcript.next_scalar();
    let first = Claim {
        value: committed + eq_kernel(&segment)[shape.segments() - 1] * output_value,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights: Weights::Dense(output.to_vec()),
    };
    let mut claim = verify_layer(transcript, height, shape, 0, &first);
    for step in 1..shape.depth {
        claim = verify_layer(transcript, height, shape, step, &claim);
    }

    // Powers of gamma batch three claims on q_keccak. One sumcheck fixes the step and slot for all 64 slices. The step
    // coordinates past the height are inactive.
    let gamma = transcript.sample();
    let value = claim.value + gamma * (committed + gamma * input_value);
    let rounds: Vec<_> = (active_rounds(height, 0, shape.slot_bits()).into_iter())
        .map(|sel| (sel, None))
        .collect();
    let (at, value) = switched_sumcheck(transcript, value, 3, &rounds);
    let slices = transcript.next_scalars(K_BITS);
    let (step, slot) = at.split_at(shape.log_steps);
    let slots = eq_kernel(slot);
    let (low, pack) = step.split_at(PACK_BITS);
    let on_inputs = multilinear_eval(&claim.mu, low) * eq_eval(&claim.point[..pack_bits(shape)], pack);
    let on_instance = eq_eval(instance, step);
    let inputs_row = slot_row(shape, &claim, 0, shape.segments(), &slots);
    let committed_row = slot_row(shape, &first, 1, shape.segments() - 1, &slots);
    let words_row = input_slice_weights(inputs, &slots);
    let weights: Vec<Val> = (0..K_BITS)
        .map(|z| on_inputs * inputs_row[z] + on_instance * gamma * (committed_row[z] + gamma * words_row[z]))
        .collect();
    dot(&weights, &slices).assert_eq(value);
    (at, slices)
}

#[cfg(test)]
mod tests {
    use leanvm_verifier::keccak::linear_transpose;

    use crate::builder::{Val, record};
    use crate::keccak::Weights;
    use crate::multilinear::eq_kernel;
    use leanvm_verifier::E;
    use leanvm_verifier::keccak::{BITS, LOCAL_BITS, STATE_LANES};
    use rand::rngs::StdRng;
    use rand::{RngCore, SeedableRng};
    use std::array::from_fn;

    /// The transposed weights read as the weights written out, by a row and at a point, at random values.
    #[test]
    fn transposed_weights_read_as_written() {
        let mut rng = StdRng::seed_from_u64(1);
        let mut next = || Val::free(E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()));
        record(|| {
            let lanes: [Val; STATE_LANES] = from_fn(|_| next());
            let point: Vec<Val> = (0..6).map(|_| next()).collect();
            let z = eq_kernel(&point);
            let dense = linear_transpose(&(0..BITS).map(|j| lanes[j / 64] * z[j % 64]).collect::<Vec<_>>());
            let scale: Vec<Val> = (0..STATE_LANES).map(|_| next()).collect();
            let local: Vec<Val> = (0..LOCAL_BITS).map(|_| next()).collect();
            let (eq_lane, eq_z) = (eq_kernel(&local[6..]), eq_kernel(&local[..6]));
            let read = |weights: Weights| {
                let at = weights.at(&local, &eq_lane, &eq_z).value();
                (weights.row(&scale).map(Val::value), at)
            };
            let lanes = lanes.to_vec();
            assert_eq!(
                read(Weights::Transposed { lanes, point, z }),
                read(Weights::Dense(dense))
            );
        });
    }
}
