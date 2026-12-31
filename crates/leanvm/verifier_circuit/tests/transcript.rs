// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Random scripts compare circuit challenges and sumcheck polynomials with the stock transcript. The checks also cover
//! grinding nonces and units that the class switches.

use leanvm_middle::circuit::Violation;
use leanvm_verifier::{Digest, E, Transcript, VerifierError};
use leanvm_verifier_circuit::builder::{Val, Word, record};
use leanvm_verifier_circuit::class::OneHot;
use leanvm_verifier_circuit::transcript;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::array::from_fn;

const GRINDING_BITS: u32 = 6;
const IV: [u8; 32] = [7; 32];

#[derive(Clone, Copy, Debug)]
enum Step {
    Scalar,
    Digest,
    Sample,
    /// A sumcheck round of three coefficients, with an equality factor or not.
    Round(bool),
    Grind,
}

/// Evaluates the script with the stock transcript and returns the challenges and round coefficients.
fn upstream(script: &[Step], proof: &[u8], public: &[u8; 32]) -> Result<Vec<E>, VerifierError> {
    let mut transcript = Transcript::new(proof, Digest(IV), Digest(*public), true);
    let mut out = vec![E::ONE];
    for step in script {
        match *step {
            Step::Scalar => drop(transcript.next_scalar()?),
            Step::Digest => drop(transcript.next_digest()?),
            Step::Sample => out.push(transcript.sample()),
            Step::Round(eq) => {
                let claim = out[out.len() - 1];
                out.extend(transcript.sumcheck_round_poly(3, claim, eq.then_some(claim))?)
            }
            Step::Grind => transcript.grind_check(GRINDING_BITS)?,
        }
    }
    transcript.finish()?;
    Ok(out)
}

fn words(public: &[u8; 32]) -> Vec<u64> {
    (public.as_chunks::<8>().0.iter())
        .map(|chunk| u64::from_le_bytes(*chunk))
        .collect()
}

/// Runs `script` on the gadget and appends its challenges and round coefficients to `out`.
fn run(transcript: &mut transcript::Transcript, script: &[Step], out: &mut Vec<Val>) {
    for step in script {
        match *step {
            Step::Scalar => drop(transcript.next_scalar()),
            Step::Digest => drop(transcript.next_digest()),
            Step::Sample => out.push(transcript.sample()),
            Step::Round(eq) => {
                let claim = out[out.len() - 1];
                out.extend(transcript.sumcheck_round_poly(3, claim, eq.then_some(claim)))
            }
            Step::Grind => transcript.grind_check(GRINDING_BITS),
        }
    }
}

/// The same on the gadget, with the circuit's check of its witness.
fn gadget(script: &[Step], proof: &[u8], public: &[u8; 32]) -> (Vec<E>, Result<(), Violation>) {
    let words = words(public);
    let (out, circuit, witness) = record(|| {
        let input = [0, 1, 2, 3].map(|i| Word::free(words[i]));
        input.iter().for_each(|word| word.public());
        let mut transcript = transcript::Transcript::new(proof, IV, input);
        let mut out = vec![Val::ONE];
        run(&mut transcript, script, &mut out);
        assert_eq!(transcript.finish(), Ok(()));
        out.iter().map(|value| value.value()).collect()
    });
    (out, circuit.check(&witness, &words))
}

#[test]
fn the_gadget_is_the_transcript() {
    let mut rng = StdRng::seed_from_u64(1);
    for _ in 0..16 {
        let public: [u8; 32] = from_fn(|_| rng.next_u64() as u8);
        let (mut script, mut proof, mut nonces) = (Vec::new(), Vec::new(), Vec::new());
        for _ in 0..40 {
            let step = [
                Step::Scalar,
                Step::Digest,
                Step::Sample,
                Step::Round(false),
                Step::Round(true),
                Step::Grind,
            ][(rng.next_u64() % 6) as usize];
            script.push(step);
            let mut token = |len: usize| proof.extend((0..len).map(|_| rng.next_u64() as u8));
            match step {
                Step::Scalar => token(24),
                Step::Digest => token(32),
                Step::Sample => {}
                Step::Round(_) => token(48),
                Step::Grind => {
                    script.push(Step::Sample);
                    nonces.push(proof.len());
                    let nonce = (0u64..)
                        .map(|nonce| [&proof[..], &E::new(nonce, 0, 0).to_bytes()].concat())
                        .find(|proof| upstream(&script, proof, &public).is_ok())
                        .unwrap();
                    proof = nonce;
                }
            }
        }
        let want = upstream(&script, &proof, &public).unwrap();
        assert_eq!(gadget(&script, &proof, &public), (want, Ok(())));
        for at in nonces {
            let mut bad = proof.clone();
            let found = (0..8).any(|bit| {
                bad[at] ^= 1 << bit;
                let rejected = upstream(&script, &bad, &public) == Err(VerifierError::GrindingNonce);
                rejected && matches!(gadget(&script, &bad, &public).1, Err(Violation::Gate(_)))
            });
            assert!(found, "a wrong nonce at byte {at}");
        }
    }
}

/// Each class of a range of three runs the units that it switches on. Each unit ends with a sample. The circuit is the
/// same for each class, the run takes the bytes of the active units alone, and its challenges and coefficients are
/// those of the stock transcript on the active units.
#[test]
fn switched_units_follow_the_class() {
    let mut rng = StdRng::seed_from_u64(2);
    for _ in 0..8 {
        let public: [u8; 32] = from_fn(|_| rng.next_u64() as u8);
        let kinds = [Step::Scalar, Step::Digest, Step::Round(false), Step::Round(true)];
        let units: Vec<(Vec<Step>, Vec<u8>, [bool; 3])> = (0..8)
            .map(|_| {
                let mut steps: Vec<Step> = (0..rng.next_u64() % 3)
                    .map(|_| kinds[(rng.next_u64() % 4) as usize])
                    .collect();
                steps.push(Step::Sample);
                let len = |step: &Step| match step {
                    Step::Scalar => 24,
                    Step::Digest => 32,
                    Step::Round(_) => 48,
                    _ => 0,
                };
                let tokens = (0..steps.iter().map(len).sum()).map(|_| rng.next_u64() as u8).collect();
                (steps, tokens, from_fn(|_| rng.next_u64() % 3 != 0))
            })
            .collect();
        let outputs = |steps: &[Step]| -> usize {
            (steps.iter())
                .map(|step| match step {
                    Step::Sample => 1,
                    Step::Round(_) => 3,
                    _ => 0,
                })
                .sum()
        };
        let mut circuits = Vec::new();
        for class in 0..3 {
            let active: Vec<_> = units.iter().filter(|unit| unit.2[class]).collect();
            let script: Vec<Step> = active.iter().flat_map(|unit| unit.0.clone()).collect();
            let proof: Vec<u8> = active.iter().flat_map(|unit| unit.1.clone()).collect();
            let want = upstream(&script, &proof, &public).unwrap();
            let words = words(&public);
            let (out, circuit, witness) = record(|| {
                let input = [0, 1, 2, 3].map(|i| Word::free(words[i]));
                input.iter().for_each(|word| word.public());
                let mut transcript = transcript::Transcript::new(&proof, IV, input);
                let one_hot = OneHot::new(0, 2, class);
                let mut out = vec![Val::ONE];
                for (steps, _, on) in &units {
                    let sel = one_hot.select(&on.map(|on| Val::from(E::new(u64::from(on), 0, 0))));
                    let new = transcript.switched(sel, vec![Val::ZERO; outputs(steps)], |t| {
                        let mut unit = vec![out[out.len() - 1]];
                        run(t, steps, &mut unit);
                        unit.split_off(1)
                    });
                    if on[class] {
                        out.extend(new);
                    } else {
                        assert!(new.iter().all(|value| value.value() == E::ZERO));
                    }
                }
                assert_eq!(transcript.finish(), Ok(()));
                out.iter().map(|value| value.value()).collect::<Vec<_>>()
            });
            assert_eq!((out, circuit.check(&witness, &words)), (want, Ok(())));
            circuits.push(circuit);
        }
        assert!(circuits.windows(2).all(|pair| pair[0] == pair[1]));
    }
}
