-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Values
public import Pi1.Flock.Bridge

/-!
# Flock's verifier as rounds

`Spec.Pi1.verifyWalked (17 + κ) 3 c'` (`crates/leanvm/statement/src/flock_min.rs`, `verify_walked` at π1-rec4) reads
the skip's eight coset values and draws `z`, runs the zerocheck's `14 + κ` rounds and reads `v_a, v_b`, draws `α`,
runs the lincheck's 11 rounds, reads the 64 slices, and requires the structured terminal plus the lincheck's last
claim zero (**`verifyWalked_eq`**): what it computes is a pure function of those reads (`flockTermE`, `flockOutE`).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Flock

/-- **Flock's zero** from its reads: the skip's coset values and `z`, the zerocheck's rounds, `v_a, v_b`, `α`, the
lincheck's rounds, the slices. -/
def flockTermE (κ : Nat) (c' : E) (coset : List E) (z : E) (zc : List (List E × E)) (vab : List E) (alpha : E)
    (lc : List (List E × E)) (slices : List E) : E :=
  let r := (Spec.Pi1.fixedChallenges ++ squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges)).map some
  let claim := UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset)
  let zr := sumcheckFold r zc claim
  let vA := vab.getD 0 0
  let vB := vab.getD 1 0
  let claim2 := vA + alpha * vB + powE alpha 2 * (zr.2 + vA * vB) + powE alpha 3
  let lr := sumcheckFold (List.replicate lincheckRounds none) lc claim2
  KeccakFlock.Terminal.structuredTerminal (some z) (zr.1.take (packing - skip))
      (((zr.1.drop (packing - skip)).take lincheckRounds)) lr.1.reverse slices alpha + lr.2

/-- **Flock's point** from its reads. -/
def flockOutE (κ : Nat) (c' : E) (coset : List E) (z : E) (zc : List (List E × E)) (vab : List E) (alpha : E)
    (lc : List (List E × E)) : List E :=
  let r := (Spec.Pi1.fixedChallenges ++ squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges)).map some
  let claim := UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset)
  let zr := sumcheckFold r zc claim
  let vA := vab.getD 0 0
  let vB := vab.getD 1 0
  let claim2 := vA + alpha * vB + powE alpha 2 * (zr.2 + vA * vB) + powE alpha 3
  let lr := sumcheckFold (List.replicate lincheckRounds none) lc claim2
  lr.1.reverse ++ (zr.1.drop (packing - skip)).drop lincheckRounds

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem length_squaresE (first : E) : ∀ n, (squaresE first n).length = n
  | 0 => rfl
  | n + 1 => by
    unfold squaresE
    have : ∀ (l : List Nat) (acc : Array E × E), (l.foldl (fun (acc : Array E × E) _ ↦ (acc.1.push (acc.2 * acc.2),
        acc.2 * acc.2)) acc).1.size = acc.1.size + l.length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
    rw [Array.length_toList, this]; simp; omega

theorem nextScalars_two : nextScalars (S := E) (M := ChannelM m) 2 = (do
    let a ← Channel.nextScalar (S := E) (M := ChannelM m)
    let b ← Channel.nextScalar (S := E) (M := ChannelM m)
    pure [a, b]) := by
  rw [nextScalars_succ, nextScalars_succ, nextScalars_zero]
  simp

theorem mapM_const_range {α β : Type} (l : List α) (p : ChannelM m β) :
    l.mapM (fun _ ↦ p) = (List.range l.length).mapM fun _ ↦ p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih, List.length_cons, List.range_succ_eq_map, List.mapM_cons,
      List.mapM_map]; rfl

/-- **Flock's verifier as its reads**, then pure. -/
theorem verifyWalked_eq (κ : Nat) (c' : E) :
    (verifyWalked (keccakR1csLogSize + κ) skip c' : ChannelM m (List E × List E)) = (do
      let coset ← nextScalars (S := E) (M := ChannelM m) 8
      let z ← Channel.sample (S := E) (M := ChannelM m)
      let zc ← (List.range (14 + κ)).mapM fun _ ↦ sumcheckRound (m := m) 3 false
      let vab ← nextScalars (S := E) (M := ChannelM m) 2
      let alpha ← Channel.sample (S := E) (M := ChannelM m)
      let lc ← (List.range 11).mapM fun _ ↦ sumcheckRound (m := m) 3 false
      let slices ← nextScalars (S := E) (M := ChannelM m) 64
      Channel.requireZero (S := E) (M := ChannelM m) (flockTermE κ c' coset z zc vab alpha lc slices)
      pure (flockOutE κ c' coset z zc vab alpha lc, slices)) := by
  unfold verifyWalked zerocheck lagrangeInterpolate sumcheck
  have hc : List.mapM (Channel.const (S := E) (M := ChannelM m)) Spec.Pi1.fixedChallenges =
      pure Spec.Pi1.fixedChallenges := mapM_congr_pure _ id (fun _ ↦ rfl) _
  have hl : (List.map some (Spec.Pi1.fixedChallenges ++
      squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges))).length = 14 + κ := by
    simp [length_squaresE, Spec.Pi1.fixedChallenges, keccakR1csLogSize, skip, nFixedChallenges]; omega
  simp only [hc, squares_eq, zero_eq, pure_bind, show (skip > 0) = True from by decide, ite_true,
    lagrangeWeights_eq, dot_eq, sumcheckDrawn_eq 3 (by norm_num), pow_eq, structuredTerminal_eq, add_eq, mul_eq,
    show 2 ^ skip = 8 from rfl, show 2 ^ (skip + 1) = 16 from rfl, show kBits = 64 from rfl]
  rw [mapM_const_range (List.map some (Spec.Pi1.fixedChallenges ++
      squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges))) (sumcheckRound 3 false), hl,
    mapM_const_range (List.replicate lincheckRounds (none : Option E)) (sumcheckRound 3 false),
    List.length_replicate, show lincheckRounds = 11 from rfl]
  rw [nextScalars_two]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.verifyWalked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.verifyWalked_eq
