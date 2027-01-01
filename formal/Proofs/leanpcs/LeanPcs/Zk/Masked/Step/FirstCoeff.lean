module

public import LeanPcs.Zk.Masked.Step.BadSplit
public import LeanPcs.Zk.FirstMessage
public import LeanPcs.Zk.Step.FirstCoeff

/-!
# The first round message is uniform given the history up to the announced commitment

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.FirstCoeff`'s, which this module imports.

The strategy of the honest table reads the masks only through its opening, which starts after the
announced commitment. Masks that set the first round message's coefficient of `X²`
(`ZkLayoutFacts.firstMessage`, at a point that hides the data) can be added to the masks: their
law is kept, the history up to the announcement is followed alike, and the coefficient moves by
any value. So, given that history and the environment's point, the coefficient is uniform.

* `openingCoeff`: the first round message's coefficient of `X²` of an opening, from the masks, the
  point and the value; `firstCoeff`: the one the masks give after an answer to `plant`, at the point
  and value the answer to `announce` gives.
* `openingCoeff_shift`: the shift of the masks.
* `firstCoeff_uniform`: the result. `firstCoeffHit_le` is its form for
  `Common.Interactive.secret_unpredictable`: no guess of an environment hits the coefficient but with
  probability its budget over `|E|`.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The first round message's coefficient on a history -/

variable (L) in
/-- **The first round message's coefficient of `X²` of an opening**, from the masks of its
commitment, the point and the claimed value: that of the first round polynomial of level `0` of
the table the honest prover opens. -/
def openingCoeff {n : Nat} (data : Vector K (L.dataLen n)) (masks : Vector K (2 ^ (n + 2)))
    (pv : Vector E n × E) : E :=
  (prodRound (level0Fold (L.point pv.1).toList ((realPick L n data).opened masks pv.1 pv.2)
    [])).getD 2 0

variable (L) in
/-- **The first round message's coefficient that the masks give on a history**, at the point and
value of the answer to `announce`: on the history of one answer to `plant`, that of the opening
(`openingCoeff`). None on another history. -/
def firstCoeff {n : Nat} (data : Vector K (L.dataLen n)) (masks : Vector K (2 ^ (n + 2))) :
    GHistory n → Vector E n × E → Option E
  | [⟨.plant, _⟩], pv => some (openingCoeff L data masks pv)
  | _, _ => none

/-! ## The shift -/

/-- **A shift of the masks moves the first round message.** At a point that hides the data, for
each `c` some masks added to the masks add `c` to the first round message's coefficient of `X²`.
-/
theorem openingCoeff_shift [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (pv : Vector E n × E) (hp : L.hides pv.1 = true) (c : E) :
    ∃ ρ : Vector K (2 ^ (n + 2)), ∀ masks,
      openingCoeff L data (addWords masks ρ) pv = openingCoeff L data masks pv + c := by
  obtain ⟨ρ, hc⟩ := ZkLayoutFacts.firstMessage hvalid pv.1 hp c
  refine ⟨ρ, fun masks ↦ ?_⟩
  have htable : L.table data (addWords masks ρ) =
      addWords (L.table data masks) (L.table (Vector.replicate _ 0) ρ) := by
    rw [← table_add, addWords_zero]
  show (prodRound (level0Fold (L.point pv.1).toList (L.table data (addWords masks ρ)) [])).getD 2 0 =
    (prodRound (level0Fold (L.point pv.1).toList (L.table data masks) [])).getD 2 0 + c
  rw [htable, firstMessage_add, hc]

/-- **The first round message is uniform given the history up to the announced commitment.**
At a point that hides the data, each value of the first round message's coefficient of `X²` has
probability at most `1 / |E|` over the masks, among those whose strategy reaches a move after the
history. -/
theorem firstCoeff_uniform [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (q : GMove n) (pv : Vector E n × E)
    (hp : L.hides pv.1 = true) (g : E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate l).Reaches τ q ∧
          firstCoeff L data l τ pv = some g] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate l).Reaches τ q] := by
  by_cases hτ : ∃ z, τ = [⟨.plant, z⟩]
  · obtain ⟨z, rfl⟩ := hτ
    have hR : ∀ l, (gameStrategy L (realPick L n data) logInvRate l).Reaches [⟨.plant, z⟩] q ↔
        q = .announce := fun l ↦ by
      simp only [gameStrategy, attemptMoves]
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_nil_iff]
    refine prEvent_and_eq_some_le_of_shift _ _ _ (fun c ↦ ?_) g
    obtain ⟨ρ, hρ⟩ := openingCoeff_shift hvalid data pv hp c
    refine ⟨fun masks ↦ addWords masks ρ, masksLaw_map_evalDistEq
      (Function.Involutive.bijective fun masks ↦ addWords_cancel_right masks ρ),
      fun l ↦ ⟨by rw [hR, hR], ?_⟩⟩
    simp only [firstCoeff, Option.map_some, hρ]
  · have hnone : ∀ l, firstCoeff L data l τ pv = none := fun l ↦ by
      unfold firstCoeff
      split
      · next z => exact absurd ⟨z, rfl⟩ hτ
      · rfl
    rw [prEvent_eq_zero_of_forall_not _ _ fun l hl ↦ by rw [hnone l] at hl; exact nomatch hl.2]
    exact zero_le

variable (L) in
/-- **A guess hits the first round message**: the move reached is the announcement of the
commitment, the guess's point hides the data, and the guess is that point and value with the first
round message's coefficient of `X²` that the masks give at them. -/
def FirstCoeffHit {n : Nat} (data : Vector K (L.dataLen n)) (l : Vector K (2 ^ (n + 2)))
    (τ : GHistory n) (q : GMove n) (guess : (Vector E n × E) × E) : Prop :=
  q = .announce ∧ L.hides guess.1.1 = true ∧ firstCoeff L data l τ guess.1 = some guess.2

/-- **No guess hits the first round message but with probability `1 / |E|`**, given that the
strategy of the honest table reaches the move after the history. -/
theorem firstCoeffHit_le [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (q : GMove n) (guess : (Vector E n × E) × E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate l).Reaches τ q ∧
          FirstCoeffHit L data l τ q guess] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate l).Reaches τ q] := by
  by_cases h : q = .announce ∧ L.hides guess.1.1 = true
  · obtain ⟨rfl, hp⟩ := h
    exact (prEvent_mono _ _ _ fun l hl ↦ ⟨hl.1, hl.2.2.2⟩).trans
      (firstCoeff_uniform hvalid data τ .announce guess.1 hp guess.2)
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l hl ↦ h ⟨hl.2.1, hl.2.2.1⟩]
    exact zero_le

end LeanPcs.Zk.Masked

end
