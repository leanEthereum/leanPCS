module

public import Pi1.Proof.KnowledgeCount
public import Pi1.Proof.FiatShamir.Cost

/-!
# π1's numbers for the chain

Round `0` of π1 hashes at most eight blocks and each later round at most two, so a verifier of at most `65` rounds makes
at most `2^9` calls in its rounds (`roundsCost_roundsOf`). Round `j` turns a lost state into a won one at most at
`roundError j · 2^896` rate answers (`counts_le`), and with a soundness error's numerator of at most `2^31` the chain's
sum over rounds is at most `2^929` (`chainSum_roundError`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Pi1.Proof.FiatShamir Pi2.Rounds Pi2.Chain PcsUse.Rate
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

theorem roundsCost_le_two : ∀ (j : ℕ) (rs : List RoundSpec), (∀ s ∈ rs, s.nv ≤ 3) →
    roundsCost chainLayout j rs ≤ 2 * rs.length
  | _, [], _ => by simp [roundsCost]
  | j, s :: rs, h => by
    rw [roundsCost, List.length_cons]
    have h1 := h s List.mem_cons_self
    have h2 := roundsCost_le_two (j + 1) rs fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    have h3 : LeanPcs.Sound.Calls.blocks (Spec.Chain.stateBytes + chainLayout.roundBytes j s) ≤ 2 := by
      unfold LeanPcs.Sound.Calls.blocks ChainLayout.roundBytes chainLayout
      dsimp only
      rw [show Spec.Chain.stateBytes = 40 from rfl]
      split_ifs <;> omega
    omega

/-- **π1's rounds hash at most `2^9` blocks**, at most `8` in round `0` and `2` in each later round. -/
theorem roundsCost_roundsOf (L : Layout) (hv : L.bytecode.vars ≤ 36) (hn : 10 + L.rows + L.slots ≤ 64) :
    roundsCost chainLayout 0 (roundsOf L) ≤ 2 ^ 9 := by
  have hT := tables_length_le L.packs
  rw [roundsOf, show 9 + L.rows + L.packs.tables.length + L.slots =
    8 + L.rows + L.packs.tables.length + L.slots + 1 by omega, List.range_succ_eq_map, List.map_cons, roundsCost]
  have h0 : LeanPcs.Sound.Calls.blocks (Spec.Chain.stateBytes + chainLayout.roundBytes 0 (roundAt L 0)) ≤ 8 := by
    unfold LeanPcs.Sound.Calls.blocks ChainLayout.roundBytes chainLayout roundAt
    dsimp only
    rw [show Spec.Chain.stateBytes = 40 from rfl]
    simp only [↓reduceIte]
    omega
  refine (Nat.add_le_add h0 (roundsCost_le_two 1 _ fun s hs ↦ ?_)).trans ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hj
    unfold roundAt
    split_ifs <;> dsimp only <;> first | omega | contradiction
  · simp only [List.length_map, List.length_range]
    omega

/-- **Round `j`'s count.** -/
theorem counts_le {c : Circuit} {s : Setup} (hF : Fits c s) {j : ℕ} (hj : j < (roundsOf s.layout).length)
    (st : Spec.Bytes) (p : Op Words) (mm : Option Words × List E) (hp : p.length = j) :
    {a : RateAns | ¬ (rbr c s hF).pre st p mm ∧ (rbr c s hF).post st p mm
      ((specOf (roundsOf s.layout) chainLayout (shapesOf s.layout) labelOf).chals j a)}.ncard ≤
      roundError s j * 2 ^ 896 := by
  have hs := (rbr c s hF).sound j st p mm hj hp
  rw [count_roundsOf _ hj] at hs
  have hdraw (a : RateAns) : (specOf (roundsOf s.layout) chainLayout (shapesOf s.layout) labelOf).chals j a =
      chalsOf (if j = 0 then 5 else if j < 8 then 2 else 1) a := by
    simp only [specOf, chainLayout]
    split_ifs <;> rfl
  simp only [hdraw]
  exact ncard_turn_le (by split_ifs <;> omega) (by split_ifs <;> omega) _ hs

/-- **The chain's sum over rounds** is at most `2^929`. -/
theorem chainSum_roundError (s : Setup) (hme : pi1Error s ≤ 2 ^ 31) :
    chainSum listsOf (fun j ↦ roundError s j * 2 ^ 896) (9 + s.layout.rows +
      s.layout.packs.tables.length + s.layout.slots) ≤
      2 ^ 929 := by
  refine (chainSum_le _ _).trans ?_
  rw [← sum_mul, sum_roundError]
  calc 4 * (pi1Error s * 2 ^ 896) ≤ 4 * (2 ^ 31 * 2 ^ 896) := by gcongr
    _ = 2 ^ 929 := by rw [← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_add]

end Pi1.Proof.Knowledge

end
