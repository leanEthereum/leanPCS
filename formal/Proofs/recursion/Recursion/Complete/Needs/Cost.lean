module

public import Recursion.Complete.Needs.Never
public import Membership.Completeness.Costs

/-!
# The honest run's calls

What each stage of the staged experiment calls of the permutation, for the opening games' budgets: before π2's prover
(`pre0_cost`: the setup's two commitments, the adversary's `Q`, π1's prover's `2^32`), the label's hash on a claim of
π2's (`seed_cost`), the channel's steps (`ChanCost`: a challenge hashes the 32-byte state and the bytes sent since,
`midWQ_cost`, `tailQ_cost`), the verifier's reduction (`verify_cost`, `Pi2.Sound.reduceF_cost`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open Membership.Completeness (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open Membership.Soundness (cost_bind cost_pure cost_map cost_mono cost_bind_always)

/-! ## The channel's calls -/

/-- A SHAKE256-320 digest is `40` bytes. -/
theorem digestBytes_length40 (c : LeanPcs.Commitment) : (LeanPcs.digestBytes c.root).length = 40 := by
  generalize c.root = d
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- A channel's state with a 32-byte Keccak state and at most `p` bytes sent since the last challenge. -/
def ChanOk (p : ℕ) (s : Chan) : Prop := s.state.length = 32 ∧ s.cursor - s.absorbed ≤ p

/-- **A channel computation's calls**: from a state with at most `pin` bytes pending, at most `n` calls, and every
state it ends in has at most `pout` pending. -/
def ChanCost {α : Type} (x : ChanM Rpm.Comp α) (pin pout n : ℕ) : Prop :=
  ∀ s, ChanOk pin s → ((x.run s).run).QueryCostAtMost Rpm.permutationCallCost n ∧
    Always (x.run s).run fun o ↦ ∀ p, o = some p → ChanOk pout p.2

theorem chanCost_bind {α β : Type} {x : ChanM Rpm.Comp α} {f : α → ChanM Rpm.Comp β} {pin pmid pout a b : ℕ}
    (hx : ChanCost x pin pmid a) (hf : ∀ v, ChanCost (f v) pmid pout b) : ChanCost (x >>= f) pin pout (a + b) :=
  fun s hs ↦ by
    rw [run_bind']
    obtain ⟨c1, a1⟩ := hx s hs
    refine ⟨cost_bind_always c1 a1 fun o ho ↦ ?_, always_bind a1 fun o ho ↦ ?_⟩
    · rcases o with _ | ⟨v, s'⟩
      · exact trivial
      · exact (hf v s' (ho _ rfl)).1
    · rcases o with _ | ⟨v, s'⟩
      · exact fun p hp ↦ by cases hp
      · exact (hf v s' (ho _ rfl)).2

theorem chanCost_pure {α : Type} (a : α) {pin pout : ℕ} (h : pin ≤ pout) : ChanCost (pure a) pin pout 0 :=
  fun _ hs ↦ ⟨trivial, fun p hp ↦ by cases hp; exact ⟨hs.1, hs.2.trans h⟩⟩

theorem chanCost_send (b : Bytes) (pin : ℕ) : ChanCost (send (m := Rpm.Comp) b) pin (pin + b.length) 0 :=
  fun s hs ↦ ⟨trivial, fun p hp ↦ by
    cases hp
    exact ⟨hs.1, by have := hs.2; dsimp only; omega⟩⟩

theorem chanCost_liftChan {α : Type} (x : Rpm.Comp α) {n : ℕ} (hx : x.QueryCostAtMost Rpm.permutationCallCost n)
    (pin : ℕ) : ChanCost (liftChan x) pin pin n := fun s hs ↦ by
  rw [← bind_pure (liftChan x), run_liftChan_bind]
  refine ⟨?_, always_bind (Membership.Soundness.always_true _) fun _ _ p hp ↦ by cases hp; exact hs⟩
  rw [← Nat.add_zero n]
  exact cost_bind hx fun _ ↦ cost_pure _ 0

theorem chanCost_mono {α : Type} {x : ChanM Rpm.Comp α} {pin pout n pout' n' : ℕ} (h : ChanCost x pin pout n)
    (hp : pout ≤ pout') (hn : n ≤ n') : ChanCost x pin pout' n' := fun s hs ↦
  ⟨cost_mono (h s hs).1 hn, PcsUse.Always.mono (fun _ ho p hp' ↦ ⟨(ho p hp').1, (ho p hp').2.trans hp⟩) (h s hs).2⟩

theorem chanCost_pre {α : Type} {x : ChanM Rpm.Comp α} {pin pin' pout n : ℕ} (h : ChanCost x pin pout n)
    (hp : pin' ≤ pin) : ChanCost x pin' pout n := fun s hs ↦ h s ⟨hs.1, hs.2.trans hp⟩

/-- **A challenge** hashes the state and the bytes pending: one call a block of at most `32 + pin` bytes. -/
theorem chanCost_sampleWith (pin : ℕ) :
    ChanCost (sampleWith (m := Rpm.Comp) Rpm.queryPermutation) pin 0 (LeanPcs.VCalls.blocks (32 + pin)) :=
  fun s hs ↦ by
    have e : sampleWith (m := Rpm.Comp) Rpm.queryPermutation =
        get >>= fun c ↦ liftChan (keccak256With Rpm.queryPermutation (c.state ++ slice c.data c.absorbed c.cursor))
          >>= fun state ↦ set { c with absorbed := c.cursor, state } >>= fun _ ↦ pure (Pi1.challengeOf state) := rfl
    rw [e, run_bind']
    simp only [StateT.run_get, OptionT.run_pure, pure_bind]
    rw [run_liftChan_bind]
    have hl : (s.state ++ slice s.data s.absorbed s.cursor).length ≤ 32 + pin := by
      rw [List.length_append, hs.1]
      have := Pi2.Sound.length_slice_le s.data s.absorbed s.cursor
      have := hs.2
      omega
    refine ⟨?_, always_bind (Pi2.Sound.always_keccak _) fun st hst ↦ ?_⟩
    · rw [← Nat.add_zero (LeanPcs.VCalls.blocks (32 + pin))]
      exact cost_bind (Pi2.Sound.keccak_cost _ hl) fun _ ↦ trivial
    · exact fun p hp ↦ by cases hp; exact ⟨hst, by simp⟩

/-- **A loop of sends** of `k` bytes each. -/
theorem chanCost_forIn_send {α : Type} (g : α → Bytes) {k : ℕ} (hg : ∀ a, (g a).length = k) :
    ∀ (l : List α) (pin : ℕ),
      ChanCost (forIn l PUnit.unit fun a _ ↦ do send (m := Rpm.Comp) (g a); pure (ForInStep.yield PUnit.unit))
        pin (pin + k * l.length) 0
  | [], pin => by
    rw [List.forIn_nil]
    exact chanCost_pure _ (by simp)
  | a :: l, pin => by
    rw [List.forIn_cons]
    have h := chanCost_forIn_send g hg l (pin + k)
    refine chanCost_mono (pout := pin + k + k * l.length) ?_ (by rw [List.length_cons, Nat.mul_succ]; omega) le_rfl
    refine chanCost_bind (pmid := pin + k) (a := 0) (b := 0) (chanCost_bind (chanCost_send (g a) pin) fun _ ↦
      chanCost_pure (ForInStep.yield PUnit.unit) (le_of_eq (by rw [hg a]))) fun r ↦ ?_
    rcases r with b | b
    · exact chanCost_pure b (Nat.le_add_right _ _)
    · exact h

/-- **Between `W`'s and `Q`'s commitments**, from at most `p` bytes pending: two challenges. -/
theorem midWQ_cost (wc : LeanPcs.Commitment) (p : ℕ) :
    ChanCost (midWQ Rpm.queryPermutation wc) p 0
      (LeanPcs.VCalls.blocks (32 + (p + 64)) + LeanPcs.VCalls.blocks 32) := by
  have hc : (comBytes wc).length = 64 := by
    rw [comBytes, List.length_append, digestBytes_length40 _,
      Pi2.Complete.Alg.scalarBytes_length]
  have h : ChanCost (midWQ Rpm.queryPermutation wc) p 0
      (0 + (LeanPcs.VCalls.blocks (32 + (p + (comBytes wc).length)) + (LeanPcs.VCalls.blocks (32 + 0) + 0))) := by
    unfold midWQ
    refine chanCost_bind (pmid := p + (comBytes wc).length)
      (b := LeanPcs.VCalls.blocks (32 + (p + (comBytes wc).length)) + (LeanPcs.VCalls.blocks (32 + 0) + 0))
      (chanCost_send _ p) fun _ ↦ ?_
    refine chanCost_bind (pmid := 0) (b := LeanPcs.VCalls.blocks (32 + 0) + 0) (chanCost_sampleWith _) fun _ ↦ ?_
    refine chanCost_bind (pmid := 0) (b := 0) (chanCost_sampleWith 0) fun _ ↦ ?_
    exact chanCost_pure _ le_rfl
  exact chanCost_mono h le_rfl (le_of_eq (by simp [hc]))

/-- **After `Q`'s commitment**, the fold values of rows of `8`, from a state with nothing pending: two challenges. -/
theorem tailQ_cost {inst : Instance} (hf : inst.spec.fold = .values) (hr : inst.circuit.logRow = 3) (w : Array K)
    (qc : LeanPcs.Commitment) :
    ChanCost (tailQ Rpm.queryPermutation inst w qc) 0 0
      (LeanPcs.VCalls.blocks 96 + LeanPcs.VCalls.blocks 248) := by
  have hc : (comBytes qc).length = 64 := by
    rw [comBytes, List.length_append, digestBytes_length40 _,
      Pi2.Complete.Alg.scalarBytes_length]
  have hfv : ∀ t : E, (foldValues ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
      (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩).length = 8 := fun _ ↦ by
    simp [foldValues, hr]
  have h : ChanCost (tailQ Rpm.queryPermutation inst w qc) 0 0
      (0 + (LeanPcs.VCalls.blocks (32 + (0 + (comBytes qc).length)) +
        (0 + (0 + (LeanPcs.VCalls.blocks (32 + (0 + 24 * 8 + 24)) + 0))))) := by
    unfold tailQ
    rw [hf]
    simp only [foldStage, valuesStage]
    refine chanCost_bind (pmid := 0 + (comBytes qc).length)
      (b := LeanPcs.VCalls.blocks (32 + (0 + (comBytes qc).length)) +
        (0 + (0 + (LeanPcs.VCalls.blocks (32 + (0 + 24 * 8 + 24)) + 0)))) (chanCost_send _ 0) fun _ ↦ ?_
    refine chanCost_bind (pmid := 0) (b := 0 + (0 + (LeanPcs.VCalls.blocks (32 + (0 + 24 * 8 + 24)) + 0)))
      (chanCost_sampleWith _) fun t ↦ ?_
    have h1 := chanCost_forIn_send (fun a ↦ Pi1.scalarBytes a)
      (fun a ↦ Pi2.Complete.Alg.scalarBytes_length a) (foldValues ⟨inst.circuit.logN, inst.circuit.logRow,
        wWordsOf inst.circuit w, (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩) 0
    rw [hfv t] at h1
    refine chanCost_bind (pmid := 0 + 24 * 8) (b := 0 + (LeanPcs.VCalls.blocks (32 + (0 + 24 * 8 + 24)) + 0)) h1
      fun _ ↦ ?_
    refine chanCost_bind (pmid := 0 + 24 * 8 + 24) (b := LeanPcs.VCalls.blocks (32 + (0 + 24 * 8 + 24)) + 0) ?_
      fun _ ↦ ?_
    · have := chanCost_send (Pi1.scalarBytes (sigmaAt ⟨inst.circuit.logN, inst.circuit.logRow,
        wWordsOf inst.circuit w, (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩)) (0 + 24 * 8)
      rwa [Pi2.Complete.Alg.scalarBytes_length] at this
    refine chanCost_bind (pmid := 0) (b := 0) (chanCost_sampleWith _) fun _ ↦ ?_
    exact chanCost_pure _ le_rfl
  exact chanCost_mono h le_rfl (le_of_eq (by simp [hc]))

end Recursion.Complete

end
