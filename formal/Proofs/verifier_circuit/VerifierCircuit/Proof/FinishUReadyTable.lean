module

public import VerifierCircuit.Proof.FinishUReadyBalance
import all VerifierCircuit.Proof.WalkStraight
import Batteries.Control.Lemmas

/-! # Readiness of the table sumcheck of a range

The table sumcheck at heights that are data, with its inactive rounds first, its masked weights and rows, keeps the
builder ready for the finisher and bounds the rows (`RowsBound`), for any hints.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Table)
open LeanPCS.Spec.VerifierCircuit.Universal (Counts)

private theorem constraints_gateBounds {s : Builder} (hs : Allocated s) (t : Spec.Verifier.Table)
    (vs : List Val) (hv : ListBound vs s) : CheckedReplay s (constraints t vs) ListBound :=
  replay_with constraints_replay using
    Replay, PartialReplay, Replay.bind, PartialReplay.bind, Replay.pure, add_replay, mul_replay
    to CheckedReplay, CheckedReplay, CheckedReplay.bind, CheckedReplay.bind, CheckedReplay.pure, CheckedReplay.add,
        CheckedReplay.mul

/-- The constraints of a table at bounded columns are bounded. -/
theorem constraints_ready {s : Builder} (t : Table) {vs : List Val} (hv : ListBound vs s) :
    ReadyStep s (constraints t vs) ListBound :=
  StateStep.of_ready fun h => (constraints_gateBounds h.allocated t vs hv).step

private theorem arrayGet {xs : Array Val} {b : Builder} (h : ∀ v ∈ xs.toList, ValBound v b) (i : Nat) :
    ValBound xs[i]! b := by
  by_cases hi : i < xs.size
  · rw [getElem!_pos xs i hi]
    exact h _ (by simp)
  · rw [getElem!_neg xs i hi]
    exact fun _ e => nomatch e

/-- The table sumcheck at bounded heights, forms, powers, point and target keeps the builder ready and bounds the
rows. -/
theorem tableSumcheckU_ready (s : Builder) (t : Transcript) (tables : List Table) {counts : Counts}
    {busForms : Array (Array SymForm)} {cp fp point : List Val} {target : Val}
    (hh : ∀ o ∈ counts.heights, OneHotBound o s) (hg : GridBound busForms s) (hc : ListBound cp s)
    (hf : ListBound fp s) (hp : ListBound point s) (ht : ValBound target s) :
    ReadyWalk s t (Universal.tableSumcheck tables counts busForms cp fp point target) RowsBound := by
  unfold Universal.tableSumcheck
  dsimp only
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ListBound) (fun h z => listBound_grow h z) fun o m b z =>
    OneHot.mask_ready ((hh o m).grow z))).bind
  intro below u₁ b₁ z₁ hbelow
  have inside (k : Nat) {c : Builder} (zc : b₁.values.size ≤ c.values.size) (x : Nat) :
      ValBound (below[x]!.getD k (Val.constant 0)) c := by
    rw [List.getD_eq_getElem?_getD]
    cases e : below[x]![k]? with
    | none => exact constant_bound _ _
    | some v =>
      have mrow : ListBound below[x]! b₁ := by
        by_cases hx : x < below.length
        · rw [getElem!_pos below x hx]; exact hbelow _ (List.getElem_mem hx)
        · rw [getElem!_neg below x hx]; exact fun _ h => nomatch h
      exact valBound_grow (mrow v (List.mem_of_getElem? e)) zc
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z)
    fun k _ c z => ?_)).bind
  rotate_left
  · split
    · exact .pure (constant_bound _ _)
    · apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun v mv d zd =>
        readyAdd _ _ (constant_bound _ _) (by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp mv; exact inside k (z.trans zd) x)).bind
      intro ys d _ zd hys
      apply (product_ready ys hys).bind; intro p _ _ _ hp'
      exact readyAdd _ _ (constant_bound _ _) hp'
  intro active u₂ b₂ z₂ hactive
  apply (switchedSumcheck_ready _ target 4 _ (valBound_grow ht (by omega)) fun r mr => ?_).bind
  rotate_left
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mr
    exact ⟨hactive a (List.mem_reverse.mp ma), fun y e => by cases e⟩
  rintro ⟨challenges, claim⟩ u₃ b₃ z₃ ⟨hch, hclaim⟩
  have hpt : ListBound challenges.reverse b₃ := fun v mv => hch v (List.mem_reverse.mp mv)
  apply (ReadyWalk.forList _ _ _ (fun (ws : Array Val) d => ∀ v ∈ ws.toList, ValBound v d) (fun v mv => by
    simp only [Array.toList_replicate, List.mem_replicate] at mv
    obtain ⟨_, rfl⟩ := mv; exact constant_bound _ _) ?_).bind
  rotate_left
  · rintro ⟨⟨challenge, act⟩, k⟩ mk ws c u z hws
    have ⟨mc, ma⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx mk)
    apply (ReadyWalk.liftBuild (readyAdd _ _ (constant_bound _ _) (valBound_grow (hp.get k) (by omega)))).bind
    intro e₁ u₁ c₁ w₁ he₁
    apply (ReadyWalk.liftBuild (readyAdd _ _ he₁ (valBound_grow (hpt _ mc) (by omega)))).bind
    intro equality u₂ c₂ w₂ heq
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow (hpt _ mc) (by omega)) (constant_bound _ _))).bind
    intro e₂ u₃ c₃ w₃ he₂
    apply (ReadyWalk.liftBuild (readyAdd _ _ he₂ (valBound_grow (hactive _ ma) (by omega)))).bind
    intro outside u₄ c₄ w₄ hout
    apply (ReadyWalk.forList _ _ _ (fun (ws : Array Val) d => ∀ v ∈ ws.toList, ValBound v d)
      (fun v mv => valBound_grow (hws v mv) (by omega)) ?_).bind
    · intro ws' _ _ _ h
      exact .pure h
    rintro table _ ws' d u' zd hws'
    apply (ReadyWalk.liftBuild (readyMux _ _ _ (inside k (by omega) table) (valBound_grow heq (by omega))
      (valBound_grow hout (by omega)))).bind
    intro mx u'' d' zd' hmx
    apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow (arrayGet hws' table) zd') hmx)).bind
    intro y _ d'' zd'' hy
    refine .pure fun v mv => ?_
    rw [Array.toList_set!] at mv
    exact (List.mem_or_eq_of_mem_set mv).elim (fun mv => valBound_grow (hws' v mv) (by omega)) (· ▸ hy)
  intro weights u₄ b₄ z₄ hweights
  apply (ReadyWalk.mapList _ (P := fun (r : List Val × List Val) b => ListBound r.1 b ∧ ListBound r.2 b)
    (fun h z => ⟨listBound_grow h.1 z, listBound_grow h.2 z⟩) fun x mx c u z => ?_).bind
  rotate_left
  · apply (ReadyWalk.liftBuild (Bus.masked_ready (listBound_grow hpt (by omega))
      (listBound_grow (hbelow _ (List.of_mem_zip mx).2) (by omega)))).bind
    intro pt u' c' z' hpt'
    apply (nextScalars_ready _ _ _).bind; intro xs _ _ z'' hxs
    exact .pure ⟨listBound_grow hpt' z'', hxs⟩
  intro rows u₅ b₅ z₅ hrows
  apply (ReadyWalk.forList _ _ _ (fun (st : Val × Nat) d => ValBound st.1 d) (constant_bound _ _) ?_).bind
  rotate_left
  · rintro ⟨⟨table, row⟩, i⟩ mi ⟨terminal, cursor⟩ c u z hterm
    have hrow := hrows row (List.of_mem_zip (List.fst_mem_of_mem_zipIdx mi)).2
    apply (ReadyWalk.liftBuild (constraints_ready table (listBound_grow hrow.2 z))).bind
    intro cs u₁ c₁ w₁ hcs
    apply (ReadyWalk.liftBuild (dot_ready (fun v mv => valBound_grow (hc v (List.mem_of_mem_drop
      (List.mem_of_mem_take mv))) (by omega)) hcs)).bind
    intro summand u₂ c₂ w₂ hsummand
    apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun f mf d zd =>
      SymForm.evaluate_ready (((gridBound_row hg i) f mf).grow (by omega))
        (listBound_grow hrow.2 (by omega)))).bind
    intro vs u₃ c₃ w₃ hvs
    apply (ReadyWalk.liftBuild (dot_ready (listBound_grow hf (by omega)) hvs)).bind; intro d₁ u₄ c₄ w₄ hd₁
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hsummand (by omega)) hd₁)).bind
    intro d₂ u₅ c₅ w₅ hd₂
    apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow (arrayGet hweights i) (by omega)) hd₂)).bind
    intro d₃ u₆ c₆ w₆ hd₃
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hterm (by omega)) hd₃)).bind
    intro d₄ _ _ _ hd₄
    exact .pure hd₄
  rintro ⟨terminal, _⟩ u₆ b₆ z₆ hterm
  apply (ReadyWalk.liftBuild (readyAssertEq _ _ hterm (valBound_grow hclaim (by omega)))).bind
  intro _ _ _ z₇ _
  exact .pure fun r mr => ⟨listBound_grow (hrows r mr).1 (by omega), listBound_grow (hrows r mr).2 (by omega)⟩

end VerifierCircuit.Proof
