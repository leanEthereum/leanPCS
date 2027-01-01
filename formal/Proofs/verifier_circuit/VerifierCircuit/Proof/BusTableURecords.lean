module

public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.BusRecordTerminal
public import VerifierCircuit.Proof.WalkRoundWires

/-! # The records of the table sumcheck at heights that are data

The last round of the switched sumcheck is the round of coordinate zero. A table whose smallest height is positive makes
the selector of this round the constant one, so the round is a present round and its claim is a wire. The terminal
check then records as in the present proof.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Table tables)
open LeanPCS.Spec.VerifierCircuit.Universal (Counts switchedSumcheck Bus.masked)

private theorem recording_lift {α β : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (ht : Ready t s) (hf : Replay s f P)
    (k : ∀ a b, Allocated b → s.values.size ≤ b.values.size → Ready t b → P a b → RecordingStage b t (g a) Q) :
    RecordingStage s t (liftM f >>= g) Q := by
  obtain ⟨a, b, run, hb, e, hp⟩ := hf
  obtain ⟨z, v, d, last, hd, bd, hv, hq⟩ := k a b hb e.size (ht.lift e) hp
  exact ⟨z, v, d, Option.bind_eq_some_iff.mpr ⟨_, Option.bind_eq_some_iff.mpr ⟨_, run, rfl⟩, last⟩, hd,
    e.size.trans bd, hv, hq⟩

private theorem switched_append (claim : Val) (count : Nat) (rounds rounds' : List (Val × Option Val)) :
    switchedSumcheck claim count (rounds ++ rounds') = (do
      let (pt, y) ← switchedSumcheck claim count rounds
      let (pt', z) ← switchedSumcheck y count rounds'
      pure (pt ++ pt', z)) := by
  induction rounds generalizing claim with
  | nil => simp [switchedSumcheck_nil]
  | cons r rounds ih =>
    obtain ⟨sel, eq⟩ := r
    simp only [List.cons_append, switchedSumcheck_cons, ih, bind_assoc, pure_bind]

private theorem mask_first (o : OneHot) :
    BuildReturns o.mask (fun m => 0 < o.low → m.getD 0 (.constant 0) = .constant 1) := by
  unfold OneHot.mask
  refine BuildReturns.skip _ fun ⟨above, _⟩ => BuildReturns.pure fun pos => ?_
  obtain ⟨k, hk⟩ : ∃ k, o.low = k + 1 := ⟨o.low - 1, by omega⟩
  simp [hk, List.replicate_succ]

private theorem masks_first (os : List OneHot) : BuildReturns (os.mapM OneHot.mask)
    (List.Forall₂ (fun o m => 0 < o.low → m.getD 0 (.constant 0) = .constant 1) os) := by
  induction os with
  | nil => exact BuildReturns.pure .nil
  | cons o os ih =>
    rw [List.mapM_cons]
    exact (mask_first o).bind fun m hm => ih.bind fun ms hms => BuildReturns.pure (.cons hm hms)

private theorem selectors_first (os : List OneHot) (count n : Nat) (hn : 0 < n) (fits : os.length = count)
    (positive : ∃ o ∈ os, 0 < o.low) :
    BuildReturns (tableSelectors os count n) (fun r => ∃ rest, r.2 = .constant 1 :: rest) := by
  obtain ⟨o, ho, pos⟩ := positive
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold tableSelectors
  refine (masks_first os).bind fun below hb => ?_
  have lt : i < below.length := hb.length_eq ▸ hi
  have one : below[i]!.getD 0 (.constant 0) = .constant 1 := by
    rw [getElem!_pos below i lt]
    exact (List.forall₂_iff_get.mp hb).2 i hi lt pos
  have yes : ((List.range count).map fun t => below[t]!.getD 0 (.constant 0)).contains (.constant 1) :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr (fits ▸ hi), one⟩)
  rw [List.range_succ_eq_map, List.mapM_cons]
  simp only [activeCell, yes, ↓reduceIte, bind_assoc, pure_bind]
  exact BuildReturns.skip _ fun rest => BuildReturns.pure ⟨rest, rfl⟩

private theorem readRowsU_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (point : List Val)
    (hp : ListBound point s) (ts : List (Table × List Val)) (hm : ∀ x ∈ ts, ListBound x.2 s) :
    Stage s t (readRowsU point ts) (fun rs b => RowsBound rs b ∧ rs.length = ts.length) := by
  induction ts generalizing s t with
  | nil => exact Stage.pure hs ht ⟨(fun _ h => nomatch h), rfl⟩
  | cons p ts ih =>
    obtain ⟨tab, mask⟩ := p
    simp only [readRowsU, List.mapM_cons, bind_assoc, pure_bind] at ih ⊢
    refine (Stage.liftBuild ht (masked_replay hs point mask hp (hm _ List.mem_cons_self))).bind
      fun mp u b hb sb hu ⟨_, hmp⟩ => (nextScalars_stage hb hu tab.width).bind fun vs v d hd bd hv hvs => ?_
    have sd := sb.trans bd
    refine (ih hd hv (listBound_grow hp sd.size)
      fun x h => listBound_grow (hm x (List.mem_cons_of_mem _ h)) sd.size).bind fun rs z e he de hz ⟨hr, nr⟩ => ?_
    refine Stage.pure he hz ⟨fun r h => ?_, by simp [nr]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨listBound_grow hmp (bd.trans de).size, listBound_grow hvs de.size⟩
    · exact hr r h

/-- The table sumcheck of a range records from a sponge with no pending value. The reason for `positive` is the claim
check at the end. A table whose smallest height is positive makes the last round a present round, so its claim is a
wire. -/
theorem tableSumcheckU_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (counts : Counts) (busForms : FormGrid) (cp fp equalityPoint : List Val)
    (target : Val) (count : counts.heights.length = tables.length)
    (positive : ∃ o ∈ counts.heights, 0 < o.low ∧ 0 < o.entries.length)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s) (gridBound : GridBound busForms s)
    (he : ListBound equalityPoint s) (hc : ListBound cp s) (hf : ListBound fp s) (hv : ValBound target s)
    (widths : busForms.toList.map Array.size = List.replicate tables.length fp.length)
    (capacity : (tables.map Table.nConstraints).sum ≤ cp.length) :
    RecordingStage s t (Universal.tableSumcheck tables counts busForms cp fp equalityPoint target) RowsBound := by
  rw [tableSumcheckU_grouped]
  unfold groupedTableU
  obtain ⟨o, ho, low, nonempty⟩ := positive
  have hn : 0 < (counts.heights.map OneHot.high).foldl max 0 :=
    (lt_foldl_max _ 0 0).mpr (.inr ⟨o.high, List.mem_map_of_mem ho, by unfold OneHot.high; omega⟩)
  refine recording_lift ht ((tableSelectors_replay hs counts.heights entries tables.length _).withResult
    (selectors_first counts.heights tables.length _ hn count ⟨o, ho, low⟩))
    fun ⟨below, active⟩ b hb sb hb' ⟨⟨lb, hbm, _, ha⟩, rest, first⟩ => ?_
  dsimp only at first ⊢
  subst first
  have sc : Stage b t (switchedSumcheck target 4 ((Val.constant 1 :: rest).reverse.map (·, none)))
      (fun r d => ListBound r.1 d ∧ ValBound r.2 d ∧ r.2.cells.isSome) := by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, switched_append]
    refine (switchedSumcheck_stage hb hb' empty target (valBound_grow hv sb) 4 _ fun x hx => ?_).stage.bind
      fun ⟨pt, y⟩ u d hd bd hu ⟨hpt, hy⟩ => ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨ha y (List.mem_cons_of_mem _ (List.mem_reverse.mp hy)), fun _ h => nomatch h⟩
    have one : switchedSumcheck y 4 [(Val.constant 1, none)] = sumcheck y 4 (List.replicate 1 none) :=
      switchedSumcheck_ones y 4 [none]
    rw [one]
    refine (plainSumcheck_wire_stage hd hu 4 1 Nat.one_pos y hy).bind fun ⟨pt', z⟩ v e he de hv ⟨hpt', hz, wire⟩ =>
      Stage.pure he hv ⟨fun x hx => ?_, hz, wire⟩
    exact (List.mem_append.mp hx).elim (fun h => valBound_grow (hpt x h) de.size) (hpt' x)
  refine sc.recording.bind fun ⟨challenges, claim⟩ u d hd bd hu ⟨hpt, hy, wire⟩ => ?_
  have sd := sb.trans bd
  unfold tableTailU
  refine (Stage.liftBuild hu (tableWeightCellsU_replay hd below tables.length equalityPoint challenges.reverse _
    (fun m hm => listBound_grow (hbm m hm) bd) (listBound_grow he sd) (fun x h => hpt x (List.mem_reverse.mp h))
    (listBound_grow ha bd))).recording.bind fun weights v e he' de hv' ⟨hw, _⟩ => ?_
  refine (readRowsU_stage he' hv' challenges.reverse (fun x h => valBound_grow (hpt x (List.mem_reverse.mp h)) de)
    (tables.zip below) fun x h => listBound_grow (hbm x.2 (List.of_mem_zip h).2) (bd.trans de)).recording.bind
    fun rows z j hj ej hz ⟨hr, nr⟩ => ?_
  have sj := (sd.trans de).trans ej
  refine (Stage.liftBuild hz (tableTerminal_replay hj busForms weights cp fp rows (gridBound.grow sj)
    (listBound_grow hw ej) (listBound_grow hc sj) (listBound_grow hf sj) (fun r h => (hr r h).2)
    (by simp [nr, lb, count]) widths capacity)).recording.bind fun term x k hk jk hx bt => ?_
  refine (assertEq_cells_records hk hx bt (valBound_grow hy ((de.trans ej).trans jk)) (.inr wire)).bind
    fun _ v' k' hk' kk hv'' _ => (Stage.pure hk' hv'' (hr.grow (jk.trans kk))).recording

end VerifierCircuit.Proof
