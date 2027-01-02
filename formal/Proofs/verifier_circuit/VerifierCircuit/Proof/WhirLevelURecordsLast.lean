module

public import VerifierCircuit.Proof.WhirLevelURecordsSteps
public import VerifierCircuit.Proof.WhirAlgebra
public import VerifierCircuit.Proof.RingSwitchUWindow
import Batteries.Control.Lemmas

/-! # The records of the last part of the levels of a range

After the levels, `FoldState.last` checks the residual at each query, runs the final sumcheck, selects the point of the
class and checks the terminal claim. It records for any hints (`last_records`). The final claim has offset zero
(`switchedSumcheck_zero`), and the selections of the ladder record where its table has one config for each stack log
and rate (`Ladder.select_records`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder FoldState)

-- Copied from `FinishResidualClasses` (`novelPairs`, `novelEval_zero_offsets`) and `WalkOffsetRounds` (`roundOffsets`).

private theorem novelPairs (r : Val) (xs : List Val) (hs : ZeroOffsets xs) :
    BuildReturns (foldPairs (fun a b => do a.add (← r.mul b)) xs) ZeroOffsets := by
  match xs with
  | [] => exact .pure (by simp [ZeroOffsets])
  | [a] => exact ⟨fun raw => by simp [foldPairs] at raw⟩
  | a::b::xs =>
    simp only [foldPairs,bind_assoc]
    apply (mul_offset_zero r b (.inr (hs b (by simp)))).bind; intro rb hz
    apply (add_zero_offsets a rb (hs a (by simp)) hz).bind; intro v hv
    apply (novelPairs r xs (fun x hx => hs x (by simp [hx]))).bind
    intro tail htail
    exact .pure (by simpa [ZeroOffsets,hv] using htail)

private theorem novelEval_zero_offsets (coeffs pt : List Val) (h : ZeroOffsets coeffs) :
    BuildReturns (Whir.novelEval coeffs pt) (fun v => v.offset = 0) := by
  unfold Whir.novelEval
  apply (BuildReturns.fold h (fun r _ xs hs => novelPairs r xs hs)).bind
  intro xs hx
  cases xs with
  | nil => exact ⟨fun raw => by cases raw⟩
  | cons a xs => exact ⟨fun raw => by cases raw; exact hx a (by simp)⟩

private theorem mux_offsets (sel : Val) {on off : Val} (hon : on.offset = 0) (hoff : off.offset = 0) :
    BuildReturns (mux sel on off) (fun v => v.offset = 0) := by
  unfold mux
  split
  · exact BuildReturns.pure hon
  split
  · exact BuildReturns.pure hoff
  exact (add_zero_offsets on off hon hoff).bind fun x hx => (mul_offset_zero sel x (.inr hx)).bind fun y hy =>
    add_zero_offsets y off hy hoff

/-- A switched round from a claim with offset zero gives a claim with offset zero. -/
private theorem switchedRound_zero (count : Nat) (sel claim : Val) (eq : Option Val) (zero : claim.offset = 0) :
    WalkReturns (Transcript.switched sel (Val.constant 0, claim) (sumcheckRound count claim eq))
      (fun r => r.2.offset = 0) := by
  have round : WalkReturns (sumcheckRound count claim eq) (fun r => r.2.offset = 0) :=
    (roundOffsets count claim zero eq).bind fun cs hcs => WalkReturns.skip _ fun r =>
      (polyEval_zero_offsets cs r hcs).liftWalk.bind fun _ hv => WalkReturns.pure hv
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one]
    exact round
  by_cases off : sel = .constant 0
  · subst off
    rw [switched_zero]
    exact WalkReturns.pure zero
  constructor
  intro s b t u a run
  obtain ⟨y, v, c, sp, d, step, -, out, -⟩ := switched_run one off run
  obtain ⟨_, _, run', -⟩ := readIf_step step
  have pair : BuildReturns (Mux.mux y sel (Val.constant 0, claim)) (fun r => r.2.offset = 0) :=
    BuildReturns.skip _ fun _ => (mux_offsets sel (round.run run') zero).bind fun _ h => BuildReturns.pure h
  exact pair.run out

/-- The switched sumcheck from a claim with offset zero ends at a claim with offset zero. -/
theorem switchedSumcheck_zero (count : Nat) (rounds : List (Val × Option Val)) (claim : Val)
    (zero : claim.offset = 0) :
    WalkReturns (Universal.switchedSumcheck claim count rounds) (fun r => r.2.offset = 0) := by
  induction rounds generalizing claim with
  | nil => exact WalkReturns.pure zero
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    rw [switchedSumcheck_cons]
    exact (switchedRound_zero count sel claim eq zero).bind fun ⟨_, c⟩ hc =>
      (ih c hc).bind fun _ hp => WalkReturns.pure hp

private theorem Records.mapM {α β : Type} (f : α → Build β) (B : β → Builder → Prop)
    (mono : ∀ y b c, B y b → b.values.size ≤ c.values.size → B y c) (xs : List α) {s : Builder} (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ q, Allocated q → s.values.size ≤ q.values.size → Records q (f x) B) :
    Records s (xs.mapM f) (fun ys q => ys.length = xs.length ∧ ∀ y ∈ ys, B y q) := by
  induction xs generalizing s with
  | nil => exact Records.pure hs ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs le_rfl).bind fun y q hq sq hy => ?_
    refine (ih hq fun x' hx' q' hq' sq' => step x' (by simp [hx']) q' hq' (sq.trans sq')).bind
      fun ys r hr qr ⟨hl, hys⟩ => Records.pure hr ⟨by simp [hl], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact mono _ _ _ hy qr
    · exact hys z hz

/-- `Ladder.pick` records where the table has one row for each stack log and one config for each rate. -/
theorem Ladder.pick_records {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (table : ladder.configs.length = ladder.stack.entries.length ∧
      ∀ row ∈ ladder.configs, row.length = ladder.rate.entries.length)
    (someRow : ladder.configs ≠ []) (someRate : ladder.rate.entries ≠ []) {value : Config → Val}
    (hv : ∀ c, ValBound (value c) s) : Records s (ladder.pick value) ValBound := by
  unfold Ladder.pick
  refine (Records.loop ladder.configs (([] : List (List Val × Val)), (#[] : Array Val)) _
    (fun pre st b => (∀ q ∈ st.1, ValBound q.2 b) ∧ ListBound st.2.toList b ∧ st.2.size = pre.length) hs
    ⟨by simp, by simp [ListBound], rfl⟩ ?_).bind fun st b hb sb ⟨_, hat, size⟩ => ?_
  · rintro pre row rest ⟨rows, atStack⟩ q split hq sq ⟨hrows, hat, size⟩
    have inside : row ∈ ladder.configs := by rw [split]; simp
    dsimp only
    split
    · rename_i _ _ found
      refine Records.pure hq ⟨_, rfl, hrows, fun x hx => ?_, by simp [size]⟩
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hat x) fun e => e ▸ hrows _ (List.mem_of_find?_eq_some found)
    · have nonempty : row ≠ [] := by
        rw [← List.length_pos_iff, table.2 row inside]
        exact List.length_pos_iff.mpr someRate
      refine (select_replay hq ladder.rate (row.map value) (hra.grow sq) (fun x hx => ?_) (by simp [table.2 row inside])
        (by simpa using nonempty)).records.bind fun selected u hu qu hsel => Records.pure hu ⟨_, rfl, ?_, ?_, ?_⟩
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        exact valBound_grow (hv c) sq
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx => valBound_grow (hrows x hx) qu) fun e => e ▸ hsel
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx => valBound_grow (hat x hx) qu) fun e => e ▸ hsel
      · simp [size]
  · refine (select_replay hb ladder.stack st.2.toList (hst.grow sb) hat (by simp [size, table.1]) ?_).records
    rw [← List.length_pos_iff, Array.length_toList, size]
    exact List.length_pos_iff.mpr someRow

/-- `Ladder.select` records a point of the largest stack log where the table has one row for each stack log and one
config for each rate. -/
theorem Ladder.select_records {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (table : ladder.configs.length = ladder.stack.entries.length ∧
      ∀ row ∈ ladder.configs, row.length = ladder.rate.entries.length)
    (someRow : ladder.configs ≠ []) (someRate : ladder.rate.entries ≠ []) {candidate : Config → List Val}
    (hc : ∀ c, ListBound (candidate c) s) :
    Records s (ladder.select candidate) (fun p b => ListBound p b ∧ p.length = ladder.stack.high) := by
  unfold Ladder.select
  refine (Records.mapM _ ValBound (fun _ _ _ h g => valBound_grow h g) _ hs fun i _ b hb sb =>
    Ladder.pick_records hb (hst.grow sb) (hra.grow sb) table someRow someRate fun c => ?_).imp
    fun p _ _ _ ⟨hl, hp⟩ => ⟨hp, by simpa using hl⟩
  rw [List.getD_eq_getElem?_getD]
  cases e : (candidate c)[i]? with
  | none => exact constant_bound _ _
  | some x => exact valBound_grow (hc c x (List.mem_of_getElem? e)) sb

private theorem rotateLeft_bound {xs : List Val} {b : Builder} (h : ListBound xs b) (n : Nat) :
    ListBound (xs.rotateLeft n) b := by
  intro v hv
  simp only [List.rotateLeft] at hv
  split at hv
  · exact h v hv
  · rcases List.mem_append.mp hv with hv | hv
    exacts [h v (List.mem_of_mem_drop hv), h v (List.mem_of_mem_take hv)]

/-- `FoldState.last` records for any hints from a sponge with no pending value, where the state is bounded, its claim
has offset zero, and the ladder holds a selection for each stack log and rate. -/
theorem last_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (opening : Universal.Opening) (state : FoldState)
    (hstate : StateRecords opening.ladder.rounds.length opening.ladder.stack.high state s)
    (offset : state.claim.offset = 0) (cells : LadderCells opening.ladder s)
    (table : opening.ladder.configs.length = opening.ladder.stack.entries.length ∧
      ∀ row ∈ opening.ladder.configs, row.length = opening.ladder.rate.entries.length)
    (top : opening.ladder.top.isSome)
    (basis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → Records q (opening.basis pt) ValBound) :
    RecordingStage s t (state.last opening) (fun _ _ => True) := by
  obtain ⟨hstack, hrate, -, -, hrounds⟩ := cells
  obtain ⟨row, hrow, filled⟩ : ∃ row ∈ opening.ladder.configs, row ≠ [] := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp top
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨row, List.mem_of_getLast? hrow, fun h => by simp [h] at hc⟩
  have someRow : opening.ladder.configs ≠ [] := List.ne_nil_of_mem hrow
  have someRate : opening.ladder.rate.entries ≠ [] := by
    rw [← List.length_pos_iff, ← table.2 row hrow]
    exact List.length_pos_iff.mpr filled
  unfold FoldState.last
  refine RecordingStage.bindSponge (pre := (·.pending = []))
    (RecordingStage.loop _ _ _ (fun _ _ _ => True) hs ht trivial fun pre y rest _ q u hxs hq sq hu _ => ?step)
    (SpongeRuns.forIn (fun _ _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
      SpongeRuns.pure _ _) _ _) empty fun _ u₁ b₁ hb₁ sb₁ hu₁ pending₁ _ => ?_
  case step =>
    have hy : y ∈ state.values.zip state.normalized := hxs ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨hc, hcl⟩ := hstate.normalized y.2 (List.of_mem_zip hy).2
    refine (((novelEval_replay hq state.residual y.2 (listBound_grow hstate.residual.1 sq) (listBound_grow hc sq)
      (by rw [hstate.residual.2.1, hcl])).withResult (novelEval_zero_offsets _ _ hstate.residual.2.2)).records.stage
      hu).bind fun e u' b' hb' sb' hu' ⟨he, ze⟩ => ?_
    refine ((assertEq_records hb' he (valBound_grow (hstate.values.1 y.1 (List.of_mem_zip hy).1) (by omega))
      (.inl (ze.trans (hstate.values.2 y.1 (List.of_mem_zip hy).1).symm))).stage hu').bind
      fun _ u'' b'' hb'' _ hu'' _ => ?_
    exact (Stage.pure hb'' hu'' ⟨_, rfl, trivial⟩).recording
  have bounds : ∀ r ∈ opening.ladder.rounds.map (fun sel => (sel, (none : Option Val))),
      ValBound r.1 b₁ ∧ ∀ x ∈ r.2, ValBound x b₁ := by
    intro r hr
    obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hr
    exact ⟨valBound_grow (hrounds sel hsel) sb₁, fun x hx => by simp at hx⟩
  refine (((switchedSumcheck_stage hb₁ hu₁ pending₁ state.claim (valBound_grow hstate.claim sb₁) 3 _
    bounds).stage.withResult (switchedSumcheck_zero 3 _ state.claim offset)).recording.strengthen
    (Q := fun p b => (ListBound p.1 b ∧ ValBound p.2 b) ∧ p.2.offset = 0 ∧ p.1.length = opening.ladder.rounds.length)
    fun p _ _ re h => ⟨h.1, h.2, by simpa using switchedSumcheck_length _ _ _ re⟩).bind
    fun ⟨tail, claim⟩ u₂ b₂ hb₂ sb₂ hu₂ ⟨⟨htail, hclaim⟩, zclaim, htl⟩ => ?_
  have hpoint : ∀ c : Config, ListBound (state.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)) b₂ :=
    fun c v hv => (List.mem_append.mp hv).elim
      (fun h => valBound_grow (hstate.folds v (List.mem_of_mem_take h)) (by omega))
      fun h => htail v (List.mem_of_mem_take h)
  refine ((Ladder.select_records hb₂ (hstack.grow (by omega)) (hrate.grow (by omega)) table someRow someRate
    hpoint).stage hu₂).bind fun point u₃ b₃ hb₃ sb₃ hu₃ ⟨hp, hpl⟩ => ?_
  refine ((Ladder.select_records hb₃ (hstack.grow (by omega)) (hrate.grow (by omega)) table someRow someRate
    fun c => rotateLeft_bound (listBound_grow (hpoint c) sb₃) _).stage hu₃).bind
    fun rotated u₄ b₄ hb₄ sb₄ hu₄ ⟨hr, hrl⟩ => ?_
  refine ((basis b₄ rotated hb₄ (by omega) hr hrl).stage hu₄).bind fun basisAt u₅ b₅ hb₅ sb₅ hu₅ hbasisAt => ?_
  refine (((Replay.listFold state.glued (Val.constant 0) (P := ValBound) hb₅ (constant_bound 0 b₅)
    fun g hg q hq sq acc hacc => ?_).records).stage hu₅).bind fun glued u₆ b₆ hb₆ sb₆ hu₆ hglued => ?_
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hstate.glued g hg
    have grow : s.values.size ≤ q.values.size := by omega
    refine (atPoint_replay hq g point (valBound_grow h₁ grow) (listBound_grow h₂ grow)
      (fun o ho => listBound_grow (h₃ o ho) grow) (listBound_grow h₄ grow) (listBound_grow hp (by omega))
      (by rw [List.length_drop, hpl, h₅])).bind fun v c hc qc hv => add_replay hc acc v (hacc.lift qc) hv
  refine ((add_replay hb₆ basisAt glued (valBound_grow hbasisAt sb₆) hglued).records.stage hu₆).bind
    fun weight u₇ b₇ hb₇ sb₇ hu₇ hweight => ?_
  refine (((multilinearEval_replay hb₇ state.residual tail (listBound_grow hstate.residual.1 (by omega))
    (listBound_grow htail (by omega)) (by rw [hstate.residual.2.1, htl])).withResult
    (multilinear_zero_offsets _ _ hstate.residual.2.2)).records.stage hu₇).bind
    fun m u₈ b₈ hb₈ sb₈ hu₈ ⟨hm, zm⟩ => ?_
  refine (((mul_replay hb₈ weight m (valBound_grow hweight sb₈) hm).withResult
    (mul_offset_zero weight m (.inr zm))).records.stage hu₈).bind fun z u₉ b₉ hb₉ sb₉ hu₉ ⟨hz, zz⟩ => ?_
  exact (assertEq_records hb₉ hz (valBound_grow hclaim (by omega)) (.inl (zz.trans zclaim.symm))).stage hu₉

end VerifierCircuit.Proof
