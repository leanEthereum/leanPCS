module

public import VerifierCircuit.Proof.FinishUReadyWalk
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusTableUWidths

/-! # The facts of the runs of the walk at the Keccak reduction

Each run of `OneHot.new` gives a one-hot with an entry and its top at `high` (`OneHot.new_top`). So each run of
`readAnnounced` gives table one-hots with their tops at the heights of `r.high` (`readAnnouncedU_tops`), and each run of
the table sumcheck gives the point of a table with one coordinate for each value below the top of its one-hot
(`tableSumcheckU_points`). When the Keccak height of `l` is the one of `r.high` and at least four, `KeccakRunsU l r`
holds (`keccakRunsU`). The layout of a range has such a Keccak height (`keccakRunsU_of_layout`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout Table tables opKeccak)
open Spec.VerifierCircuit.Universal (Range Counts)

theorem guardReturns (p : Prop) [Decidable p] : BuildReturns (guard p : Build Unit) (fun _ => p) := by
  constructor; intro s b x run
  by_cases h : p
  · exact h
  · simp [h, Option.failure_eq_none] at run

theorem mapMLength {α β : Type} (f : α → Build β) (xs : List α) :
    BuildReturns (xs.mapM f) (fun ys => ys.length = xs.length) := ⟨fun run => mapM_run_length f xs run⟩

theorem booleansLength (vs : List Bool) : BuildReturns (booleans vs) (fun bs => bs.length = vs.length) := by
  unfold booleans
  exact (mapMLength _ _).bind fun bits h => BuildReturns.skip _ fun _ => BuildReturns.pure (by simp [h])

/-- Each run of `OneHot.new` gives a one-hot with an entry and its top at `high`. -/
theorem OneHot.new_top (low high value : Nat) :
    BuildReturns (OneHot.new low high value) (fun o => 0 < o.entries.length ∧ o.high = high) := by
  unfold OneHot.new
  refine (guardReturns _).bind fun _ g => BuildReturns.skip _ fun _ => (booleansLength _).bind fun bits nb =>
    BuildReturns.bind ⟨fun run => eqKernel_size _ run⟩ fun entries ne => BuildReturns.skip _ fun _ =>
      BuildReturns.pure ?_
  have fits := (log2Ceil_le (high - low + 1) _).mp le_rfl
  simp only [List.length_map, List.length_range] at nb
  rw [nb] at ne
  have len : (entries.take (high - low + 1)).length = high - low + 1 := by
    rw [List.length_take, ne]; omega
  simp only [OneHot.high, len]
  omega

/-- The table one-hots of the range, each with an entry and its top at the height of the table in `r.high`. -/
abbrev TopsOf (r : Range) (heights : List OneHot) : Prop :=
  List.Forall₂ (fun t (o : OneHot) => 0 < o.entries.length ∧ o.high = r.high.tableLogHeights[t]!)
    (List.range tables.length) heights

private theorem buildForall₂ {α β : Type} {f : α → Build β} {R : α → β → Prop} (xs : List α)
    (each : ∀ x, BuildReturns (f x) (R x)) : BuildReturns (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact BuildReturns.pure .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (each x).bind fun _ h => ih.bind fun _ hs => BuildReturns.pure (.cons h hs)

/-- Each run of `readAnnounced` gives table one-hots with an entry and their tops at the heights of `r.high`. -/
theorem readAnnouncedU_tops (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => TopsOf r x.1.heights) := by
  have kept (memory : OneHot) (heights : List OneHot) (rate : OneHot) :
      BuildReturns (Universal.Counts.new memory heights rate l) (fun c => c.heights = heights) := by
    unfold Universal.Counts.new
    exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.pure rfl
  unfold Universal.readAnnounced
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun found => ?_
  split
  rotate_left
  refine WalkReturns.skip _ fun _ => ?_
  all_goals refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun memory => WalkReturns.skip _ fun rate => ?_
  all_goals exact (walkForall₂ _ fun _ => (OneHot.new_top _ _ _).liftWalk).bind fun heights h =>
    WalkReturns.skip _ fun _ => (kept memory heights rate).liftWalk.bind fun _ hx => WalkReturns.pure (hx ▸ h)

private theorem foldMax (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a ∧ ∀ x ∈ xs, x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    have h := ih (max a y)
    refine ⟨(Nat.le_max_left a y).trans h.1, fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact (Nat.le_max_right a x).trans h.1
    · exact h.2 x m

/-- Each run of the table sumcheck gives the point of table `k` with one coordinate for each value below the top of
its one-hot. -/
theorem tableSumcheckU_points (tables : List Table) (counts : Counts) (forms : Array (Array SymForm))
    (fp point : List Val) (target : Val) {k : Nat} (hk : k < tables.length) :
    WalkReturns (Universal.tableSumcheck tables counts forms fp point target)
      fun ev => ∀ o ∈ counts.heights[k]?, 0 < o.entries.length → (ev[k]!).1.length = o.high := by
  unfold Universal.tableSumcheck
  refine (BuildReturns.liftWalk (buildForall₂ (R := fun o m => m.length = o.low + (o.entries.length - 1)) _
    fun o => mask_length o)).bind fun below hbelow => ?_
  refine (BuildReturns.liftWalk (mapMLength _ _)).bind fun active hactive => ?_
  refine WalkReturns.bind ⟨fun run => switchedSumcheck_length _ _ _ run⟩ fun res hres => ?_
  obtain ⟨challenges, claim⟩ := res
  dsimp only at hres ⊢
  refine WalkReturns.skip _ fun _ => ?_
  refine (walkForall₂ (R := fun (p : Table × List Val) (row : TableEvaluations) =>
    row.1.length = (challenges.reverse.zip p.2).length) _ fun p =>
      (BuildReturns.liftWalk (show BuildReturns (Universal.Bus.masked _ _) _ from mapMLength _ _)).bind
        fun pm hpm => WalkReturns.skip _ fun _ => WalkReturns.pure hpm).bind fun rows hrows => ?_
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.pure ?_
  intro o mo pos
  obtain ⟨hko, rfl⟩ := List.getElem?_eq_some_iff.mp mo
  have kb : k < below.length := hbelow.length_eq ▸ hko
  have kz : k < (tables.zip below).length := by simp only [List.length_zip]; omega
  have kr : k < rows.length := hrows.length_eq ▸ kz
  have hb := hbelow.get hko kb
  have hr := hrows.get kz kr
  have top := (foldMax (counts.heights.map OneHot.high) 0).2 _ (List.mem_map_of_mem (List.getElem_mem hko))
  rw [getElem!_pos rows k kr]
  simp only [List.get_eq_getElem, List.getElem_zip, List.length_zip, List.length_reverse] at hb hr ⊢
  simp only [List.length_map, List.length_reverse, List.length_range] at hres hactive
  simp only [OneHot.high] at top ⊢
  omega

/-- The facts of the runs at the Keccak reduction hold when the Keccak height of `l` is at least four and is the one
of `r.high`. -/
theorem keccakRunsU {l : Layout} {r : Range} (four : 4 ≤ l.tableLogHeights[opKeccak]!)
    (top : l.tableLogHeights[opKeccak]! = r.high.tableLogHeights[opKeccak]!) : KeccakRunsU l r where
  four := four
  heights := ⟨fun run o mo => by
    have h := (readAnnouncedU_tops l r).run run
    obtain ⟨hko, rfl⟩ := List.getElem?_eq_some_iff.mp mo
    have e := h.get (h.length_eq ▸ hko) hko
    simp only [List.get_eq_getElem, List.getElem_range] at e
    exact ⟨e.1, e.2.trans top.symm⟩⟩
  points counts forms fp point target :=
    tableSumcheckU_points tables counts forms fp point target (by decide)

/-- The layout of a range has its Keccak height at the one of `r.high`, at least four, so the facts of the runs at the
Keccak reduction hold. -/
theorem keccakRunsU_of_layout {code : List K} {l : Layout} {r : Range} (h : r.layout code = some l) :
    KeccakRunsU l r := by
  unfold Range.layout at h
  by_cases has : r.has r.low = true
  swap
  · simp [has] at h
  cases hlow : r.low.layout code with
  | none => simp [has, hlow] at h
  | some low =>
    by_cases g₁ : low.stackLog ≤ r.capacity ∧ r.capacity ≤ LeanVM.Parameters.Whir.maxLogStack
    swap
    · simp [has, hlow, g₁] at h
    by_cases g₂ : r.high.logInvRate ≤ 4
    swap
    · simp [has, hlow, g₁, g₂] at h
    cases built : LeanVM.Protocol.Verifier.buildLayout code r.high.logMemory (r.high.tableLogHeights.map (2 ^ ·)) with
    | none => simp [has, hlow, g₁, g₂, built] at h
    | some x =>
      simp [has, hlow, g₁, g₂, built] at h
      subst h
      obtain ⟨-, lowLength, ok, -⟩ := fixed_rows_valid hlow
      unfold LeanVM.Protocol.Verifier.buildLayout at built
      split at built <;> try contradiction
      split at built <;> try contradiction
      rename_i accepted
      obtain ⟨-, -, -, -, -, len⟩ := accepted
      cases built
      have kt : opKeccak < tables.length := by decide
      simp only [List.length_map] at len
      have kh : opKeccak < r.high.tableLogHeights.length := len ▸ kt
      have kl : opKeccak < r.low.tableLogHeights.length := lowLength ▸ kt
      have kf : opKeccak < LeanVM.Protocol.Verifier.tableLogFloors.length := ok.length_eq ▸ kl
      have entry : (List.zipWith (fun rows floor => max (log2Ceil rows) floor)
          (r.high.tableLogHeights.map (2 ^ ·)) LeanVM.Protocol.Verifier.tableLogFloors)[opKeccak]! =
          max r.high.tableLogHeights[opKeccak] LeanVM.Protocol.Verifier.tableLogFloors[opKeccak] := by
        rw [getElem!_pos _ _ (by simp only [List.length_zipWith, List.length_map]; omega), List.getElem_zipWith,
          List.getElem_map, log2Ceil_pow]
      have floor := (ok.get kl kf).1
      simp only [List.get_eq_getElem] at floor
      simp only [Range.has, Bool.and_eq_true, List.all_eq_true] at has
      have z : opKeccak < ((r.low.tableLogHeights.zip r.low.tableLogHeights).zip r.high.tableLogHeights).length := by
        simp only [List.length_zip]; omega
      have between := has.2 _ (List.getElem_mem z)
      simp only [List.getElem_zip, decide_eq_true_eq] at between
      have four := (by decide : 4 ≤ LeanVM.Protocol.Verifier.tableLogFloors[opKeccak]!)
      rw [getElem!_pos LeanVM.Protocol.Verifier.tableLogFloors opKeccak kf] at four
      refine keccakRunsU ?_ ?_
      · dsimp only
        rw [entry]; omega
      · dsimp only
        rw [entry, getElem!_pos r.high.tableLogHeights opKeccak kh]; omega

end VerifierCircuit.Proof
