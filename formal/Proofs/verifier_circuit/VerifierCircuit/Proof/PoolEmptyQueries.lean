module

public import VerifierCircuit.Proof.PoolEmptyQueriesWindows
public import VerifierCircuit.Proof.WhirLevelU
import VerifierCircuit.Proof.SizesUBase
import LeanPcs.Field

/-! # The query slots of a level at the recorded values

At the recorded values of the empty proof, each query slot of a level reads as an integer below `2 ^ height` at the
tree height `height` that the one-hot reads, and each slot whose query mask reads zero reads as slot 0
(`queries_values`). A slot selects the window of that height (`slot_value`), and a slot past the count is
`mux mask_j (slot j) slot0` with the mask zero (`slotsOf_value`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

-- `KeptRun` stays folded, so that a term of it is not applied to its implicit arguments.
attribute [local irreducible] KeptRun

/-- Slot `j` reads as window `j` of the height that the one-hot reads, or as zero past the windows. -/
private theorem slot_value {s t : Builder} (ht : Allocated t) (st : Keeps s t) {level : Universal.Whir.Level}
    (hheight : OneHotBound level.height s) {windows : List (List Val)}
    (hw : List.Forall₂ (fun h ws => WindowsAt s h.1 ws) (heightsOf level) windows)
    (heights : level.height.entries.length = level.counts.length) {height : Nat}
    (reads : OneHotReads (hints s) level.height height) (fits : height ≤ 64) (j : Nat) :
    Replay t (level.height.select (windows.map fun ws => ws.getD j (.constant 0))) fun v u => ValBound v u ∧
      ∀ w, Agrees w u → ReadsBelow w height v := by
  obtain ⟨lo, hi, read⟩ := reads
  have lengths : windows.length = level.height.entries.length := by
    rw [← hw.length_eq, heights]
    simp [heightsOf]
  have k : height - level.height.low < windows.length := by omega
  have window := hw.get (by rw [hw.length_eq]; exact k) k
  have depth : ((heightsOf level).get ⟨_, by rw [hw.length_eq]; exact k⟩).1 = height := by
    simp [heightsOf]
    omega
  rw [depth] at window
  have values : ListBound (windows.map fun ws => ws.getD j (.constant 0)) t := fun v hv => by
    obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hv
    rw [List.getD_eq_getElem?_getD]
    cases e : ws[j]? with
    | none => exact constant_bound 0 t
    | some v =>
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hws
      exact valBound_grow ((hw.get (by rw [hw.length_eq]; exact hm) hm).1 _ (List.mem_of_getElem? e)) st.size
  refine (select_kept ht _ _ (hheight.grow st.size) values (by simp [lengths])
    (by simp [← List.length_pos_iff]; omega)).imp fun v u _ tu ⟨hv, value⟩ => ⟨hv, fun w hw => ?_⟩
  have ws : Agrees w s := st.agrees (tu.agrees hw)
  have entries : level.height.entries.map (eval w) =
      indicator (windows.map fun ws => ws.getD j (.constant 0)).length (height - level.height.low) := by
    rw [List.length_map, lengths, ← read]
    exact List.map_congr_left fun e he => eval_agrees (hheight e he) ws
  rw [ReadsBelow, value w hw (by rw [entries, indicator_sum]; simp [k]),
    weighted_indicator w _ _ _ entries (by simpa using k), List.getElem_map, List.getD_eq_getElem?_getD]
  cases e : windows[height - level.height.low][j]? with
  | none => exact ⟨0, Nat.two_pow_pos _, by rw [Option.getD_none, eval_constant]; rfl⟩
  | some v =>
    have mem := List.mem_of_getElem? e
    rw [Option.getD_some, eval_agrees (window.1 v mem) ws]
    exact window.2 fits v mem

/-- The slots read as integers below `2 ^ height`, and a slot whose query mask reads zero reads as slot 0. -/
private theorem slotsOf_value {s : Builder} (hs : Allocated s) {level : Universal.Whir.Level}
    (hheight : OneHotBound level.height s) (hqueries : ListBound level.queries s) {windows : List (List Val)}
    (hw : List.Forall₂ (fun h ws => WindowsAt s h.1 ws) (heightsOf level) windows)
    (heights : level.height.entries.length = level.counts.length) {height count : Nat}
    (reads : OneHotReads (hints s) level.height height)
    (masks : level.queries.map (eval (hints s)) = ones level.queries.length count) (fits : height ≤ 64)
    (nonempty : level.queries ≠ []) :
    Replay s (slotsOf level windows) fun positions b => ListBound positions b ∧
      positions.length = level.queries.length ∧ ∀ w, Agrees w b → (∀ p ∈ positions, ReadsBelow w height p) ∧
        ∀ p ∈ positions.drop count, ∀ q ∈ positions.head?, eval w p = eval w q := by
  unfold slotsOf
  refine (slot_value hs (Keeps.refl s) hheight hw heights reads fits 0).bind
    fun first t ht st ⟨hfirst, firstBelow⟩ => ?_
  refine (Replay.mapM_extends (P := fun (x : Val × Nat) v u => ValBound v u ∧
      ∀ w, Agrees w u → ReadsBelow w height v ∧ (count ≤ x.2 → eval w v = eval w first))
    (fun {_ _ _ _} h e => ⟨h.1.lift e, fun w hw => h.2 w (e.agrees hw)⟩) (level.queries.zipIdx.drop 1) ht
    fun x hx u hu tu => ?_).bind fun rest d hd td hrest => Replay.pure hd ⟨?_, ?_, fun w hw => ⟨?_, ?_⟩⟩
  · obtain ⟨active, j⟩ := x
    obtain ⟨hj, e⟩ := List.mem_zipIdx' (List.mem_of_mem_drop hx)
    have e : active = level.queries[j] := e
    subst e
    have su : Keeps s u := st.keeps.trans tu.keeps
    have hactive : ValBound level.queries[j] s := hqueries _ (List.getElem_mem hj)
    have mask : eval (hints s) level.queries[j] = if j < count then 1 else 0 := by
      have m := List.getElem_of_eq masks (i := j) (by simpa using hj)
      simpa [ones] using m
    dsimp only
    refine (slot_value hu su hheight hw heights reads fits j).bind fun sl v hv uv ⟨hsl, slotBelow⟩ => ?_
    refine (mux_value hv (valBound_grow hactive (su.size.trans uv.size)) hsl ((hfirst.lift tu).lift uv)).imp
      fun m e _ ve ⟨hm, read⟩ => ⟨hm, fun w hw => ?_⟩
    have wv : Agrees w v := ve.agrees hw
    have value : eval w m = if j < count then eval w sl else eval w first := by
      rw [read w hw, eval_agrees hactive (su.agrees (uv.agrees wv)), mask]
      split
      · rw [one_mul, add_assoc, LeanPcs.Field.add_self_E, add_zero]
      · rw [zero_mul, zero_add]
    split at value
    · exact ⟨by rw [ReadsBelow, value]; exact slotBelow w wv, fun h => absurd h (by omega)⟩
    · exact ⟨by rw [ReadsBelow, value]; exact firstBelow w (tu.agrees (uv.agrees wv)), fun _ => value⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hfirst.lift td
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hrest.get (by rw [hrest.length_eq]; exact hm) hm).1
  · have := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons, ← hrest.length_eq, List.length_drop, List.length_zipIdx]
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact firstBelow w (td.agrees hw)
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ((hrest.get (by rw [hrest.length_eq]; exact hm) hm).2 w hw).1
  · intro p hp q hq
    obtain rfl : q = first := (Option.mem_some_iff.mp hq).symm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_drop, List.getElem_cons]
    split
    · rfl
    · have hm : count + i - 1 < rest.length := by simp at hi; omega
      refine ((hrest.get (by rw [hrest.length_eq]; exact hm) hm).2 w hw).2 ?_
      simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_zipIdx]
      omega

/-- At the recorded values each query slot of a level is a window of `height` bits, and each slot whose mask reads
zero has the value of slot 0. -/
theorem queries_values {s : Builder} {t : Transcript} (hs : Allocated s) {first : Val}
    {slot : Universal.Whir.Level} (hlevel : QueriesBound slot s)
    (heights : slot.height.entries.length = slot.counts.length)
    {height count : Nat} (reads : OneHotReads (hints s) slot.height height)
    (masks : slot.queries.map (eval (hints s)) = ones slot.queries.length count)
    (fits : height ≤ 64) (nonempty : slot.queries ≠ []) :
    ∀ {positions : List Val} {u : Transcript} {b : Builder},
      ((Universal.Whir.queries first slot).run t).run s = some ((positions, u), b) →
      Keeps s b ∧ ListBound positions b ∧ positions.length = slot.queries.length ∧
      (∀ p ∈ positions, ∃ x, x < 2 ^ height ∧ eval (hints b) p = eOfNat x) ∧
      ∀ p ∈ positions.drop count, ∀ q ∈ positions.head?, eval (hints b) p = eval (hints b) q := by
  intro positions u b run
  have single : (heightsOf slot).length = 1 → ∀ h ∈ heightsOf slot, h.1 ≤ 64 := by
    intro one h hh
    have length : (heightsOf slot).length = slot.counts.length := by simp [heightsOf]
    have := List.mem_range'_1.mp (List.of_mem_zip hh).1
    have := reads.1
    have := reads.2.1
    omega
  have main : KeptRun s ((Universal.Whir.queries first slot).run t) fun r b => ListBound r.1 b ∧
      r.1.length = slot.queries.length ∧ ∀ w, Agrees w b → (∀ p ∈ r.1, ReadsBelow w height p) ∧
        ∀ p ∈ r.1.drop count, ∀ q ∈ r.1.head?, eval w p = eval w q := by
    rw [queriesU_eq, StateT.run_bind]
    refine (sampleWindows_kept hs first slot single t).bind fun r c sc ⟨hc, hw⟩ => ?_
    have same (xs : List Val) (h : ListBound xs s) : xs.map (eval (hints c)) = xs.map (eval (hints s)) :=
      List.map_congr_left fun v hv => eval_agrees (h v hv) sc.hints
    exact (KeptRun.lift (KeptRun.ofReplay (slotsOf_value hc (hlevel.1.grow sc.size) (listBound_grow hlevel.2.2 sc.size)
      hw heights ⟨reads.1, reads.2.1, by rw [same _ hlevel.1, reads.2.2]⟩ (by rw [same _ hlevel.2.2, masks]) fits
      nonempty))).imp fun _ _ _ h => h.2
  unfold KeptRun at main
  obtain ⟨keeps, bound, length, values⟩ := main run
  exact ⟨keeps, bound, length, (values (hints b) fun _ _ => rfl).1, (values (hints b) fun _ _ => rfl).2⟩

end VerifierCircuit.Proof
