module

public import VerifierCircuit.Proof.SizesUAnnouncedFind
public import VerifierCircuit.Proof.SizesUFits
import VerifierCircuit.Proof.SizesUStackReplay
import VerifierCircuit.Proof.SizesURowCountReplay
public import VerifierCircuit.Proof.SizesUAnnouncedPlaceSim

/-! # The honest recording of the announced sizes

From an honest builder at the start of a proof whose scalars hold the memory log, the row counts and the rate of an
admitted class `c` of the range, the size gadget `Universal.readAnnounced` has an honest run. Its one-hots read as the
sizes of `c` and the derived sizes of the layout of `c`, and its bits as the bits of the row counts
(`readAnnouncedU_replay`). A proof that the stock verifier admits within the capacity starts so (`fitsU_replay_sizes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors announcedLayoutAndRate)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Spec.VerifierCircuit.Universal (Range)

/-- The ladder of the counts has an honest run where the stack log, the rate and the lanes read as values and each
stack log and rate of the one-hots has a WHIR ladder. The WHIR part of stage 2 proves it and chooses `Bound` and
`Reads`, the honest mirror of `LadderChecked`. -/
structure LadderReplay (Bound : Universal.Whir.Ladder → Builder → Prop)
    (Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop) : Prop where
  replay : ∀ {s : Builder}, Allocated s → Honest s → ∀ {stack rate lanes : OneHot}, OneHotBound stack s →
    OneHotBound rate s → OneHotBound lanes s → ∀ {k ρ n : Nat}, (∀ w, Agrees w s → OneHotReads w stack k) →
    (∀ w, Agrees w s → OneHotReads w rate ρ) → (∀ w, Agrees w s → OneHotReads w lanes n) →
    (∀ k', stack.low ≤ k' → k' ≤ stack.high → ∀ ρ', rate.low ≤ ρ' → ρ' ≤ rate.high →
      (LeanVM.Parameters.Whir.ladder k' ρ').isSome) →
    HonestBuild s (ladderOf stack rate lanes)
      (fun ladder t => Bound ladder t ∧ ∀ w, Agrees w t → Reads w stack rate lanes ladder)

/-- The layout of the range has the bytecode of the range. -/
theorem layout_bytecode {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    l.bytecode = code := by
  obtain ⟨_, _, _, _, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  unfold LeanVM.Protocol.Verifier.buildLayout at highBuilt
  split at highBuilt
  · contradiction
  · split at highBuilt
    · cases highBuilt
      rfl
    · contradiction

theorem ofCapacity_capacity {code : List K} {capacity : Nat} {r : Range}
    (hr : Range.ofCapacity code capacity = some r) : r.capacity = capacity := by
  unfold Range.ofCapacity at hr
  simp only [guard, bind] at hr
  obtain ⟨_, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h₁
  obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  rfl

/-- The layout of an admitted range has the pull blocks of the tables, the twin of the push fact of
`range_layout_window`. -/
theorem range_layout_pull {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    l.pull.length = (tables.map (·.flushes.pull.length)).sum := by
  obtain ⟨_, -, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨_, _, -, -, -, -, -, rowsLength, heights, -, -, -, blocks⟩ := buildLayout_parts highBuilt
  have pulls := congrArg (·.2.1) blocks
  simp only at pulls
  have lengths : highLayout.tableLogHeights.length ≤ (r.high.tableLogHeights.map (2 ^ ·)).length := by
    rw [heights]; simp
  have groups := congrArg List.length (busBlocks_groups _ _ lengths).2.1
  simp only [List.length_map] at groups
  simp only [pulls, groups, groupSizes, List.length_flatMap, List.length_replicate, List.map_map]
  have heightsLength : highLayout.tableLogHeights.length = tables.length := by
    rw [heights]; simp only [List.length_zipWith, List.length_map] at rowsLength ⊢
    rw [rowsLength]; decide
  have first : ((fun a => a.1) ∘ fun x : LeanVM.Protocol.Verifier.Table × Nat => (x.1.flushes.pull.length, x.2)) =
      (·.flushes.pull.length) ∘ Prod.fst := rfl
  rw [first, ← List.map_map, List.map_fst_zip (by omega)]

/-- The one-hot of `OneHot.new` holds its value argument. -/
theorem new_value {low high value : Nat} {s t : Builder} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) : o.value = value := by
  unfold OneHot.new at run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  obtain ⟨⟨⟩, _, _, run⟩ := run_bind_some run
  cases run
  rfl

/-- The one-hot of `announcedSize` holds its value argument. -/
theorem announcedSize_value {low high value : Nat} {announced : Val} {s t : Builder} {o : OneHot}
    (run : (announcedSize low high value announced).run s = some (o, t)) : o.value = value := by
  unfold announcedSize at run
  obtain ⟨_, _, first, run⟩ := run_bind_some run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  obtain ⟨_, _, _, run⟩ := run_bind_some run
  cases run
  exact new_value first

/-- The row counts of the announced scalars have honest runs whose bits read as the bits of the counts. -/
theorem rows_replay :
    ∀ {heights : List OneHot} {s : Builder} {counts : List Val} {floors ns hs : List Nat},
      Allocated s → Honest s → ListBound counts s → (∀ o ∈ heights, OneHotBound o s) →
      (∀ o ∈ heights, o.high < 64) → (∀ w, Agrees w s → counts.map (eval w) = ns.map eOfNat) →
      (∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs) →
      ns.zipWith (fun n f => max (log2Ceil n) f) floors = hs → counts.length = heights.length →
      heights.length = floors.length →
      HonestBuild s ((counts.zip (heights.zip floors)).mapM fun (count, height, floor) =>
          Universal.rowCount count height floor)
        (fun rows t => (∀ row ∈ rows, ListBound row t) ∧
          ∀ w, Agrees w t → rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) heights ns)
  | [], s, counts, _, ns, _, alloc, h, _, _, _, values, _, _, lc, _ => by
    obtain rfl : counts = [] := List.eq_nil_of_length_eq_zero lc
    obtain rfl : ns = [] := by
      have := congrArg List.length (values _ fun _ _ => rfl)
      simp only [List.map_nil, List.length_nil, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this.symm
    exact HonestBuild.pure alloc h ⟨by simp, fun _ _ => by simp⟩
  | o :: os, s, counts, floors, ns, hs, alloc, h, hc, hh, high, values, reads, classes, lc, lf => by
    obtain ⟨count, counts, rfl⟩ := List.exists_cons_of_length_eq_add_one lc
    obtain ⟨f, floors, rfl⟩ := List.exists_cons_of_length_eq_add_one lf.symm
    obtain ⟨n, ns, rfl⟩ : ∃ n ns', ns = n :: ns' := by
      have := congrArg List.length (values _ fun _ _ => rfl)
      simp only [List.map_cons, List.length_cons, List.length_map] at this
      exact List.exists_cons_of_length_eq_add_one this.symm
    subst classes
    have value (w) (aw : Agrees w s) : eval w count = eOfNat n := (List.cons.inj (values w aw)).1
    have head (w) (aw : Agrees w s) : OneHotReads w o (max (log2Ceil n) f) := by
      cases reads w aw with
      | cons first _ => exact first
    rw [List.zip_cons_cons, List.zip_cons_cons, List.mapM_cons]
    refine (rowCountU_replay alloc h (hc count List.mem_cons_self) (hh o List.mem_cons_self) f value head rfl
      (high o List.mem_cons_self)).bind fun row t ht wt st back ⟨hrow, _, rowBits⟩ => ?_
    refine (rows_replay ht wt (fun x hx => valBound_grow (hc x (List.mem_cons_of_mem _ hx)) st)
      (fun o' ho' => (hh o' (List.mem_cons_of_mem _ ho')).grow st) (fun o' ho' => high o' (List.mem_cons_of_mem _ ho'))
      (fun w aw => (List.cons.inj (values w (back w aw))).2)
      (fun w aw => by cases reads w (back w aw) with | cons _ rest => exact rest) rfl (by simpa using lc)
      (by simpa using lf)).bind fun rows u hu wu tu back' ⟨hrows, rowsBits⟩ =>
        HonestBuild.pure hu wu ⟨fun r hr => ?_, fun w aw => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact listBound_grow hrow tu
      · exact hrows r hr
    · simp [rowBits w (back' w aw), rowsBits w aw]

theorem chooseClass_found {r : Range} {vs : List Val} {code : List K} {tr : Transcript} {s : Builder}
    {c : Shape} (found : (r.find vs code).run s = some (some c, s)) :
    ((chooseClass r vs code).run tr).run s = some ((c, tr), s) := by
  unfold chooseClass
  rw [StateT.run_bind]
  change ((((r.find vs code) >>= fun x => pure (x, tr)) >>= _).run s) = _
  rw [bind_assoc, StateT.run_bind, found]
  rfl

end VerifierCircuit.Proof
