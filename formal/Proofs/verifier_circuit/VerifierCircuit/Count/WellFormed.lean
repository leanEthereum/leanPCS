module

public import VerifierCircuit.Count.Ports
public import VerifierCircuit.Count.ZeroPinsRecorded
public import VerifierCircuit.Proof.ComposeUClosed
import VerifierCircuit.Proof.PoolEmptyLevelPorts
import VerifierCircuit.Proof.AsmUFrontFacts
import Batteries.Control.Lemmas

/-!
# Cell bounds, pins and shuffles of the universal circuit

The compact index preserves the order of used words and sends word zero to cell zero.
The pins of every other cell agree. The check at cell zero is equivalent to agreement of all pins, and it holds
since no nonzero constant is in the copy class of word zero.
Each level adds one shuffle, and the closing of the pool adds one.
-/

@[expose] public section

namespace VerifierCircuit.Count

open Spec.VerifierCircuit
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Statement (Admitted circuit)
open Proof

variable {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {c : Circuit} {e : Universal.PoolEncoding}

private abbrev Index := Array Word × Array UInt64

/-- The index assigns increasing addresses to used words below the cursor. -/
private structure Indexed (u : Array Nat) (n : Nat) (a : Index) : Prop where
  size : a.1.size = u.size
  empty : n = 0 → a.2.size = 0
  zero : a.1[0]! = 0
  bound : ∀ i : Word, a.1[i]! = 0 ∨ a.1[i]! < a.2.size
  used : ∀ i < n, 0 < u[i]! → a.1[i]! < a.2.size
  ordered : ∀ i < n, 0 < u[i]! → ∀ j < i, 0 < u[j]! → a.1[j]! < a.1[i]!

private def insert (u : Array Nat) (v : Array UInt64) (a : Index) (n : Nat) : Index :=
  if u[n]! > 0 then (a.1.set! n a.2.size, a.2.push v[n]!) else a

private theorem Indexed.step {u : Array Nat} {n : Nat} {a : Index}
    (h : Indexed u n a) (hn : n < u.size) (v : Array UInt64) : Indexed u (n+1) (insert u v a n) := by
  unfold insert
  split
  · have ha : n < a.1.size := h.size ▸ hn
    have here : (a.1.set! n a.2.size)[n]! = a.2.size := by simp [Array.set!, ha]
    have other {i : Word} (ne : i ≠ n) : (a.1.set! n a.2.size)[i]! = a.1[i]! := by
      simp [Array.set!, getElem!_def, Ne.symm ne]
    refine ⟨by simp [h.size], by simp, ?_, fun i => ?_, fun i hi hu => ?_, fun i hi hu j hj hv => ?_⟩
    · by_cases eq : 0 = n
      · subst n
        exact here.trans (h.empty rfl)
      · exact (other eq).trans h.zero
    · simp only [Array.size_push]
      by_cases eq : i = n
      · exact .inr (by rw [eq, here]; exact Nat.lt_succ_self _)
      · rw [other eq]
        exact (h.bound i).imp_right Nat.lt_succ_of_lt
    · simp only [Array.size_push]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · rw [here]
        exact Nat.lt_succ_self _
      · rw [other lt.ne]
        exact Nat.lt_succ_of_lt (h.used i lt hu)
    · rw [other (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · rw [here]
        exact h.used j hj hv
      · rw [other lt.ne]
        exact h.ordered i lt hu j hj hv
  · rename_i unused
    have prior (i : Nat) (hi : i < n+1) (hu : 0 < u[i]!) : i < n :=
      (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).resolve_left fun he => unused (he ▸ hu)
    exact ⟨h.size, by simp, h.zero, h.bound, fun i hi hu => h.used i (prior i hi hu) hu,
      fun i hi hu => h.ordered i (prior i hi hu) hu⟩

private theorem fold_indexed (u : Array Nat) (v : Array UInt64) (n : Nat) (hn : n ≤ u.size) :
    Indexed u n ((List.range n).foldl (insert u v) (Array.replicate u.size 0, #[])) := by
  induction n with
  | zero =>
    have rep (i : Word) : (Array.replicate u.size (0 : Word))[i]! = 0 := by
      by_cases hi : i < u.size <;> simp [hi]
    exact ⟨Array.size_replicate, fun _ => rfl, rep 0, fun i => Or.inl (rep i),
      fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (ih (Nat.le_of_succ_le hn)).step hn v

private def compact (u : Array Nat) (v : Array UInt64) : Index := Id.run do
  let mut ix := Array.replicate u.size 0
  let mut w := #[]
  for i in [:u.size] do
    if u[i]! > 0 then
      ix := ix.set! i w.size
      w := w.push v[i]!
  return (ix, w)

private theorem compact_indexed (u : Array Nat) (v : Array UInt64) : Indexed u u.size (compact u v) := by
  have loop := List.forIn_pure_yield_eq_foldl (m := Id) (l := List.range u.size)
    (fun i a => insert u v a i) (Array.replicate u.size 0, #[])
  refine Eq.mpr (congrArg (Indexed u u.size) ?_) (fold_indexed u v _ le_rfl)
  unfold compact
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, ← List.range_eq_range']
  refine Eq.trans ?_ loop
  change forIn (m := Id) (List.range u.size) (Array.replicate u.size 0, #[]) _ = _
  congr 1
  funext i a
  unfold insert
  split <;> rfl

private theorem positive_inside {u : Array Nat} {i : Word} (h : 0 < u[i]!) : i < u.size := by
  by_contra outside
  rw [getElem!_neg u i outside] at h
  exact Nat.lt_irrefl 0 h

private theorem Indexed.unique {u : Array Nat} {a : Index} (h : Indexed u u.size a)
    {i j : Word} (hi : 0 < u[i]!) (hj : 0 < u[j]!) (eq : a.1[i]! = a.1[j]!) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · exact absurd eq (h.ordered j (positive_inside hj) hj i lt hi).ne
  · exact same
  · exact absurd eq.symm (h.ordered i (positive_inside hi) hi j gt hj).ne

private abbrev usage (b : Builder) := uses (prepare b).body b.values.size

private theorem finish_slots (b : Builder) :
    b.finishWithWires.circuit.slots = (prepare b).body.slots.map ((compact (usage b) b.values).1[·]!) :=
  slots_renumber (prepare b).body _

private theorem finish_constant {b : Builder} {q : Word × UInt64} :
    q ∈ b.finishWithWires.circuit.constants ↔
    ∃ i, (i, q.2) ∈ (prepare b).pins ∧ 0 < (usage b)[i]! ∧ (compact (usage b) b.values).1[i]! = q.1 := by
  let ix := (compact (usage b) b.values).1
  let ps := (prepare b).pins.filterMap fun (i, v) => if 0 < (usage b)[i]! then some (ix[i]!, v) else none
  change q ∈ (ps.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))).toArray ↔ _
  rw [List.mem_toArray, List.mem_mergeSort]
  constructor
  swap
  · rintro ⟨i, mem, used, eq⟩
    apply List.mem_filterMap.mpr
    refine ⟨(i,q.2), mem, ?_⟩
    change (if 0 < (usage b)[i]! then some (ix[i]!, q.2) else none) = some q
    rw [ite_eq_left used, show ix[i]! = q.1 from eq]
  intro hq
  obtain ⟨⟨i, v⟩, mem, eq⟩ := List.mem_filterMap.mp hq
  change (if 0 < (usage b)[i]! then some (ix[i]!, v) else none) = some q at eq
  split at eq
  · cases eq
    exact ⟨i, mem, ‹_›, rfl⟩
  · contradiction

private theorem finish_bounds {b : Builder} (hz : 0 < (usage b)[0]!) :
    ∀ i ∈ b.finishWithWires.circuit.slots ++ b.finishWithWires.circuit.constants.toList.map Prod.fst,
      i < b.finishWithWires.circuit.cells := by
  have h := compact_indexed (usage b) b.values
  have pos := Nat.zero_lt_of_lt (h.used 0 (positive_inside hz) hz)
  intro i hi
  rcases List.mem_append.mp hi with slot | pin
  · rw [finish_slots] at slot
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp slot
    exact (h.bound j).elim (fun z => z.symm ▸ pos) id
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp pin
    obtain ⟨j, -, used, eq⟩ := finish_constant.mp (Array.mem_toList_iff.mp hq)
    rw [← eq]
    exact h.used _ (positive_inside used) used

private theorem zero_used {b : Builder} (ready : FinishReady b) (ext : 0 ∈ externalSlots b.circuit) :
    0 < (usage b)[0]! := by
  have bound := Nat.zero_lt_of_lt ready.allocated.base
  rw [usage, uses_eq_count _ bound, List.count_pos_iff]
  have slot : 0 ∈ externalSlots (prepare b).body := by
    rw [external_slots_finish]
    exact List.mem_map.mpr ⟨0, ext, (root_parent ready.downward 0 (ready.allocated.size ▸ bound)).trans
      (Pins.root_zero_word _)⟩
  simp only [externalSlots, Circuit.slots, List.flatMap_nil, List.nil_append, List.mem_append] at slot
  simp only [Circuit.slots, List.mem_append]
  tauto

/-- The constants of cell zero are exactly the cache keys in the copy class of word zero. -/
theorem pin_zero_iff {b : Builder} (ready : FinishReady b) (st : Pins.PinState b)
    (ext : 0 ∈ externalSlots b.circuit) (k : UInt64) :
    (0, k) ∈ b.finishWithWires.circuit.constants ↔ ∃ i, b.constants[k]? = some i ∧ root b.parent i = 0 := by
  have index := compact_indexed (usage b) b.values
  have used := zero_used ready ext
  rw [← class_pin_iff b ready.downward st.cached, finish_constant]
  constructor
  · rintro ⟨i, pin, live, eq⟩
    have hi := index.unique live used (eq.trans index.zero.symm)
    exact hi ▸ pin
  · exact fun pin => ⟨0, pin, used, index.zero⟩

private theorem finish_agree {b : Builder} (ready : FinishReady b) (st : Pins.PinState b) :
    ∀ p ∈ b.finishWithWires.circuit.constants, ∀ q ∈ b.finishWithWires.circuit.constants,
      p.1 = q.1 → p.1 ≠ 0 → p.2 = q.2 := by
  intro p hp q hq same nz
  obtain ⟨i, pi, hi, ei⟩ := finish_constant.mp hp
  obtain ⟨j, qj, hj, ej⟩ := finish_constant.mp hq
  have eq := (compact_indexed (usage b) b.values).unique hi hj (ei.trans (same.trans ej.symm))
  obtain ⟨x, px, rx⟩ := (class_pin_iff b ready.downward st.cached _ _).mp pi
  obtain ⟨y, qy, ry⟩ := (class_pin_iff b ready.downward st.cached _ _).mp qj
  have roots := rx.trans (eq.trans ry.symm)
  have nonzero : root b.parent x ≠ 0 := by
    intro h
    have hi0 := rx.symm.trans h
    rw [hi0] at ei
    exact nz (ei.symm.trans (compact_indexed _ _).zero)
  have sameWord := st.separate _ _ _ _ px qy roots nonzero
  rw [← (ready.allocated.pin _ _ px).2, ← (ready.allocated.pin _ _ qy).2, sameWord]

section Shuffles

attribute [local instance] sameShuffles
open Universal.Merkle Universal.Whir
open Pins.Front (walk_bind lift_run)

private def AddsOne {α : Type} (f : Build α) : Prop :=
  ∀ {s b : Builder} {x}, f.run s = some (x,b) → b.circuit.shuffles.size = s.circuit.shuffles.size + 1

private theorem AddsOne.afterStep {α β : Type} {f : Build α} {g : α → Build β}
    (hf : PortsKept f) (hg : ∀ x, AddsOne (g x)) : AddsOne (f >>= g) := by
  intro s b x run
  obtain ⟨y, _, first, rest⟩ := run_bind run
  rw [hg y rest, show s.circuit.shuffles = _ from KeepsPorts.eq hf first]

private theorem AddsOne.beforeStep {α β : Type} {f : Build α} {g : α → Build β}
    (hf : AddsOne f) (hg : ∀ x, PortsKept (g x)) : AddsOne (f >>= g) := by
  intro s b x run
  obtain ⟨y, a, first, rest⟩ := run_bind run
  have eq : a.circuit.shuffles = b.circuit.shuffles := KeepsPorts.eq (hg y) rest
  rw [← eq, hf first]

private theorem shuffle_one (rows : List (Val × Val)) (dest : List Nat) : AddsOne (shuffle rows dest) := by
  unfold shuffle assignShuffle recordShuffle freeRecord
  dsimp only
  refine AddsOne.afterStep (show PortsKept (get : Build Builder) from ⟨fun h => by cases h; rfl⟩) fun _ => ?_
  refine AddsOne.afterStep ?_ fun _ => AddsOne.beforeStep ?_ fun _ => PortActions.pure _
  · repeat port_step
  refine AddsOne.afterStep ?_ fun _ => AddsOne.afterStep ?_ fun _ => ?_
  · repeat port_step
  · repeat port_step
  intro s b x run
  cases run
  exact Array.size_push _

private theorem close_one (pool : Pool) (sizes : Universal.Merkle.Sizes) : AddsOne (pool.close sizes) := by
  unfold Pool.close
  repeat first
    | with_reducible apply AddsOne.beforeStep (shuffle_one _ _)
    | with_reducible apply AddsOne.afterStep
    | with_reducible apply Pool.unit_ports | with_reducible apply Pool.free_ports
    | with_reducible apply Pool.sink_ports | with_reducible apply Hint.of_ports | port_step

private theorem opening_one (pool : Pool) (tree : Tree) (queries : List Val) (entries : List Entry)
    (rowWords : OneHot) (fold : List Word → Build Val) (hf : ∀ ws, PortsKept (fold ws)) :
    AddsOne (Universal.Merkle.opening pool tree queries entries rowWords fold) := by
  unfold Universal.Merkle.opening
  repeat first
    | with_reducible apply AddsOne.beforeStep (shuffle_one _ _)
    | with_reducible apply AddsOne.afterStep
    | with_reducible apply hf | with_reducible apply leaf_ports | with_reducible apply OneHot.select_ports
    | with_reducible apply prepare_ports | with_reducible apply hashPrefix_ports
    | with_reducible apply assertEqIf_ports | with_reducible apply mux_ports
    | with_reducible apply Pool.give_ports | with_reducible apply Pool.take_ports | port_step

private def AddsOnWalk {α : Type} (n : Nat) (f : Walk α) : Prop :=
  ∀ {s b : Builder} {t u : Transcript} {x}, (f.run t).run s = some ((x,u),b) →
    b.circuit.shuffles.size = s.circuit.shuffles.size + n

private theorem AddsOnWalk.switched {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α}
    (h : AddsOnWalk 1 step) (nonzero : sel ≠ .constant 0) (hm : ∀ a, PortsKept (Mux.mux a sel keep)) :
    AddsOnWalk 1 (Transcript.switched sel keep step) := by
  intro s b t u x run
  by_cases one : sel = .constant 1
  · rw [one, switched_one] at run
    exact h run
  obtain ⟨y, _, c, _, d, read, sponge, select, -⟩ := switched_run one nonzero run
  obtain ⟨_, _, stepRun, -⟩ := readIf_step read
  have a : c.circuit.shuffles = d.circuit.shuffles := KeepsPorts.eq (Mux.sponge_ports ..) sponge
  have z : d.circuit.shuffles = b.circuit.shuffles := KeepsPorts.eq (hm y) select
  rw [← z, ← a, h stepRun]

private theorem rows_one (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) (hf : ∀ ws, PortsKept (fold ws))
    (active : tree.active ≠ .constant 0) : AddsOnWalk 1 (rows openings pool tree queries rowWords fold) := by
  refine AddsOnWalk.switched ?_ active fun a =>
    Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) a _
  intro s b t u x run
  change ((Universal.Merkle.open pool tree queries rowWords fold).run t).run s = _ at run
  unfold Universal.Merkle.open at run
  obtain ⟨⟨es, p⟩, _, a, first, second⟩ := walk_bind run
  have eq : s.circuit.shuffles = a.circuit.shuffles :=
    (entries_effect keepPorts_lift readPaths_ports pool tree queries rowWords.value t).eq first
  rw [eq, opening_one p tree queries es rowWords fold hf (lift_run second).1]

private theorem level_one {ladder : Ladder} (shape : LadderShape ladder)
    (active : ∀ slot ∈ ladder.levels, slot.active ≠ .constant 0)
    (state : FoldState) (pool : Pool) (k : Nat) (hk : k < ladder.levels.length) :
    AddsOnWalk 1 (state.level openings pool ladder k) := by
  intro s b t u x run
  obtain ⟨top, htop, len, -⟩ := shape.top
  rw [level_eq htop (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem (len ▸ hk)), levelWalk_head] at run
  have head : PortsKept (levelHead state ladder.levels[k] (top.folds[k]'(len ▸ hk))) := by
    rw [levelHead_front]
    refine PortActions.bind (levelFront_ports ?_ (fun sel => grindCheckIf_ports sel _) _ _ _) fun f =>
      PortActions.bind (queriesU_ports _ _) fun xs =>
        levelBack_ports _ _ (fun e v => (⟨f.1, f.2.1, f.2.2, xs, e, v⟩ : LevelHead))
    exact fun sel => switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports)
      fun a => Mux.list_ports (fun x y => Mux.val_ports x sel y) a _
  obtain ⟨h, _, a, first, rest⟩ := walk_bind run
  obtain ⟨factors, _, a', weights, afterWeights⟩ := walk_bind rest
  obtain ⟨⟨_, _⟩, v, d, opened, last⟩ := walk_bind afterWeights
  have same : a.circuit.shuffles = a'.circuit.shuffles :=
    (show KeepsPorts _ from levelWeights_ports _ _ _).eq (Pins.Front.lift_run weights).1
  have front : s.circuit.shuffles = a.circuit.shuffles := (head t).eq first
  have back : d.circuit.shuffles = b.circuit.shuffles := (levelEnd_ports _ _ _ _ _ _ _ _ _ _ _ _ _ v).eq last
  rw [front, same, ← back]
  exact rows_one _ _ _ _ _ (rowFold_kept k factors) (active _ (List.getElem_mem hk)) opened

private theorem AddsOnWalk.fold {α : Type} {step : α → Nat → Walk α} (ks : List Nat) (init : α)
    (each : ∀ y k, k ∈ ks → AddsOnWalk 1 (step y k)) :
    AddsOnWalk ks.length (ks.foldlM step init) := by
  induction ks generalizing init with
  | nil =>
    intro s b t u x run
    cases run
    rfl
  | cons k ks ih =>
    intro s b t u x run
    rw [List.foldlM_cons] at run
    obtain ⟨y, _, _, first, rest⟩ := walk_bind run
    have tail := ih y (fun z j m => each z j (List.mem_cons_of_mem _ m)) rest
    rw [tail, each init k List.mem_cons_self first, List.length_cons]
    omega

private theorem whir_shuffles (opening : Universal.Opening) (shape : LadderShape opening.ladder)
    (active : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0)
    (basis : ∀ p, PortsKept (opening.basis p)) :
    AddsOnWalk (opening.ladder.levels.length + 1) (verifyWhir openings opening) := by
  intro s b t u x run
  unfold verifyWhir at run
  obtain ⟨_, _, a, guardRun, rest⟩ := walk_bind run
  obtain ⟨⟨state, pool⟩, v, d, levels, rest⟩ := walk_bind rest
  obtain ⟨_, _, e, last, rest⟩ := walk_bind rest
  obtain ⟨sizes, _, g, plan, rest⟩ := walk_bind rest
  obtain ⟨_, _, _, close, done⟩ := walk_bind rest
  cases done
  have start : s.circuit.shuffles = a.circuit.shuffles := (keepPorts_walkGuard _ t).eq guardRun
  have end₁ : d.circuit.shuffles = e.circuit.shuffles := (lastU_effect _ opening basis v).eq last
  have end₂ : e.circuit.shuffles = g.circuit.shuffles := KeepsPorts.eq (keepPorts_option _) (lift_run plan).1
  have len := AddsOnWalk.fold (step := fun (st : FoldState × Pool) k => st.1.level openings st.2 opening.ladder k)
    (List.range opening.ladder.levels.length) (FoldState.new opening, openings.default)
    (fun st k m => level_one shape active st.1 st.2 k (List.mem_range.mp m)) levels
  rw [close_one pool sizes (lift_run close).1, ← end₂, ← end₁, len, List.length_range, start, Nat.add_assoc]

/-- The circuit has one shuffle per level and one for the pool. -/
theorem shuffles_lt (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    c.shuffles.size < 2 ^ 64 := by
  obtain ⟨r, l, f, o, range, layout, front, opening, rfl⟩ := circuit_recorded ha hc
  have facts := recordedFrontU_facts range layout front
  obtain ⟨ws, _, t, a, pub, seed, walk⟩ := frontU_parts front
  have raw : a.circuit.shuffles = f.builder.circuit.shuffles :=
    (walkU_expose_effect (fun _ => ⟨fun h => by cases h; rfl⟩) l r ws t).eq walk
  have length := whir_shuffles _ facts.shape facts.active (walkU_basis_ports walk) opening
  have finish : ∀ b : Builder, b.finishWithWires.circuit.shuffles.size = b.circuit.shuffles.size := by
    intro b
    simp only [Builder.finishWithWires, Id.run, bind, pure, renumber, Array.size_map]
  rw [finish, length, ← raw, seed_shuffles pub seed, Array.size_empty, Nat.zero_add]
  have := facts.shape.numbers
  omega

end Shuffles

/-- The circuit uses cell zero, and pins agree outside that cell. -/
theorem wiring (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    (∀ i ∈ c.slots ++ c.constants.toList.map Prod.fst, i < c.cells) ∧ (0, 0) ∈ c.constants ∧
    ∀ p ∈ c.constants, ∀ q ∈ c.constants, p.1 = q.1 → p.1 ≠ 0 → p.2 = q.2 := by
  obtain ⟨r, l, f, o, range, layout, front, opening, rfl⟩ := circuit_recorded ha hc
  have ready := recordedU_ready layout front opening
  have st := recordedU_pinState range layout front opening
  have ext := recordedU_zero_external front opening
  refine ⟨finish_bounds (zero_used ready ext), (pin_zero_iff ready st ext 0).mpr ?_, finish_agree ready st⟩
  exact ⟨0, ready.zero, Pins.root_zero_word _⟩

/-- Agreement of the pins reduces to the constants of cell zero. -/
theorem pins_iff (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    (∀ p ∈ c.constants, ∀ q ∈ c.constants, p.1 = q.1 → p.2 = q.2) ↔
      ∀ q ∈ c.constants, q.1 = 0 → q.2 = 0 := by
  obtain ⟨-, base, other⟩ := wiring ha hc
  refine ⟨fun agree q hq h => agree q hq _ base h, ?_⟩
  intro zero p hp q hq same
  by_cases h : p.1 = 0
  · exact (zero p hp h).trans (zero q hq (same.symm.trans h)).symm
  · exact other p hp q hq same h

/-- The constants of cell zero are 0 for each admitted program. -/
theorem zero_of_admitted (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    ∀ q ∈ c.constants, q.1 = 0 → q.2 = 0 := by
  obtain ⟨r, l, f, o, range, layout, front, opening, rfl⟩ := circuit_recorded ha hc
  have ready := recordedU_ready layout front opening
  have st := recordedU_pinState range layout front opening
  have ext := recordedU_zero_external front opening
  rintro ⟨cell, k⟩ hq (h : cell = 0)
  subst h
  obtain ⟨i, pin, z⟩ := (pin_zero_iff ready st ext k).mp hq
  exact recordedU_zero range layout front opening k i pin z

/-- The slot bounds, agreement of pins and the bound on shuffle levels hold for each admitted program. -/
theorem wellFormed (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    (∀ i ∈ c.slots ++ c.constants.toList.map Prod.fst, i < c.cells) ∧
      (∀ p ∈ c.constants, ∀ q ∈ c.constants, p.1 = q.1 → p.2 = q.2) ∧ c.shuffles.size < 2 ^ 64 := by
  exact ⟨(wiring ha hc).1, (pins_iff ha hc).mpr (zero_of_admitted ha hc), shuffles_lt ha hc⟩

end VerifierCircuit.Count

end
