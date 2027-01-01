module

public import VerifierCircuit.Proof.FinishWhirUHeightsSelect
public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.FinishDescriptorClasses
import all VerifierCircuit.Proof.FinishWhirUClassesReach
import VerifierCircuit.Proof.FinishPermutation
import VerifierCircuit.Proof.FinishBooleanWires
import Batteries.Control.Lemmas

/-! # The entries of the row one-hot of a leaf are read by new gates that reach a covered class

`ReadBetween s t P i` states that a gate made between the builders `s` and `t` reads the word `i` as an operand, and
its first output limb reaches `P` through the gates of `t`. A read of a leaf sums the entries of its row one-hot after
entry 0 from the top down (`OneHot.mask`). Each sum with cells is the selector of a guarded equality of a leaf word with
zero, whose product the equality joins with the pin of zero. So each cell word of each such entry is read by a gate
made in the read whose output reaches a covered class (`leaf_reads`), where the leaf has a word for each word of a row.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Merkle
open Pins.Front (build_bind)
attribute [local instance] growthInvariant

/-- A gate made between `s` and `t` reads `i` as an operand, and its first output limb reaches a word of `P` through
the gates of `t`. -/
def ReadBetween (s t : Builder) (P : Word → Prop) (i : Word) : Prop :=
  ∃ g ∈ t.circuit.gates, (i ∈ g.a.toList ∨ i ∈ g.b.toList ∨ i ∈ g.c.toList) ∧ s.values.size ≤ g.d[0] ∧
    g.d[0] < t.values.size ∧ Reaches t P g.d[0]

theorem ReadBetween.move {s t u : Builder} {P Q : Word → Prop} {i : Word} (h : ReadBetween s t P i)
    (g : RecordingGrowth t u) (f : ∀ j, P j → Reaches u Q j) : ReadBetween s u Q i :=
  let ⟨G, hG, read, low, high, r⟩ := h
  ⟨G, g.gates _ hG, read, low, high.trans_le g.size, r.move g.gates f⟩

theorem ReadBetween.before {s s' t : Builder} {P : Word → Prop} {i : Word} (h : ReadBetween s t P i)
    (le : s'.values.size ≤ s.values.size) : ReadBetween s' t P i :=
  let ⟨G, hG, read, low, high, r⟩ := h
  ⟨G, hG, read, le.trans low, high, r⟩

/-- A word that a gate reads reaches what the output of the gate reaches. -/
theorem ReadBetween.reaches {s t : Builder} {P : Word → Prop} {i : Word} (h : ReadBetween s t P i) :
    Reaches t P i :=
  let ⟨_, hG, read, _, _, r⟩ := h
  .gate hG r (by simp only [gateSlots, List.mem_append]; tauto)

theorem growth {a b c : Builder} (x : RecordingGrowth a b) (y : RecordingGrowth b c) : RecordingGrowth a c :=
  growthInvariant.trans x y

private theorem gate_read {s t : Builder} {x y z d : Ext} (run : (gate x y z).run s = some (d, t)) {i : Word}
    (hi : i ∈ x.toList ∨ i ∈ y.toList ∨ i ∈ z.toList) : ReadBetween s t (· = d[0]) i :=
  let ⟨fresh, bound, emitted⟩ := gate_out run
  ⟨_, emitted, hi, fresh, bound _ (by simp), .here rfl⟩

/-- The limbs of a value of cells `x` are `x` with the builder kept, or a gate made in the read reads `x`. -/
private theorem limbs_read {s t : Builder} {v : Val} {x z : Ext} (hv : v.cells = some x)
    (run : v.limbs.run s = some (z, t)) : z = x ∧ t = s ∨ ∀ i ∈ x.toList, ReadBetween s t (· = z[0]) i := by
  obtain ⟨cells, k⟩ := v
  cases hv
  by_cases k0 : k = 0
  · simp only [Val.limbs, k0, ↓reduceIte] at run
    cases run
    exact .inl ⟨rfl, rfl⟩
  simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨K, s₁⟩, consts, g⟩ := Option.bind_eq_some_iff.mp run
  exact .inr fun i hi => (gate_read g (.inl hi)).before ((keepPorts_vec _ KeepsPorts.constant).eq consts).size

/-- A product of two values of cells is a value of new cells, and a gate made in the product reads each cell word of
the left factor. -/
private theorem mul_read {s t : Builder} {a b r : Val} {x y : Ext} (ha : a.cells = some x) (hb : b.cells = some y)
    (run : (a.mul b).run s = some (r, t)) :
    ∃ d, r = Val.fromLimbs d ∧ d[0] < t.values.size ∧ ∀ i ∈ x.toList, ReadBetween s t (· = d[0]) i := by
  obtain ⟨xa, k⟩ := a
  obtain ⟨yb, l⟩ := b
  cases ha
  cases hb
  have out {u : Builder} {d : Ext} (g : (gate x y x).run s = some (d, u) ∨ (gate x y y).run s = some (d, u))
      (e : (Val.fromLimbs d, u) = (r, t)) :
      ∃ d, r = Val.fromLimbs d ∧ d[0] < t.values.size ∧ ∀ i ∈ x.toList, ReadBetween s t (· = d[0]) i := by
    cases e
    rcases g with g | g <;>
      exact ⟨d, rfl, (gate_out g).2.1 _ (by simp), fun i hi => gate_read g (.inl hi)⟩
  by_cases c₁ : (k = 0 && l = 1) = true
  · simp only [Val.mul, c₁, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    exact out (.inl g) (Option.some.inj done)
  by_cases c₂ : (k = 1 && l = 0) = true
  · simp only [Val.mul, c₁, c₂, ↓reduceIte] at run
    obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    exact out (.inr g) (Option.some.inj done)
  simp only [Val.mul, c₁, c₂, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨x', s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
  have first := limbs_read rfl lim
  -- Each word of `x` reaches the first limb of `x'`, which the last gate reads.
  have chain {u : Builder} {z w d : Ext} (g : (gate x' z w).run u = some (d, t)) (Gu : RecordingGrowth s₁ u) :
      ∀ i ∈ x.toList, ReadBetween s t (· = d[0]) i := by
    intro i hi
    have last : ∀ j ∈ x'.toList, ReadBetween u t (· = d[0]) j := fun j hj => gate_read g (.inl hj)
    rcases first with ⟨rfl, rfl⟩ | read
    · exact (last i hi).before Gu.size
    · exact (read i hi).move (growth Gu ((KeepsPorts.gate _ _ _).eq g)) fun j e =>
        (last j (e ▸ by simp)).reaches
  by_cases l1 : l = 1
  · simp only [l1, ↓reduceIte] at run
    obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    exact ⟨d, rfl, (gate_out g).2.1 _ (by simp), chain g (growthInvariant.refl _)⟩
  simp only [l1, ↓reduceIte] at run
  obtain ⟨⟨y', s₂⟩, lim', run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  exact ⟨d, rfl, (gate_out g).2.1 _ (by simp), chain g ((limbs_ports _).eq lim')⟩

private theorem ext_list (v : Ext) : v.toList = [v[0], v[1], v[2]] := by
  apply List.ext_getElem (by simp)
  intro n h _
  have : n < 3 := by simpa using h
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp


/-- An equality of the cells `d` with zero puts the first word of `d` into a covered class. -/
private theorem assertZero_covered {s t : Builder} (hs : ForestReady s) {d : Ext} (hd : d[0] < s.values.size)
    (run : ((Val.fromLimbs d).assertEq (.constant 0)).run s = some ((), t)) : CoveredClass t d[0] := by
  change (((words (0 + 0)).mapM Word.constant).run s).bind _ = _ at run
  obtain ⟨⟨rhs, b⟩, constants, tail⟩ := Option.bind_eq_some_iff.mp run
  have g : RecordingGrowth s b := (keepPorts_vec _ KeepsPorts.constant).eq constants
  obtain ⟨k, cache⟩ := (cache_vector _ constants).2 rhs[0] (by simp)
  have hb := g.forest hs
  change ((forIn (d.toList.zip rhs.toList) PUnit.unit fun (x, y) (_ : PUnit) => do
    join x y; pure (ForInStep.yield PUnit.unit)) >>= fun _ => (pure () : Build Unit)).run b = some ((), t) at tail
  rw [ext_list d, ext_list rhs, List.zip_cons_cons, List.forIn_cons] at tail
  simp only [bind_assoc, pure_bind] at tail
  obtain ⟨_, b₂, j, rest⟩ := build_bind tail
  have g₂ : RecordingGrowth b b₂ := growthInvariant.join j
  have g₃ : RecordingGrowth b₂ t := (show KeepsPorts _ from KeepsPorts.bind (keepPorts_for (m := Build) _ _
    fun x _ => by rcases x with ⟨x, y⟩; exact KeepsPorts.bind (KeepsPorts.join x y) fun _ => KeepsPorts.pure _)
    fun _ => KeepsPorts.pure _).eq rest
  have size : b₂.parent.size = b.parent.size := join_size j
  have hx : d[0] < b.parent.size := hb.allocated.size ▸ hd.trans_le g.size
  have hy : rhs[0] < b.parent.size := hb.allocated.size ▸ (hb.allocated.pin _ _ cache).1
  have covered : CoveredClass b₂ d[0] := ⟨size ▸ hx, rhs[0], size ▸ hy, .inr ⟨k, g₂.pin _ _ cache⟩,
    (copies_eq_root _ fun w copies => ((join_iff w hx hy j).mp copies).2).symm⟩
  exact covered.grow (g₂.forest hb) g₃

/-- A guarded equality of a word with zero under a selector of cells `x` reads each word of `x` by a new gate whose
output reaches a covered class. -/
private theorem assertEqIf_read {s t : Builder} (hs : ForestReady s) {sel : Val} {x : Ext} {w : Word}
    (hx : sel.cells = some x) (run : (assertEqIf sel (.ofWord w) (.constant 0)).run s = some ((), t)) :
    ∀ i ∈ x.toList, ReadBetween s t (CoveredClass t) i := by
  have one : sel ≠ .constant 1 := fun e => by rw [e] at hx; cases hx
  have zero : sel ≠ .constant 0 := fun e => by rw [e] at hx; cases hx
  simp only [assertEqIf, one, zero, ↓reduceIte] at run
  obtain ⟨difference, s₁, add, run⟩ := build_bind run
  simp only [Val.add, Val.ofWord, Val.fromLimbs, Val.constant, pure_bind] at add
  cases add
  rw [ite_eq_left (show ({ cells := some #v[w, 0, 0], offset := 0 + 0 } : Val) ≠ .constant 0 by
    simp [Val.constant])] at run
  obtain ⟨v, s₂, value, r₂⟩ := build_bind run
  have Gv : RecordingGrowth s s₂ := (show KeepsPorts _ from keepPorts_valValue _).eq value
  obtain ⟨_, s₃, g, r₃⟩ := build_bind r₂
  obtain ⟨-, rfl⟩ := Pins.Front.guard_run g
  obtain ⟨p, s₄, mul, assert⟩ := build_bind r₃
  obtain ⟨d, rfl, hd, reads⟩ := mul_read hx rfl mul
  have G : RecordingGrowth s s₄ := growth Gv ((KeepsPorts.mul _ _).eq mul)
  have covered := assertZero_covered (G.forest hs) hd assert
  have G' : RecordingGrowth s₄ t := (KeepsPorts.assertEq _ _).eq assert
  exact fun i hi => ((reads i hi).move G' fun j e => .here (e ▸ covered)).before Gv.size

/-- A cell word of a value of the list. -/
def CellWord (A : List Val) (j : Word) : Prop := ∃ a ∈ A, ∃ e ∈ a.cells, j ∈ e.toList

/-- A sum with a value of cells `y` keeps `y` as the cells of a summand or of the sum, or reads `y` by a new gate whose
output is the cells of the sum. -/
private theorem add_read {s t : Builder} {a b r : Val} {y : Ext} (hb : b.cells = some y)
    (run : (a.add b).run s = some (r, t)) :
    a.cells = some y ∨ r.cells = some y ∨ ∀ i ∈ y.toList, ReadBetween s t (CellWord [r]) i := by
  obtain ⟨xa, k⟩ := a
  obtain ⟨yb, l⟩ := b
  cases hb
  cases xa with
  | none =>
    simp only [Val.add] at run
    cases run
    exact .inr (.inl rfl)
  | some x =>
    by_cases e : x = y
    · exact .inl (congrArg some e)
    have xy : (x == y) = false := by simpa using e
    simp only [Val.add, xy, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_map] at run
    obtain ⟨⟨cells, u⟩, h, done⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨d, u'⟩, g, e'⟩ := Option.map_eq_some_iff.mp h
    cases e'
    cases done
    exact .inr (.inr fun i hi => (gate_read g (.inr (.inr hi))).move (growthInvariant.refl _)
      fun j hj => .here ⟨_, List.mem_singleton_self _, d, rfl, by rw [hj]; simp⟩)

/-- The running sums of a list of values keep each cell word of each summand as a cell word of a sum, or read it by a
new gate whose output reaches a cell word of a sum. -/
private theorem sums_reads : ∀ (L : List Val) {acc out : List Val × Val} {s t : Builder},
    (∀ c ∈ acc.2.cells, acc.2 ∈ acc.1) →
    (L.foldlM (fun (x : List Val × Val) (entry : Val) => do
      let above ← x.2.add entry; pure (above :: x.1, above)) acc).run s =
      some (out, t) →
    RecordingGrowth s t ∧ (∃ B, out.1 = B ++ acc.1 ∧ B.length = L.length) ∧
      ∀ x ∈ L, ∀ c ∈ x.cells, ∀ i ∈ c.toList, CellWord out.1 i ∨ ReadBetween s t (CellWord out.1) i
  | [], acc, out, s, t, _, run => by
    simp only [List.foldlM_nil] at run
    cases run
    exact ⟨growthInvariant.refl _, ⟨[], rfl, rfl⟩, fun _ h => nomatch h⟩
  | e :: L, acc, out, s, t, above, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨acc₁, s₁, first, rest⟩ := build_bind run
    obtain ⟨a', s₂, add, done⟩ := build_bind first
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    have G₁ : RecordingGrowth s s₂ := (KeepsPorts.add _ _).eq add
    obtain ⟨G, ⟨B, hB, len⟩, each⟩ := sums_reads L (acc := (a' :: acc.1, a')) (fun _ _ => List.mem_cons_self) rest
    have sub : ∀ j, CellWord (a' :: acc.1) j → CellWord out.1 j := fun j ⟨a, ha, h⟩ =>
      ⟨a, hB ▸ List.mem_append_right _ ha, h⟩
    refine ⟨growth G₁ G, ⟨B ++ [a'], by simp [hB], by simp [len]⟩, fun x hx c hc i hi => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases add_read hc add with old | new | read
      · exact .inl (sub i ⟨acc.2, .tail _ (above _ old), c, old, hi⟩)
      · exact .inl (sub i ⟨a', List.mem_cons_self, c, new, hi⟩)
      · exact .inr ((read i hi).move G fun j ⟨r, hr, d, hd, hj⟩ => .here (sub j ⟨a', List.mem_cons_self, d,
          (List.mem_singleton.mp hr) ▸ hd, hj⟩))
    · exact (each x hx c hc i hi).imp id fun r => r.before G₁.size

/-- The mask of a one-hot is `low` constant ones and the running sums `A` of its entries after entry 0. Each cell word
of such an entry is a cell word of `A`, or a new gate reads it whose output reaches one. -/
private theorem mask_reads {o : OneHot} {s t : Builder} {kept : List Val} (run : o.mask.run s = some (kept, t)) :
    ∃ A, kept = List.replicate o.low (.constant 1) ++ A ∧ A.length = o.entries.length - 1 ∧ RecordingGrowth s t ∧
      ∀ x ∈ o.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, CellWord A i ∨ ReadBetween s t (CellWord A) i := by
  dsimp only [OneHot.mask] at run
  obtain ⟨out, u, fold, done⟩ := build_bind run
  cases done
  obtain ⟨G, ⟨B, hB, len⟩, each⟩ := sums_reads _ (acc := ([], .constant 0)) (fun _ h => nomatch h) fold
  exact ⟨out.1, rfl, by simp [hB, len], G, fun x hx => each x (List.mem_reverse.mpr hx)⟩

/-- Each body run of a loop whose steps extend the recording and yield happens between the start and the end. -/
private theorem forIn_each {α : Type} {f : α → PUnit → Build (ForInStep PUnit)}
    (step : ∀ x u {b r b'}, (f x u).run b = some (r, b') → RecordingGrowth b b' ∧ r = .yield PUnit.unit) :
    ∀ (xs : List α) {s t : Builder}, (forIn xs PUnit.unit f).run s = some (PUnit.unit, t) →
      RecordingGrowth s t ∧ ∀ x ∈ xs, ∃ b₁ b₂, RecordingGrowth s b₁ ∧
        (f x PUnit.unit).run b₁ = some (.yield PUnit.unit, b₂) ∧ RecordingGrowth b₂ t
  | [], s, t, run => by
    simp only [List.forIn_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl⟩ := run
    exact ⟨growthInvariant.refl _, fun _ h => nomatch h⟩
  | x :: xs, s, t, run => by
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨r, b⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨G, rfl⟩ := step x _ first
    change (forIn xs PUnit.unit f).run b = _ at rest
    obtain ⟨G', each⟩ := forIn_each step xs rest
    refine ⟨growth G G', fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | m
    · exact ⟨s, b, growthInvariant.refl _, first, G'⟩
    · obtain ⟨b₁, b₂, g₁, body, g₂⟩ := each y m
      exact ⟨b₁, b₂, growth G g₁, body, g₂⟩

/-- One plus a value of cells `e` has the cells `e` and keeps the builder. -/
private theorem one_add {s t : Builder} {a l : Val} {e : Ext} (he : a.cells = some e)
    (run : ((Val.constant 1).add a).run s = some (l, t)) : l.cells = some e ∧ t = s := by
  obtain ⟨ac, ak⟩ := a
  cases he
  simp only [Val.add, Val.constant] at run
  cases run
  exact ⟨rfl, rfl⟩

/-- Each cell word of each entry after entry 0 of the row one-hot of a leaf is read by a new gate whose output reaches
a covered class, where the leaf has a word for each word of a row. -/
theorem leaf_reads {path : Spec.Verifier.Compile.Opening} {rowWords : OneHot} {leafWords : Nat} {s t : Builder}
    {row : List Word} (hs : ForestReady s) (long : leafWords ≤ path.leaf.length)
    (run : (leaf path rowWords leafWords).run s = some (row, t)) :
    ∀ x ∈ rowWords.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, ReadBetween s t (CoveredClass t) i := by
  dsimp only [leaf] at run
  obtain ⟨_, s₁, g, r₁⟩ := build_bind run
  obtain ⟨fits, rfl⟩ := Pins.Front.guard_run g
  obtain ⟨kept, s₂, mask, r₂⟩ := build_bind r₁
  obtain ⟨A, rfl, len, G₂, reads⟩ := mask_reads mask
  obtain ⟨ws, s₃, hw, r₃⟩ := build_bind r₂
  obtain ⟨_, s₄, loop, done⟩ := build_bind r₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have G₃ : RecordingGrowth s₂ s₃ := (show KeepsPorts _ from keepPorts_list (m := Build) _ fun x => by
    rcases x with ⟨w, j⟩
    by_cases h : j < leafWords - rowWords.high <;> simp only [h, ↓reduceIte] <;>
      first | exact KeepsPorts.constant _ | exact KeepsPorts.free _).eq hw
  have length : ws.length = path.leaf.length := by simpa using mapM_run_length _ _ hw
  have visits := forIn_each ?step _ loop
  case step =>
    intro x u b r b' h
    split at h
    · obtain ⟨l, b₁, add, h⟩ := build_bind h
      obtain ⟨_, b₂, assert, h⟩ := build_bind h
      cases h
      exact ⟨growth ((KeepsPorts.add _ _).eq add) ((show KeepsPorts _ from assertEqIf_ports _ _ _).eq assert), rfl⟩
    · obtain ⟨_, _, f, -⟩ := build_bind h
      simp [StateT.run_failure, Option.failure_eq_none] at f
  obtain ⟨G₄, visits⟩ := visits
  have high : rowWords.high = rowWords.low + rowWords.entries.length - 1 := rfl
  have kept_reads : ∀ a ∈ A, ∀ e ∈ a.cells, ∀ j ∈ e.toList, ReadBetween s₁ s₄ (CoveredClass s₄) j := by
    intro a ha e he j hj
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
    have hk : (List.replicate rowWords.low (Val.constant 1) ++ A)[rowWords.low + p]? = some A[p] := by
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hp
    have hj' : leafWords - 1 - (rowWords.low + p) < ws.length := by omega
    have mem : (ws[leafWords - 1 - (rowWords.low + p)]'hj', leafWords - 1 - (rowWords.low + p)) ∈
        ws.zipIdx.drop (leafWords - rowWords.high) := by
      rw [List.mem_iff_getElem]
      refine ⟨leafWords - 1 - (rowWords.low + p) - (leafWords - rowWords.high), by simp; omega, ?_⟩
      have e : leafWords - rowWords.high + (leafWords - 1 - (rowWords.low + p) - (leafWords - rowWords.high)) =
          leafWords - 1 - (rowWords.low + p) := by omega
      simp only [List.getElem_drop, List.getElem_zipIdx, e, Nat.zero_add]
    obtain ⟨b₁, b₂, g₁, body, g₂⟩ := visits _ mem
    dsimp only at body
    rw [show leafWords - 1 - (leafWords - 1 - (rowWords.low + p)) = rowWords.low + p by omega, hk] at body
    dsimp only at body
    obtain ⟨l, b₃, add, rest⟩ := build_bind body
    obtain ⟨hl, rfl⟩ := one_add he add
    obtain ⟨_, b₄, assert, done⟩ := build_bind rest
    obtain rfl : b₄ = b₂ := (Prod.mk.inj (Option.some.inj done)).2
    have G₁ : RecordingGrowth s₁ b₃ := growth G₂ (growth G₃ g₁)
    have hb₁ := G₁.forest hs
    have Gb : RecordingGrowth b₃ b₄ := (show KeepsPorts _ from assertEqIf_ports _ _ _).eq assert
    exact ((assertEqIf_read hb₁ hl assert j hj).move g₂ fun i h => .here (h.grow (Gb.forest hb₁) g₂)).before
      G₁.size
  intro x hx c hc i hi
  rcases reads x hx c hc i hi with ⟨a, ha, e, he, hj⟩ | r
  · exact kept_reads a ha e he i hj
  · exact r.move (growth G₃ G₄) fun j ⟨a, ha, e, he, hj⟩ => (kept_reads a ha e he j hj).reaches

end VerifierCircuit.Proof
