module

public import VerifierCircuit.Proof.FinishWhirUHeightsSelect
import VerifierCircuit.Proof.FinishWhirUHeightsOpening
import VerifierCircuit.Proof.WalkGateWires

/-! # The entries of a one-hot are read by a scale gate of its selection of constants

`ScaledRead b P i` states that a gate of `b` reads the word `i` as its first operand, that the first word of its second
operand is the cached word of a value other than one, and that its first output limb reaches a word of `P` through the
gates. The product of a value of cells with a constant other than zero and one is such a gate, the `scale` gate.
`OneHot.select` of pairwise distinct nonzero constants multiplies each entry with cells by its constant and sums the
products, so each cell word of an entry whose constant has a first limb other than one has a scale gate whose output
reaches the selection (`OneHot.select_scaledRead`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pins.Front (addProduct build_bind)
attribute [local instance] growthInvariant

/-- A gate of `b` reads the word as its first operand, the first word of its second operand is the cached word of a
value other than one, and its first output limb reaches a word of `P` through the gates of `b`. -/
def ScaledRead (b : Builder) (P : Word → Prop) (i : Word) : Prop :=
  ∃ g ∈ b.circuit.gates, i ∈ g.a.toList ∧ (∃ k : UInt64, k ≠ 1 ∧ b.constants[k]? = some g.b[0]) ∧
    Reaches b P g.d[0]

/-- A scale read moves to a builder that extends the recording, where each word of `P` reaches a word of `Q`. -/
theorem ScaledRead.move {s t : Builder} {P Q : Word → Prop} {i : Word} (h : ScaledRead s P i)
    (g : RecordingGrowth s t) (k : ∀ j, P j → Reaches t Q j) : ScaledRead t Q i :=
  let ⟨x, hx, read, ⟨c, c1, hc⟩, r⟩ := h
  ⟨x, g.gates x hx, read, ⟨c, c1, g.pin c _ hc⟩, r.move g.gates k⟩

/-- A scale read into the cells of `v` is a scale read into the cells of each value that `v` feeds. -/
theorem ScaledRead.feeds {b : Builder} {v w : Val} {i : Word}
    (h : ScaledRead b (fun j => ∃ d ∈ v.cells, j ∈ d.toList) i) (f : Feeds b v w) :
    ScaledRead b (fun j => ∃ d ∈ w.cells, j ∈ d.toList) i :=
  h.move (growthInvariant.refl b) fun j ⟨d, hd, m⟩ => f d hd j m

/-- The limbs of a constant start with the cached word of its first limb. -/
private theorem limbs_cached {s t : Builder} {v : E} {d : Ext} (run : (Val.constant v).limbs.run s = some (d, t)) :
    t.constants[v.c0.lane]? = some d[0] := by
  have eq : Array.toList <$> (Vector.toArray <$> (words v).mapM Word.constant) =
      (words v).toList.mapM Word.constant := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have h := congrArg (fun f => f.run s) eq
  change ((words v).mapM Word.constant).run s = some (d, t) at run
  simp only [StateT.run_map, run, Option.map_eq_map, Option.map_some] at h
  rw [show (words v).toList = v.c0.lane :: [v.c1.lane, v.c2.lane] from rfl, List.mapM_cons] at h
  obtain ⟨i, s₁, first, rest⟩ := build_bind h.symm
  obtain ⟨l, s₂, tail, done⟩ := build_bind rest
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have g : RecordingGrowth s₁ s₂ :=
    (show KeepsPorts _ from keepPorts_list (m := Build) _ fun x => keepPorts_constant x).eq tail
  have d0 : d[0] = i := by
    have := congrArg (·[0]?) e
    simp only [List.getElem?_cons_zero, Array.getElem?_toList, Vector.getElem?_toArray] at this
    simpa using this.symm
  exact d0 ▸ g.pin _ _ (constant_cached first)

/-- One product and sum of a selection at a nonzero constant whose first limb is not one. Each cell word of the entry
has a scale gate whose output reaches the new sum. -/
private theorem product_scaled {s t : Builder} {acc e r : Val} {l : E} {x : Ext}
    (run : (addProduct acc (.constant l, e)).run s = some (r, t)) (hacc : ValBound acc s) (hx : e.cells = some x)
    (l0 : l ≠ 0) (l1 : l.c0.lane ≠ 1) : ∀ i ∈ x.toList, ScaledRead t (fun j => ∃ d ∈ r.cells, j ∈ d.toList) i := by
  unfold addProduct at run
  obtain ⟨m, s₁, mul, add⟩ := build_bind run
  obtain ⟨xc, k⟩ := e
  cases hx
  have one : l ≠ 1 := fun h => l1 (by rw [h]; rfl)
  simp only [Val.mul, Val.constant, Val.scale, l0, one, ↓reduceIte, StateT.run_bind] at mul
  obtain ⟨⟨K, s₂⟩, consts, mul⟩ := Option.bind_eq_some_iff.mp mul
  obtain ⟨⟨d, s₃⟩, g, done⟩ := Option.bind_eq_some_iff.mp mul
  cases done
  have fresh : s.values.size ≤ d[0] := ((limbs_ports _).eq consts).size.trans (gate_first g).ge
  have ne : ∀ a, acc.cells = some a → (⟨some d, k * l⟩ : Val).cells ≠ some a := fun a ha e => by
    cases e
    exact absurd (hacc d ha d[0] (by simp)) (Nat.not_lt.mpr fresh)
  obtain ⟨-, fm, -⟩ := Val.add_feeds ne add
  have G := (KeepsPorts.add _ _).eq add
  intro i hi
  exact ⟨⟨x, K, zeroExt, d⟩, G.gates _ (emitted_raw_gate g), hi,
    ⟨l.c0.lane, l1, G.pin _ _ (((KeepsPorts.gate _ _ _).eq g).pin _ _ (limbs_cached consts))⟩, fm d rfl d[0] (by simp)⟩

/-- The sums of the products of a selection of distinct nonzero constants and of entries allocated at `s₀`. Each cell
word of an entry whose constant has a first limb other than one has a scale gate whose output reaches the last sum. -/
private theorem products_scaled {s₀ : Builder} : ∀ (F : List (Val × Val)) {acc r : Val} {s t : Builder},
    (F.foldlM addProduct acc).run s = some (r, t) → s₀.values.size ≤ s.values.size → ValBound acc s →
    (∀ p ∈ F, p.1.cells = none ∧ p.1.offset ≠ 0 ∧ ValBound p.2 s₀) → (F.map Prod.fst).Nodup →
    (∀ a, acc.cells = some a → s₀.values.size ≤ a[0] ∨ ∀ p ∈ F, p.1 ≠ .constant 1) →
    ∀ p ∈ F, p.1.offset.c0.lane ≠ 1 → ∀ c ∈ p.2.cells, ∀ i ∈ c.toList,
      ScaledRead t (fun j => ∃ d ∈ r.cells, j ∈ d.toList) i
  | [], _, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | (⟨vc, l⟩, e) :: F, acc, r, s, t, run, size, hacc, hF, nd, fresh => by
    rw [List.foldlM_cons] at run
    obtain ⟨acc₁, s₁, step, rest⟩ := build_bind run
    obtain ⟨hv, l0, he⟩ := hF _ List.mem_cons_self
    cases (hv : vc = none)
    have g₁ := (addProduct_ports _ _).eq step
    have g₂ := (show KeepsPorts _ from keepPorts_fold (f := addProduct) F acc₁ fun _ _ => addProduct_ports _ _).eq rest
    obtain ⟨notIn, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨-, -, bound, fresh₁⟩ := constantProduct_step step l0 size hacc he fun a ha =>
      (fresh a ha).imp id fun h one => h _ List.mem_cons_self (by rw [one]; rfl)
    have fresh₂ : ∀ a, acc₁.cells = some a → s₀.values.size ≤ a[0] ∨ ∀ p ∈ F, p.1 ≠ .constant 1 := by
      intro a ha
      rcases fresh₁ a ha with low | same | one
      · exact .inl low
      · exact (fresh a (same ▸ ha)).imp id fun h p hp => h p (.tail _ hp)
      · subst one
        exact .inr fun p hp e' => notIn (List.mem_map.mpr ⟨p, hp, e'⟩)
    have hF' : ∀ p ∈ F, p.1.cells = none ∧ p.1.offset ≠ 0 ∧ ValBound p.2 s₀ := fun p hp => hF p (.tail _ hp)
    intro p hp l1 c hc i hi
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨ra, -⟩ := products_feeds F rest (size.trans g₁.size) bound hF' nd' fresh₂
      exact ((product_scaled step hacc hc l0 l1 i hi).move g₂ fun _ h => .here h).feeds ra
    · exact products_scaled F rest (size.trans g₁.size) bound hF' nd' fresh₂ p hp l1 c hc i hi

/-- A selection of pairwise distinct nonzero constants, two or more, reads each cell word of each entry that is
allocated before it, and whose constant has a first limb other than one, by a scale gate whose output reaches the
selection. -/
theorem OneHot.select_scaledRead {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r, t)) (ho : OneHotBound o s)
    (constants : ∀ v ∈ values, v.cells = none ∧ v.offset ≠ 0) (nd : values.Nodup) (two : 2 ≤ values.length) :
    ∀ p ∈ o.entries.zip values, p.2.offset.c0.lane ≠ 1 → ∀ c ∈ p.1.cells, ∀ i ∈ c.toList,
      ScaledRead t (fun j => ∃ d ∈ r.cells, j ∈ d.toList) i := by
  obtain _ | ⟨first, _ | ⟨second, rest⟩⟩ := values
  · simp at two
  · simp at two
  have differ : ((first :: second :: rest).all fun x => decide (x = first)) = false := by
    have : second ≠ first := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
    simp [this]
  rw [Pins.Front.select_form] at run
  simp only [differ, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, s₁, g, body⟩ := build_bind run
  obtain ⟨len, rfl⟩ := guard_run g
  let pairs := o.entries.zip (first :: second :: rest)
  have fsts : pairs.map Prod.fst = o.entries := List.map_fst_zip (by omega)
  have snds : pairs.map Prod.snd = first :: second :: rest := List.map_snd_zip (by omega)
  have keep : (pairs.map Prod.swap).filter (fun x => decide (x.1 ≠ .constant 0)) = pairs.map Prod.swap :=
    List.filter_eq_self.mpr fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have nz := (constants q.2 (snds ▸ List.mem_map_of_mem hq)).2
      simpa using fun h : q.2 = .constant 0 => nz (by rw [h]; rfl)
  rw [addPairs_fresh pairs [] (by simpa [snds] using nd), pure_bind, List.nil_append, keep] at body
  have hF : ∀ p ∈ pairs.map Prod.swap, p.1.cells = none ∧ p.1.offset ≠ 0 ∧ ValBound p.2 s₁ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(constants q.2 (snds ▸ List.mem_map_of_mem hq)).1, (constants q.2 (snds ▸ List.mem_map_of_mem hq)).2,
      ho q.1 (fsts ▸ List.mem_map_of_mem hq)⟩
  have nd' : ((pairs.map Prod.swap).map Prod.fst).Nodup := by
    rw [List.map_map]; simpa [Function.comp_def, snds] using nd
  intro p hp
  exact products_scaled (s₀ := s₁) _ body le_rfl (fun _ h => (nomatch h)) hF nd' (fun _ h => (nomatch h)) p.swap
    (List.mem_map_of_mem hp)

end VerifierCircuit.Proof
