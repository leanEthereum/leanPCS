module

public import VerifierCircuit.Proof.SizesURowCountRuns
public import VerifierCircuit.Proof.ComposePinsUSizesInput
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas
import LeanPcs.Field

/-! # The cells of the checks of a group

The check of the place of a block in a group compares a product of candidate powers and a window weight with the power
of the block. Where the power of the block is a constant, the check records only where the product has cells. The
power of a candidate is the constant 1 or new cells, and new cells where a bit of the candidate is a word
(`powerOf_newCells`). The carry selects between a new power and an older one, so the selection has cells
(`mux_cells`). A factor of the window weight has cells where its step is not the constant 1 (`bitMul_cells`), and a
product of values that are the constant 1 or have cells keeps the cells (`oneOrCells_mul`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

/-- A bit of a candidate is the constant zero or a word. -/
def BitVal (b : Val) : Prop := b = .constant 0 ∨ ∃ i, b = Val.ofWord i

/-- The constant 1 or a value with cells. -/
def OneOrCells (v : Val) : Prop := v = .constant 1 ∨ v.cells.isSome

theorem NewCells.mono {n m : Nat} {v : Val} (h : NewCells n v) (le : m ≤ n) : NewCells m v :=
  let ⟨x, hx, nx⟩ := h
  ⟨x, hx, le.trans nx⟩

theorem NewCells.cells {n : Nat} {v : Val} (h : NewCells n v) : v.cells.isSome := by
  obtain ⟨x, hx, -⟩ := h
  simp [hx]

private theorem quiet_le {s t : Builder} (q : Pins.Quiet s t) (hs : s.parent.size = s.values.size) :
    s.values.size ≤ t.values.size := by
  rw [← hs, ← q.values hs]
  exact q.size

/-- A scaling by a constant other than 0 and 1 is a new gate output. -/
theorem scale_newCells {x : Ext} {k l : E} {v : Val} {s t : Builder} (hs : s.parent.size = s.values.size)
    (run : (Val.scale x k l).run s = some (v, t)) (zero : l ≠ 0) (one : l ≠ 1) : NewCells s.values.size v := by
  rcases Pins.Front.scale_run run with ⟨h, -⟩ | ⟨h, -⟩ | ⟨u, r, d, hr, hd, rfl⟩
  · exact absurd h zero
  · exact absurd h one
  · exact ⟨d, rfl, (gate_first hd).symm ▸ quiet_le (Pins.Val.limbs_quiet _ hr hs) hs⟩

/-- A product of two values with cells is a new gate output. -/
theorem mul_cells_new {a b v : Val} {s t : Builder} (hs : s.parent.size = s.values.size)
    (run : (a.mul b).run s = some (v, t)) (ha : a.cells.isSome) (hb : b.cells.isSome) : NewCells s.values.size v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨u, p, q, r, d, qu, hd, rfl⟩ := Pins.Front.mul_run run hx hy hs
  exact ⟨d, rfl, (gate_first hd).symm ▸ quiet_le qu hs⟩

/-- A product of values that are the constant 1 or have cells is the constant 1 or has cells, and it has cells where a
factor has. -/
theorem oneOrCells_mul {a b v : Val} {s t : Builder} (hs : s.parent.size = s.values.size)
    (run : (a.mul b).run s = some (v, t)) (ha : OneOrCells a) (hb : OneOrCells b) :
    OneOrCells v ∧ (a.cells.isSome ∨ b.cells.isSome → v.cells.isSome) := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rcases Pins.mul_none_right run rfl with ⟨-, rfl, -⟩ | ⟨x, hx, -⟩
    · exact ⟨.inl (by simp [Val.constant]), fun h => by simp [Val.constant] at h⟩
    · cases hx
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
    rcases Pins.mul_none_left run rfl with ⟨h, -⟩ | ⟨y', hy', hsc⟩
    · rw [hy] at h; cases h
    · obtain ⟨rfl, -⟩ := Pins.Front.scale_one hsc
      exact ⟨.inr rfl, fun _ => rfl⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
    rcases Pins.mul_none_right run rfl with ⟨h, -⟩ | ⟨x', hx', hsc⟩
    · rw [hx] at h; cases h
    · obtain ⟨rfl, -⟩ := Pins.Front.scale_one hsc
      exact ⟨.inr rfl, fun _ => rfl⟩
  · have c := (mul_cells_new hs run ha hb).cells
    exact ⟨.inr c, fun _ => c⟩

/-- A word times a value that is not the constant 0 has cells, and the product is the constant 0 or has cells. -/
theorem bitMul_cells {i : Word} {a v : Val} {s t : Builder} (hs : s.parent.size = s.values.size)
    (run : ((Val.ofWord i).mul a).run s = some (v, t)) :
    (v = .constant 0 ∨ v.cells.isSome) ∧ (a ≠ .constant 0 → v.cells.isSome) := by
  cases ha : a.cells with
  | some y =>
    have c := (mul_cells_new hs run rfl (by simp [ha])).cells
    exact ⟨.inr c, fun _ => c⟩
  | none =>
    rcases Pins.mul_none_right run ha with ⟨h, -⟩ | ⟨x, hx, hsc⟩
    · cases h
    rcases Pins.Front.scale_run hsc with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨u, r, d, -, -, rfl⟩
    · refine ⟨.inl rfl, fun ne => absurd ?_ ne⟩
      obtain ⟨ac, k⟩ := a
      simp only at ha h
      subst ha h
      rfl
    · exact ⟨.inr rfl, fun _ => rfl⟩
    · exact ⟨.inr rfl, fun _ => rfl⟩

private theorem factor_ne {k : Nat} : gpow (2 ^ k) + 1 ≠ 0 ∧ gpow (2 ^ k) + 1 ≠ 1 :=
  ⟨fun e => Pins.Front.gpow_two_pow_ne_one k (CharTwo.add_eq_zero.mp e),
    fun e => Pins.Front.gpow_ne_zero (2 ^ k) (by simpa using e)⟩

private theorem powerOf_fold {n : Nat} : ∀ (xs : List (Val × Nat)) (acc : Val) {s t : Builder} {v : Val},
    (∀ x ∈ xs, BitVal x.1) → s.parent.size = s.values.size → n ≤ s.values.size →
    (acc = .constant 1 ∨ NewCells n acc) →
    (xs.foldlM (fun (power : Val) ((bit, k) : Val × Nat) => do
      power.mul (← (Val.constant 1).add (← bit.mul (.constant (gpow (2 ^ k) + 1))))) acc).run s = some (v, t) →
    (v = .constant 1 ∨ NewCells n v) ∧ (NewCells n acc ∨ (∃ x ∈ xs, x.1 ≠ .constant 0) → NewCells n v)
  | [], acc, s, t, v, _, _, _, hacc, hr => by
    rw [List.foldlM_nil] at hr
    cases hr
    exact ⟨hacc, fun h => h.elim id fun ⟨_, hx, _⟩ => nomatch hx⟩
  | (bit, k) :: xs, acc, s, t, v, hb, hs, ns, hacc, hr => by
    rw [List.foldlM_cons] at hr
    obtain ⟨p, u, hp, rest⟩ := Pins.Front.build_bind hr
    obtain ⟨m, u₁, hm, hp⟩ := Pins.Front.build_bind hp
    obtain ⟨f, u₂, hf, hp⟩ := Pins.Front.build_bind hp
    have q₁ := Pins.Val.mul_quiet _ _ hm hs
    have hs₁ := q₁.values hs
    have q₂ := Pins.Val.add_quiet _ _ hf hs₁
    have hs₂ := q₂.values hs₁
    have q₃ := Pins.Val.mul_quiet _ _ hp hs₂
    have n₂ : n ≤ u₂.values.size := ns.trans ((quiet_le q₁ hs).trans (quiet_le q₂ hs₁))
    obtain ⟨rfl, -⟩ := Pins.add_none_left hf rfl
    have factor : (⟨m.cells, (Val.constant 1).offset + m.offset⟩ : Val) = .constant 1 ∧ bit = .constant 0 ∨
        NewCells n ⟨m.cells, (Val.constant 1).offset + m.offset⟩ := by
      rcases hb (bit, k) List.mem_cons_self with h | ⟨i, h⟩
      · subst h
        rcases Pins.mul_none_right hm rfl with ⟨-, rfl, -⟩ | ⟨x, hx, -⟩
        · exact .inl ⟨by simp [Val.constant], rfl⟩
        · cases hx
      · subst h
        rcases Pins.mul_none_right hm rfl with ⟨hx, -⟩ | ⟨x, -, hsc⟩
        · cases hx
        · exact .inr ((scale_newCells hs hsc factor_ne.1 factor_ne.2).mono ns)
    have product : (p = .constant 1 ∨ NewCells n p) ∧ (NewCells n acc ∨ bit ≠ .constant 0 → NewCells n p) := by
      rcases factor with ⟨e, hbit⟩ | hf'
      · rw [e] at hp
        rcases Pins.mul_none_right hp rfl with ⟨ha, rfl, -⟩ | ⟨x, hx, hsc⟩
        · obtain rfl : acc = .constant 1 := hacc.resolve_right fun h => absurd h.cells (by simp [ha])
          exact ⟨.inl (by simp [Val.constant]), fun h => h.elim (fun h => absurd h.cells (by simp [Val.constant]))
            fun h => absurd hbit h⟩
        · obtain ⟨rfl, -⟩ := Pins.Front.scale_one hsc
          have hn : NewCells n acc := hacc.resolve_left fun e => by rw [e] at hx; cases hx
          obtain ⟨y, hy, le⟩ := hn
          rw [hx] at hy
          cases hy
          exact ⟨.inr ⟨x, rfl, le⟩, fun _ => ⟨x, rfl, le⟩⟩
      · cases hac : acc.cells with
        | none =>
          obtain rfl : acc = .constant 1 := hacc.resolve_right fun h => absurd h.cells (by simp [hac])
          obtain ⟨y, hy, le⟩ := hf'
          rcases Pins.mul_none_left hp rfl with ⟨h, -⟩ | ⟨y', hy', hsc⟩
          · rw [hy] at h; cases h
          · obtain ⟨rfl, -⟩ := Pins.Front.scale_one hsc
            rw [hy] at hy'
            cases hy'
            exact ⟨.inr ⟨y, rfl, le⟩, fun _ => ⟨y, rfl, le⟩⟩
        | some x =>
          have h := (mul_cells_new hs₂ hp (by simp [hac]) hf'.cells).mono n₂
          exact ⟨.inr h, fun _ => h⟩
    have ih := powerOf_fold xs p (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (q₃.values hs₂)
      (n₂.trans (quiet_le q₃ hs₂)) product.1 rest
    refine ⟨ih.1, fun h => ih.2 ?_⟩
    rcases h with h | ⟨x, hx, ne⟩
    · exact .inl (product.2 (.inl h))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (product.2 (.inr ne))
      · exact .inr ⟨x, hx, ne⟩

/-- The power of candidate bits is the constant 1 or new cells, and new cells where a bit is a word. -/
theorem powerOf_newCells {bits : List Val} (hb : ∀ b ∈ bits, BitVal b) {s t : Builder} {v : Val}
    (hs : s.parent.size = s.values.size) (run : (powerOf bits).run s = some (v, t)) :
    OneOrCells v ∧ ((∃ b ∈ bits, b ≠ .constant 0) → NewCells s.values.size v) := by
  unfold powerOf at run
  obtain ⟨h1, h2⟩ := powerOf_fold bits.zipIdx (.constant 1) (fun x hx => hb _ (List.fst_mem_of_mem_zipIdx hx)) hs
    le_rfl (.inl rfl) run
  refine ⟨h1.imp_right NewCells.cells, fun ⟨b, mb, ne⟩ => h2 (.inr ?_)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
  exact ⟨(bits[i], i), List.mem_iff_getElem?.mpr ⟨i, by simp [hi]⟩, ne⟩

/-- The selection of a carry with cells between new cells and an older power that is the constant 1 or has cells has
cells. -/
theorem mux_cells {carry hP lP m : Val} {n : Nat} {s t : Builder} (hs : s.parent.size = s.values.size)
    (run : (mux carry hP lP).run s = some (m, t)) (hc : carry.cells.isSome) (hh : NewCells n hP)
    (hl : lP = .constant 1 ∨ ∃ y, lP.cells = some y ∧ y[0] < n) (ns : n ≤ s.values.size) : m.cells.isSome := by
  have one : carry ≠ .constant 1 := fun e => by simp [e, Val.constant] at hc
  have zero : carry ≠ .constant 0 := fun e => by simp [e, Val.constant] at hc
  unfold mux at run
  simp only [one, zero, ite_false] at run
  obtain ⟨H, u₁, hH, run⟩ := Pins.Front.build_bind run
  obtain ⟨X, u₂, hX, run⟩ := Pins.Front.build_bind run
  obtain ⟨x, hx, nx⟩ := hh
  have q₁ := Pins.Val.add_quiet _ _ hH hs
  have cells : H.cells.isSome := by
    rcases hl with rfl | ⟨y, hy, ly⟩
    · obtain ⟨rfl, -⟩ := Pins.add_none_right hH rfl
      simp [hx]
    · rcases Pins.Front.add_run hH hx hy with ⟨e, -⟩ | ⟨-, d, -, hd⟩
      · subst e
        exact absurd ly (Nat.not_lt.mpr nx)
      · simp [hd]
  obtain ⟨z, hz, nz⟩ := mul_cells_new (q₁.values hs) hX hc cells
  have n₁ : n ≤ z[0] := (ns.trans (quiet_le q₁ hs)).trans nz
  rcases hl with rfl | ⟨y, hy, ly⟩
  · obtain ⟨rfl, -⟩ := Pins.add_none_right run rfl
    simp [hz]
  · rcases Pins.Front.add_run run hz hy with ⟨e, -⟩ | ⟨-, d, -, hd⟩
    · subst e
      exact absurd ly (Nat.not_lt.mpr n₁)
    · simp [hd]
