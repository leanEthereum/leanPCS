module

public import VerifierCircuit.Proof.FinishWhirUWeight
public import VerifierCircuit.Proof.StackUBasisReplay
import VerifierCircuit.Proof.ComposePinsFrontRead
import Batteries.Control.Lemmas

/-! # The stacked basis ends with a new gate at fresh points

Each factor `(1 + z_i) + x_i` of `eqEval z x` is the constant 1 or has cells, where each entry of `z` is the constant 0
or has cells below `n` and each coordinate of `x` is `Fresh n`. The factor of an entry of `z` with cells has cells. So
where the first entry of `z` has cells, `eqEval z x` has cells (`eqEval_cells`). A product of two values with cells is a
new gate, so the last term of a dot product whose last scale has cells is new, and so is the sum (`dot_new`). The
stacked basis ends with such a dot product (`stackBasis_new`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pins.Front (build_bind)

private theorem offset_one_ne_zero : (Val.constant 1).offset ≠ 0 := fun h =>
  constant_one_ne_zero (congrArg Val.constant h).symm

/-- A product of two values, each the constant 1 or with cells, one of them with cells, has cells. -/
theorem mul_cells {a r m : Val} {s t : Builder} (run : (a.mul r).run s = some (m, t))
    (ha : a = .constant 1 ∨ a.cells ≠ none) (hr : r = .constant 1 ∨ r.cells ≠ none)
    (one : a.cells ≠ none ∨ r.cells ≠ none) : m.cells ≠ none := by
  rcases mul_cases run with ⟨-, ⟨an, rn | ao⟩ | ⟨rn, ro⟩⟩ | ⟨rn, -, e⟩ | ⟨an, -, e⟩ | ⟨P, e, -⟩
  · exact (one.elim (· an) (· rn)).elim
  · rcases ha with rfl | ha
    · exact absurd ao offset_one_ne_zero
    · exact absurd an ha
  · rcases hr with rfl | hr
    · exact absurd ro offset_one_ne_zero
    · exact absurd rn hr
  · rw [e]; exact one.resolve_right fun h => h rn
  · rw [e]; exact one.resolve_left fun h => h an
  · simp [e]

private theorem add_some {a b v : Val} {s t : Builder} (run : (a.add b).run s = some (v, t))
    (one : a.cells ≠ none ∨ b.cells ≠ none) (ne : a.cells ≠ b.cells) : v.cells ≠ none := by
  rcases add_cases run with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, -⟩ | ⟨_, _, P, -, -, -, e, -⟩
  · rw [e]; exact one.resolve_right fun k => k h
  · rw [e]; exact one.resolve_left fun k => k h
  · exact absurd h ne
  · simp [e]

private theorem add_none {a b v : Val} {s t : Builder} (run : (a.add b).run s = some (v, t))
    (ha : a.cells = none) (hb : b.cells = none) : v.cells = none := by
  rcases add_cases run with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, _, _, h, _⟩
  · rw [e, ha]
  · rw [e, hb]
  · exact e
  · simp [ha] at h

/-- The factor `(1 + z_i) + x_i` of `eqEval` is the constant 1 or has cells, and it has cells where `z_i` has. -/
private theorem factor_cells {n : Nat} {zi xi t₁ f : Val} {s t u : Builder}
    (hz : zi = .constant 0 ∨ ∃ Z, zi.cells = some Z ∧ Z[0] < n) (hx : Fresh n xi)
    (r₁ : ((Val.constant 1).add zi).run s = some (t₁, t)) (r₂ : (t₁.add xi).run t = some (f, u)) :
    (f = .constant 1 ∨ f.cells ≠ none) ∧ (zi.cells ≠ none → f.cells ≠ none) := by
  have e₁ : t₁.cells = zi.cells := by
    rcases add_cases r₁ with ⟨h, e⟩ | ⟨-, e⟩ | ⟨h, e⟩ | ⟨x, -, -, h, -⟩
    · rw [e, h]; rfl
    · exact e
    · rw [e, ← h]; rfl
    · simp [Val.constant] at h
  rcases hz with rfl | ⟨Z, hZ, lt⟩
  · rcases hx with rfl | ⟨-, X, hX, -⟩
    · have cells := add_none r₂ e₁ rfl
      have o₁ := (add_offset _ _).run r₁
      have o₂ := (add_offset _ _).run r₂
      obtain ⟨fc, fo⟩ := f
      simp only at cells o₂
      subst cells o₂
      rw [o₁]
      refine ⟨.inl ?_, fun h => absurd rfl h⟩
      show (⟨none, (1 + 0) + 0⟩ : Val) = ⟨none, 1⟩
      congr 1
    · have h := add_some r₂ (.inr (by simp [hX])) (by simp [e₁, hX, Val.constant])
      exact ⟨.inr h, fun _ => h⟩
  · rcases hx with rfl | ⟨-, X, hX, le⟩
    · have h := add_some r₂ (.inl (by simp [e₁, hZ])) (by simp [e₁, hZ, Val.constant])
      exact ⟨.inr h, fun _ => h⟩
    · have ne : t₁.cells ≠ xi.cells := by
        rw [e₁, hZ, hX]
        exact fun e => Nat.ne_of_lt (lt.trans_le le) (congrArg (·[0]) (Option.some.inj e))
      have h := add_some r₂ (.inl (by simp [e₁, hZ])) ne
      exact ⟨.inr h, fun _ => h⟩

/-- `eqEval z x` has cells where the first entry of `z` has cells, each entry of `z` is the constant 0 or has cells
below `n`, and each coordinate of `x` is `Fresh n`. -/
theorem eqEval_cells {n : Nat} {z x : List Val} (hz : ∀ v ∈ z, v = .constant 0 ∨ ∃ Z, v.cells = some Z ∧ Z[0] < n)
    (head : ∃ v, z.head? = some v ∧ v.cells ≠ none) (hx : ∀ v ∈ x, Fresh n v) :
    BuildReturns (eqEval z x) (·.cells ≠ none) := by
  have step (acc zi xi : Val) (ha : acc = .constant 1 ∨ acc.cells ≠ none)
      (hzi : zi = .constant 0 ∨ ∃ Z, zi.cells = some Z ∧ Z[0] < n) (hxi : Fresh n xi)
      (one : acc.cells ≠ none ∨ zi.cells ≠ none) :
      BuildReturns (do let t₁ ← (Val.constant 1).add zi; let f ← t₁.add xi; acc.mul f) (·.cells ≠ none) := by
    constructor
    intro s b m run
    obtain ⟨t₁, u₁, r₁, run⟩ := build_bind run
    obtain ⟨f, u₂, r₂, run⟩ := build_bind run
    have hf := factor_cells hzi hxi r₁ r₂
    exact mul_cells run ha hf.1 (one.imp_right hf.2)
  obtain ⟨z₀, h₀, c₀⟩ := head
  obtain ⟨zs, rfl⟩ := List.head?_eq_some_iff.mp h₀
  unfold eqEval
  by_cases len : zs.length + 1 = x.length
  · obtain ⟨x₀, xs, rfl⟩ : ∃ x₀ xs, x = x₀ :: xs := by
      cases x with
      | nil => simp at len
      | cons a l => exact ⟨a, l, rfl⟩
    simp only [List.length_cons, len, guard_true, pure_bind, List.zip_cons_cons, List.foldlM_cons]
    refine (step _ z₀ x₀ (.inl rfl) (hz z₀ (by simp)) (hx x₀ (by simp)) (.inr c₀)).bind fun acc h => ?_
    exact BuildReturns.fold h fun p hp acc h => step acc p.1 p.2 (.inr h)
      (hz p.1 (.tail _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1))
      (hx p.2 (.tail _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2)) (.inl h)
  · exact ⟨fun run => by simp [len, StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem eqEval_partial {s : Builder} (hs : Allocated s) {xs ys : List Val} (hx : ListBound xs s)
    (hy : ListBound ys s) : PartialReplay s (eqEval xs ys) ValBound := by
  apply PartialReplay.guard
  intro len
  simpa only [eqEval, len, guard_true, pure_bind] using (eqEval_replay hs xs ys hx hy len).partial

/-- A dot product whose last scale and last value have cells gives the bounded cells of a gate output past the start.
-/
theorem dot_new {c d : Builder} (hc : Allocated c) {scales values : List Val} {a v B : Val}
    (hs : ListBound (scales ++ [a]) c) (hv : ListBound (values ++ [v]) c) (ha : a.cells ≠ none)
    (cells : v.cells ≠ none) (run : (dot (scales ++ [a]) (values ++ [v])).run c = some (B, d)) :
    ∃ X, B.cells = some X ∧ c.values.size ≤ X[0] ∧ Bounded X d := by
  by_cases len : scales.length = values.length
  swap
  · simp [dot, len, StateT.run_failure, Option.failure_eq_none] at run
  simp only [dot, List.length_append, List.length_singleton, len, guard_true, pure_bind, List.zip_append len,
    List.zip_cons_cons, List.zip_nil_left, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure] at run
  obtain ⟨acc, e, pre, run⟩ := build_bind run
  have dotRun : (dot scales values).run c = some (acc, e) := by
    simpa only [dot, len, guard_true, pure_bind] using pre
  obtain ⟨ae, xe, hacc⟩ := (dot_partial hc _ _ (fun x m => hs x (by simp [m])) fun x m => hv x (by simp [m])).run
    dotRun
  obtain ⟨m, e', mr, ar⟩ := build_bind run
  obtain ⟨ae', xe', hm⟩ := (mul_replay ae a v (valBound_grow (hs a (by simp)) xe.size)
    (valBound_grow (hv v (by simp)) xe.size)).partial.run mr
  obtain ⟨-, -, hB⟩ := (add_replay ae' acc m (valBound_grow hacc xe'.size) hm).partial.run ar
  rcases mul_cases mr with ⟨-, ⟨an, -⟩ | ⟨vn, -⟩⟩ | ⟨vn, -⟩ | ⟨an, -⟩ | ⟨P, hP, le, -⟩
  · exact absurd an ha
  · exact absurd vn cells
  · exact absurd vn cells
  · exact absurd an ha
  rcases add_cases ar with ⟨h, -⟩ | ⟨-, e₂⟩ | ⟨h, -⟩ | ⟨_, _, Q, -, -, -, e₂, -, le', -⟩
  · simp [hP] at h
  · exact ⟨P, e₂.trans hP, xe.size.trans le, hB P (e₂.trans hP)⟩
  · exact absurd (hacc P (h.trans hP) P[0] (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by decide))))
      (Nat.not_lt.mpr le)
  · exact ⟨Q, e₂, xe.size.trans (xe'.size.trans le'), hB Q e₂⟩

/-- At each point of fresh coordinates the stacked basis gives the bounded cells of a gate output past the start of
the call, where its last scale and the first entry of its out-of-domain point have cells and each entry of that point
is the constant 0 or has cells. -/
theorem stackBasis_new {b : Builder} {P : Placements} (hP : PlacementsBound P b) {weight : Weight}
    (ring : BasisChecked weight b) {scales : List Val} (hscales : ListBound scales b)
    (last : ∃ a, scales.getLast? = some a ∧ a.cells ≠ none) {claims : List ColumnClaim}
    (hclaims : ∀ c ∈ claims, ListBound c.point b) {z : List Val} (hz : ListBound z b)
    (zero : ∀ v ∈ z, v = .constant 0 ∨ v.cells ≠ none) (head : ∃ v, z.head? = some v ∧ v.cells ≠ none) :
    BasisNew (stackBasis P weight scales claims (eqEval z)) b.values.size := by
  intro q d x B hq hn hx fresh run
  unfold stackBasis Placements.atStack at run
  obtain ⟨shared, c₁, r₁, run⟩ := build_bind run
  obtain ⟨a₁, x₁, hsh⟩ := (atCube_partial hq.allocated (hP.grow hn) 0 hx).run r₁
  have y₁ := x₁.size
  obtain ⟨ab, c₂, r₂, run⟩ := build_bind run
  obtain ⟨a₂, x₂, hab⟩ := (above_partial a₁ (hP.grow (by omega)) _ hsh).run r₂
  have y₂ := x₂.size
  obtain ⟨wv, c₃, r₃, run⟩ := build_bind run
  obtain ⟨a₃, y₃, hwv, -⟩ := (ring c₂ x a₂ (by omega) (listBound_grow hx (by omega))).check r₃
  obtain ⟨first, c₄, r₄, run⟩ := build_bind run
  obtain ⟨a₄, x₄, hfirst⟩ := (mul_replay a₃ ab wv (valBound_grow hab y₃) hwv).partial.run r₄
  have y₄ := x₄.size
  obtain ⟨ws, c₅, r₅, run⟩ := build_bind run
  obtain ⟨a₅, x₅, hws⟩ := (onStack_partial a₄ (hP.grow (by omega))
    (fun c m => listBound_grow (hclaims c m) (by omega)) (hsh.grow (by omega))).run r₅
  have y₅ := x₅.size
  obtain ⟨o, c₆, r₆, run⟩ := build_bind run
  obtain ⟨a₆, x₆, ho⟩ := (eqEval_partial a₅ (listBound_grow hz (by omega)) (listBound_grow hx (by omega))).run r₆
  have y₆ := x₆.size
  have below : ∀ v ∈ z, v = .constant 0 ∨ ∃ Z, v.cells = some Z ∧ Z[0] < b.values.size := fun v m =>
    (zero v m).imp_right fun h =>
      let ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.mp h
      ⟨Z, hZ, hz v m Z hZ Z[0] (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by decide)))⟩
  have cells := (eqEval_cells below head fresh).run r₆
  have values : ListBound ([first] ++ ws ++ [o]) c₆ := by
    intro v m
    simp only [List.mem_append, List.mem_singleton] at m
    rcases m with (rfl | m) | rfl
    exacts [valBound_grow hfirst (by omega), valBound_grow (hws v m) y₆, ho]
  obtain ⟨a, ha, ca⟩ := last
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨X, hX, le, bX⟩ := dot_new a₆ (listBound_grow hscales (by omega)) values ca cells run
  exact ⟨X, hX, by omega, bX⟩

end VerifierCircuit.Proof
