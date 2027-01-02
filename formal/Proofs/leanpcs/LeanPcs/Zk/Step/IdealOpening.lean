module

public import LeanPcs.Zk.Step.BadSplit
public import LeanPcs.Zk.Alg.Conds
public import LeanPcs.Zk.Alg.Count
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Common.FieldLaws

/-!
# The ideal opening

The challenges of an opening whose every draw is fresh, as an experiment with no oracle
(`idealOpening`): at a point the environment chose, the six fold challenges of level `0` are
uniform (`idealDraws`) and the opened positions follow any law.

* Events after draws (`prEvent_bind_le`), and uniform draws by counting: a coordinate in `K`
  (`prEvent_uniform_exists_inK_le`), a conjugate (`prEvent_uniform_conjugate_left_le`).
* `idealOpening_eq`: the ideal opening as its draws in order.
-/

@[expose] public section

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The experiment -/

/-- **The challenges of the ideal opening**: six uniform fold challenges of level `0`, and opened
positions drawn by `queries`. -/
noncomputable def idealDraws (queries : ProbComp (List Nat)) : ProbComp Level0Coins :=
  ($ᵗ (Fin LeanVM.Parameters.Whir.initialFold → E)) >>= fun a ↦
    queries >>= fun positions ↦ pure ⟨List.ofFn a, positions⟩

/-- **Whether the challenges of the ideal opening at the point `p` are in `B`.** -/
noncomputable def idealOpening {n : Nat} (B : Vector E n → Level0Coins → Prop) (p : Vector E n)
    (queries : ProbComp (List Nat)) : ProbComp Prop :=
  (fun c ↦ B p c) <$> idealDraws queries

/-! ## Events after draws -/

/-- A pointwise comparison of events that are computed after a common draw survives the draw. -/
theorem prEvent_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] := by
  have h' := prEvent_bind_mono_of_forall_le mx f g (fun b ↦ b) (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- A bound on an event computed after each possible value of a draw bounds it after the draw. -/
theorem prEvent_bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) : Pr{let b ← mx >>= f}[b] ≤ ε := by
  have h' := prEvent_bind_le_of_forall_le_of_support mx f (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-! ## Uniform draws, by counting -/

/-- **A uniform draw is in a set** with probability at most `b / w`, if the set has at most
`b / w` of the points. -/
theorem prEvent_uniformSample_le {α : Type} [SampleableType α] [Fintype α] (p : α → Prop)
    [DecidablePred p] {b w : Nat} (hw : 0 < w)
    (h : (Finset.univ.filter p).card * w ≤ b * Fintype.card α) :
    Pr{let x ← $ᵗ α}[p x] ≤ ENNReal.ofReal ((b : ℝ) / w) := by
  have hα : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hw' : (w : ℝ≥0∞) ≠ 0 := by exact_mod_cast hw.ne'
  rw [SampleableType.prEvent_uniformSample, ENNReal.ofReal_div_of_pos (by exact_mod_cast hw),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.div_le_iff hα (ENNReal.natCast_ne_top _), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl hw') (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

open Classical in
/-- **One coordinate of a uniform point in few values**: an event that, the other coordinates
fixed, holds for at most `a` values of one coordinate has probability at most `a / |E|`. -/
theorem prEvent_uniform_coord_le {m : Nat} (i : Fin m) (S : (Fin m → E) → Prop) (a : Nat)
    (h : ∀ f, (Finset.univ.filter fun x : E ↦ S (Function.update f i x)).card ≤ a) :
    Pr{let w ← $ᵗ (Fin m → E)}[S w] ≤ ENNReal.ofReal ((a : ℝ) / 2 ^ 192) := by
  have hc := card_filter_update (F := E) (R := Unit) i (fun x : (Fin m → E) × Unit ↦ S x.1) a
    (fun f _ ↦ h f)
  have h2 : (Finset.univ.filter fun x : (Fin m → E) × Unit ↦ S x.1).card =
      (Finset.univ.filter S).card :=
    Finset.card_equiv (Equiv.prodPUnit _) (fun x ↦ by simp)
  rw [h2, Fintype.card_prod, Fintype.card_unit, mul_one, E.card] at hc
  have h3 := prEvent_uniformSample_le S (b := a) (w := 2 ^ 192) (by positivity) hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h3

open Classical in
/-- The elements of `E` in `K` are `2^64`. -/
theorem card_inK_le : (Finset.univ.filter fun x : E ↦ inK x = true).card ≤ 2 ^ 64 := by
  have hsub : (Finset.univ.filter fun x : E ↦ inK x = true) ⊆
      Finset.univ.image (algebraMap K E) := by
    intro x hx
    obtain ⟨a, rfl⟩ := (inK_iff x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, K.card]

open Classical in
/-- An element has at most three conjugates. -/
theorem card_isConjugate_left_le (y : E) :
    (Finset.univ.filter fun x : E ↦ IsConjugate x y).card ≤ 3 := by
  have hsub : (Finset.univ.filter fun x : E ↦ IsConjugate x y) ⊆
      (Finset.univ : Finset (Fin 3)).image fun t : Fin 3 ↦ frob^[(t : Nat)] y := by
    intro x hx
    obtain ⟨t, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin]

open Classical in
/-- An entry of the list of a function's values. -/
theorem getD_ofFn_eq {m : Nat} (f : Fin m → E) (i : Nat) (h : i < m) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **A coordinate of a uniform point is in `K`** with probability at most `m / 2^128`. -/
theorem prEvent_uniform_exists_inK_le (m : Nat) :
    Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true] ≤
      ENNReal.ofReal ((m : ℝ) / 2 ^ 128) := by
  classical
  have h1 : ∀ i : Fin m, Pr{let w ← $ᵗ (Fin m → E)}[inK (w i) = true] ≤
      ENNReal.ofReal (1 / 2 ^ 128) := fun i ↦ by
    refine (prEvent_uniform_coord_le i (fun w ↦ inK (w i) = true) (2 ^ 64) fun f ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal (by norm_num))
    simpa only [Function.update_self] using card_inK_le
  calc Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true]
      = Pr{let w ← $ᵗ (Fin m → E)}[∃ i ∈ (Finset.univ : Finset (Fin m)), inK (w i) = true] :=
        prEvent_congr _ _ _ fun w ↦ by simp
    _ ≤ (Finset.univ : Finset (Fin m)).card * ENNReal.ofReal (1 / 2 ^ 128) :=
        prEvent_exists_finset_le_card_mul _ _ _ fun i _ ↦ h1 i
    _ = ENNReal.ofReal ((m : ℝ) / 2 ^ 128) := by
        rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast m,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        exact congrArg _ (by ring)

/-- **A fold challenge is a conjugate of a given element**, for one of the last five, with
probability at most `15 / |E|`. -/
theorem prEvent_uniform_conjugate_left_le (y : Fin 5 → E) :
    Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 5,
        IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] ≤ ENNReal.ofReal (15 / 2 ^ 192) := by
  classical
  have h1 : ∀ b : Fin 5, Pr{let a ← $ᵗ (Fin 6 → E)}[
      IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] ≤ ENNReal.ofReal (3 / 2 ^ 192) :=
    fun b ↦ by
      have hb : (b : Nat) + 1 < 6 := by omega
      refine (prEvent_uniform_coord_le ⟨b + 1, hb⟩ _ 3 fun f ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
      simp only [getD_ofFn_eq _ _ hb, Function.update_self]
      exact card_isConjugate_left_le (y b)
  calc Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 5, IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)]
      = Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b ∈ (Finset.univ : Finset (Fin 5)),
          IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] :=
        prEvent_congr _ _ _ fun w ↦ by simp
    _ ≤ (Finset.univ : Finset (Fin 5)).card * ENNReal.ofReal (3 / 2 ^ 192) :=
        prEvent_exists_finset_le_card_mul _ _ _ fun b _ ↦ h1 b
    _ = ENNReal.ofReal (15 / 2 ^ 192) := by
        rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast 5,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg 5)]
        exact congrArg _ (by norm_num)

/-! ## The ideal opening -/

/-- An event of the challenges of the ideal opening, as a computation after its draws. -/
theorem idealOpening_eq {n : Nat} (B : Vector E n → Level0Coins → Prop) (p : Vector E n)
    (queries : ProbComp (List Nat)) :
    idealOpening B p queries =
      ($ᵗ (Fin LeanVM.Parameters.Whir.initialFold → E)) >>= fun a ↦
        queries >>= fun positions ↦ pure (B p ⟨List.ofFn a, positions⟩) := by
  simp only [idealOpening, idealDraws, map_bind, map_pure]

end LeanPcs.Zk

end
