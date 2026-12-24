module

public import PcsUse.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.Alg.BadCount
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Common.FieldLaws

/-!
# The ideal opening

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/IdealOpening.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The challenges of an opening whose every draw is fresh, as an experiment with no oracle
(`idealOpening`): the out-of-domain point is the first of `zkAttempts` uniform points with no
coordinate in `K`; the point and the batching challenge are chosen from it, by any rule; the six
fold challenges of level `0` are uniform; the opened positions follow any law.

* `idealOpening_foldInK_le`: a fold challenge is in `K` with probability at most `foldError`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The experiment -/

/-- **The out-of-domain point of the ideal commitment** after `k + 1` attempts, as its
coordinates: the first of `k + 1` uniform points with no coordinate in `K`, the last if each has
one. -/
noncomputable def idealPoint (m : Nat) : Nat → ProbComp (Fin m → E)
  | 0 => $ᵗ (Fin m → E)
  | k + 1 => ($ᵗ (Fin m → E)) >>= fun w ↦
      if ((List.ofFn w).all fun x ↦ !inK x) = true then pure w else idealPoint m k

/-- **The ideal opening** of data of `2^n` words, with the challenges it draws: the
out-of-domain point `z` of the ideal commitment, the point and the batching challenge that
`choose` gives from `z`, six uniform fold challenges of level `0`, and opened positions drawn by
`queries`. -/
noncomputable def idealDraws {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) : ProbComp (Vector E n × List E × Level0Coins) :=
  idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
    ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
      queries >>= fun positions ↦
        pure ((choose (List.ofFn w)).1, List.ofFn w,
          ⟨(choose (List.ofFn w)).2, List.ofFn a, positions⟩)

/-- **Whether the challenges of the ideal opening are in `B`.** -/
noncomputable def idealOpening {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) : ProbComp Prop :=
  (fun y ↦ B y.1 y.2.1 y.2.2) <$> idealDraws choose queries

/-! ## The error terms -/

/-- **A fold challenge of level `0` in `K`**: six uniform challenges, each in `K` with
probability `2^-128`. -/
noncomputable def foldError : ℝ := 6 / 2 ^ 128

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

/-- An event computed after a draw, at most another one plus an event that does not read the
draw, for each value of it, is so after the draw. -/
theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (my : ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← my}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← my}[b] := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g (fun _ ↦ my) (fun b ↦ b) (fun b ↦ b)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simp only [id_map'] at h'
  exact h'.trans (add_le_add le_rfl (prEvent_bind_le mx (fun _ ↦ my) fun _ _ ↦ le_rfl))

/-- An event that does not read a draw is at most as likely after it. -/
theorem prEvent_bind_const_le {α : Type} (mx : ProbComp α) (my : ProbComp Prop) :
    Pr{let b ← mx >>= fun _ ↦ my}[b] ≤ Pr{let b ← my}[b] :=
  prEvent_bind_le mx (fun _ ↦ my) fun _ _ ↦ le_rfl

/-- **The out-of-domain point of the ideal commitment against a uniform point**: an event
computed after it is at most as likely as after a uniform point, times the attempts. -/
theorem prEvent_idealPoint_le (m : Nat) (g : (Fin m → E) → ProbComp Prop) :
    ∀ k : Nat, Pr{let b ← idealPoint m k >>= g}[b] ≤
      (k + 1 : Nat) * Pr{let b ← ($ᵗ (Fin m → E)) >>= g}[b]
  | 0 => by rw [idealPoint, Nat.zero_add, Nat.cast_one, one_mul]
  | k + 1 => by
    have hstep : Pr{let b ← idealPoint m (k + 1) >>= g}[b] ≤
        Pr{let b ← ($ᵗ (Fin m → E)) >>= g}[b] + Pr{let b ← idealPoint m k >>= g}[b] := by
      rw [idealPoint, bind_assoc]
      refine prEvent_bind_le_add _ _ _ _ fun w ↦ ?_
      split_ifs
      · rw [pure_bind]
        exact le_self_add
      · exact le_add_self
    refine hstep.trans ((add_le_add le_rfl (prEvent_idealPoint_le m g k)).trans (le_of_eq ?_))
    push_cast
    ring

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

/-- An event computed after a draw, zero where the draw is outside a set and at most `c` inside it,
is at most the probability of the set times `c`. -/
theorem prEvent_bind_le_mul {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    {c : ℝ≥0∞} (h0 : ∀ a, ¬p a → Pr{let b ← f a}[b] = 0)
    (h1 : ∀ a, p a → Pr{let b ← f a}[b] ≤ c) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] * c := by
  classical
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_eq_tsum_ite mx p, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : p a
  · simp only [ha, ↓reduceIte]
    exact mul_le_mul' le_rfl (h1 a ha)
  · simp only [ha, ↓reduceIte, zero_mul, h0 a ha, mul_zero, le_refl]

/-- **The out-of-domain point of the ideal commitment has a coordinate in `K`** after `k + 1`
attempts with probability at most the product over the attempts: it does only if every attempt's
uniform point does. -/
theorem prEvent_idealPoint_exists_inK_le {m : Nat} (hm : m ≤ 32) :
    ∀ k : Nat, Pr{let w ← idealPoint m k}[∃ i, inK (w i) = true] ≤
      ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1))
  | 0 => by
    rw [idealPoint, zero_add, pow_one]
    refine (prEvent_uniform_exists_inK_le m).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  | k + 1 => by
    have hc : (0 : ℝ) ≤ 32 / 2 ^ 128 := by positivity
    have hu : Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true] ≤
        ENNReal.ofReal (32 / 2 ^ 128) :=
      (prEvent_uniform_exists_inK_le m).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)))
    rw [idealPoint, ← bind_pure_comp, bind_assoc]
    refine (prEvent_bind_le_mul _ _ (fun w ↦ ∃ i, inK (w i) = true)
      (c := ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1))) ?_ ?_).trans ?_
    · intro w hw
      have hall : ∀ i, inK (w i) = false := fun i ↦ by simpa using fun h ↦ hw ⟨i, h⟩
      simp [hall]
    · intro w hw
      have hall : ¬((List.ofFn w).all fun x ↦ !inK x) = true := by
        simpa [List.all_eq_true, List.mem_ofFn'] using hw
      simp only [hall, Bool.false_eq_true, ↓reduceIte]
      simpa only [bind_pure_comp] using prEvent_idealPoint_exists_inK_le hm k
    · calc _ ≤ ENNReal.ofReal (32 / 2 ^ 128) * ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1)) :=
            mul_le_mul' hu le_rfl
        _ = ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1 + 1)) := by
            rw [← ENNReal.ofReal_mul hc, pow_succ' _ (k + 1)]

/-! ## The ideal opening -/

/-- An event of the challenges of the ideal opening, as a computation after its draws. -/
theorem idealOpening_eq {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) :
    idealOpening B choose queries =
      idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
        ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
          queries >>= fun positions ↦
            pure (B (choose (List.ofFn w)).1 (List.ofFn w)
              ⟨(choose (List.ofFn w)).2, List.ofFn a, positions⟩) := by
  simp only [idealOpening, idealDraws, map_bind, map_pure]

/-- **A fold challenge of the ideal opening is in `K`** with probability at most `foldError`. -/
theorem idealOpening_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  rw [idealOpening_eq]
  refine prEvent_bind_le _ _ fun w _ ↦ ?_
  refine (prEvent_bind_mono _ _ (fun a ↦ pure (∃ i, inK (a i) = true)) fun a ↦ ?_).trans ?_
  · refine prEvent_bind_le _ _ fun positions _ ↦ le_of_eq ?_
    exact congrArg (fun P : Prop ↦ prEvent (pure P : ProbComp Prop))
      (propext (by simp [List.mem_ofFn]))
  · rw [bind_pure_comp]
    refine (prEvent_uniform_exists_inK_le Whir.initialFold).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp [foldError, Whir.initialFold]

end LeanPcs.Zk.Masked

end
