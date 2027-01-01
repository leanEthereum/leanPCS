module

public import Spec.Pi1.Keccak
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.CharP.Two

/-!
# The packed AND identity at the deployed constants

`project (embed a * embed b) k = a_k ∧ b_k` for `k < 16` (`project_embed_mul`). The product of two embeddings
projects to the AND. `embed` and `project` are `GF(2)`-linear and `K`'s product is bilinear, so the identity is the
`16 · 16 · 16` basis facts `project (e_i e_j) k = [i = j = k]`, a kernel check (`project_unit_mul`). Hence
`decode (embed a * embed b) = embed (a ∧ b)` (`decode_embed_mul`) and the embedding is injective (`embed_inj`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## The folds as sums -/

theorem embed_eq_sum (bits : ℕ → Bool) : embed bits = ∑ i ∈ range 16, if bits i then unit i else 0 := by
  suffices h : ∀ n acc, (List.range n).foldl (fun acc i ↦ if bits i then acc + unit i else acc) acc =
      acc + ∑ i ∈ range n, if bits i then unit i else 0 by
    exact (h 16 0).trans (zero_add _)
  intro n
  induction n with
  | zero => intro acc; simp
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp [add_assoc]

/-- `parity` adds bit by bit. -/
private theorem foldl_xor (f g : ℕ → Bool) : ∀ (n : ℕ) (a b : Bool),
    (List.range n).foldl (fun acc j ↦ acc ^^ (f j ^^ g j)) (a ^^ b) =
      ((List.range n).foldl (fun acc j ↦ acc ^^ f j) a ^^ (List.range n).foldl (fun acc j ↦ acc ^^ g j) b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [List.range_succ, List.foldl_append, foldl_xor f g n a b, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun acc j ↦ acc ^^ f j) a = x
    generalize (List.range n).foldl (fun acc j ↦ acc ^^ g j) b = y
    cases x <;> cases y <;> cases f n <;> cases g n <;> rfl

private theorem foldl_congr (f g : ℕ → Bool) (h : ∀ j < 64, f j = g j) :
    (List.range 64).foldl (fun acc j ↦ acc ^^ f j) false = (List.range 64).foldl (fun acc j ↦ acc ^^ g j) false := by
  refine congrArg (fun l ↦ List.foldl _ false l) rfl |>.trans ?_
  apply List.foldl_ext
  intro acc j hj
  rw [h j (List.mem_range.mp hj)]

/-! ## Linearity -/

theorem embed_xor (a b : ℕ → Bool) : embed (fun i ↦ a i ^^ b i) = embed a + embed b := by
  rw [embed_eq_sum, embed_eq_sum, embed_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases a i <;> cases b i <;> simp [CharTwo.add_self_eq_zero]

theorem embed_congr {a b : ℕ → Bool} (h : ∀ i < 16, a i = b i) : embed a = embed b := by
  rw [embed_eq_sum, embed_eq_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

theorem project_add (x y : K) (k : ℕ) : project (x + y) k = (project x k ^^ project y k) := by
  unfold project parity
  rw [← foldl_xor]
  apply foldl_congr
  intro j _
  show ((x.lane ^^^ y.lane) &&& _).toNat.testBit j = _
  simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
  cases x.lane.toNat.testBit j <;> cases y.lane.toNat.testBit j <;> simp

theorem project_zero (k : ℕ) : project 0 k = false := by
  unfold project
  rw [show (0 : K).lane = 0 from rfl, UInt64.zero_and]
  decide +kernel

/-- Bit `k` of the projection, an additive map to `ZMod 2`. -/
def projectBit (k : ℕ) : K →+ ZMod 2 where
  toFun q := if project q k then 1 else 0
  map_zero' := by rw [project_zero]; rfl
  map_add' x y := by rw [project_add]; cases project x k <;> cases project y k <;> decide

private theorem projectBit_apply (k : ℕ) (q : K) :
    projectBit k q = if project q k then 1 else 0 := rfl

private theorem projectBit_iff (k : ℕ) (q : K) (b : Bool) :
    projectBit k q = (if b then 1 else 0) ↔ project q k = b := by
  show (if project q k then (1 : ZMod 2) else 0) = _ ↔ _
  cases project q k <;> cases b <;> decide

/-! ## The basis facts -/

/-- `parity` as six halving `xor` folds, which the kernel evaluates with its native `Nat` operations. -/
private def parityFold (w : ℕ) : Bool :=
  let w := w ^^^ (w >>> 32); let w := w ^^^ (w >>> 16); let w := w ^^^ (w >>> 8)
  let w := w ^^^ (w >>> 4); let w := w ^^^ (w >>> 2); (w ^^^ (w >>> 1)).testBit 0

/-- The parity of the low `2k` bits is the parity of the low `k` bits of `x ^^^ (x >>> k)`. -/
private theorem foldl_halve (x n k : ℕ) (hn : n = k + k) :
    (List.range n).foldl (fun acc j ↦ acc ^^ x.testBit j) false =
      (List.range k).foldl (fun acc j ↦ acc ^^ (x ^^^ (x >>> k)).testBit j) false := by
  have shift : ∀ (l : List ℕ) (a : Bool), l.foldl (fun acc j ↦ acc ^^ x.testBit (k + j)) a =
      (a ^^ l.foldl (fun acc j ↦ acc ^^ x.testBit (k + j)) false) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons j l ih => intro a; rw [List.foldl_cons, List.foldl_cons, ih, ih (false ^^ _)]; simp
  subst hn
  rw [List.range_add, List.foldl_append, List.foldl_map, shift, ← foldl_xor]
  apply List.foldl_ext
  intro acc j _
  rw [Nat.testBit_xor, Nat.testBit_shiftRight]

private theorem parity_eq (w : UInt64) : parity w = parityFold w.toNat := by
  unfold parity parityFold
  rw [foldl_halve _ 64 32 rfl, foldl_halve _ 32 16 rfl, foldl_halve _ 16 8 rfl, foldl_halve _ 8 4 rfl,
    foldl_halve _ 4 2 rfl, foldl_halve _ 2 1 rfl]
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Bool.false_xor]

/-- **Kernel check** that the `16 · 16` products of the embedded unit vectors project to `[i = j = k]`. -/
theorem project_unit_mul :
    ∀ i < 16, ∀ j < 16, ∀ k < 16, project (unit i * unit j) k = (i == k && j == k) := by
  have h : ∀ i < 16, ∀ j < 16, ∀ k < 16,
      parityFold ((unit i * unit j).lane &&& (LeanVM.Protocol.Verifier.rmfeProject.getD k 0).toUInt64).toNat =
        (i == k && j == k) := by
    decide +kernel
  intro i hi j hj k hk
  rw [project, parity_eq]
  exact h i hi j hj k hk

/-! ## The identity -/

/-- **The packed AND identity.** The product of two embeddings projects to the AND, at the deployed `RMFE_EMBED`
and `RMFE_PROJECT`. -/
theorem project_embed_mul (a b : ℕ → Bool) {k : ℕ} (hk : k < 16) :
    project (embed a * embed b) k = (a k && b k) := by
  rw [← projectBit_iff, embed_eq_sum, embed_eq_sum, Finset.sum_mul_sum, map_sum]
  have hterm : ∀ i ∈ range 16, ∀ j ∈ range 16,
      projectBit k ((if a i then unit i else 0) * if b j then unit j else 0) =
        if i = k ∧ j = k ∧ a k = true ∧ b k = true then 1 else 0 := by
    intro i hi j hj
    rw [show ((if a i then unit i else 0) * if b j then unit j else 0) =
        if a i && b j then unit i * unit j else 0 by cases a i <;> cases b j <;> simp,
      apply_ite (projectBit k), map_zero, projectBit_apply,
      project_unit_mul i (mem_range.mp hi) j (mem_range.mp hj) k hk]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik, hjk]; cases a k <;> cases b k <;> simp
    all_goals simp [hik, hjk]
  rw [Finset.sum_congr rfl fun i hi ↦ map_sum (projectBit k) _ _ |>.trans
    (Finset.sum_congr rfl (hterm i hi))]
  rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hik])
    (fun h ↦ absurd (mem_range.mpr hk) h)]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd (mem_range.mpr hk) h)]
  cases a k <;> cases b k <;> simp

/-- **`D` on a product of two embeddings** is the embedding of the AND. -/
theorem decode_embed_mul (a b : ℕ → Bool) : decode (embed a * embed b) = embed fun i ↦ a i && b i :=
  embed_congr fun _ hk ↦ project_embed_mul a b hk

/-- **The embedding is injective** on the sixteen bits. The AND with all ones reads them back. -/
theorem embed_inj {a b : ℕ → Bool} (h : embed a = embed b) : ∀ i < 16, a i = b i := by
  intro i hi
  have := project_embed_mul a (fun _ ↦ true) hi
  rw [h, project_embed_mul b (fun _ ↦ true) hi] at this
  simpa using this.symm

end Pi1.Proof

end
