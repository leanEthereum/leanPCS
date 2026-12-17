-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Semantics.lean` on v5z's graph (`Evm5.Emitted`); the graph-independent lemmas (`go`,
-- `operands`, `findFrom_spec`, `Spec`) are `Implementation`'s.
import Evm5.Program
import Implementation.Semantics

/-!
# What each node of v5z's graph computes

The interpreter's values (`values`) read as elements of a field `F` whose limbs are `F192`'s
(`IsF192`): `val k` is the element node `k`'s value stands for. Node by node (`val_add`,
`val_mul`, `val_frob`, `val_const`): an `add` node is the sum of its operands, a `mul` node their
product, a `frob` node `x^(2^64)`, a `const` node its constant. Then the operations of
`Program.lean` (`look` and the folds `record.rs` does) have the same meaning (`add_spec`,
`mul_spec`, `frob_spec`, `cnst_spec`), and so do its blocks: the `w` chain (`wChain_spec`), the
folds and maps, the inversion by the norm (`inverse_spec`: `x⁻¹`, from `card_eq`), the batch
inversion (`prefixes_spec`, `backInv_spec`) and the cells (`cell_spec`).

Statements about a program `p : Option α` are `Spec p Q`: whatever `p` gives meets `Q`.
-/

set_option linter.unusedSectionVars false

namespace Evm5

open Implementation Evm5.Program Evm5.Emitted

/-! ## The values, node by node -/

/-- **Every node reads only nodes before it.** -/
theorem nodes_wf : ∀ k < nodes.length, ∀ a ∈ operands (nodes.getD k default), a < k := by
  decide +kernel

theorem getD_of_getElem? {k : Nat} {n : Node} (h : nodes[k]? = some n) : nodes.getD k default = n := by
  simp [List.getD_eq_getElem?_getD, h]

section Values

variable (e : Env)

theorem values_eq : values e = go (step e) #[] nodes := rfl

/-- A node's value is the interpreter's step on the values before it. -/
theorem values_getD {k : Nat} {n : Node} (h : nodes[k]? = some n) :
    (values e).getD k 0 = step e (go (step e) #[] (nodes.take k)) n := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [values_eq, go_getD _ _ _ hk, e]

theorem prefix_getD {k a : Nat} {n : Node} (h : nodes[k]? = some n) (ha : a ∈ operands n) :
    (go (step e) #[] (nodes.take k)).getD a 0 = (values e).getD a 0 := by
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
  have hwf := nodes_wf k hk a (by rw [getD_of_getElem? h]; exact ha)
  exact go_getD_prefix _ _ _ _ hwf hk.le

theorem values_add {k a b : Nat} (h : nodes[k]? = some (.add a b)) :
    (values e).getD k 0 = (values e).getD a 0 ^^^ (values e).getD b 0 := by
  rw [values_getD e h]
  simp only [step]
  rw [prefix_getD e h (by simp [operands]), prefix_getD e h (by simp [operands])]

theorem values_mul {k a b : Nat} (h : nodes[k]? = some (.mul a b)) :
    (values e).getD k 0 = mulE ((values e).getD a 0) ((values e).getD b 0) := by
  rw [values_getD e h]
  simp only [step]
  rw [prefix_getD e h (by simp [operands]), prefix_getD e h (by simp [operands])]

theorem values_frob {k a : Nat} (h : nodes[k]? = some (.frob a)) :
    (values e).getD k 0 = frobE ((values e).getD a 0) := by
  rw [values_getD e h]
  simp only [step]
  rw [prefix_getD e h (by simp [operands])]

theorem values_const {k c : Nat} (h : nodes[k]? = some (.const c)) :
    (values e).getD k 0 = c := by
  rw [values_getD e h]
  rfl

theorem values_low {k a : Nat} (h : nodes[k]? = some (.low a)) :
    (values e).getD k 0 = (values e).getD a 0 % B192 := by
  rw [values_getD e h]
  simp only [step]
  rw [prefix_getD e h (by simp [operands])]

theorem values_hash {k st : Nat} {xs : List Nat} (h : nodes[k]? = some (.hash st xs)) :
    (values e).getD k 0 = beNat (e.H (beBytes 32 ((values e).getD st 0) ++
      xs.flatMap fun x => beBytes 32 ((values e).getD x 0))).toList := by
  rw [values_getD e h]
  simp only [step]
  have he : (xs.flatMap fun x => beBytes 32 ((go (step e) #[] (nodes.take k)).getD x 0)) =
      xs.flatMap fun x => beBytes 32 ((values e).getD x 0) :=
    List.flatMap_congr fun x hx => by rw [prefix_getD e h (by simp [operands, hx])]
  rw [prefix_getD e h (by simp [operands]), he]

theorem values_seed {k : Nat} (h : nodes[k]? = some .seed) :
    (values e).getD k 0 =
      beNat (e.H (bytesOf name ++ e.idx ++ (beBytes 32 e.ood).drop 8 ++ e.cd.take 64)).toList := by
  rw [values_getD e h]
  rfl

theorem values_statement {k j : Nat} (h : nodes[k]? = some (.statement j)) :
    (values e).getD k 0 = cdWord e.cd (8 * j) >>> 192 := by
  rw [values_getD e h]
  rfl

theorem values_root {k j : Nat} (h : nodes[k]? = some (.root j)) :
    (values e).getD k 0 = half (cdWord e.cd (64 + 32 * (j / 2))) j := by
  rw [values_getD e h]
  rfl

theorem values_input {k i : Nat} (h : nodes[k]? = some (.input i)) :
    (values e).getD k 0 = cdWord e.cd (128 + 24 * i) >>> 64 := by
  rw [values_getD e h]
  rfl

end Values

/-! ## In the field -/

variable {F : Type} [Field F] [CharP F 2] {limbs : F ≃ Limbs}
variable (limbs) (e : Env)

/-- **The element node `k` stands for.** -/
def val (k : Nat) : F := elem limbs ((values e).getD k 0)

variable {limbs e}

variable (hF : IsF192 limbs)
include hF

theorem val_add {k a b : Nat} (h : nodes[k]? = some (.add a b)) :
    val limbs e k = val limbs e a + val limbs e b := by
  simp only [val, values_add e h, elem_xor hF]

theorem val_mul {k a b : Nat} (h : nodes[k]? = some (.mul a b)) :
    val limbs e k = val limbs e a * val limbs e b := by
  simp only [val, values_mul e h, elem_mulE hF]

theorem val_const {k c : Nat} (h : nodes[k]? = some (.const c)) : val limbs e k = elem limbs c := by
  simp only [val, values_const e h]

omit hF in
theorem val_frob (hfr : FrobOK limbs) {k a : Nat} (h : nodes[k]? = some (.frob a)) :
    val limbs e k = val limbs e a ^ 2 ^ 64 := by
  simp only [val, values_frob e h]
  exact hfr _

/-! ## The operations of `Program.lean` -/

omit hF in
theorem look_spec {n : Node} {k : Nat} (h : look n = some k) : nodes[k]? = some n := by
  simpa using (findFrom_spec h).2

omit hF in
theorem constAt_spec {a c : Nat} (h : constAt a = some c) : nodes[a]? = some (.const c) := by
  unfold constAt at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

theorem cnst_spec (c : Nat) : Spec (cnst c) fun k => val limbs e k = elem limbs c :=
  fun _ h => val_const hF (look_spec h)

theorem constAt_val {a c : Nat} (h : constAt a = some c) : val limbs e a = elem limbs c :=
  val_const hF (constAt_spec h)

theorem add_spec (a b : Nat) :
    Spec (Evm5.Program.add a b) fun k => val limbs e k = val limbs e a + val limbs e b := by
  intro k h
  unfold Evm5.Program.add at h
  rcases hx : constAt a with _ | x <;> rcases hy : constAt b with _ | y <;>
    simp only [hx, hy, reduceCtorEq, ite_false, Option.some.injEq] at h
  · split_ifs at h with hab
    · subst hab; rw [cnst_spec hF _ k h, elem_zero hF, CharTwo.add_self_eq_zero]
    · rw [val_add hF (look_spec h)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
  · split_ifs at h with hy0 hab
    · cases h; rw [constAt_val hF hy, hy0, elem_zero hF, add_zero]
    · subst hab; rw [cnst_spec hF _ k h, elem_zero hF, CharTwo.add_self_eq_zero]
    · rw [val_add hF (look_spec h)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
  · split_ifs at h with hx0 hab
    · cases h; rw [constAt_val hF hx, hx0, elem_zero hF, zero_add]
    · subst hab; rw [cnst_spec hF _ k h, elem_zero hF, CharTwo.add_self_eq_zero]
    · rw [val_add hF (look_spec h)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
  · rw [cnst_spec hF _ k h, constAt_val hF hx, constAt_val hF hy, elem_xor hF]

theorem mul_spec (a b : Nat) :
    Spec (Evm5.Program.mul a b) fun k => val limbs e k = val limbs e a * val limbs e b := by
  intro k h
  unfold Evm5.Program.mul at h
  have hlook : look (.mul (min a b) (max a b)) = some k →
      val limbs e k = val limbs e a * val limbs e b := fun h => by
    rw [val_mul hF (look_spec h)]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  rcases hx : constAt a with _ | x <;> rcases hy : constAt b with _ | y <;>
    simp only [hx, hy, reduceCtorEq, ite_false, false_or, or_false, Option.some.injEq] at h
  · exact hlook h
  · split_ifs at h with hy0 hy1
    · rw [cnst_spec hF _ k h, constAt_val hF hy, hy0, elem_zero hF, mul_zero]
    · cases h; rw [constAt_val hF hy, hy1, elem_one hF, mul_one]
    · exact hlook h
  · split_ifs at h with hx0 hx1
    · rw [cnst_spec hF _ k h, constAt_val hF hx, hx0, elem_zero hF, zero_mul]
    · cases h; rw [constAt_val hF hx, hx1, elem_one hF, one_mul]
    · exact hlook h
  · rw [cnst_spec hF _ k h, constAt_val hF hx, constAt_val hF hy, elem_mulE hF]

theorem frob_spec (hfr : FrobOK limbs) (a : Nat) :
    Spec (Evm5.Program.frob a) fun k => val limbs e k = val limbs e a ^ 2 ^ 64 := by
  intro k h
  unfold Evm5.Program.frob at h
  split at h
  · rename_i x hx
    rw [cnst_spec hF _ k h, constAt_val hF hx, hfr]
  · exact val_frob hfr (look_spec h)

end Evm5
