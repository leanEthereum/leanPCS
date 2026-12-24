-- The operations' specifications are ported from b928045d:formal/legacy/Evm5/Evm5/{Semantics,Blocks}.lean (this
-- repository; MIT OR Apache-2.0, see AGENTS.md), made generic in the graph; `mul_conj` is leanVM `3f48028f`'s
-- (`formal/Proofs/common/Common/FieldLaws.lean`, private there; MIT OR Apache-2.0).
module

public import Base.Evm.Look
public import Base.Evm.Eval
public import Common.FieldLaws
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.ReduceModChar

/-!
# What a replay's nodes hold

A replay (`Base.Evm.Look`) is a program `p : Option α` over a graph's node indices; `Holds p Q`: whatever `p`
gives meets `Q`. Its operations mean what the verifier's do (`V g data k`, the element node `k` stands for): a sum
(`add_spec`), a product (`mul_spec`), a constant (`cnst_spec`), the inversion by the norm (`inverseWith_spec`, given a
Frobenius), every result a value node (`isWord`). A sum and a product mean the same of any nodes (`add_val`,
`mul_val`).
-/

@[expose] public section

namespace Base.Evm

open Spec Spec.Evm LeanVM.Parameters

/-! ## Statements about a program -/

/-- **Whatever `p` gives meets `Q`.** -/
def Holds {α : Type} (p : Option α) (Q : α → Prop) : Prop := ∀ a, p = some a → Q a

namespace Holds

variable {α β : Type} {Q R : α → Prop}

theorem some {a : α} (h : Q a) : Holds (Option.some a) Q := fun _ e ↦ by cases e; exact h

theorem pure {a : α} (h : Q a) : Holds (Pure.pure a : Option α) Q := some h

theorem none : Holds (Option.none : Option α) Q := fun _ e ↦ by cases e

theorem bind {p : Option α} {f : α → Option β} {S : β → Prop} (h : Holds p fun a ↦ Holds (f a) S) :
    Holds (p >>= f) S := by
  intro b hb
  rcases hp : p with _ | a
  · rw [hp] at hb; cases hb
  · rw [hp] at hb; exact h a hp b hb

theorem weaken {p : Option α} (h : Holds p Q) (hQR : ∀ a, Q a → R a) : Holds p R :=
  fun a ha ↦ hQR a (h a ha)

theorem map {p : Option α} {f : α → β} {S : β → Prop} (h : Holds p fun a ↦ S (f a)) : Holds (p.map f) S := by
  intro b hb
  rcases hp : p with _ | a
  · rw [hp] at hb; cases hb
  · rw [hp] at hb; cases hb; exact h a hp

theorem and {p : Option α} (h₁ : Holds p Q) (h₂ : Holds p R) : Holds p fun a ↦ Q a ∧ R a :=
  fun a ha ↦ ⟨h₁ a ha, h₂ a ha⟩

end Holds

/-- `xs[i]?` holds what `Q` says of every element. -/
theorem holds_getElem? {α : Type} {Q : α → Prop} (xs : List α) (i : Nat) (h : ∀ x ∈ xs, Q x) : Holds xs[i]? Q := by
  intro a ha
  exact h a (List.mem_of_getElem? ha)

/-! ## Lookups -/

theorem NodeTree.mem_insert {e : Nat × Node} {key idx : Nat} {n : Node} {t : NodeTree} :
    e ∈ (t.insert key idx n).entries ↔ e = (idx, n) ∨ e ∈ t.entries := by
  induction t with
  | leaf => simp [NodeTree.insert, NodeTree.entries]
  | node l k i m r ihl ihr =>
    unfold NodeTree.insert
    split_ifs <;> simp only [NodeTree.entries, List.mem_cons, List.mem_append, ihl, ihr] <;> tauto

theorem NodeTree.find_mem {key : Nat} {ok : Nat → Node → Bool} {t : NodeTree} {e : Nat × Node}
    (h : t.find key ok = some e) : e ∈ t.entries ∧ ok e.1 e.2 = true := by
  induction t with
  | leaf => cases h
  | node l k i m r ihl ihr =>
    unfold NodeTree.find at h
    split_ifs at h with h1 h2
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (ihl h).1), (ihl h).2⟩
    · cases h; exact ⟨List.mem_cons_self, h2.2⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ihr h).1), (ihr h).2⟩

/-- **The trees of `L` index `L`.** -/
theorem Index.of_sound (L : List Node) : (Index.of L).Sound L := by
  suffices h : ∀ (l : List (Node × Nat)) (ix : Index),
      (∀ i n, (i, n) ∈ ix.byNode.entries ∨ (i, n) ∈ ix.byIdx.entries → (n, i) ∈ L.zipIdx) →
      (∀ p ∈ l, p ∈ L.zipIdx) →
      ∀ i n, (i, n) ∈ (l.foldl (fun ix (n, i) ↦ (⟨ix.byNode.insert (nodeKey n) i n,
        ix.byIdx.insert (idxKey i) i n⟩ : Index)) ix).byNode.entries ∨
        (i, n) ∈ (l.foldl (fun ix (n, i) ↦ (⟨ix.byNode.insert (nodeKey n) i n,
        ix.byIdx.insert (idxKey i) i n⟩ : Index)) ix).byIdx.entries → (n, i) ∈ L.zipIdx by
    intro i n hm
    have := h L.zipIdx ⟨.leaf, .leaf⟩ (fun _ _ h ↦ by simp [NodeTree.entries] at h) (fun _ h ↦ h) i n hm
    rw [List.mem_zipIdx_iff_getElem?] at this
    simpa using this
  intro l
  induction l with
  | nil => intro ix h _; exact h
  | cons p l ih =>
    intro ix h hl
    apply ih
    · intro i n hm
      simp only [NodeTree.mem_insert, Prod.mk.injEq] at hm
      rcases hm with (⟨rfl, rfl⟩ | hm) | (⟨rfl, rfl⟩ | hm)
      · exact hl p List.mem_cons_self
      · exact h i n (Or.inl hm)
      · exact hl p List.mem_cons_self
      · exact h i n (Or.inr hm)
    · exact fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)

section Lookups

variable {ix : Index} {L : List Node} (hix : ix.Sound L)
include hix

theorem look_spec {n : Node} {k : Nat} (h : look ix n = some k) : L[k]? = some n := by
  unfold look at h
  rcases hf : ix.byNode.find (nodeKey n) (fun _ m ↦ m == n) with _ | ⟨i, m⟩ <;> rw [hf] at h <;> cases h
  obtain ⟨hm, hok⟩ := NodeTree.find_mem hf
  have := hix _ _ (Or.inl hm)
  simp only [beq_iff_eq] at hok
  rwa [hok] at this

theorem nodeAt_spec {i : Nat} {m : Node} (h : nodeAt ix i = some m) : L[i]? = some m := by
  unfold nodeAt at h
  rcases hf : ix.byIdx.find (idxKey i) (fun j _ ↦ j == i) with _ | ⟨j, m'⟩ <;> rw [hf] at h <;> cases h
  obtain ⟨hm, hok⟩ := NodeTree.find_mem hf
  have := hix _ _ (Or.inr hm)
  simp only [beq_iff_eq] at hok
  rwa [hok] at this

theorem constAt_spec {a : Nat} {c : E} (h : constAt ix a = some c) : L[a]? = some (.const c) := by
  unfold constAt at h
  split at h
  · rename_i e; cases h; exact nodeAt_spec hix e
  · cases h

end Lookups

section Ops

variable {g : Graph} {L : List Node} (hg : Replayable g L) {ix : Index} (hix : ix.Sound L) (data : Bytes)

include hg hix

local notation "V" => Base.Evm.V g data

theorem constAt_val {a : Nat} {c : E} (h : constAt ix a = some c) : V a = c := V_const hg data (constAt_spec hix h)

theorem cnst_spec (c : E) : Holds (cnst ix c) fun k ↦ V k = c ∧ isWord L k = true := fun _ h ↦ by
  have hl := look_spec hix h
  exact ⟨V_const hg data hl, by simp [isWord, hl]⟩

omit hg hix in
theorem add_self (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- **A sum**, of any nodes. -/
theorem add_val (a b : Nat) : Holds (add ix a b) fun k ↦ V k = V a + V b := by
  intro k h
  unfold add at h
  split_ifs at h with h0 h1 h2
  · cases h; rw [constAt_val hg hix data h0, zero_add]
  · cases h; rw [constAt_val hg hix data h1, add_zero]
  · subst h2; rw [(cnst_spec hg hix data _ k h).1, add_self]
  · rcases hx : constAt ix a with _ | x <;> rcases hy : constAt ix b with _ | y <;> simp only [hx, hy] at h
    rotate_right
    · rw [(cnst_spec hg hix data _ k h).1, constAt_val hg hix data hx, constAt_val hg hix data hy]
    all_goals
      rw [V_add hg data (look_spec hix h)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]

/-- **A product**, of any nodes. -/
theorem mul_val (a b : Nat) : Holds (mul ix a b) fun k ↦ V k = V a * V b := by
  intro k h
  unfold mul at h
  split_ifs at h with h0 h1 h2
  · rw [(cnst_spec hg hix data _ k h).1]
    rcases h0 with h0 | h0
    · rw [constAt_val hg hix data h0, zero_mul]
    · rw [constAt_val hg hix data h0, mul_zero]
  · cases h; rw [constAt_val hg hix data h1, one_mul]
  · cases h; rw [constAt_val hg hix data h2, mul_one]
  · rcases hx : constAt ix a with _ | x <;> rcases hy : constAt ix b with _ | y <;> simp only [hx, hy] at h
    rotate_right
    · rw [(cnst_spec hg hix data _ k h).1, constAt_val hg hix data hx, constAt_val hg hix data hy]
    all_goals
      rw [V_mul hg data (look_spec hix h)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, mul_comm]

omit hg in
theorem isWord_of_constAt {a : Nat} {c : E} (h : constAt ix a = some c) : isWord L a = true := by
  simp [isWord, constAt_spec hix h]

/-- **A sum**: a value node, given value nodes. -/
theorem add_spec {a b : Nat} (ha : isWord L a = true) (hb : isWord L b = true) :
    Holds (add ix a b) fun k ↦ V k = V a + V b ∧ isWord L k = true := by
  intro k h
  unfold add at h
  have hlook : look ix (.add (min a b) (max a b)) = some k → V k = V a + V b ∧ isWord L k = true := fun h ↦ by
    have hl := look_spec hix h
    refine ⟨?_, by simp [isWord, hl]⟩
    rw [V_add hg data hl]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, add_comm]
  split_ifs at h with h0 h1 h2
  · cases h; rw [constAt_val hg hix data h0, zero_add]; exact ⟨rfl, hb⟩
  · cases h; rw [constAt_val hg hix data h1, add_zero]; exact ⟨rfl, ha⟩
  · subst h2; obtain ⟨e1, e2⟩ := cnst_spec hg hix data _ k h; rw [e1, add_self]; exact ⟨rfl, e2⟩
  · rcases hx : constAt ix a with _ | x <;> rcases hy : constAt ix b with _ | y <;> simp only [hx, hy] at h
    · exact hlook h
    · exact hlook h
    · exact hlook h
    · obtain ⟨e1, e2⟩ := cnst_spec hg hix data _ k h
      rw [e1, constAt_val hg hix data hx, constAt_val hg hix data hy]
      exact ⟨rfl, e2⟩

/-- **A product**: a value node, given value nodes. -/
theorem mul_spec {a b : Nat} (ha : isWord L a = true) (hb : isWord L b = true) :
    Holds (mul ix a b) fun k ↦ V k = V a * V b ∧ isWord L k = true := by
  intro k h
  unfold mul at h
  have hlook : look ix (.mul (min a b) (max a b)) = some k → V k = V a * V b ∧ isWord L k = true := fun h ↦ by
    have hl := look_spec hix h
    refine ⟨?_, by simp [isWord, hl]⟩
    rw [V_mul hg data hl]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  split_ifs at h with h0 h1 h2
  · obtain ⟨e1, e2⟩ := cnst_spec hg hix data _ k h
    refine ⟨?_, e2⟩
    rcases h0 with h0 | h0
    · rw [e1, constAt_val hg hix data h0, zero_mul]
    · rw [e1, constAt_val hg hix data h0, mul_zero]
  · cases h; rw [constAt_val hg hix data h1, one_mul]; exact ⟨rfl, hb⟩
  · cases h; rw [constAt_val hg hix data h2, mul_one]; exact ⟨rfl, ha⟩
  · rcases hx : constAt ix a with _ | x <;> rcases hy : constAt ix b with _ | y <;> simp only [hx, hy] at h
    · exact hlook h
    · exact hlook h
    · exact hlook h
    · obtain ⟨e1, e2⟩ := cnst_spec hg hix data _ k h
      rw [e1, constAt_val hg hix data hx, constAt_val hg hix data hy]
      exact ⟨rfl, e2⟩

theorem squareN_spec {x : Nat} (hx : isWord L x = true) :
    ∀ n, Holds (squareN ix x n) fun r ↦ V r = V x ^ 2 ^ n ∧ isWord L r = true
  | 0 => Holds.some ⟨by simp, hx⟩
  | n + 1 => by
    unfold squareN
    apply Holds.bind
    refine (squareN_spec hx n).weaken fun y hy ↦ ?_
    refine (mul_spec hg hix data hy.2 hy.2).weaken fun r hr ↦ ⟨?_, hr.2⟩
    rw [hr.1, hy.1, ← pow_add, pow_succ]
    ring_nf

omit hg hix in
theorem exp_round (k : Nat) : (2 ^ k - 1) * 2 ^ k + (2 ^ k - 1) + ((2 ^ k - 1) * 2 ^ k + (2 ^ k - 1)) + 1 =
    2 ^ (2 * k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : 2 ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k) := by rw [pow_succ, two_mul, pow_add]; ring
  rw [e]
  zify [h1, show 1 ≤ 2 * (2 ^ k * 2 ^ k) by nlinarith]
  ring

theorem invRound_spec {norm : Nat} (hn : isWord L norm = true) (p : Nat × Nat)
    (hp : V p.1 = V norm ^ (2 ^ p.2 - 1)) (hw : isWord L p.1 = true) :
    Holds (invRound ix norm p) fun q ↦ q.2 = 2 * p.2 + 1 ∧ V q.1 = V norm ^ (2 ^ q.2 - 1) ∧
      isWord L q.1 = true := by
  unfold invRound
  apply Holds.bind
  refine (squareN_spec hg hix data hw _).weaken fun sh hsh ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data hsh.2 hw).weaken fun o ho ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data ho.2 ho.2).weaken fun s hs ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data hs.2 hn).weaken fun o' ho' ↦ ?_
  apply Holds.pure
  refine ⟨rfl, ?_, ho'.2⟩
  rw [ho'.1, hs.1, ho.1, hsh.1, hp, ← exp_round p.2]
  ring

theorem invRounds_spec {norm : Nat} (hn : isWord L norm = true) (n : Nat) :
    ∀ (p : Nat × Nat), V p.1 = V norm ^ (2 ^ p.2 - 1) → isWord L p.1 = true →
    Holds (invRounds ix norm n p) fun q ↦ q.2 = (fun k ↦ 2 * k + 1)^[n] p.2 ∧
      V q.1 = V norm ^ (2 ^ q.2 - 1) ∧ isWord L q.1 = true := by
  induction n with
  | zero => exact fun p hp hw ↦ Holds.some ⟨rfl, hp, hw⟩
  | succ n ih =>
    intro p hp hw
    unfold invRounds
    apply Holds.bind
    refine (invRound_spec hg hix data hn p hp hw).weaken fun q hq ↦ ?_
    refine (ih q hq.2.1 hq.2.2).weaken fun r hr ↦ ⟨?_, hr.2⟩
    rw [hr.1, hq.1, Function.iterate_succ_apply]

omit hg hix in
/-- **`x` times its two conjugates lies in `K`.** -/
theorem mul_conj (x : E) :
    x * (E.frobenius x * E.frobenius (E.frobenius x)) =
      ofK (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0 := by
  have := instCharPK
  refine E.ext_c rfl ?_ ?_ <;>
    simp only [E.c1_ofK, E.c2_ofK, E.mul_def, E.frobenius_def, E.c1_ofLimbs, E.c2_ofLimbs] <;>
    ring_nf <;> reduce_mod_char!

omit hg hix in
/-- Fermat in `K`: `a^(2^64 - 2) = a⁻¹`. -/
theorem K.pow_eq_inv (a : K) : a ^ (2 ^ 64 - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, inv_zero, zero_pow (by norm_num)]
  · have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [K.card] at h
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by norm_num, h]

/-- **The inversion by the norm is `x⁻¹`** (`0` at `0`, `E.inv_def`), given a Frobenius. -/
theorem inverseWith_spec {frob : Nat → Option Nat}
    (hf : ∀ a, isWord L a = true → Holds (frob a) fun k ↦ V k = E.frobenius (V a) ∧ isWord L k = true)
    {x : Nat} (hx : isWord L x = true) :
    Holds (inverseWith ix frob x) fun r ↦ V r = (V x)⁻¹ ∧ isWord L r = true := by
  unfold inverseWith
  apply Holds.bind
  refine (hf _ hx).weaken fun f1 hf1 ↦ ?_
  apply Holds.bind
  refine (hf _ hf1.2).weaken fun f2 hf2 ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data hf1.2 hf2.2).weaken fun m hm ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data hx hm.2).weaken fun norm hnorm ↦ ?_
  apply Holds.bind
  refine (invRounds_spec hg hix data hnorm.2 5 (norm, 1) (by simp) hnorm.2).weaken fun p hp ↦ ?_
  apply Holds.bind
  refine (mul_spec hg hix data hp.2.2 hp.2.2).weaken fun s hs ↦ ?_
  refine (mul_spec hg hix data hm.2 hs.2).weaken fun r hr ↦ ⟨?_, hr.2⟩
  obtain ⟨hp2, hp1, -⟩ := hp
  have h63 : p.2 = 63 := by rw [hp2]; rfl
  rw [h63] at hp1
  set a := V x
  have hmv : V m = E.frobenius a * E.frobenius (E.frobenius a) := by rw [hm.1, hf1.1, hf2.1, hf1.1]
  have hNv : V norm = ofK (a * (E.frobenius a * E.frobenius (E.frobenius a))).c0 := by
    rw [hnorm.1, hmv]
    exact mul_conj a
  have hpow : ∀ N : K, ofK N ^ (2 ^ 64 - 2) = ofK N⁻¹ := fun N ↦ by
    rw [← K.pow_eq_inv]
    exact (map_pow ofKHom N _).symm
  rw [hr.1, hs.1, hp1, hmv, hNv, ← pow_add, show 2 ^ 63 - 1 + (2 ^ 63 - 1) = 2 ^ 64 - 2 by norm_num, hpow,
    E.inv_def]

end Ops

/-- info: 'Base.Evm.Index.of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Index.of_sound

/-- info: 'Base.Evm.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_spec

/-- info: 'Base.Evm.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_spec

/-- info: 'Base.Evm.inverseWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inverseWith_spec

end Base.Evm

end
