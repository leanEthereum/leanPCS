-- The operations' and blocks' specifications are ported from b928045d:formal/legacy/Evm5/Evm5/{Semantics,Blocks}.lean (this
-- repository; MIT OR Apache-2.0, see AGENTS.md), restated in `Spec.Field`'s `E`. `mul_conj` is leanVM `3f48028f`'s
-- (`formal/Proofs/common/Common/FieldLaws.lean`, private there; MIT OR Apache-2.0).
module

public import Membership.Contract.Program
public import Common.FieldLaws
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.ReduceModChar

/-!
# What the program's nodes hold

The deployed graph's values read as elements of `E` (`V data k`, the element of node `k`'s word): node by node,
an `add` node is the sum of its operands, a `mul` node their product, a `const` node its constant, a `frob` node
the Frobenius of its operand when that is a word node (`V_add`, `V_mul`, `V_const`, `V_frob`). Every word node's
word is below `2^192` (`W_lt`), so it is the word of its element (`ofE_V`).

Then the operations of `Program.lean` (the lookups and the recorder's folds) have the same meaning (`add_spec`,
`mul_spec`, `cnst_spec`, `frob_spec`), and so do its blocks: the `w` chain (`wChain_spec`), the folds and maps, the
inversion by the norm (`inverse_spec`: `x⁻¹`, `0` at `0`), the prefix products and the batch inversion
(`prefixes_spec`, `backInv_spec`). Statements about a program `p : Option α` are `Holds p Q`: whatever `p` gives
meets `Q`.
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm LeanVM.Parameters Program

/-! ## Statements about a program -/

/-- **Whatever `p` gives meets `Q`.** -/
def Holds {α : Type} (p : Option α) (Q : α → Prop) : Prop := ∀ a, p = some a → Q a

namespace Holds

variable {α β : Type} {Q R : α → Prop}

theorem some {a : α} (h : Q a) : Holds (Option.some a) Q := fun _ e ↦ by cases e; exact h

theorem pure {a : α} (h : Q a) : Holds (Pure.pure a : Option α) Q := some h

theorem bind {p : Option α} {f : α → Option β} {S : β → Prop} (h : Holds p fun a ↦ Holds (f a) S) :
    Holds (p >>= f) S := by
  intro b hb
  rcases hp : p with _ | a
  · rw [hp] at hb; cases hb
  · rw [hp] at hb; exact h a hp b hb

theorem weaken {p : Option α} (h : Holds p Q) (hQR : ∀ a, Q a → R a) : Holds p R :=
  fun a ha ↦ hQR a (h a ha)

end Holds

/-! ## The values, node by node -/

variable {data : Bytes}

/-- **The element node `k` stands for**: its word's low 192 bits. -/
def V (data : Bytes) (k : Nat) : E := toE (W data k)

theorem V_const {k : Nat} {c : E} (h : nodesL[k]? = some (.const c)) : V data k = c := by
  rw [V, W_const h, toE_ofE]

theorem V_add {k a b : Nat} (h : nodesL[k]? = some (.add a b)) : V data k = V data a + V data b := by
  rw [V, W_add h, toE_xor]
  rfl

theorem V_mul {k a b : Nat} (h : nodesL[k]? = some (.mul a b)) : V data k = V data a * V data b := by
  rw [V, W_mul h, fieldMul, toE_ofE]
  rfl

/-- The nodes whose words are elements': constants, sums, products, Frobenius, challenges, and calldata reads of at
most 24 bytes. -/
def isWord (k : Nat) : Bool :=
  match nodesL[k]? with
  | some (.const _) | some (.add _ _) | some (.mul _ _) | some (.frob _) | some (.low _) => true
  | some (.calldata _ len) => decide (len ≤ 24)
  | _ => false

/-- Sums and Frobenius read word nodes. -/
def wordClosed : Node → Bool
  | .add a b => isWord a && isWord b
  | .frob a => isWord a
  | _ => true

theorem wordClosed_all : ∀ k (hk : k < nodesL.length), wordClosed nodesL[k] = true := by
  decide +kernel

theorem length_bytesAt (d : Bytes) (o len : Nat) : (bytesAt d o len).length = len := by
  simp only [bytesAt, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

/-- **A word node's word is below `2^192`.** -/
theorem W_lt (k : Nat) (h : isWord k = true) : W data k < 2 ^ 192 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases hn : nodesL[k]? with _ | n
  · simp [isWord, hn] at h
  obtain ⟨hk, hkn⟩ := List.getElem?_eq_some_iff.mp hn
  have hc := wordClosed_all k hk
  have hop := operands_lt k hk
  rw [hkn] at hc hop
  cases n with
  | const x => rw [W_const hn]; exact ofE_lt x
  | calldata o len =>
    simp only [isWord, hn, decide_eq_true_eq] at h
    rw [W_calldata hn]
    have := beNat_lt (bytesAt data o len)
    rw [length_bytesAt] at this
    have h24 : 256 ^ len ≤ 2 ^ 192 := by
      calc 256 ^ len ≤ 256 ^ 24 := Nat.pow_le_pow_right (by norm_num) h
        _ = 2 ^ 192 := by norm_num
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  | add a b =>
    simp only [wordClosed, Bool.and_eq_true] at hc
    simp only [Node.operands, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hop
    rw [W_add hn]
    exact Nat.xor_lt_two_pow (ih a hop.1 hc.1) (ih b hop.2 hc.2)
  | mul a b => rw [W_mul hn]; exact ofE_lt _
  | frob a =>
    simp only [wordClosed] at hc
    simp only [Node.operands, List.mem_singleton, forall_eq] at hop
    rw [W_frob hn, ← ofE_toE (ih a hop hc), frobWord_ofE]
    exact ofE_lt _
  | low a =>
    rw [W_low hn, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  | _ => simp [isWord, hn] at h

/-- **A word node's word is its element's.** -/
theorem ofE_V {k : Nat} (h : isWord k = true) : W data k = ofE (V data k) := (ofE_toE (W_lt k h)).symm

theorem V_frob {k a : Nat} (h : nodesL[k]? = some (.frob a)) (ha : isWord a = true) :
    V data k = E.frobenius (V data a) := by
  rw [V, W_frob h, ofE_V ha, frobWord_ofE, toE_ofE]

/-! ## The operations of `Program.lean` -/

theorem findFrom_spec (n : Node) (l : List Node) (i k : Nat) (h : findFrom n l i = some k) :
    i ≤ k ∧ l[k - i]? = some n := by
  induction l generalizing i with
  | nil => cases h
  | cons x xs ih =>
    simp only [findFrom] at h
    split at h
    · rename_i hx
      cases h
      simp [hx]
    · obtain ⟨h1, h2⟩ := ih (i + 1) h
      refine ⟨by omega, ?_⟩
      rw [show k - i = (k - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

theorem look_spec {n : Node} {k : Nat} (h : look n = some k) : nodesL[k]? = some n := by
  simpa using (findFrom_spec n nodesL 0 k h).2

theorem constAt_spec {a : Nat} {c : E} (h : constAt a = some c) : nodesL[a]? = some (.const c) := by
  unfold constAt at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

theorem constAt_val {a : Nat} {c : E} (h : constAt a = some c) : V data a = c := V_const (constAt_spec h)

theorem cnst_spec (c : E) : Holds (cnst c) fun k ↦ V data k = c ∧ isWord k = true := fun _ h ↦ by
  have hl := look_spec h
  exact ⟨V_const hl, by simp [isWord, hl]⟩

theorem add_self (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem add_spec (a b : Nat) : Holds (Program.add a b) fun k ↦ V data k = V data a + V data b := by
  intro k h
  unfold Program.add at h
  have hlook : look (.add (min a b) (max a b)) = some k → V data k = V data a + V data b := fun h ↦ by
    rw [V_add (look_spec h)]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, add_comm]
  rcases hx : constAt a with _ | x <;> rcases hy : constAt b with _ | y <;>
    simp only [hx, hy, reduceCtorEq, ite_false, Option.some.injEq] at h
  · split_ifs at h with hab
    · subst hab; rw [(cnst_spec _ k h).1, add_self]
    · exact hlook h
  · split_ifs at h with hy0 hab
    · cases h; rw [constAt_val hy, hy0, add_zero]
    · subst hab; rw [(cnst_spec _ k h).1, add_self]
    · exact hlook h
  · split_ifs at h with hx0 hab
    · cases h; rw [constAt_val hx, hx0, zero_add]
    · subst hab; rw [(cnst_spec _ k h).1, add_self]
    · exact hlook h
  · rw [(cnst_spec _ k h).1, constAt_val hx, constAt_val hy]

theorem mul_spec (a b : Nat) : Holds (Program.mul a b) fun k ↦ V data k = V data a * V data b := by
  intro k h
  unfold Program.mul at h
  have hlook : look (.mul (min a b) (max a b)) = some k → V data k = V data a * V data b := fun h ↦ by
    rw [V_mul (look_spec h)]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  rcases hx : constAt a with _ | x <;> rcases hy : constAt b with _ | y <;>
    simp only [hx, hy, reduceCtorEq, ite_false, false_or, or_false, Option.some.injEq] at h
  · exact hlook h
  · split_ifs at h with hy0 hy1
    · rw [(cnst_spec _ k h).1, constAt_val hy, hy0, mul_zero]
    · cases h; rw [constAt_val hy, hy1, mul_one]
    · exact hlook h
  · split_ifs at h with hx0 hx1
    · rw [(cnst_spec _ k h).1, constAt_val hx, hx0, zero_mul]
    · cases h; rw [constAt_val hx, hx1, one_mul]
    · exact hlook h
  · rw [(cnst_spec _ k h).1, constAt_val hx, constAt_val hy]

theorem frob_spec (a : Nat) (ha : isWord a = true) :
    Holds (Program.frob a) fun k ↦ V data k = E.frobenius (V data a) ∧ isWord k = true := by
  intro k h
  unfold Program.frob at h
  split at h
  · rename_i x hx
    obtain ⟨h1, h2⟩ := cnst_spec (data := data) _ k h
    rw [h1, constAt_val hx]
    exact ⟨rfl, h2⟩
  · have hl := look_spec h
    exact ⟨V_frob hl ha, by simp [isWord, hl]⟩

/-! ## The blocks -/

local notation "MUL" => mul_spec (data := data)
local notation "ADD" => add_spec (data := data)

/-- `w_{k+1} = w_k² + w_k`. -/
def sq (x : E) : E := x * x + x

theorem wChain_spec (t : Nat) : ∀ n, Holds (wChain t n) fun ws ↦
    ws.length = n + 1 ∧ ∀ k < n + 1, V data (ws.getD k 0) = sq^[k] (V data t)
  | 0 => Holds.some ⟨rfl, fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      simp⟩
  | n + 1 => by
    unfold wChain
    apply Holds.bind
    refine (wChain_spec t n).weaken fun ws hws ↦ ?_
    obtain ⟨hlen, hw⟩ := hws
    apply Holds.bind
    refine (MUL _ _).weaken fun s hs ↦ ?_
    apply Holds.bind
    refine (ADD _ _).weaken fun w' hw' ↦ ?_
    apply Holds.pure
    have hlast : ws.getLastD 0 = ws.getD n 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hlen]
      simp
    refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
    by_cases hkn : k < n + 1
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hw k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [hw', hs, hlast, hw n (by omega), Function.iterate_succ_apply']
      rfl

theorem foldO_spec {f : Nat → Nat → Option Nat} (g : E → Nat → E) (ks : List Nat)
    (hf : ∀ acc, ∀ k ∈ ks, Holds (f acc k) fun r ↦ V data r = g (V data acc) k) :
    ∀ acc : Nat, Holds (foldO f acc ks) fun r ↦ V data r = ks.foldl g (V data acc) := by
  induction ks with
  | nil => exact fun acc ↦ Holds.some rfl
  | cons k ks ih =>
    intro acc
    unfold foldO
    apply Holds.bind
    refine (hf acc k List.mem_cons_self).weaken fun acc' h' ↦ ?_
    refine (ih (fun a j hj ↦ hf a j (List.mem_cons_of_mem _ hj)) acc').weaken fun r hr ↦ ?_
    rw [hr, h', List.foldl_cons]

theorem mapO_spec {f : Nat → Option Nat} (g : Nat → E) (ks : List Nat)
    (hf : ∀ k ∈ ks, Holds (f k) fun r ↦ V data r = g k) :
    Holds (mapO f ks) fun rs ↦ rs.map (V data) = ks.map g := by
  induction ks with
  | nil => exact Holds.some rfl
  | cons k ks ih =>
    unfold mapO
    apply Holds.bind
    refine (hf k List.mem_cons_self).weaken fun r hr ↦ ?_
    apply Holds.bind
    refine (ih fun j hj ↦ hf j (List.mem_cons_of_mem _ hj)).weaken fun rs hrs ↦ ?_
    apply Holds.pure
    simp [hr, hrs]

theorem squareN_spec (x : Nat) : ∀ n, Holds (Program.squareN x n) fun r ↦ V data r = V data x ^ 2 ^ n
  | 0 => Holds.some (by simp)
  | n + 1 => by
    unfold Program.squareN
    apply Holds.bind
    refine (squareN_spec x n).weaken fun y hy ↦ ?_
    refine (MUL _ _).weaken fun r hr ↦ ?_
    rw [hr, hy, ← pow_add, pow_succ]
    ring_nf

theorem exp_round (k : Nat) : (2 ^ k - 1) * 2 ^ k + (2 ^ k - 1) + ((2 ^ k - 1) * 2 ^ k + (2 ^ k - 1)) + 1 =
    2 ^ (2 * k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : 2 ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k) := by rw [pow_succ, two_mul, pow_add]; ring
  rw [e]
  zify [h1, show 1 ≤ 2 * (2 ^ k * 2 ^ k) by nlinarith]
  ring

theorem invRound_spec (norm : Nat) (p : Nat × Nat) (hp : V data p.1 = V data norm ^ (2 ^ p.2 - 1)) :
    Holds (invRound norm p) fun q ↦ q.2 = 2 * p.2 + 1 ∧ V data q.1 = V data norm ^ (2 ^ q.2 - 1) := by
  unfold invRound
  apply Holds.bind
  refine (squareN_spec (data := data) _ _).weaken fun sh hsh ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun o ho ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun s hs ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun o' ho' ↦ ?_
  apply Holds.pure
  refine ⟨rfl, ?_⟩
  rw [ho', hs, ho, hsh, hp, ← exp_round p.2]
  ring

theorem invRounds_spec (norm : Nat) (n : Nat) : ∀ (p : Nat × Nat), V data p.1 = V data norm ^ (2 ^ p.2 - 1) →
    Holds (invRounds norm n p) fun q ↦ q.2 = (fun k ↦ 2 * k + 1)^[n] p.2 ∧
      V data q.1 = V data norm ^ (2 ^ q.2 - 1) := by
  induction n with
  | zero => exact fun p hp ↦ Holds.some ⟨rfl, hp⟩
  | succ n ih =>
    intro p hp
    unfold invRounds
    apply Holds.bind
    refine (invRound_spec (data := data) norm p hp).weaken fun q hq ↦ ?_
    refine (ih q hq.2).weaken fun r hr ↦ ⟨?_, hr.2⟩
    rw [hr.1, hq.1, Function.iterate_succ_apply]

theorem prefixes_spec : ∀ (ds : List Nat) (acc : Nat), Holds (prefixes acc ds) fun ps ↦
    ps.length = ds.length + 1 ∧
      ∀ i ≤ ds.length, V data (ps.getD i 0) = V data acc * ((ds.take i).map (V data)).prod
  | [], acc => Holds.some ⟨rfl, fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      simp⟩
  | d :: ds, acc => by
    unfold prefixes
    apply Holds.bind
    refine (MUL _ _).weaken fun acc' h' ↦ ?_
    apply Holds.bind
    refine (prefixes_spec ds acc').weaken fun ps hps ↦ ?_
    apply Holds.pure
    obtain ⟨hlen, hp⟩ := hps
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.prod_cons]
      rw [hp i (by simpa using hi), h', mul_assoc]

/-- The batch inversion: from the last, `inverses[i] = running · prefix[i]`, `running ·= d_i`. -/
theorem backInv_spec (pre den : Nat → Nat) (P : Nat → E)
    (hP : ∀ i, P (i + 1) = P i * V data (den i)) (n : Nat) :
    ∀ (running : Nat), (∀ i < n, V data (pre i) = P i) → V data running = (P n)⁻¹ → P n ≠ 0 →
      Holds (backInv running ((List.range n).reverse.map fun i ↦ (pre i, den i))) fun r ↦
        r.length = n ∧ ∀ i < n, V data (r.reverse.getD i 0) = (V data (den i))⁻¹ := by
  induction n with
  | zero => exact fun _ _ _ _ ↦ Holds.some ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro running hpre hr hn
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    unfold backInv
    have hd : V data (den n) ≠ 0 := by rw [hP] at hn; exact right_ne_zero_of_mul hn
    have hpn : P n ≠ 0 := by rw [hP] at hn; exact left_ne_zero_of_mul hn
    apply Holds.bind
    refine (MUL _ _).weaken fun inv hinv ↦ ?_
    apply Holds.bind
    refine (MUL _ _).weaken fun r' hr' ↦ ?_
    apply Holds.bind
    refine (ih r' (fun i hi ↦ hpre i (by omega)) ?_ hpn).weaken fun tail ht ↦ ?_
    · rw [hr', hr, hP, mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · apply Holds.pure
      obtain ⟨hlen, htail⟩ := ht
      refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
      rw [List.reverse_cons]
      by_cases hin : i < n
      · rw [List.getD_append _ _ _ _ (by simp [hlen, hin])]
        exact htail i hin
      · obtain rfl : i = n := by omega
        rw [List.getD_append_right _ _ _ _ (by simp [hlen]), List.length_reverse, hlen,
          Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [hinv, hr, hpre i (by omega), hP, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpn,
          one_mul]

/-- **`x` times its two conjugates lies in `K`.** -/
theorem mul_conj (x : E) :
    x * (E.frobenius x * E.frobenius (E.frobenius x)) =
      ofK (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0 := by
  have := instCharPK
  refine E.ext_c rfl ?_ ?_ <;>
    simp only [E.c1_ofK, E.c2_ofK, E.mul_def, E.frobenius_def, E.c1_ofLimbs, E.c2_ofLimbs] <;>
    ring_nf <;> reduce_mod_char!

/-- Fermat in `K`: `a^(2^64 - 2) = a⁻¹`. -/
theorem K.pow_eq_inv (a : K) : a ^ (2 ^ 64 - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, inv_zero, zero_pow (by norm_num)]
  · have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [K.card] at h
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by norm_num, h]

/-- **The inversion is `x⁻¹`**: `m · N^(2^64 - 2)` with `m = σ(x) σ²(x)` and `N = x m` in `K`, `0` at `0`
(`E.inv_def`). -/
theorem inverse_spec (x : Nat) (hx : isWord x = true) : Holds (inverse x) fun r ↦ V data r = (V data x)⁻¹ := by
  unfold inverse
  apply Holds.bind
  refine (frob_spec (data := data) _ hx).weaken fun f1 hf1 ↦ ?_
  apply Holds.bind
  refine (frob_spec (data := data) _ hf1.2).weaken fun f2 hf2 ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun m hm ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun norm hnorm ↦ ?_
  apply Holds.bind
  refine (invRounds_spec (data := data) norm 5 (norm, 1) (by simp)).weaken fun p hp ↦ ?_
  apply Holds.bind
  refine (MUL _ _).weaken fun s hs ↦ ?_
  refine (MUL _ _).weaken fun r hr ↦ ?_
  obtain ⟨hp2, hp1⟩ := hp
  have h63 : p.2 = 63 := by rw [hp2]; rfl
  rw [h63] at hp1
  set a := V data x
  have hmv : V data m = E.frobenius a * E.frobenius (E.frobenius a) := by rw [hm, hf1.1, hf2.1, hf1.1]
  have hNv : V data norm = ofK (a * (E.frobenius a * E.frobenius (E.frobenius a))).c0 := by
    rw [hnorm, hmv]
    exact mul_conj a
  have hpow : ∀ N : K, ofK N ^ (2 ^ 64 - 2) = ofK N⁻¹ := fun N ↦ by
    rw [← K.pow_eq_inv]
    exact (map_pow ofKHom N _).symm
  rw [hr, hs, hp1, hmv, hNv, ← pow_add, show 2 ^ 63 - 1 + (2 ^ 63 - 1) = 2 ^ 64 - 2 by norm_num, hpow,
    E.inv_def]


/-- info: 'Membership.Contract.W_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.W_lt

/-- info: 'Membership.Contract.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.inverse_spec

/-- info: 'Membership.Contract.backInv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.backInv_spec

end Membership.Contract

end
