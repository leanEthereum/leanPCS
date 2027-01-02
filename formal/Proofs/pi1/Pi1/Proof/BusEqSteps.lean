module

public import Pi1.Proof.CopyLayout
public import Pi1.Proof.Parts.Front

/-!
# The scalar steps of the bus on `E`

On `E` a step of `bus` is `pure` of a value with a property (`Gives`), and a `foldlM` keeps an invariant of the
processed items (`gives_foldlM`). The scalar helpers are `pure` of their values. These are the digits `w_j(z)`
(`digits_eq`), the powers (`powers_eq`), the coordinates (`coordinates_eq`), the ratio (`ratio_eq`) and the products
of the others (`others_eq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Steps that are `pure` -/

/-- `x` is `pure a` for an `a` with `P a`. -/
def Gives {α : Type} (x : ChannelM m α) (P : α → Prop) : Prop := ∃ a, x = pure a ∧ P a

omit [LawfulMonad m] in
theorem gives_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Gives (pure a : ChannelM m α) P := ⟨a, rfl, h⟩

omit [LawfulMonad m] in
theorem Gives.mono {α : Type} {x : ChannelM m α} {P Q : α → Prop} (hx : Gives x P) (h : ∀ a, P a → Q a) :
    Gives x Q :=
  let ⟨a, hx, ha⟩ := hx; ⟨a, hx, h a ha⟩

theorem Gives.bind {α β : Type} {x : ChannelM m α} {P : α → Prop} {f : α → ChannelM m β} {Q : β → Prop}
    (hx : Gives x P) (hf : ∀ a, P a → Gives (f a) Q) : Gives (x >>= f) Q := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, hb, hQ⟩ := hf a ha
  exact ⟨b, by rw [pure_bind, hb], hQ⟩

/-- A `foldlM` whose step keeps the invariant `I` of the processed items. -/
theorem gives_foldlM {α β : Type} {f : β → α → ChannelM m β} {l : List α} {s : β} {Q : β → Prop}
    (I : List α → β → Prop) (h : ∀ pre a post s, l = pre ++ a :: post → I pre s → Gives (f s a) (I (pre ++ [a])))
    (hs : I [] s) (hQ : ∀ s, I l s → Q s) : Gives (l.foldlM f s) Q := by
  suffices ∀ post pre s, l = pre ++ post → I pre s → Gives (post.foldlM f s) Q from this l [] s rfl hs
  intro post
  induction post with
  | nil => intro pre s hl hs; rw [hl, List.append_nil] at hQ; exact gives_pure (hQ s hs)
  | cons a post ih =>
    intro pre s hl hs
    rw [List.foldlM_cons]
    exact (h pre a post s hl hs).bind fun s' hs' ↦ ih (pre ++ [a]) s' (by rw [hl, List.append_assoc]; rfl) hs'

theorem mem_of_split {α : Type} {l pre post : List α} {a : α} (h : l = pre ++ a :: post) : a ∈ l :=
  h ▸ List.mem_append_right _ List.mem_cons_self

theorem gives_foldlM' {α β : Type} {f : β → α → ChannelM m β} {l : List α} {s : β} (I : List α → β → Prop)
    (h : ∀ pre a post s, l = pre ++ a :: post → I pre s → Gives (f s a) (I (pre ++ [a]))) (hs : I [] s) :
    Gives (l.foldlM f s) (I l) :=
  gives_foldlM I h hs fun _ ↦ id

/-! ## Digits, powers and coordinates -/

theorem foldl_iterate (g : E → E) (f : ℕ → E) (hf : ∀ k, f (k + 1) = g (f k)) : ∀ n,
    (List.range n).foldl (fun (acc : Array E × E) (_ : ℕ) ↦ (acc.1.push acc.2, g acc.2)) (#[], f 0) =
      (((List.range n).map f).toArray, f n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_iterate g f hf n, List.foldl_cons, List.foldl_nil, ← hf,
      List.map_append]
    simp only [List.push_toArray, List.map_cons, List.map_nil]

/-- `successorsTake` of a pure step is the list of its iterates. -/
theorem successorsTake_eq (next : E → ChannelM m E) (g : E → E) (hnext : ∀ x, next x = pure (g x)) (f : ℕ → E)
    (hf : ∀ k, f (k + 1) = g (f k)) (first : E) (h0 : f 0 = first) (n : ℕ) :
    (Spec.Cantor.successorsTake first next n : ChannelM m (List E)) = pure ((List.range n).map f) := by
  subst h0
  unfold Spec.Cantor.successorsTake
  split_ifs with h
  · subst h; rfl
  · rw [foldlM_congr_pure _ (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, g acc.2))
      (fun b _ ↦ by simp only [hnext, pure_bind]), foldl_iterate g f hf, pure_bind]

/-- `digits` gives `w_0(z), …, w_(n−1)(z)`. -/
theorem digits_eq (z : E) (n : ℕ) : (digits z n : ChannelM m (List E)) = pure ((List.range n).map (digitAt z)) :=
  successorsTake_eq _ (fun w ↦ w * w + w) (fun _ ↦ by simp only [square_eq, add_eq, pure_bind]) (digitAt z)
    (fun k ↦ by simp only [digitAt, sq]) z rfl n

/-- `powers` gives `1, base, …, base^(n−1)`. -/
theorem powers_eq (base : E) (n : ℕ) :
    (Spec.Scalar.powers base n : ChannelM m (List E)) = pure ((List.range n).map (base ^ ·)) := by
  simp only [Spec.Scalar.powers, one_eq, mul_eq, pure_bind]
  have h := foldl_iterate (· * base) (base ^ ·) (fun k ↦ pow_succ base k) n
  rw [pow_zero] at h
  rw [foldlM_congr_pure _ (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, acc.2 * base)) (fun _ _ ↦ rfl), h,
    pure_bind]

theorem esum_eq_sum (l : List E) : KeccakVmProofs.UniStatement.esum l = l.sum := by
  rw [esum_def, List.sum_eq_foldl]

theorem length_of_mem_functionals {r : ℕ} {row : List K} (h : row ∈ functionals r) : row.length = r := by
  simp only [functionals, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  simp only [List.length_map, List.length_range]

/-- `coordinates` gives `y_0(t), …, y_(r−1)(t)`. -/
theorem coordinates_eq (t : E) (r : ℕ) : (coordinates t r : ChannelM m (List E)) = pure (coordinatesAt t r) := by
  unfold coordinates
  rw [successorsTake_eq Spec.Scalar.square (fun x ↦ x * x) square_eq (fun k ↦ t ^ 2 ^ k)
    (fun k ↦ by rw [pow_succ, pow_mul, sq]) t (by rw [pow_zero, pow_one]), pure_bind]
  simp only [const_eq, mul_eq, pure_bind, sumMap_pure, List.mapM_pure]
  refine congrArg pure (List.map_congr_left fun row hrow ↦ ?_)
  rw [esum_eq_sum, List.zip_map_right, List.map_map, List.zipIdx_eq_zip_range', length_of_mem_functionals hrow,
    ← List.range_eq_range']
  rfl

/-- `ratio` gives the product of `1 + w` over the digits `w_r … w_(m−1)`. -/
theorem ratio_eq (w : List E) (r m' : ℕ) :
    (ratio w r m' : ChannelM m E) = pure ((((w.drop r).take (m' - r)).map (1 + ·)).prod) := by
  simp only [ratio, extend, one_eq, add_eq, mul_eq, pure_bind]
  rw [foldlM_congr_pure _ (fun p x ↦ p * (1 + x)) (fun _ _ ↦ rfl), List.prod_eq_foldl, List.foldl_map]

/-! ## The products of the others -/

theorem getElem?_set!_self (a : Array E) {i : ℕ} (x : E) (h : i < a.size) : (a.set! i x)[i]? = some x := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, h, ↓reduceIte]

theorem getElem?_set!_ne (a : Array E) {i j : ℕ} (x : E) (h : i ≠ j) : (a.set! i x)[j]? = a[j]? := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

theorem size_set! (a : Array E) (i : ℕ) (x : E) : (a.set! i x).size = a.size := by
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem lt_size_of_getElem? {α : Type} {a : Array α} {i : ℕ} {x : α} (h : a[i]? = some x) : i < a.size := by
  by_contra hi
  rw [Array.getElem?_eq_none (by omega)] at h
  cases h

/-- The forward pass of `others` puts the product of the entries before each index. -/
theorem foldl_before : ∀ (l : List E) (s : ℕ) (out : Array E) (before : E), out.size = s + l.length → ∀ i,
    ((l.zipIdx s).foldl (fun acc xo ↦ (acc.1.set! xo.2 acc.2, acc.2 * xo.1)) (out, before)).1[i]? =
      if s ≤ i ∧ i < s + l.length then some (before * (l.take (i - s)).prod) else out[i]?
  | [], s, _, _, _, i => (ite_eq_right (show ¬(s ≤ i ∧ i < s + 0) by omega)).symm
  | x :: l, s, out, before, hsize, i => by
    rw [List.length_cons] at hsize
    rw [List.zipIdx_cons, List.foldl_cons]
    dsimp only
    rw [foldl_before l (s + 1) _ _ (by rw [size_set!]; omega), List.length_cons]
    by_cases hi : i = s
    · subst hi
      rw [ite_eq_right (show ¬(i + 1 ≤ i ∧ i < i + 1 + l.length) by omega), getElem?_set!_self _ _ (by omega),
        ite_eq_left (show i ≤ i ∧ i < i + (l.length + 1) by omega), Nat.sub_self, List.take_zero, List.prod_nil,
        mul_one]
    · rw [getElem?_set!_ne _ _ (Ne.symm hi)]
      by_cases hl : s + 1 ≤ i ∧ i < s + 1 + l.length
      · rw [ite_eq_left hl, ite_eq_left (show s ≤ i ∧ i < s + (l.length + 1) by omega),
          show i - s = i - (s + 1) + 1 by omega, List.take_succ_cons, List.prod_cons, mul_assoc]
      · rw [ite_eq_right hl, ite_eq_right (show ¬(s ≤ i ∧ i < s + (l.length + 1)) by omega)]

theorem size_foldl_before : ∀ (l : List (E × ℕ)) (out : Array E) (before : E),
    (l.foldl (fun acc xo ↦ (acc.1.set! xo.2 acc.2, acc.2 * xo.1)) (out, before)).1.size = out.size
  | [], _, _ => rfl
  | _ :: l, out, _ => by rw [List.foldl_cons, size_foldl_before l, size_set!]

theorem foldr_after_snd : ∀ (l : List E) (s : ℕ) (out : Array E) (after : E),
    ((l.zipIdx s).foldr (fun xo acc ↦ (acc.1.set! xo.2 (acc.1[xo.2]! * acc.2), acc.2 * xo.1)) (out, after)).2 =
      after * l.prod
  | [], _, _, _ => (mul_one _).symm
  | x :: l, s, out, after => by
    rw [List.zipIdx_cons, List.foldr_cons, foldr_after_snd l (s + 1), List.prod_cons]
    ring

/-- The backward pass of `others` multiplies each entry by the product of the entries after its index. -/
theorem foldr_after : ∀ (l : List E) (s : ℕ) (out : Array E) (after : E), out.size = s + l.length → ∀ i,
    ((l.zipIdx s).foldr (fun xo acc ↦ (acc.1.set! xo.2 (acc.1[xo.2]! * acc.2), acc.2 * xo.1)) (out, after)).1[i]? =
      if s ≤ i ∧ i < s + l.length then out[i]?.map (· * (after * (l.drop (i - s + 1)).prod)) else out[i]?
  | [], s, _, _, _, i => (ite_eq_right (show ¬(s ≤ i ∧ i < s + 0) by omega)).symm
  | x :: l, s, out, after, hsize, i => by
    rw [List.length_cons] at hsize
    have hl := foldr_after l (s + 1) out after (by omega)
    rw [List.zipIdx_cons, List.foldr_cons, foldr_after_snd, List.length_cons]
    dsimp only
    by_cases hi : i = s
    · subst hi
      have hs : i < out.size := by omega
      have hout : (List.foldr (fun xo acc ↦ (acc.1.set! xo.2 (acc.1[xo.2]! * acc.2), acc.2 * xo.1)) (out, after)
          (l.zipIdx (i + 1))).1[i]? = out[i]? := by
        rw [hl, ite_eq_right (show ¬(i + 1 ≤ i ∧ i < i + 1 + l.length) by omega)]
      rw [getElem?_set!_self _ _ (lt_size_of_getElem? (hout.trans (Array.getElem?_eq_getElem hs))),
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hout, Array.getElem?_eq_getElem hs,
        ite_eq_left (show i ≤ i ∧ i < i + (l.length + 1) by omega), Nat.sub_self, List.drop_succ_cons, List.drop_zero]
      rfl
    · rw [getElem?_set!_ne _ _ (Ne.symm hi), hl]
      by_cases hl : s + 1 ≤ i ∧ i < s + 1 + l.length
      · rw [ite_eq_left hl, ite_eq_left (show s ≤ i ∧ i < s + (l.length + 1) by omega),
          show i - s + 1 = i - (s + 1) + 1 + 1 by omega, List.drop_succ_cons]
      · rw [ite_eq_right hl, ite_eq_right (show ¬(s ≤ i ∧ i < s + (l.length + 1)) by omega)]

/-- `others` gives for each entry the product of the entries before it times the product of those after it. -/
theorem others_eq (values : List E) : (Spec.Pi1.others values : ChannelM m (List E)) =
    pure ((List.range values.length).map fun i ↦ (values.take i).prod * (values.drop (i + 1)).prod) := by
  simp only [Spec.Pi1.others, one_eq, mul_eq, pure_bind, foldlM_pure', List.foldl_reverse]
  refine congrArg pure (List.ext_getElem? fun i ↦ ?_)
  have hsize : (Array.replicate values.length (1 : E)).size = 0 + values.length := by
    rw [Array.size_replicate, zero_add]
  rw [Array.getElem?_toList, foldr_after _ 0 _ _ (by rw [size_foldl_before, hsize]) i, foldl_before _ 0 _ _ hsize i,
    List.getElem?_map]
  by_cases hi : i < values.length
  · rw [ite_eq_left (show 0 ≤ i ∧ i < 0 + values.length by omega), ite_eq_left (show 0 ≤ i ∧ i < 0 + values.length
      by omega), List.getElem?_range hi, Nat.sub_zero, one_mul, one_mul]
    rfl
  · rw [ite_eq_right (show ¬(0 ≤ i ∧ i < 0 + values.length) by omega), ite_eq_right (show ¬(0 ≤ i ∧ i < 0 +
      values.length) by omega), List.getElem?_eq_none (by rw [List.length_range]; omega),
      Array.getElem?_eq_none (by rw [Array.size_replicate]; omega)]
    rfl

theorem prod_zipIdx_ite_eq : ∀ (l : List E) (s i : ℕ), s ≤ i →
    ((l.zipIdx s).map fun dk : E × ℕ ↦ if dk.2 = i then 1 else dk.1).prod =
      (l.take (i - s)).prod * (l.drop (i - s + 1)).prod
  | [], _, _, _ => by simp only [List.zipIdx_nil, List.map_nil, List.prod_nil, List.take_nil, List.drop_nil, mul_one]
  | d :: l, s, i, h => by
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons]
    by_cases hs : s = i
    · subst hs
      rw [prod_zipIdx_ite_of_lt s l (s + 1) (by omega), ite_eq_left rfl, Nat.sub_self, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.prod_nil, one_mul]
    · rw [prod_zipIdx_ite_eq l (s + 1) i (by omega), show i - s = i - (s + 1) + 1 by omega, List.take_succ_cons,
        List.drop_succ_cons, List.prod_cons, ite_eq_right hs, mul_assoc]

end Pi1.Proof

end
