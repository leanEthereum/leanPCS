module

public import Pi1.Proof.BusEqSteps
public import Pi1.Proof.Frobenius
public import KeccakVmProofs.UniStatement.BasicFacts

/-!
# The verifier's Keccak weights on `E` are the pure weights

On `E` every operation of `Spec.Pi1.Generic` is `pure`, so each Keccak function of the verifier gives the value of
the pure function of the same name in `Spec.Pi1.Keccak`.
-/

@[expose] public section

namespace Pi1.Proof.Generic

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (ChannelM)
open Pi1.Flock (const_eq add_eq mul_eq zero_eq one_eq square_eq foldlM_pure' foldlM_congr_pure dot_eq)
open KeccakVmProofs.UniStatement (eqKernel dot eqKernel_getD eqKernel_getElem size_eqKernel)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Lists and sums -/

theorem getElem!_map_range {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) :
    ((List.range n).map f)[i]! = f i := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem getElem!_eq_getD (l : List E) (i : ℕ) : l[i]! = l.getD i 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem getD_map_range (f : ℕ → E) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem eq_map_getD (l : List E) : l = (List.range l.length).map (l.getD · 0) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i _ h ↦ ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem]

theorem sum_eq_map (n : ℕ) (f : ℕ → E) : Keccak.sum n f = ((List.range n).map f).sum := by
  rw [Keccak.sum, List.sum_eq_foldl, List.foldl_map]

theorem sum_congr' (n : ℕ) (F G : ℕ → E) (h : ∀ i < n, F i = G i) : Keccak.sum n F = Keccak.sum n G := by
  rw [sum_eq, sum_eq]
  exact sum_congr rfl fun i hi ↦ h i (mem_range.mp hi)

theorem sum_map_filter (p : ℕ → Bool) (w : ℕ → E) : ∀ n : ℕ,
    (((List.range n).filter p).map w).sum = ∑ z ∈ range n, if p z then w z else 0
  | 0 => by rw [List.range_zero, List.filter_nil, List.map_nil, List.sum_nil, sum_range_zero]
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, sum_map_filter p w n,
      sum_range_succ, List.filter_cons, List.filter_nil]
    cases p n <;> simp

theorem length_foldl_set {α : Type} (f : α → ℕ) (c : α → List E → E) :
    ∀ (l : List α) (s : List E), (l.foldl (fun s a ↦ s.set (f a) (c a s)) s).length = s.length
  | [], _ => rfl
  | a :: l, s => by rw [List.foldl_cons, length_foldl_set f c l, List.length_set]

/-- Adding `c a` at entry `f a` for each `a` of `l` adds to entry `σ` the `c a` with `f a = σ`. -/
theorem getD_foldl_set_add {α : Type} (f : α → ℕ) (c : α → E) (σ : ℕ) :
    ∀ (l : List α) (s : List E), σ < s.length →
      (l.foldl (fun s a ↦ s.set (f a) (s[f a]! + c a)) s).getD σ 0 =
        s.getD σ 0 + (l.map fun a ↦ if f a = σ then c a else 0).sum
  | [], _, _ => by rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | a :: l, s, h => by
    rw [List.foldl_cons, getD_foldl_set_add f c σ l _ (by rw [List.length_set]; exact h), List.map_cons,
      List.sum_cons, getElem!_eq_getD]
    by_cases hσ : f a = σ
    · subst hσ
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some, ite_eq_left rfl, add_assoc]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hσ, ← List.getD_eq_getElem?_getD, ite_eq_right hσ, zero_add]

/-- `dot a l` is `Σ_(i < |a|) a_i l_i`, with `l` read as `0` past its end. -/
theorem dot_eq_sum (a l : List E) :
    dot a l = ∑ i ∈ range a.length, a.getD i 0 * l.getD i 0 := by
  suffices h : ∀ (a l : List E) (c : E), (a.zip l).foldl (fun acc (p : E × E) ↦ acc + p.1 * p.2) c =
      c + ∑ i ∈ range a.length, a.getD i 0 * l.getD i 0 from (h a l 0).trans (zero_add _)
  intro a
  induction a with
  | nil => intro _ c; rw [List.zip_nil_left, List.foldl_nil, List.length_nil, sum_range_zero, add_zero]
  | cons x a ih =>
    intro l c
    cases l with
    | nil => simp only [List.zip_nil_right, List.foldl_nil, List.getD_nil, mul_zero, sum_const_zero, add_zero]
    | cons y l =>
      rw [List.zip_cons_cons, List.foldl_cons, ih, List.length_cons, sum_range_succ', add_assoc]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_comm (x * y)]

theorem map_read (A : Array E) (g : E → E) {i : ℕ} (h : i < A.size) : (A.map g)[i]! = g A[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some]

theorem getElem!_eq_getElem?_getD (A : Array E) (i : ℕ) : A[i]! = A[i]?.getD 0 := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rfl

/-! ## Steps on `E` -/

omit [LawfulMonad m] in
theorem eq_of_gives {α : Type} {x : ChannelM m α} {a : α} (h : Gives x (· = a)) : x = pure a := by
  obtain ⟨b, hx, rfl⟩ := h
  exact hx

omit [LawfulMonad m] in
theorem gives_eq {α : Type} {x : ChannelM m α} {a : α} (h : x = pure a) : Gives x (· = a) := ⟨a, h, rfl⟩

theorem gives_bind_eq {α β : Type} {x : ChannelM m α} {a : α} {f : α → ChannelM m β} {Q : β → Prop}
    (hx : x = pure a) (h : Gives (f a) Q) : Gives (x >>= f) Q := by
  rw [hx, pure_bind]
  exact h

theorem foldlM_mem {α β : Type} (F : β → α → ChannelM m β) (G : β → α → β) :
    ∀ (l : List α) (b : β), (∀ b, ∀ a ∈ l, F b a = pure (G b a)) → l.foldlM F b = pure (l.foldl G b)
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldlM_cons, h b a List.mem_cons_self, pure_bind,
      foldlM_mem F G l _ fun b' a' ha ↦ h b' a' (List.mem_cons_of_mem a ha), List.foldl_cons]

/-- A `foldlM` over `l.zipIdx s` whose step takes state `S i` to `S (i + 1)` ends at `S (s + l.length)`. -/
theorem foldlM_zipIdx {α β : Type} (step : β → α × ℕ → ChannelM m β) (S : ℕ → β) :
    ∀ (l : List α) (s : ℕ), (∀ i (h : i < l.length), step (S (s + i)) (l[i], s + i) = pure (S (s + i + 1))) →
      (l.zipIdx s).foldlM step (S s) = pure (S (s + l.length))
  | [], s, _ => by rw [List.zipIdx_nil, List.foldlM_nil, List.length_nil, add_zero]
  | a :: l, s, h => by
    have h0 := h 0 (by rw [List.length_cons]; omega)
    rw [add_zero, List.getElem_cons_zero] at h0
    rw [List.zipIdx_cons, List.foldlM_cons, h0, pure_bind, foldlM_zipIdx step S l (s + 1) fun i hi ↦ ?_,
      List.length_cons, Nat.add_right_comm, add_assoc]
    have := h (i + 1) (by rw [List.length_cons]; omega)
    rwa [List.getElem_cons_succ, show s + (i + 1) = s + 1 + i by omega] at this

/-- A `foldlM` over `l` whose step takes state `S i` to `S (i + 1)` at `l[i]` ends at `S l.length`. -/
theorem foldlM_index {α β : Type} (step : β → α → ChannelM m β) (S : ℕ → β) :
    ∀ (l : List α) (s : ℕ), (∀ i (h : i < l.length), step (S (s + i)) l[i] = pure (S (s + i + 1))) →
      l.foldlM step (S s) = pure (S (s + l.length))
  | [], s, _ => by rw [List.foldlM_nil, List.length_nil, add_zero]
  | a :: l, s, h => by
    have h0 := h 0 (by rw [List.length_cons]; omega)
    rw [add_zero, List.getElem_cons_zero] at h0
    rw [List.foldlM_cons, h0, pure_bind, foldlM_index step S l (s + 1) fun i hi ↦ ?_, List.length_cons,
      Nat.add_right_comm, add_assoc]
    have := h (i + 1) (by rw [List.length_cons]; omega)
    rwa [List.getElem_cons_succ, show s + (i + 1) = s + 1 + i by omega] at this

theorem mapM_mem {α β : Type} (F : α → ChannelM m β) (G : α → β) :
    ∀ (l : List α), (∀ a ∈ l, F a = pure (G a)) → l.mapM F = pure (l.map G)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, pure_bind, mapM_mem F G l fun b hb ↦ h b (List.mem_cons_of_mem a hb),
      pure_bind, List.map_cons]

theorem mapM_range {α : Type} (n : ℕ) (F : ℕ → ChannelM m α) (G : ℕ → α) (h : ∀ i < n, F i = pure (G i)) :
    ((List.range n).mapM F : ChannelM m (List α)) = pure ((List.range n).map G) :=
  mapM_mem F G _ fun i hi ↦ h i (List.mem_range.mp hi)

theorem sumList_range (n : ℕ) (F G : ℕ → E) (h : ∀ i < n, F i = G i) :
    (Spec.Scalar.sumList ((List.range n).map F) : ChannelM m E) = pure (Keccak.sum n G) := by
  rw [Pi1.Flock.sumList_eq, esum_eq_sum, sum_eq_map, List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)]

theorem sumMap_range (n : ℕ) (F : ℕ → ChannelM m E) (G : ℕ → E) (h : ∀ i < n, F i = pure (G i)) :
    (Spec.Scalar.sumMap (List.range n) F : ChannelM m E) = pure (Keccak.sum n G) := by
  rw [Spec.Scalar.sumMap, zero_eq, pure_bind, foldlM_mem _ (fun acc i ↦ acc + G i) _ _ fun b i hi ↦ by
    rw [h i (List.mem_range.mp hi), pure_bind, add_eq]]
  rfl

theorem dot_range (n : ℕ) (F G H : ℕ → E) (h : ∀ i < n, F i * G i = H i) :
    (Spec.Scalar.dot ((List.range n).map F) ((List.range n).map G) : ChannelM m E) = pure (Keccak.sum n H) := by
  rw [dot_eq, dot_eq_sum, List.length_map, List.length_range, sum_eq]
  exact congrArg pure (sum_congr rfl fun i hi ↦ by
    rw [getD_map_range _ (mem_range.mp hi), getD_map_range _ (mem_range.mp hi), h i (mem_range.mp hi)])

theorem powLoop_eq : ∀ (fuel : ℕ) (base out : E) (n : ℕ), n < 2 ^ fuel →
    (Spec.Scalar.powLoop fuel base out n : ChannelM m E) = pure (out * base ^ n)
  | 0, _, out, n, h => by
    obtain rfl : n = 0 := by simpa using h
    rw [pow_zero, mul_one]
    rfl
  | fuel + 1, base, out, n, h => by
    rw [Spec.Scalar.powLoop]
    split_ifs with h0 h1
    · rw [h0, pow_zero, mul_one]
    · simp only [mul_eq, square_eq, pure_bind]
      rw [powLoop_eq fuel _ _ _ (by rw [pow_succ] at h; omega), ← sq, ← pow_mul, mul_assoc, ← pow_succ']
      congr 3
      omega
    · simp only [square_eq, pure_bind]
      rw [powLoop_eq fuel _ _ _ (by rw [pow_succ] at h; omega), ← sq, ← pow_mul]
      congr 3
      omega

theorem pow_eq (a : E) (n : ℕ) : (Spec.Scalar.pow a n : ChannelM m E) = pure (a ^ n) := by
  rw [Spec.Scalar.pow, one_eq, pure_bind, powLoop_eq _ _ _ _ (Nat.lt_two_pow_self.trans
    (Nat.pow_lt_pow_right (by norm_num) n.lt_succ_self)), one_mul]

theorem eqKernel_read (l : List E) {d i : ℕ} (hl : l.length = d) (hi : i < 2 ^ d) :
    (eqKernel l)[i]! = Keccak.eqAt l i := by
  rw [Array.getElem!_eq_getD, Pi1.Flock.default_E, eqKernel_getD _ _ (hl ▸ hi), eqAt_eq_prod]

theorem eqKernel_toList (l : List E) {d : ℕ} (hl : l.length = d) :
    (eqKernel l).toList = (List.range (2 ^ d)).map (Keccak.eqAt l) := by
  refine List.ext_getElem (by rw [Array.length_toList, size_eqKernel, hl,
    List.length_map, List.length_range]) fun i h _ ↦ ?_
  rw [Array.length_toList, size_eqKernel, hl] at h
  rw [Array.getElem_toList, eqKernel_getElem, List.getElem_map, List.getElem_range,
    eqAt_eq_prod]

/-! ## `φ`, `ψ` and the moments -/

theorem phi_succ : ∀ (a : E) (k : ℕ), Keccak.phi a (k + 1) = Keccak.phi a k * Keccak.phi a k
  | a, 0 => by rw [Keccak.phi.eq_2, Keccak.phi.eq_1, Keccak.phi.eq_1]
  | a, k + 1 => by rw [Keccak.phi.eq_2 a (k + 1), Keccak.phi.eq_2 a k]; exact phi_succ (a * a) k

theorem phi_eq (a : E) (n : ℕ) : (Generic.phi a n : ChannelM m E) = pure (Keccak.phi a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Generic.phi, Spec.Scalar.squareN, square_eq, pure_bind]
    exact ih (a * a)

theorem psi_eq (a : E) (n : ℕ) : (Generic.psi a n : ChannelM m E) = pure (Keccak.psi a n) := by
  unfold Generic.psi Keccak.psi
  split_ifs
  · rfl
  · exact phi_eq a (192 - n)

theorem moment_eq (r : List E) (x : E) : (Generic.moment r x : ChannelM m E) = pure (Keccak.moment r x) := by
  simp only [Generic.moment, one_eq, add_eq, mul_eq, square_eq, pure_bind]
  rw [foldlM_congr_pure _ (fun (acc : E × E) ri ↦ (acc.1 * (1 + ri * (acc.2 + 1)), acc.2 * acc.2))
    (fun _ _ ↦ rfl), pure_bind]
  rfl

theorem rawMoments_eq (t : E) : (Generic.rawMoments t : ChannelM m (E × E)) = pure (Keccak.rawMoments t) := by
  simp only [Generic.rawMoments, const_eq, add_eq, mul_eq, square_eq, pure_bind, foldlM_pure']
  rfl

/-! ## The factors -/

/-- One fold of `factors` appends `w_i φ^i(λ)` for `i < j`, reading `w` only. -/
theorem factors_step (w : List E) (lam : E) : ∀ j ≤ w.length,
    (List.range j).foldl (fun (p : Array E × E) k ↦ (p.1.push (p.1[k]! * p.2), p.2 * p.2)) (w.toArray, lam) =
      ((w ++ (List.range j).map fun i ↦ w.getD i 0 * Keccak.phi lam i).toArray, Keccak.phi lam j)
  | 0, _ => by simp only [List.range_zero, List.foldl_nil, List.map_nil, List.append_nil, Keccak.phi.eq_1]
  | j + 1, hj => by
    rw [List.range_succ, List.foldl_append, factors_step w lam j (by omega), List.foldl_cons, List.foldl_nil,
      List.map_append, ← List.append_assoc, phi_succ]
    simp only [List.push_toArray, List.map_cons, List.map_nil, List.getElem!_toArray, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left (show j < w.length by omega), List.getD_eq_getElem?_getD, Pi1.Flock.default_E]

theorem factors_outer : ∀ (lams w : List E),
    lams.foldl (fun (a : Array E) lam ↦ ((List.range a.size).foldl
      (fun (p : Array E × E) k ↦ (p.1.push (p.1[k]! * p.2), p.2 * p.2)) (a, lam)).1) w.toArray =
      (lams.foldl (fun w lam ↦ w ++ (List.range w.length).map fun i ↦ w.getD i 0 * Keccak.phi lam i) w).toArray
  | [], _ => rfl
  | lam :: lams, w => by
    rw [List.foldl_cons, List.foldl_cons, List.size_toArray, factors_step w lam _ le_rfl]
    exact factors_outer lams _

theorem factors_eq (lams : List E) : (Generic.factors lams : ChannelM m (List E)) = pure (Keccak.factors lams) := by
  simp only [Generic.factors, one_eq, mul_eq, square_eq, pure_bind]
  rw [foldlM_congr_pure _ fun (a : Array E) lam ↦ ((List.range a.size).foldl
      (fun (p : Array E × E) k ↦ (p.1.push (p.1[k]! * p.2), p.2 * p.2)) (a, lam)).1, pure_bind,
    show (#[1] : Array E) = [1].toArray from rfl, factors_outer]
  · rfl
  · intro a lam
    rw [foldlM_congr_pure _ (fun (p : Array E × E) k ↦ (p.1.push (p.1[k]! * p.2), p.2 * p.2)) (fun _ _ ↦ rfl),
      pure_bind]

/-! ## The cover -/

theorem ends_eq (x : ℕ) :
    Keccak.ends x = if (x + 1) % 5 % 2 = 0 then ((x + 1) % 5, (x + 2) % 5) else ((x + 2) % 5, (x + 1) % 5) := rfl

theorem sum_xi (xi : E) (σ : ℕ) :
    ((List.range 3).map fun i ↦ if 2 * i = σ then ((List.range 4).map (xi ^ ·))[i + 1]! else 0).sum =
      if σ % 2 = 0 ∧ σ < 6 then xi ^ (σ / 2 + 1) else 0 := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceMul,
    getElem!_map_range _ (show 1 < 4 by norm_num), getElem!_map_range _ (show 2 < 4 by norm_num),
    getElem!_map_range _ (show 3 < 4 by norm_num)]
  by_cases h : σ < 6
  · interval_cases σ <;> simp
  · simp only [show (0 = σ) = False by simp; omega, show (2 = σ) = False by simp; omega,
      show (4 = σ) = False by simp; omega, h, and_false, ite_false, add_zero]

theorem cover_eq (slots product even : List E) (xi : E) :
    (Generic.cover slots product even xi : ChannelM m (List E × E)) =
      pure ((List.range slots.length).map
          (Keccak.cover (fun σ ↦ slots.getD σ 0) (fun x ↦ product.getD x 0) even xi).1,
        (Keccak.cover (fun σ ↦ slots.getD σ 0) (fun x ↦ product.getD x 0) even xi).2) := by
  simp only [Generic.cover, add_eq, mul_eq, pure_bind, powers_eq, foldlM_pure', dot_eq, ← ends_eq]
  set first := (List.range 5).foldl (fun (s : List E) x ↦ s.set (Keccak.ends x).2
      (s[(Keccak.ends x).2]! + product[x]! * even[(Keccak.ends x).1 / 2]!)) slots with hfirst
  have hlen : first.length = slots.length := length_foldl_set _ _ _ _
  refine congrArg pure (Prod.ext ?_ ?_)
  · dsimp only
    rw [eq_map_getD (List.foldl _ first _), length_foldl_set, hlen]
    refine List.map_congr_left fun σ hσ ↦ ?_
    rw [List.mem_range] at hσ
    rw [getD_foldl_set_add (2 * ·) _ σ _ _ (by omega), hfirst, getD_foldl_set_add _ _ σ _ _ hσ, sum_xi]
    simp only [Keccak.cover, sum_eq_map, getElem!_eq_getD]
  · rw [show List.drop 1 ((List.range 4).map (xi ^ ·)) = (List.range 3).map (fun i ↦ xi ^ (i + 1)) from rfl,
      dot_eq_sum, List.length_map, List.length_range]
    simp only [Keccak.cover, sum_eq]
    exact sum_congr rfl fun i hi ↦ by rw [getD_map_range _ (mem_range.mp hi)]

/-! ## The round constants -/

theorem foldl_square (u : E) : ∀ n : ℕ,
    (List.range n).foldl (fun (b : E × E) _ ↦ (b.1 * (1 + b.2), b.2 * b.2)) (1, u) =
      ((List.range n).foldl (fun acc i ↦ acc * (1 + u ^ 2 ^ i)) 1, u ^ 2 ^ n)
  | 0 => by rw [List.range_zero, List.foldl_nil, List.foldl_nil, pow_zero, pow_one]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, foldl_square u n, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, pow_succ, pow_mul, sq]

theorem roundConstants_eq (packs : Keccak.Packs) (u v : E) :
    (Generic.roundConstants packs u v : ChannelM m E) = pure (Keccak.roundConstants packs u v) := by
  simp only [Generic.roundConstants, Generic.run, powers_eq, Pi1.Proof.Generic.pow_eq, one_eq, mul_eq,
    add_eq, zero_eq, const_eq, square_eq,
    pure_bind, Pi1.Flock.sumList_eq, Pi1.Flock.ite_pure, Pi1.Flock.sumMap_pure, foldlM_pure', foldl_square]
  simp only [getElem!_map_range _ (show 1 < 5 by norm_num), getElem!_map_range _ (show 4 < 5 by norm_num),
    getElem!_map_range _ (show 64 < 65 by norm_num), pow_one, ← pow_succ, esum_eq_sum, ← sum_eq_map,
    sum_map_filter, foldl_add_range, zero_add, Keccak.roundConstants, Nat.reduceAdd]
  congr 3
  simp only [Pi1.Proof.sum_eq]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [getElem!_map_range _ (by have := mem_range.mp hj; omega)]
  refine congrArg (HMul.hMul _) (sum_congr rfl fun z hz ↦ ?_)
  have hz := mem_range.mp hz
  rw [getElem!_map_range _ (by omega), getElem!_map_range _ (by omega : (z + 1) % 64 < 65)]

/-! ## The terminal -/

theorem powTwoPow_succ : ∀ (a : K) (k : ℕ), K.powTwoPow a (k + 1) = K.powTwoPow a k * K.powTwoPow a k
  | a, 0 => by rw [K.powTwoPow.eq_2, K.powTwoPow.eq_1, K.powTwoPow.eq_1]
  | a, k + 1 => by rw [K.powTwoPow.eq_2 a (k + 1), K.powTwoPow.eq_2 a k]; exact powTwoPow_succ (a * a) k

/-- The array `rotated` of `terminal`, set from `c = 63` down, holds `Rot_c`. -/
theorem rotated_read (z j b : E) (eb : Array E) (e : ℕ → E) (he : ∀ c < 64, eb[c]! = e c) {c : ℕ} (hc : c < 64) :
    ((List.range 63).foldl (fun A i ↦ A.set! (63 - i) (z * A[(63 - i + 1) % 64]! + eb[63 - i]! * (1 + j)))
      ((Array.replicate 64 0).set! 0 b))[c]! =
      if c = 0 then b else (List.range (64 - c)).foldl (fun acc i ↦ z * acc + e (63 - i) * (1 + j)) b := by
  let R (c : ℕ) := (List.range (64 - c)).foldl (fun acc i ↦ z * acc + e (63 - i) * (1 + j)) b
  have key : ∀ n ≤ 63, ((List.range n).foldl (fun A i ↦ A.set! (63 - i) (z * A[(63 - i + 1) % 64]! +
      eb[63 - i]! * (1 + j))) ((Array.replicate 64 0).set! 0 b)).size = 64 ∧ ∀ c < 64, (c = 0 ∨ 64 - n ≤ c) →
      ((List.range n).foldl (fun A i ↦ A.set! (63 - i) (z * A[(63 - i + 1) % 64]! + eb[63 - i]! * (1 + j)))
        ((Array.replicate 64 0).set! 0 b))[c]? = some (if c = 0 then b else R c) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, size_set!, Array.size_replicate]
      refine ⟨rfl, fun c _ h ↦ ?_⟩
      obtain rfl : c = 0 := by omega
      rw [getElem?_set!_self _ _ (by rw [Array.size_replicate]; omega), ite_eq_left rfl]
    | succ n ih =>
      intro hn
      obtain ⟨hs, hA⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [size_set!, hs], fun c hc h ↦ ?_⟩
      by_cases hcn : c = 63 - n
      · subst hcn
        have hprev : ((List.range n).foldl (fun A i ↦ A.set! (63 - i) (z * A[(63 - i + 1) % 64]! +
            eb[63 - i]! * (1 + j))) ((Array.replicate 64 0).set! 0 b))[(63 - n + 1) % 64]! = R (64 - n) := by
          rw [getElem!_eq_getElem?_getD, hA _ (Nat.mod_lt _ (by norm_num)) (by omega)]
          by_cases h0 : n = 0
          · subst h0
            rfl
          · rw [ite_eq_right (by omega), show (63 - n + 1) % 64 = 64 - n by omega]
            rfl
        rw [getElem?_set!_self _ _ (by omega), hprev, he _ (by omega), ite_eq_right (by omega)]
        refine congrArg some ?_
        simp only [R, show 64 - (63 - n) = n + 1 by omega, show 64 - (64 - n) = n by omega, List.range_succ,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      · rw [getElem?_set!_ne _ _ (Ne.symm hcn)]
        exact hA c hc (by omega)
  rw [getElem!_eq_getElem?_getD, (key 63 le_rfl).2 c hc (by omega)]
  rfl

/-- `Steps.new` on `E`, with the step `J = φ^6(v^25)` of a round. -/
def stepsOf (v : E) : Generic.Steps E :=
  ⟨(List.range 26).map (v ^ ·), Keccak.sum 5 (fun y ↦ v ^ (5 * y)),
    (List.range 9).map (Keccak.phi (v ^ 25) 6 ^ ·), (List.range 4).map ((Keccak.phi (v ^ 25) 6 ^ 8) ^ ·)⟩

theorem steps_new_eq (v : E) : (Generic.Steps.new v : ChannelM m (Generic.Steps E)) = pure (stepsOf v) := by
  simp only [Generic.Steps.new, powers_eq, pure_bind]
  rw [sumMap_range 5 _ (fun y ↦ v ^ (5 * y)) fun y hy ↦ by rw [getElem!_map_range _ (by omega)], pure_bind,
    getElem!_map_range _ (show 25 < 26 by norm_num), phi_eq, pure_bind]
  simp only [getElem!_map_range _ (show 8 < 9 by norm_num)]
  rfl

omit [LawfulMonad m] in
theorem steps_column_eq (v : E) (x : ℕ) :
    ((stepsOf v).column x : ChannelM m E) = pure (v ^ (x % 5) * Keccak.sum 5 fun y ↦ v ^ (5 * y)) := by
  rw [Generic.Steps.column, mul_eq, stepsOf, getElem!_map_range _ (by omega)]

theorem keccakPi_div {l : ℕ} (hl : l < 25) : keccakPi l / 5 < 5 := by
  unfold keccakPi
  omega

theorem keccakRho_lt : ∀ l < 25, keccakRho.getD l 0 < 64 := by decide

/-- The verifier sets the linear weights at the first factor only, so `f` is not empty. -/
theorem ownTerminal_eq (table : Keccak.Table) (u v : E) (f r : List E) (hr : table.pageLog + 13 ≤ r.length)
    (hf : f ≠ []) :
    (Generic.ownTerminal table u v f r : ChannelM m (Generic.Terminal E)) =
      pure ⟨(List.range 5).map (Keccak.ownTerminal table u v f r).linear,
        (List.range 5).map (Keccak.ownTerminal table u v f r).product⟩ := by
  simp only [Generic.ownTerminal, Pi1.Flock.eqKernel_eq, one_eq, zero_eq, mul_eq, add_eq, const_eq, square_eq,
    pure_bind, List.drop_drop, Nat.add_assoc, Nat.reduceAdd]
  let part (k : ℕ) := Keccak.conjugate table r (Keccak.phi u k) (Keccak.phi v k)
  let S (n : ℕ) : Generic.Terminal E × E × E :=
    (⟨if n = 0 then List.replicate 5 0 else (List.range 5).map (part 0).linear,
      (List.range 5).map fun x ↦ (List.range n).foldl
        (fun acc k ↦ acc + f.getD k 0 * ofK (Keccak.dualDecode k) * (part k).product x) 0⟩,
      Keccak.phi u n, Keccak.phi v n)
  have hS : ((⟨List.replicate 5 0, List.replicate 5 0⟩, u, v) : Generic.Terminal E × E × E) = S 0 := rfl
  rw [hS, foldlM_zipIdx _ S f 0 fun n hn ↦ ?_, pure_bind]
  · have hf0 : f.length ≠ 0 := fun h ↦ hf (List.length_eq_zero_iff.mp h)
    simp only [S, zero_add, hf0, ↓reduceIte]
    rfl
  simp only [S, zero_add]
  rw [steps_new_eq, pure_bind]
  have hbitL : (List.take 6 (List.drop table.pageLog r)).length = 6 := by
    simp only [List.length_take, List.length_drop]; omega
  have hlowL : (List.take 3 (List.drop (table.pageLog + 6) r)).length = 3 := by
    simp only [List.length_take, List.length_drop]; omega
  have hgroupL : (List.take 4 (List.drop (table.pageLog + 9) r)).length = 4 := by
    simp only [List.length_take, List.length_drop]; omega
  set u' := Keccak.phi u n
  set v' := Keccak.phi v n
  set j := Keccak.phi (v' ^ 25) 6
  have hl : ∀ i < 26, (stepsOf v').lanes[i]! = v' ^ i := fun i hi ↦ getElem!_map_range _ hi
  have hp : ∀ i < 9, (stepsOf v').roundPowers[i]! = j ^ i := fun i hi ↦ getElem!_map_range _ hi
  have hg : ∀ i < 4, (stepsOf v').groups[i]! = (j ^ 8) ^ i := fun i hi ↦ getElem!_map_range _ hi
  have hbit : (stepsOf v').bit = v' ^ 25 := hl 25 (by norm_num)
  have htake : (stepsOf v').roundPowers.take 8 = (List.range 8).map (j ^ ·) := by
    rw [stepsOf, ← List.map_take, List.take_range]
    rfl
  rw [htake, eqKernel_toList _ hlowL, show 2 ^ 3 = 8 from rfl, hbit, hp 1 (by norm_num), pow_one, hg 3 (by norm_num)]
  refine eq_of_gives ?_
  refine gives_bind_eq (dot_range 8 _ _ (fun i ↦ j ^ i * Keccak.eqAt (List.take 3 (List.drop (table.pageLog + 6) r)) i)
    fun i _ ↦ rfl) ?_
  set low := Keccak.sum 8 fun i ↦ j ^ i * Keccak.eqAt (List.take 3 (List.drop (table.pageLog + 6) r)) i
  set all : ℕ → E := fun y ↦ low * Keccak.sum 3 fun i ↦ Keccak.eqAt (List.take 4 (List.drop (table.pageLog + 9) r))
    (5 * i + y) * (j ^ 8) ^ i
  refine gives_bind_eq (mapM_range 5 _ all fun y hy ↦ ?_) ?_
  · rw [sumMap_range 3 _ (fun i ↦ Keccak.eqAt (List.take 4 (List.drop (table.pageLog + 9) r)) (5 * i + y) *
      (j ^ 8) ^ i) fun i hi ↦ by rw [eqKernel_read _ hgroupL (by omega), hg i (by omega)], pure_bind]
  set lowR := List.take 3 (List.drop (table.pageLog + 6) r)
  set groupR := List.take 4 (List.drop (table.pageLog + 9) r)
  set bitR := List.take 6 (List.drop table.pageLog r)
  refine gives_bind_eq (mapM_range 5 _ (fun y ↦ j * all y + Keccak.eqAt lowR 7 * Keccak.eqAt groupR (10 + y) *
    (j ^ 8) ^ 3) fun y hy ↦ by
      rw [getElem!_map_range _ hy, eqKernel_read _ hlowL (by norm_num), eqKernel_read _ hgroupL (by omega)]) ?_
  refine gives_bind_eq (sumList_range 5 _ _ fun _ _ ↦ rfl) ?_
  refine gives_bind_eq (dot_range 5 _ _ (fun y ↦ v' ^ (5 * y) * all y) fun y hy ↦ by rw [hl _ (by omega)]) ?_
  refine gives_bind_eq (pow_eq _ _) ?_
  refine gives_bind_eq (Generic.moment_eq _ _) ?_
  refine gives_bind_eq (Generic.moment_eq _ _) ?_
  set CS := Keccak.sum 5 fun y ↦ v' ^ (5 * y)
  set FS := Keccak.sum 5 fun x ↦ j * all x + Keccak.eqAt lowR 7 * Keccak.eqAt groupR (10 + x) * (j ^ 8) ^ 3
  set bits := Keccak.moment bitR (v' ^ 25)
  set pm := u' ^ table.first * Keccak.moment (List.take table.pageLog r ++ List.drop (table.pageLog + 13) r) u'
  let P (x : ℕ) : E := bits * (v' ^ (x % 5) * (j * Keccak.sum 5 fun y ↦ v' ^ (5 * y) * all y) +
    v' ^ ((x + 1) % 5) * CS * FS) + (v' ^ 25 * bits + Keccak.eqAt bitR 63 * (1 + j)) * (v' ^ ((x + 4) % 5) * CS) * FS
  have hP : ∀ x, (part n).product x = pm * P x := fun x ↦ rfl
  refine gives_bind_eq (mapM_range 5 _ P fun x hx ↦ by
    rw [steps_column_eq, pure_bind, steps_column_eq, pure_bind, hl _ (by omega), eqKernel_read _ hbitL (by norm_num)])
    ?_
  refine gives_bind_eq (mapM_range 5 _ (fun x ↦ (List.range (n + 1)).foldl
    (fun acc k ↦ acc + f.getD k 0 * ofK (Keccak.dualDecode k) * (part k).product x) 0) fun x hx ↦ by
      rw [getElem!_map_range _ hx, getElem!_map_range _ hx, List.range_succ (n := n), List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hn, hP, mul_assoc (f[n] * _)]) ?_
  rw [← phi_succ, ← phi_succ]
  by_cases hk : n = 0
  swap
  · rw [ite_eq_right hk]
    exact gives_pure (by simp only [hk, ↓reduceIte, Nat.add_one_ne_zero])
  rw [ite_eq_left hk]
  refine gives_bind_eq (mapM_range 5 _ (fun x ↦ P x + P ((x + 3) % 5)) fun x hx ↦ by
    rw [getElem!_map_range _ hx, getElem!_map_range _ (Nat.mod_lt _ (by norm_num))]) ?_
  refine gives_bind_eq (foldlM_pure' _ _ _) ?_
  refine gives_bind_eq (foldlM_pure' _ _ _) ?_
  refine gives_bind_eq (mapM_mem _ (pm * ·) _ fun _ _ ↦ rfl) ?_
  refine gives_pure ?_
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  subst hk
  rw [eq_map_getD (List.foldl _ _ _), length_foldl_set, List.length_map, List.length_range, List.map_map]
  refine congrArg (fun l ↦ ((⟨l, _⟩ : Generic.Terminal E), _, _)) (List.map_congr_left fun x hx ↦ ?_)
  have hx := List.mem_range.mp hx
  rw [Function.comp_apply, getD_foldl_set_add _ _ x _ _ (by rw [List.length_map, List.length_range]; exact hx),
    getD_map_range _ hx, ← sum_eq_map]
  let rot (c : ℕ) : E := if c = 0 then bits else
    (List.range (64 - c)).foldl (fun acc i ↦ v' ^ 25 * acc + Keccak.eqAt bitR (63 - i) * (1 + j)) bits
  have hrot (c : ℕ) (hc : c < 64) : ((List.range 63).foldl (fun A i ↦ A.set! (63 - i)
      (v' ^ 25 * A[(63 - i + 1) % 64]! + (eqKernel bitR)[63 - i]! *
        (1 + j))) ((Array.replicate 64 0).set! 0 bits))[c]! =
        rot c :=
    rotated_read (v' ^ 25) j _ _ (Keccak.eqAt bitR) (fun c hc ↦ eqKernel_read _ hbitL (by omega)) hc
  have hlin : (part 0).linear x = pm * P x + pm * P ((x + 3) % 5) + Keccak.sum 25 fun l ↦
      if keccakPi l % 5 = x then pm * v' ^ l * all (keccakPi l / 5) * rot (keccakRho.getD l 0) else 0 := rfl
  rw [hlin, mul_add, mul_add, sum_eq, sum_eq, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
  have ha := Finset.mem_range.mp ha
  rw [mul_ite, mul_zero, hl a (by omega), getElem!_map_range _ (keccakPi_div ha), hrot _ (keccakRho_lt a ha)]
  split_ifs <;> ring

theorem combine_eq (a b : ℕ → E) (sel : E) :
    ((List.range 5).mapM (fun x ↦ do
      Spec.Scalar.Channel.add ((List.range 5).map a)[x]! (← Spec.Scalar.Channel.mul sel ((List.range 5).map b)[x]!)) :
        ChannelM m (List E)) = pure ((List.range 5).map fun x ↦ a x + sel * b x) := by
  refine mapM_range _ _ _ fun i hi ↦ ?_
  rw [mul_eq, pure_bind, add_eq, getElem!_map_range _ hi, getElem!_map_range _ hi]

/-- The weights of a table with its nested packs. The nested point reads the four high pack coordinates of a table of
one page, so `r` has the row variables of the table. -/
theorem terminal_eq (t : Keccak.Table) (u v : E) (f r : List E) (hp : t.pageLog ≤ t.log)
    (hr : r.length = t.rowVars) (hf : f ≠ []) :
    (Generic.terminal t u v f r : ChannelM m (Generic.Terminal E)) =
      pure ⟨(List.range 5).map (Keccak.terminal t u v f r).linear,
        (List.range 5).map (Keccak.terminal t u v f r).product⟩ := by
  have hb : t.pageLog + 13 ≤ r.length := by rw [hr]; exact Nat.add_le_add_right hp _
  rw [Generic.terminal, ownTerminal_eq t u v f r hb hf, pure_bind]
  by_cases hs : 0 < t.nestedPacks
  · have hv : t.nestedTable.pageLog + 13 ≤ (t.point r).length := le_of_eq (length_point hs hr).symm
    have hsel : (((r.drop t.log).drop 10).foldlM Spec.Scalar.Channel.mul (r.drop t.log)[9]! : ChannelM m E) =
        pure (Keccak.selector t r) := by
      rw [nestedSelector_eq t hr, getElem!_eq_getD]
      exact foldlM_mem _ _ _ _ fun x y _ ↦ mul_eq x y
    simp only [hs, ↓reduceIte, ownTerminal_eq t.nestedTable u v f _ hv hf, pure_bind,
      hsel, Keccak.terminal]
    rw [combine_eq, pure_bind, combine_eq, pure_bind]
  · simp only [hs, ↓reduceIte, Keccak.terminal]

/-! ## Aligned runs of raw lanes -/

open Spec.Pi1.Keccak (Packs eqAt moment rawMoments phi unit)

def inputRuns : List (ℕ × ℕ) := [(0, 4), (16, 3), (24, 0)]
def outputRuns : List (ℕ × ℕ) := [(25, 0), (26, 1), (28, 2), (32, 4), (48, 1)]

/-- The coordinates from bit m on, including the zero extension. -/
def high (lane : List E) (outside : E) (a m : ℕ) : E :=
  outside * eqAt (lane.drop m) (a / 2 ^ m)

def laneRun (lane : List E) (outside v : E) (base a m : ℕ) : E :=
  high lane outside a m * v ^ (a - base) * moment (lane.take m) v

def runs (lane : List E) (outside v : E) (rs : List (ℕ × ℕ)) (base : ℕ) : E :=
  (rs.map fun (a, m) ↦ laneRun lane outside v base a m).sum

def runConjugate (packs : Packs) (r : List E) (u v : E) (e : Nat → K) : E :=
  let call := r.take 4
  let rawPack := (r.drop 4).take packs.log
  let lane := (r.drop (4 + packs.log)).take 6
  let outside := (r.drop (10 + packs.log)).foldl (fun a x ↦ a * (1 + x)) 1
  let eqLane (i : Nat) : E := eqAt lane i * outside
  let lanes (i : Nat) : E := v ^ i
  let columnSum := Keccak.sum 5 fun y ↦ lanes (5 * y)
  let z := lanes 25
  let j := phi z 6
  let column (x : Nat) : E := lanes (x % 5) * columnSum
  let moments := rawMoments z
  let calls := Keccak.sum 16 fun i ↦ eqAt call i * ofK (e i)
  let rowSum (x : Nat) : E := Keccak.sum 5 fun y ↦ eqLane (x + 5 * y)
  let input := runs lane outside v inputRuns 0 + Keccak.sum 5 fun x ↦ rowSum x * column (x + 1)
  let inputShifted := Keccak.sum 5 fun x ↦ rowSum x * column (x + 4)
  let output := runs lane outside v outputRuns 25
  moment rawPack u * calls * (moments.1 * (input + (j ^ 8) ^ 3 * output) + moments.2 * inputShifted)

/-- Sum from lane `base` through lane `stop - 1`. -/
def lanePrefix (lane : List E) (outside v : E) (base stop : ℕ) : E :=
  ∑ i ∈ range (stop - base), eqAt lane (base + i) * outside * v ^ i

theorem eqAt_aligned (lane : List E) {a m i : ℕ} (hm : m ≤ lane.length)
    (ha : 2 ^ m ∣ a) (hi : i < 2 ^ m) :
    eqAt lane (a + i) = eqAt (lane.take m) i * eqAt (lane.drop m) (a / 2 ^ m) := by
  have hl : (lane.take m).length = m := by simp [hm]
  rw [← eqAt_append _ _ (by rw [hl]; exact hi), List.take_append_drop, hl, Nat.mul_div_cancel' ha, add_comm]

/-- The outside factor can be any field element. -/
theorem laneRun_eq (lane : List E) (outside v : E) {base a m : ℕ} (hm : m ≤ lane.length)
    (ha : 2 ^ m ∣ a) :
    laneRun lane outside v base a m =
      ∑ i ∈ range (2 ^ m), eqAt lane (a + i) * outside * v ^ (a - base + i) := by
  have hl : (lane.take m).length = m := by simp [hm]
  rw [laneRun, high, ← sum_eqAt_pow, hl, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eqAt_aligned lane hm ha (mem_range.mp hi), pow_add]
  ac_rfl

theorem lanePrefix_add (lane : List E) (outside v : E) {base a m : ℕ} (hm : m ≤ lane.length)
    (ha : 2 ^ m ∣ a) (hb : base ≤ a) :
    lanePrefix lane outside v base (a + 2 ^ m) =
      lanePrefix lane outside v base a + laneRun lane outside v base a m := by
  rw [lanePrefix, lanePrefix, show a + 2 ^ m - base = a - base + 2 ^ m by omega,
    sum_range_add, laneRun_eq lane outside v hm ha]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  rw [show base + (a - base + i) = a + i by omega]

/-- A check of adjacency, alignment, and the available low coordinates. -/
def covers (n stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | start, [] => decide (start = stop)
  | start, (a, m) :: rs =>
    decide (start = a ∧ m ≤ n ∧ 2 ^ m ∣ a) && covers n stop (a + 2 ^ m) rs

theorem runs_cover (lane : List E) (outside v : E) {base start stop : ℕ}
    {rs : List (ℕ × ℕ)} (hb : base ≤ start) (hc : covers lane.length stop start rs = true) :
    lanePrefix lane outside v base start + runs lane outside v rs base =
      lanePrefix lane outside v base stop := by
  induction rs generalizing start with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    simp [runs, hc]
  | cons am rs ih =>
    obtain ⟨a, m⟩ := am
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hm, ha⟩, hrest⟩ := hc
    rw [← ih (by omega) hrest, lanePrefix_add lane outside v hm ha hb, add_assoc]
    simp [runs]

/-- Sum over the five columns of five lanes. -/
theorem runs_lanes {lane : List E} (hl : lane.length = 6) (outside v : E) {base : ℕ}
    {rs : List (ℕ × ℕ)} (hc : covers 6 (base + 25) base rs = true) :
    runs lane outside v rs base =
      Keccak.sum 5 fun x ↦ Keccak.sum 5 fun y ↦ eqAt lane (base + x + 5 * y) * outside * v ^ (x + 5 * y) := by
  have h := runs_cover lane outside v (le_refl base) (show covers lane.length (base + 25) base rs = true by
    rw [hl]; exact hc)
  simp only [lanePrefix, Nat.sub_self, range_zero, sum_empty, zero_add, Nat.add_sub_cancel_left] at h
  rw [h, sum_range_25, sum_comm]
  simp only [Pi1.Proof.sum_eq, add_assoc]

theorem input_runs {lane : List E} (hl : lane.length = 6) (outside v : E) (correction : ℕ → E) :
    runs lane outside v inputRuns 0 + Keccak.sum 5 correction =
      Keccak.sum 5 fun x ↦ (Keccak.sum 5 fun y ↦ eqAt lane (x + 5 * y) * outside * v ^ (x + 5 * y)) +
        correction x := by
  rw [runs_lanes hl outside v (by decide)]
  simp only [Nat.zero_add, Pi1.Proof.sum_eq, sum_add_distrib]

theorem output_runs {lane : List E} (hl : lane.length = 6) (outside v : E) :
    runs lane outside v outputRuns 25 =
      Keccak.sum 5 fun x ↦ Keccak.sum 5 fun y ↦ eqAt lane (25 + x + 5 * y) * outside * v ^ (x + 5 * y) :=
  runs_lanes hl outside v (by decide)

theorem runConjugate_eq (s : Packs) {r : List E} (hr : s.callVars + 6 ≤ r.length) (u v : E) (e : ℕ → K) :
    runConjugate s r u v e = Keccak.rawConjugate s r u v e := by
  have hl : ((r.drop (4 + s.log)).take 6).length = 6 := by
    rw [List.length_take, List.length_drop, min_eq_left]
    unfold Packs.callVars at hr
    omega
  unfold runConjugate Keccak.rawConjugate
  dsimp only
  rw [input_runs hl, output_runs hl]

theorem high_eq (lane : List E) (hl : lane.length = 6) (outside : E) (a j : ℕ) :
    (Spec.Pi1.Generic.high lane outside a j : ChannelM m E) = pure (high lane outside a j) := by
  have hr : (List.range 6).drop j = (List.range (6 - j)).map (j + ·) := by
    rw [← List.range'_eq_map_range, List.range_eq_range', List.drop_range', mul_one, zero_add]
  simp only [Spec.Pi1.Generic.high, one_eq, pure_bind, add_eq, Pi1.Flock.ite_pure, mul_eq, foldlM_pure', hr,
    List.foldl_map, ← mul_ite, foldl_mul_range, high, eqAt_eq_prod, List.length_drop, hl]
  refine congrArg pure (congrArg (outside * ·) (prod_congr rfl fun i _ ↦ ?_))
  rw [Nat.testBit_div_two_pow, Nat.add_comm i j, getElem!_eq_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem runs_eq (lane : List E) (hl : lane.length = 6) (outside v : E) (rs : List (ℕ × ℕ)) (base : ℕ)
    (hr : ∀ am ∈ rs, am.1 - base < 26) :
    (Spec.Pi1.Generic.runs lane outside v (stepsOf v).lanes rs base : ChannelM m E) =
      pure (runs lane outside v rs base) := by
  rw [Spec.Pi1.Generic.runs, Spec.Scalar.sumMap, zero_eq, pure_bind,
    foldlM_mem _ (fun acc am ↦ acc + laneRun lane outside v base am.1 am.2) _ _ (by
      intro b am ham
      obtain ⟨a, j⟩ := am
      have ha := hr _ ham
      simp only [high_eq lane hl, pure_bind, mul_eq, Pi1.Proof.Generic.moment_eq, add_eq, laneRun,
        stepsOf, getElem!_map_range _ ha])]
  rw [runs, List.sum_eq_foldl, List.foldl_map]

/-- The raw lanes' weight on `E`, at a point past the call, the pack and the lane coordinates. -/
theorem rawTerminal_eq (packs : Keccak.Packs) (u v : E) (f r : List E) (hr : 10 + packs.log ≤ r.length) :
    (Generic.rawTerminal packs u v f r : ChannelM m E) = pure (Keccak.rawTerminal packs u v f r) := by
  simp only [Generic.rawTerminal, Spec.Pi1.extend, Pi1.Flock.eqKernel_eq, one_eq, zero_eq, mul_eq, add_eq,
    const_eq, square_eq, pure_bind, foldlM_pure', Array.mapM_pure, List.drop_drop]
  let S (n : ℕ) : E × List K × E × E :=
    ((List.range n).foldl (fun acc k ↦ acc + f.getD k 0 *
        runConjugate packs r (Keccak.phi u k) (Keccak.phi v k) fun i ↦ K.powTwoPow (Keccak.unit i) k) 0,
      (List.range 16).map fun i ↦ K.powTwoPow (Keccak.unit i) n, Keccak.phi u n, Keccak.phi v n)
  have hS : ((0, (List.range 16).map Keccak.unit, u, v) : E × List K × E × E) = S 0 := rfl
  rw [hS, foldlM_index _ S f 0 fun n hn ↦ ?_, pure_bind, zero_add]
  · have hl : packs.callVars + 6 ≤ r.length := by unfold Packs.callVars; omega
    simp only [S, Keccak.rawTerminal, runConjugate_eq packs hl]
  simp only [S, zero_add]
  rw [steps_new_eq, pure_bind, show 4 + packs.log + 6 = 10 + packs.log by omega]
  set u' := Keccak.phi u n
  set v' := Keccak.phi v n
  set j := Keccak.phi (v' ^ 25) 6
  have hl : ∀ i < 26, (stepsOf v').lanes[i]! = v' ^ i := fun i hi ↦ getElem!_map_range _ hi
  have hbit : (stepsOf v').bit = v' ^ 25 := hl 25 (by norm_num)
  have hg3 : (stepsOf v').groups[3]! = (j ^ 8) ^ 3 := getElem!_map_range _ (by norm_num)
  have hcallL : (List.take 4 r).length = 4 := by simp only [List.length_take]; omega
  set laneR := List.take 6 (List.drop (4 + packs.log) r)
  have hlaneL : laneR.length = 6 := by simp only [laneR, List.length_take, List.length_drop]; omega
  have hsz : (eqKernel laneR).size = 64 := by rw [size_eqKernel, hlaneL]; rfl
  set outside := List.foldl (fun b a ↦ b * (1 + a)) 1 (List.drop (10 + packs.log) r)
  set CS := Keccak.sum 5 fun y ↦ v' ^ (5 * y)
  set inT : ℕ → E := fun x ↦ (Keccak.sum 5 fun y ↦ Keccak.eqAt laneR (x + 5 * y) * outside) *
    (v' ^ ((x + 1) % 5) * CS)
  set shT : ℕ → E := fun x ↦ (Keccak.sum 5 fun y ↦ Keccak.eqAt laneR (x + 5 * y) * outside) *
    (v' ^ ((x + 4) % 5) * CS)
  let start := runs laneR outside v' inputRuns 0
  let out := runs laneR outside v' outputRuns 25
  rw [hbit, hg3]
  refine eq_of_gives ?_
  refine gives_bind_eq (Pi1.Proof.Generic.rawMoments_eq _) ?_
  refine gives_bind_eq (sumMap_range 16 _ (fun i ↦ Keccak.eqAt (List.take 4 r) i *
    ofK (K.powTwoPow (Keccak.unit i) n)) fun i hi ↦ by
      rw [eqKernel_read _ hcallL (by omega), getElem!_map_range _ hi]) ?_
  refine gives_bind_eq (runs_eq laneR hlaneL outside v' inputRuns 0 (by decide)) ?_
  refine gives_bind_eq (runs_eq laneR hlaneL outside v' outputRuns 25 (by decide)) ?_
  refine gives_bind_eq (a := (start + Keccak.sum 5 inT, Keccak.sum 5 shT)) (eq_of_gives
    (gives_foldlM (fun pre s ↦ s = (start + (pre.map inT).sum, (pre.map shT).sum))
      (fun pre x post s hsplit hs ↦ ?_) (by simp [start]) fun s hs ↦ ?_)) ?_
  · have hx : x < 5 := List.mem_range.mp (mem_of_split hsplit)
    subst hs
    rw [sumMap_range 5 _ (fun y ↦ Keccak.eqAt laneR (x + 5 * y) * outside) fun y hy ↦ by
        rw [map_read _ _ (by rw [hsz]; omega), eqKernel_read _ hlaneL (by omega)], pure_bind,
      steps_column_eq, pure_bind, steps_column_eq, pure_bind]
    refine gives_pure ?_
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, add_assoc]
    rfl
  · exact hs.trans (by rw [sum_eq_map, sum_eq_map])
  refine gives_bind_eq (Pi1.Proof.Generic.moment_eq _ _) (gives_pure ?_)
  have hemb : List.map (fun e ↦ e * e) ((List.range 16).map fun i ↦ K.powTwoPow (Keccak.unit i) n) =
      (List.range 16).map fun i ↦ K.powTwoPow (Keccak.unit i) (n + 1) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ ↦ (powTwoPow_succ _ _).symm
  have hraw : runConjugate packs r u' v' (fun i ↦ K.powTwoPow (Keccak.unit i) n) =
      Keccak.moment (List.take packs.log (List.drop 4 r)) u' *
        (Keccak.sum 16 fun i ↦ Keccak.eqAt (List.take 4 r) i * ofK (K.powTwoPow (Keccak.unit i) n)) *
        ((Keccak.rawMoments (v' ^ 25)).1 * (start + Keccak.sum 5 inT + (j ^ 8) ^ 3 * out) +
          (Keccak.rawMoments (v' ^ 25)).2 * Keccak.sum 5 shT) := rfl
  rw [hemb, ← phi_succ, ← phi_succ, List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem _ _ hn, hraw]
  simp only [mul_assoc, out]

end Pi1.Proof.Generic

end
