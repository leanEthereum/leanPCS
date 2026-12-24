-- New here: a table's leaf quotient is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Bytecode

/-!
# A table's leaf quotient

`tableLeafQuotient trace t columns rNovel` divides **`tableNum`** `= R (P Z_pad + Z_act) + P' Z_pad + Z_act` by `w_r`:
`R` the heap block's polynomial, `P`, `P'` the products of the pull and push tuples' fingerprints on the columns'
polynomials (`prodP`, `fingerprintP`, `formP`), `Z_act`, `Z_pad` the active and padding rows' vanishing polynomials
(`vanP` of `activeFactors`, `paddingFactors`). At `ω_i`, `i < 2^r`: an active row's `Z_act` vanishes (`vanP_active`),
and `R P + P'` is zero when the heap's leaf is `P' / P`; a padding row's `Z_pad` vanishes (`vanP_padding`), and
`R + 1` is zero when the heap's leaf is `1` (`HeapFacts.leaf`). Its degree is at most `max(pull, push)(n − 1) +
(n − leastRows r)` (`tableNum_natDegree`), below the verifier's count plus `2^r`.
**`tableLeafQuotient_exact`**, **`tableLeafQuotient_honest`** (`c2Of`'s arguments).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover Spec.KeccakVm
open Membership.Completeness.Novel (nov natDegree_nov_lt digit_monic digit_natDegree)
open Membership.Completeness.Honest (getD_ofFn)

/-! ## Forms and fingerprints on polynomials -/

/-- A monomial's polynomial `c · Π_(i ∈ m) P_i` (`Form::evaluate`'s inner fold). -/
noncomputable def monoP (m : List ℕ) (c : E) (P : ℕ → E[X]) : E[X] := m.foldl (fun x i ↦ x * P i) (C c)

/-- **A form on polynomials** (`formAt`). -/
noncomputable def formP (f : Form) (P : ℕ → E[X]) : E[X] :=
  f.terms.foldl (fun acc t ↦ acc + monoP t.1 t.2 P) 0

/-- **A tuple's fingerprint on polynomials** (`fingerprintAt`). -/
noncomputable def fingerprintP (tuple : List Form) (w : Array E) (β : E) (P : ℕ → E[X]) : E[X] :=
  tuple.zipIdx.foldl (fun acc fs ↦ if fs.2 < w.size then acc + C (w.getD fs.2 0) * formP fs.1 P else acc) (C β)

/-- **The product of tuples' fingerprints** on polynomials. -/
noncomputable def prodP (tuples : List (List Form)) (w : Array E) (β : E) (P : ℕ → E[X]) : E[X] :=
  tuples.foldl (fun acc f ↦ acc * fingerprintP f w β P) 1

theorem monoP_eval (m : List ℕ) (P : ℕ → E[X]) (x : E) :
    ∀ c, (monoP m c P).eval x = m.foldl (fun y i ↦ y * (P i).eval x) c := by
  unfold monoP
  induction m with
  | nil => intro c; simp
  | cons i m ih =>
    intro c
    rw [List.foldl_cons, List.foldl_cons]
    have := ih c
    -- generalize the start
    suffices h : ∀ (a : E[X]) (b : E), a.eval x = b →
        (m.foldl (fun x i ↦ x * P i) a).eval x = m.foldl (fun y i ↦ y * (P i).eval x) b by
      exact h _ _ (by rw [Polynomial.eval_mul, Polynomial.eval_C])
    clear ih this
    induction m with
    | nil => intro a b h; simpa using h
    | cons k m ih2 =>
      intro a b h
      rw [List.foldl_cons, List.foldl_cons]
      exact ih2 _ _ (by rw [Polynomial.eval_mul, h])

theorem formP_eval (f : Form) (P : ℕ → E[X]) (x : E) : (formP f P).eval x = formAt f fun i ↦ (P i).eval x := by
  unfold formP formAt
  suffices h : ∀ (l : List (List ℕ × E)) (a : E[X]) (b : E), a.eval x = b →
      (l.foldl (fun acc t ↦ acc + monoP t.1 t.2 P) a).eval x =
        l.foldl (fun acc (mc : List ℕ × E) ↦ acc + mc.1.foldl (fun y i ↦ y * (P i).eval x) mc.2) b by
    exact h _ 0 0 Polynomial.eval_zero
  intro l
  induction l with
  | nil => intro a b h; simpa using h
  | cons t l ih =>
    intro a b h
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (by rw [Polynomial.eval_add, h, monoP_eval])

theorem fingerprintP_eval (tuple : List Form) (w : Array E) (β : E) (P : ℕ → E[X]) (x : E) :
    (fingerprintP tuple w β P).eval x = fingerprintAt tuple w β fun i ↦ (P i).eval x := by
  unfold fingerprintP fingerprintAt
  suffices h : ∀ (l : List (Form × ℕ)) (a : E[X]) (b : E), a.eval x = b →
      (l.foldl (fun acc fs ↦ if fs.2 < w.size then acc + C (w.getD fs.2 0) * formP fs.1 P else acc) a).eval x =
        l.foldl (fun acc (fs : Form × ℕ) ↦ if fs.2 < w.size then acc + w.getD fs.2 0 * formAt fs.1
          (fun i ↦ (P i).eval x) else acc) b by
    exact h _ _ _ (Polynomial.eval_C)
  intro l
  induction l with
  | nil => intro a b h; simpa using h
  | cons fs l ih =>
    intro a b h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    split_ifs
    · rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h, formP_eval]
    · exact h

theorem prodP_eval (tuples : List (List Form)) (w : Array E) (β : E) (P : ℕ → E[X]) (x : E) :
    (prodP tuples w β P).eval x = tuples.foldl (fun acc f ↦ acc * fingerprintAt f w β fun i ↦ (P i).eval x) 1 := by
  unfold prodP
  suffices h : ∀ (l : List (List Form)) (a : E[X]) (b : E), a.eval x = b →
      (l.foldl (fun acc f ↦ acc * fingerprintP f w β P) a).eval x =
        l.foldl (fun acc f ↦ acc * fingerprintAt f w β fun i ↦ (P i).eval x) b by
    exact h _ 1 1 Polynomial.eval_one
  intro l
  induction l with
  | nil => intro a b h; simpa using h
  | cons f l ih =>
    intro a b h
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (by rw [Polynomial.eval_mul, h, fingerprintP_eval])

/-! ## Degrees of forms and fingerprints -/

theorem foldl_max_ge' {α : Type} (g : ℕ → α → ℕ) (hg : ∀ d a, d ≤ g d a) :
    ∀ (l : List α) (d : ℕ), d ≤ l.foldl g d
  | [], _ => le_rfl
  | a :: l, d => (hg d a).trans (foldl_max_ge' g hg l _)

theorem foldl_max_mono {α : Type} (g : ℕ → α → ℕ) (hm : ∀ d d' a, d ≤ d' → g d a ≤ g d' a) :
    ∀ (l : List α) (d d' : ℕ), d ≤ d' → l.foldl g d ≤ l.foldl g d'
  | [], _, _, h => h
  | a :: l, d, d', h => foldl_max_mono g hm l _ _ (hm d d' a h)

/-- The fold of `Spec.Pi1.tupleDegree` over a form's terms. -/
def termsDeg (d : ℕ) (f : Form) : ℕ := f.terms.foldl (fun d (mc : List ℕ × E) ↦ if mc.2 ≠ 0 then max d mc.1.length else d) d

theorem termsDeg_ge (d : ℕ) (f : Form) : d ≤ termsDeg d f :=
  foldl_max_ge' _ (fun d mc ↦ by split_ifs <;> omega) _ _

theorem termsDeg_mono (f : Form) {d d' : ℕ} (h : d ≤ d') : termsDeg d f ≤ termsDeg d' f :=
  foldl_max_mono _ (fun d d' mc h ↦ by split_ifs <;> omega) _ _ _ h

theorem term_le_termsDeg (f : Form) : ∀ mc ∈ f.terms, mc.2 ≠ 0 → ∀ d, mc.1.length ≤ termsDeg d f := by
  unfold termsDeg
  generalize f.terms = l
  intro mc hmc hc
  induction l with
  | nil => simp at hmc
  | cons a l ih =>
    intro d
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmc with rfl | h
    · have : mc.1.length ≤ (if mc.2 ≠ 0 then max d mc.1.length else d) := by rw [if_pos hc]; omega
      exact this.trans (foldl_max_ge' _ (fun d mc ↦ by split_ifs <;> omega) _ _)
    · exact ih h _

/-- Every nonzero term of a form of the tuple has at most `Spec.Pi1.tupleDegree` factors. -/
theorem term_le_tupleDegree (tuple : List Form) : ∀ f ∈ tuple, ∀ mc ∈ f.terms, mc.2 ≠ 0 →
    mc.1.length ≤ Spec.Pi1.tupleDegree tuple := by
  intro f hf mc hmc hc
  unfold Spec.Pi1.tupleDegree
  refine le_trans ?_ (le_max_right _ _)
  show mc.1.length ≤ tuple.foldl termsDeg 0
  suffices h : ∀ (l : List Form) (d : ℕ), f ∈ l → mc.1.length ≤ l.foldl termsDeg d from h tuple 0 hf
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons g l ih =>
    intro d hfl
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hfl with rfl | h
    · exact (term_le_termsDeg f mc hmc hc d).trans
        (foldl_max_ge' (fun d f ↦ termsDeg d f) (fun d f ↦ termsDeg_ge d f) l _)
    · exact ih _ h

theorem one_le_tupleDegree (tuple : List Form) : 1 ≤ Spec.Pi1.tupleDegree tuple := le_max_left _ _

theorem monoP_natDegree {m : List ℕ} {P : ℕ → E[X]} {D : ℕ} (hP : ∀ i, (P i).natDegree ≤ D) :
    ∀ c, (monoP m c P).natDegree ≤ m.length * D := by
  unfold monoP
  suffices h : ∀ (a : E[X]) (k : ℕ), a.natDegree ≤ k * D →
      (m.foldl (fun x i ↦ x * P i) a).natDegree ≤ (k + m.length) * D by
    intro c; simpa using h (C c) 0 (by simp)
  induction m with
  | nil => intro a k h; simpa using h
  | cons i m ih =>
    intro a k h
    rw [List.foldl_cons, List.length_cons]
    have := ih (a * P i) (k + 1) ((natDegree_mul_le).trans (by rw [add_mul, one_mul]; exact add_le_add h (hP i)))
    rwa [show k + 1 + m.length = k + (m.length + 1) by omega] at this

theorem monoP_zero (m : List ℕ) (P : ℕ → E[X]) : monoP m 0 P = 0 := by
  unfold monoP
  rw [C_0]
  induction m with
  | nil => rfl
  | cons i m ih => rw [List.foldl_cons, zero_mul, ih]

theorem formP_natDegree {f : Form} {P : ℕ → E[X]} {D L : ℕ} (hP : ∀ i, (P i).natDegree ≤ D)
    (hL : ∀ mc ∈ f.terms, mc.2 ≠ 0 → mc.1.length ≤ L) : (formP f P).natDegree ≤ L * D := by
  unfold formP
  suffices h : ∀ (l : List (List ℕ × E)) (a : E[X]), (∀ mc ∈ l, mc.2 ≠ 0 → mc.1.length ≤ L) → a.natDegree ≤ L * D →
      (l.foldl (fun acc t ↦ acc + monoP t.1 t.2 P) a).natDegree ≤ L * D from h _ 0 hL (by simp)
  intro l
  induction l with
  | nil => intro a _ h; exact h
  | cons mc l ih =>
    intro a hl ha
    rw [List.foldl_cons]
    refine ih _ (fun x hx ↦ hl x (by simp [hx])) ((natDegree_add_le _ _).trans (max_le ha ?_))
    by_cases hc : mc.2 = 0
    · rw [hc, monoP_zero]; simp
    · exact (monoP_natDegree hP mc.2).trans (Nat.mul_le_mul_right _ (hl mc (by simp) hc))

theorem fingerprintP_natDegree {tuple : List Form} {w : Array E} {β : E} {P : ℕ → E[X]} {D : ℕ}
    (hP : ∀ i, (P i).natDegree ≤ D) : (fingerprintP tuple w β P).natDegree ≤ Spec.Pi1.tupleDegree tuple * D := by
  unfold fingerprintP
  suffices h : ∀ (l : List (Form × ℕ)) (a : E[X]), (∀ fs ∈ l, fs.1 ∈ tuple) →
      a.natDegree ≤ Spec.Pi1.tupleDegree tuple * D →
      (l.foldl (fun acc fs ↦ if fs.2 < w.size then acc + C (w.getD fs.2 0) * formP fs.1 P else acc) a).natDegree ≤
        Spec.Pi1.tupleDegree tuple * D from
    h _ _ (fun fs hfs ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfs
      rw [List.getElem_zipIdx]; exact List.getElem_mem _) (by simp)
  intro l
  induction l with
  | nil => intro a _ h; exact h
  | cons fs l ih =>
    intro a hl ha
    rw [List.foldl_cons]
    refine ih _ (fun x hx ↦ hl x (by simp [hx])) ?_
    split_ifs
    · refine (natDegree_add_le _ _).trans (max_le ha ((natDegree_C_mul_le _ _).trans ?_))
      exact formP_natDegree hP (fun mc hmc hc ↦ term_le_tupleDegree tuple fs.1 (hl fs (by simp)) mc hmc hc)
    · exact ha

theorem prodP_natDegree {tuples : List (List Form)} {w : Array E} {β : E} {P : ℕ → E[X]} {D : ℕ}
    (hP : ∀ i, (P i).natDegree ≤ D) : (prodP tuples w β P).natDegree ≤ (tuples.map Spec.Pi1.tupleDegree).sum * D := by
  unfold prodP
  suffices h : ∀ (l : List (List Form)) (a : E[X]) (k : ℕ), a.natDegree ≤ k * D →
      (l.foldl (fun acc f ↦ acc * fingerprintP f w β P) a).natDegree ≤ (k + (l.map Spec.Pi1.tupleDegree).sum) * D by
    simpa using h tuples 1 0 (by simp)
  intro l
  induction l with
  | nil => intro a k h; simpa using h
  | cons f l ih =>
    intro a k h
    rw [List.foldl_cons]
    have hstep : (a * fingerprintP f w β P).natDegree ≤ (k + Spec.Pi1.tupleDegree f) * D := by
      refine natDegree_mul_le.trans ?_
      rw [add_mul]; exact add_le_add h (fingerprintP_natDegree hP)
    have := ih _ _ hstep
    simpa [add_assoc] using this

/-! ## The rows' vanishing polynomials -/

/-- **`Π (w_b + ω_a)`** over the factors (`vanishingAt` on polynomials). -/
noncomputable def vanP (factors : List (ℕ × ℕ)) : E[X] :=
  factors.foldl (fun acc ba ↦ acc * (digitPoly ba.1 + C (ofK (pointK ba.2)))) 1

theorem vanP_eval (factors : List (ℕ × ℕ)) (hb : ∀ ba ∈ factors, ba.1 ≤ basisSize) {j : ℕ}
    (hj : j < 2 ^ basisSize) : (vanP factors).eval (ofK (point j)) = ofK (vanishingAt factors j) := by
  unfold vanP vanishingAt
  suffices h : ∀ (l : List (ℕ × ℕ)) (a : E[X]) (b : K), (∀ ba ∈ l, ba.1 ≤ basisSize) → a.eval (ofK (point j)) = ofK b →
      (l.foldl (fun acc ba ↦ acc * (digitPoly ba.1 + C (ofK (pointK ba.2)))) a).eval (ofK (point j)) =
        ofK (l.foldl (fun acc (ba : ℕ × ℕ) ↦ acc * (pointK (j >>> ba.1) + pointK ba.2)) b) from
    h _ 1 1 hb (by rw [Polynomial.eval_one, ofK_one'])
  intro l
  induction l with
  | nil => intro a b _ h; exact h
  | cons ba l ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ (fun x hx ↦ hl x (by simp [hx])) ?_
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, h, digitPoly_eval_ofK, iterate_pointK hj (hl ba (by simp)), ofK_mul',
      FlockSound.Uni.tx_ofK_add]
    rfl

theorem foldl_mul_zero {α : Type} (g : α → K) : ∀ (l : List α), (∃ a ∈ l, g a = 0) → ∀ b : K,
    l.foldl (fun acc a ↦ acc * g a) b = 0
  | [], ⟨_, h, _⟩, _ => by simp at h
  | a :: l, ⟨x, hx, hgx⟩, b => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · rw [hgx, mul_zero]
      clear hx
      induction l generalizing b with
      | nil => rfl
      | cons y l ih => rw [List.foldl_cons, zero_mul]; exact ih 0
    · exact foldl_mul_zero g l ⟨x, h, hgx⟩ _

/-- `vanishingAt` vanishes at a row in one of its cosets. -/
theorem vanishingAt_zero {factors : List (ℕ × ℕ)} {j : ℕ} (h : ∃ ba ∈ factors, j >>> ba.1 = ba.2) :
    vanishingAt factors j = 0 := by
  unfold vanishingAt
  obtain ⟨ba, hba, he⟩ := h
  exact foldl_mul_zero (fun ba : ℕ × ℕ ↦ pointK (j >>> ba.1) + pointK ba.2) factors
    ⟨ba, hba, by show pointK (j >>> ba.1) + pointK ba.2 = 0; rw [he]; exact CharTwo.add_self_eq_zero _⟩ 1

/-- Row `j` in the coset of bit `b` (`2^b ≤ 2^r − j − 1 < 2^(b+1)`): `j >>> b = 2^(r − b) − 2`. -/
theorem shift_coset {r b j : ℕ} (hbr : b < r) (h1 : 2 ^ b ≤ 2 ^ r - j - 1) (h2 : 2 ^ r - j - 1 < 2 ^ (b + 1))
    (hj : j < 2 ^ r) : j >>> b = 2 ^ (r - b) - 2 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hr : 2 ^ r = 2 ^ (r - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  have hb2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
  have hrb : 2 ≤ 2 ^ (r - b) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRB : 2 * 2 ^ b ≤ 2 ^ (r - b) * 2 ^ b := Nat.mul_le_mul_right _ hrb
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul]; omega
  · rw [show 2 ^ (r - b) - 2 + 1 = 2 ^ (r - b) - 1 by omega, Nat.sub_mul, one_mul]; omega

theorem log2_bounds {v : ℕ} (hv : v ≠ 0) : 2 ^ Nat.log2 v ≤ v ∧ v < 2 ^ (Nat.log2 v + 1) :=
  ⟨Nat.log2_self_le hv, Nat.lt_log2_self⟩

/-- The bit of row `j`'s gap: `b = log₂(2^r − j − 1) < r`, with `j` in its coset. -/
theorem gap_bit {r j : ℕ} (hj : j < 2 ^ r) (hgap : 2 ≤ 2 ^ r - j) :
    Nat.log2 (2 ^ r - j - 1) < r ∧ j >>> Nat.log2 (2 ^ r - j - 1) = 2 ^ (r - Nat.log2 (2 ^ r - j - 1)) - 2 := by
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.log2 (2 ^ r - j - 1) := ⟨_, rfl⟩
  rw [← hb]
  have hne : 2 ^ r - j - 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := log2_bounds hne
  rw [← hb] at h1 h2
  have hbr : b < r := by
    by_contra hc
    have : 2 ^ r ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨hbr, shift_coset hbr h1 h2 hj⟩

/-- **An active row is in an active coset**: `Z_act` vanishes there. -/
theorem vanishing_active {rows r j : ℕ} (hj : j < 2 ^ r) (hact : isActive j rows r = true) :
    vanishingAt (activeFactors rows r) j = 0 := by
  apply vanishingAt_zero
  unfold activeFactors
  unfold isActive at hact
  split_ifs with hfull
  · refine ⟨(r, 0), by simp, ?_⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hj]
  · simp only [hfull, if_false, Bool.and_eq_true, decide_eq_true_eq] at hact
    obtain ⟨hgap, hbit⟩ := hact
    obtain ⟨hbr, hsh⟩ := gap_bit hj hgap
    refine ⟨(Nat.log2 (2 ^ r - j - 1), 2 ^ (r - Nat.log2 (2 ^ r - j - 1)) - 2), ?_, hsh⟩
    rw [List.mem_filterMap]
    refine ⟨Nat.log2 (2 ^ r - j - 1), by simpa using hbr, ?_⟩
    rw [if_pos hbit]

/-- **A padding row is in a padding coset** (or is the last row): `Z_pad` vanishes there. -/
theorem vanishing_padding {rows r j : ℕ} (hj : j < 2 ^ r) (hact : isActive j rows r = false) :
    vanishingAt (paddingFactors rows r) j = 0 := by
  apply vanishingAt_zero
  unfold paddingFactors
  unfold isActive at hact
  split_ifs with hfull
  · simp [hfull] at hact
  · by_cases hlast : 2 ^ r - j < 2
    · refine ⟨(0, 2 ^ r - 1), by simp, ?_⟩
      simp only [Nat.shiftRight_zero]; omega
    · have hgap : 2 ≤ 2 ^ r - j := by omega
      simp only [hfull, if_false, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hact
      have hbit : rows.testBit (Nat.log2 (2 ^ r - j - 1)) = false := by
        rcases hact with h | h
        · omega
        · exact h
      obtain ⟨hbr, hsh⟩ := gap_bit hj hgap
      refine ⟨(Nat.log2 (2 ^ r - j - 1), 2 ^ (r - Nat.log2 (2 ^ r - j - 1)) - 2), ?_, hsh⟩
      rw [List.mem_append]
      left
      rw [List.mem_filterMap]
      refine ⟨Nat.log2 (2 ^ r - j - 1), by simpa using hbr, ?_⟩
      rw [hbit]; rfl

/-! ## The degrees of the vanishing polynomials -/

theorem vanP_natDegree (factors : List (ℕ × ℕ)) :
    (vanP factors).natDegree ≤ (factors.map fun ba ↦ 2 ^ ba.1).sum := by
  unfold vanP
  suffices h : ∀ (l : List (ℕ × ℕ)) (a : E[X]) (k : ℕ), a.natDegree ≤ k →
      (l.foldl (fun acc ba ↦ acc * (digitPoly ba.1 + C (ofK (pointK ba.2)))) a).natDegree ≤
        k + (l.map fun ba ↦ 2 ^ ba.1).sum by simpa using h factors 1 0 (by simp)
  intro l
  induction l with
  | nil => intro a k h; simpa using h
  | cons ba l ih =>
    intro a k h
    rw [List.foldl_cons]
    have hd : (digitPoly ba.1 + C (ofK (pointK ba.2)) : E[X]).natDegree ≤ 2 ^ ba.1 :=
      (natDegree_add_le _ _).trans (max_le (by rw [digit_natDegree]) (by rw [natDegree_C]; positivity))
    have := ih _ (k + 2 ^ ba.1) ((natDegree_mul_le).trans (add_le_add h hd))
    simpa [add_assoc] using this

theorem sum_filterMap_bits (u r : ℕ) (P : Bool → Bool) :
    (((List.range r).reverse.filterMap fun b ↦ if P (u.testBit b) then some (b, 2 ^ (r - b) - 2) else none).map
      fun ba ↦ 2 ^ ba.1).sum = ∑ b ∈ range r, if P (u.testBit b) then 2 ^ b else 0 := by
  rw [← list_sum_range]
  have key : ∀ l : List ℕ, ((l.filterMap fun b ↦ if P (u.testBit b) then some (b, 2 ^ (r - b) - 2) else none).map
      fun ba ↦ 2 ^ ba.1).sum = (l.map fun b ↦ if P (u.testBit b) then 2 ^ b else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.filterMap_cons, List.map_cons, List.sum_cons]; split_ifs <;> simp [ih]
  rw [key, List.map_reverse, List.sum_reverse]

theorem sum_pow_range (r : ℕ) : ∑ b ∈ range r, 2 ^ b = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega

/-- `Z_act`'s degree is at most `2^r`. -/
theorem vanP_active_natDegree {rows r : ℕ} (hrows : rows < 2 ^ r ∨ rows = 2 ^ r) :
    (vanP (activeFactors rows r) : E[X]).natDegree ≤ 2 ^ r := by
  refine (vanP_natDegree _).trans ?_
  unfold activeFactors
  split_ifs with hfull
  · simp
  · rw [show (fun b ↦ if rows.testBit b then some (b, 2 ^ (r - b) - 2) else none) =
        (fun b ↦ if id (rows.testBit b) then some (b, 2 ^ (r - b) - 2) else none) from rfl,
      sum_filterMap_bits rows r id]
    simp only [id]
    rw [sum_bits r rows (by omega)]
    omega

/-- `Z_pad`'s degree is `2^r − rows` at most. -/
theorem vanP_padding_natDegree {rows r : ℕ} (hrows : rows ≤ 2 ^ r) :
    (vanP (paddingFactors rows r) : E[X]).natDegree ≤ 2 ^ r - rows := by
  refine (vanP_natDegree _).trans ?_
  unfold paddingFactors
  split_ifs with hfull
  · simp
  · rw [List.map_append, List.sum_append]
    rw [show (fun b ↦ if rows.testBit b then none else some (b, 2 ^ (r - b) - 2)) =
        (fun b ↦ if (!rows.testBit b) then some (b, 2 ^ (r - b) - 2) else none) from by
          funext b; cases rows.testBit b <;> rfl,
      sum_filterMap_bits rows r (fun x ↦ !x)]
    have hs := sum_bits r rows (by omega)
    have hall := sum_pow_range r
    have hsplit : ∑ b ∈ range r, (if (!rows.testBit b) = true then 2 ^ b else 0) +
        ∑ b ∈ range r, (if rows.testBit b then 2 ^ b else 0) = ∑ b ∈ range r, 2 ^ b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by cases rows.testBit b <;> simp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, add_zero]
    omega

/-! ## The numerator -/

/-- **Table `t`'s leaf numerator** `R (P Z_pad + Z_act) + P' Z_pad + Z_act`, the columns' polynomials from their
novel coefficients. -/
noncomputable def tableNum (trace : Trace) (t : ℕ) (columns : Array (Array K)) (R : E[X]) (w : Array E) (β : E) :
    E[X] :=
  let table := Spec.KeccakVm.tables.getD t default
  let r := trace.shape.heights.getD t 0
  let rows := trace.shape.tableRows.getD t 0
  let P := fun c ↦ memPoly r (columns.getD c #[])
  R * (prodP table.flushes.pull w β P * vanP (paddingFactors rows r) + vanP (activeFactors rows r)) +
    prodP table.flushes.push w β P * vanP (paddingFactors rows r) + vanP (activeFactors rows r)

/-- **The numerator's degree** is below the verifier's count plus `2^r`. -/
theorem tableNum_natDegree {trace : Trace} {t : ℕ} (columns : Array (Array K)) {R : E[X]} (w : Array E) (β : E)
    (hr : 2 ≤ trace.shape.heights.getD t 0)
    (hrows : 2 ^ (trace.shape.heights.getD t 0 - 1) < trace.shape.tableRows.getD t 0 ∧
      trace.shape.tableRows.getD t 0 ≤ 2 ^ trace.shape.heights.getD t 0)
    (hpull : (Spec.KeccakVm.tables.getD t default).flushes.pull ≠ [])
    (hR : R.natDegree < 2 ^ trace.shape.heights.getD t 0) :
    (tableNum trace t columns R w β).natDegree <
      Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) (trace.shape.heights.getD t 0) +
        2 ^ trace.shape.heights.getD t 0 := by
  set table := Spec.KeccakVm.tables.getD t default
  set r := trace.shape.heights.getD t 0 with hr'
  set rows := trace.shape.tableRows.getD t 0
  set n := 2 ^ r with hn
  set pS := (table.flushes.pull.map Spec.Pi1.tupleDegree).sum
  set qS := (table.flushes.push.map Spec.Pi1.tupleDegree).sum
  have hn4 : 4 ≤ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hhalf : n = 2 * 2 ^ (r - 1) := by rw [hn, ← pow_succ']; congr 1; omega
  have hpS : 1 ≤ pS := by
    obtain ⟨f, l, hfl⟩ := List.exists_cons_of_ne_nil hpull
    simp only [pS, hfl, List.map_cons, List.sum_cons]
    have := one_le_tupleDegree f; omega
  have hlr : Spec.Pi1.leastRows r = 2 ^ (r - 1) + 1 := by unfold Spec.Pi1.leastRows; rw [if_neg (by omega)]
  have hP : ∀ c, (memPoly r (columns.getD c #[])).natDegree ≤ n - 1 := fun c ↦ by
    have := natDegree_memPoly_lt r (columns.getD c #[]); omega
  have hPull := prodP_natDegree (tuples := table.flushes.pull) (w := w) (β := β) hP
  have hPush := prodP_natDegree (tuples := table.flushes.push) (w := w) (β := β) hP
  change _ ≤ pS * (n - 1) at hPull
  change _ ≤ qS * (n - 1) at hPush
  set M := max (1 + pS) qS * (n - 1) with hM
  set A := pS * (n - 1) with hA
  set B := qS * (n - 1) with hB
  have hMA : n - 1 + A ≤ M := by
    have e : (1 + pS) * (n - 1) = n - 1 + A := by rw [hA]; ring
    rw [← e]; exact Nat.mul_le_mul_right _ (le_max_left _ _)
  have hMB : B ≤ M := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hA1 : n - 1 ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_left _ hpS
  set D := M + (n - Spec.Pi1.leastRows r) with hD
  have hnD : n - 1 + n ≤ D := by rw [hD, hlr]; omega
  have hZa : (vanP (activeFactors rows r) : E[X]).natDegree ≤ n := vanP_active_natDegree (by omega)
  have hZp : (vanP (paddingFactors rows r) : E[X]).natDegree ≤ n - Spec.Pi1.leastRows r :=
    (vanP_padding_natDegree hrows.2).trans (by rw [hlr]; omega)
  have hND : (tableNum trace t columns R w β).natDegree ≤ D := by
    unfold tableNum
    simp only
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 := (natDegree_mul_le (p := prodP table.flushes.pull w β fun c ↦ memPoly r (columns.getD c #[]))
        (q := vanP (paddingFactors rows r))).trans (add_le_add hPull hZp)
      have hin := (natDegree_add_le (prodP table.flushes.pull w β (fun c ↦ memPoly r (columns.getD c #[])) *
        vanP (paddingFactors rows r)) (vanP (activeFactors rows r))).trans (max_le_max h1 hZa)
      have hRn : R.natDegree ≤ n - 1 := by omega
      refine (add_le_add hRn hin).trans ?_
      rcases le_total (A + (n - Spec.Pi1.leastRows r)) n with hc | hc
      · rw [max_eq_right hc]; omega
      · rw [max_eq_left hc]; omega
    · exact natDegree_mul_le.trans ((add_le_add hPush hZp).trans (by omega))
    · exact hZa.trans (by omega)
  have hcount : Spec.Pi1.tableLeafCount table r = D - n + 1 := by
    unfold Spec.Pi1.tableLeafCount Spec.Pi1.degree; rfl
  rw [hcount]
  omega

/-! ## The piece -/

/-- `tableLeafQuotient`'s piece. -/
def tablePiece (trace : Trace) (t : ℕ) (columns : Array (Array K)) (rNovel : Array E) (weights : Array E) (beta : E)
    (first p : ℕ) : Array E :=
  let table := Spec.KeccakVm.tables.getD t default
  let r := trace.shape.heights.getD t 0
  let rows := trace.shape.tableRows.getD t 0
  let (act, pad) := (activeFactors rows r, paddingFactors rows r)
  let cols := columns.map fun c ↦ if c.isEmpty then #[] else valuesOnK r c first p
  let rv := valuesOnE r rNovel first p
  Array.ofFn (n := 2 ^ p) fun i ↦
    let j := first + i.val
    let col := fun c ↦ ofK ((cols.getD c #[]).getD i.val 0)
    let pull := table.flushes.pull.foldl (fun acc f ↦ acc * fingerprintAt f weights beta col) 1
    let push := table.flushes.push.foldl (fun acc f ↦ acc * fingerprintAt f weights beta col) 1
    let (za, zp) := (ofK (vanishingAt act j), ofK (vanishingAt pad j))
    (rv.getD i.val 0 * (pull * zp + za) + push * zp + za) * wInv r j

theorem tableLeafQuotient_eq (trace : Trace) (t : ℕ) (columns : Array (Array K)) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    tableLeafQuotient trace t columns rNovel weights beta count =
      prefixQuotient (trace.shape.heights.getD t 0) count (tablePiece trace t columns rNovel weights beta) := rfl

theorem activeFactors_le (rows r : ℕ) : ∀ ba ∈ activeFactors rows r, ba.1 ≤ r := by
  intro ba hba
  unfold activeFactors at hba
  split_ifs at hba
  · simp at hba; rw [hba]
  · obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp hba
    split_ifs at he
    · simp at he hb; rw [← he]; omega

theorem paddingFactors_le (rows r : ℕ) : ∀ ba ∈ paddingFactors rows r, ba.1 ≤ r := by
  intro ba hba
  unfold paddingFactors at hba
  split_ifs at hba
  · simp at hba
  · rcases List.mem_append.mp hba with h | h
    · obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp h
      split_ifs at he
      · simp at he hb; rw [← he]; omega
    · simp at h; rw [h]; omega

theorem arr_getD_map {α β : Type} (a : Array α) (f : α → β) (d : β) (d' : α) {c : ℕ} (hc : c < a.size) :
    (a.map f).getD c d = f (a.getD c d') := by
  simp [Array.getD_eq_getD_getElem?, hc]

theorem arr_getD_ge {α : Type} (a : Array α) (d : α) {c : ℕ} (hc : a.size ≤ c) : a.getD c d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hc]

/-- A column's value on a block of points. -/
theorem colValue {r : ℕ} (hr : r ≤ basisSize) {columns : Array (Array K)}
    (hcols : ∀ c < columns.size, (columns.getD c #[]).size = 2 ^ r) {first p : ℕ} (hdiv : 2 ^ p ∣ first)
    (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ} (hi : i < 2 ^ p) (c : ℕ) :
    ofK (((columns.map fun c ↦ if c.isEmpty then #[] else valuesOnK r c first p).getD c #[]).getD i 0) =
      (memPoly r (columns.getD c #[])).eval (ofK (point (first + i))) := by
  by_cases hc : c < columns.size
  · have hs := hcols c hc
    rw [arr_getD_map columns _ #[] #[] hc]
    have hne : (columns.getD c #[]).isEmpty = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [Array.isEmpty_iff_size_eq_zero, hs] at h; exact absurd h (by positivity)
    simp only [hne, Bool.false_eq_true, if_false]
    exact ofK_valuesOnK hr _ hs hdiv hlt hi
  · have h1 : (columns.map fun c ↦ if c.isEmpty then #[] else valuesOnK r c first p).getD c #[] = #[] :=
      arr_getD_ge _ _ (by rw [Array.size_map]; omega)
    have h2 : columns.getD c #[] = #[] := arr_getD_ge _ _ (by omega)
    rw [h1, h2]
    unfold memPoly
    rw [show (fun j ↦ ofK ((#[] : Array K).getD j 0)) = fun _ ↦ (0 : E) from funext fun j ↦ ofK_zero',
      Membership.Completeness.Novel.nov_zero_fun, Polynomial.eval_zero]
    exact ofK_zero'

/-- **The pieces are the numerator's values over `w_r`.** -/
theorem tablePiece_spec {trace : Trace} {t : ℕ} (hr : trace.shape.heights.getD t 0 ≤ basisSize)
    {columns : Array (Array K)}
    (hcols : ∀ c < columns.size, (columns.getD c #[]).size = 2 ^ trace.shape.heights.getD t 0)
    {heap : Array E} {pos : ℕ} (hpos : pos + 2 ^ trace.shape.heights.getD t 0 ≤ heap.size) (w : Array E) (β : E)
    {first p : ℕ} (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    let r := trace.shape.heights.getD t 0
    (tablePiece trace t columns (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) w β first p).size = 2 ^ p ∧
      ∀ i < 2 ^ p, (tablePiece trace t columns (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) w β first p).getD
        i 0 = (tableNum trace t columns (blockPoly r heap pos) w β).eval (ofK (point (first + i))) *
          wInv r (first + i) := by
  intro r
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  unfold tablePiece
  rw [getD_ofFn _ hi]
  simp only
  have hcol : (fun c ↦ ofK (((columns.map fun c ↦ if c.isEmpty then #[] else valuesOnK r c first p).getD c
      #[]).getD i 0)) = fun c ↦ (memPoly r (columns.getD c #[])).eval (ofK (point (first + i))) :=
    funext (colValue hr hcols hdiv hlt hi)
  have hj : first + i < 2 ^ basisSize := by omega
  rw [hcol, blockPoly_valuesOnE hr hpos hdiv hlt hi,
    ← vanP_eval _ (fun ba hba ↦ (activeFactors_le _ _ ba hba).trans hr) hj,
    ← vanP_eval _ (fun ba hba ↦ (paddingFactors_le _ _ ba hba).trans hr) hj]
  unfold tableNum
  simp only
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, prodP_eval, prodP_eval]

/-! ## Exactness -/

/-- **Table `t`'s leaf quotient is exact** when its numerator vanishes on `V_r`. -/
theorem tableLeafQuotient_exact {trace : Trace} {t : ℕ} (hr : 2 ≤ trace.shape.heights.getD t 0)
    (hr30 : trace.shape.heights.getD t 0 ≤ 30)
    (hrows : 2 ^ (trace.shape.heights.getD t 0 - 1) < trace.shape.tableRows.getD t 0 ∧
      trace.shape.tableRows.getD t 0 ≤ 2 ^ trace.shape.heights.getD t 0)
    (hpull : (Spec.KeccakVm.tables.getD t default).flushes.pull ≠ [])
    (hcnt : Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) (trace.shape.heights.getD t 0) +
      2 ^ trace.shape.heights.getD t 0 ≤ 2 ^ 32) {columns : Array (Array K)}
    (hcols : ∀ c < columns.size, (columns.getD c #[]).size = 2 ^ trace.shape.heights.getD t 0)
    {heap : Array E} {pos : ℕ} (hpos : pos + 2 ^ trace.shape.heights.getD t 0 ≤ heap.size) (w : Array E) (β : E)
    (hvan : ∀ j < 2 ^ trace.shape.heights.getD t 0,
      (tableNum trace t columns (blockPoly (trace.shape.heights.getD t 0) heap pos) w β).eval (ofK (point j)) = 0) :
    let r := trace.shape.heights.getD t 0
    let count := Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) r
    ∃ q : ℕ → E, (∀ a, count ≤ a → q a = 0) ∧
      tableNum trace t columns (blockPoly r heap pos) w β = nov 0 basisSize q * digitPoly r ∧
      (tableLeafQuotient trace t columns (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) w β count).novel =
        Array.ofFn (n := T (prefixSizes count (r - 2))) (fun a ↦ q a.val) ∧
      (tableLeafQuotient trace t columns (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) w β count).holds =
        true ∧
      (tableLeafQuotient trace t columns (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) w β count).fits =
        true := by
  intro r count
  have h30 : 2 ^ r ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hr30
  have hr36 : r ≤ basisSize := by unfold basisSize; omega
  have hdeg := tableNum_natDegree columns w β hr hrows hpull (natDegree_blockPoly_lt r heap pos)
  rw [tableLeafQuotient_eq]
  exact prefixQuotient_exact (r := r) (d := r) (by omega) le_rfl hcnt hvan hdeg
    (fun first p _ hdiv _ hlt ↦ tablePiece_spec hr36 hcols hpos w β hdiv hlt)

/-! ## On the honest trace -/

/-- The honest table columns (`c2Of`'s `tableNovel.getD t #[]`). -/
def honestColumns (trace : Trace) (t : ℕ) : Array (Array K) :=
  (trace.tables.getD t #[]).map (novelK (trace.shape.heights.getD t 0))

theorem honestColumns_size (trace : Trace) (t : ℕ) :
    ∀ c < (honestColumns trace t).size, ((honestColumns trace t).getD c #[]).size = 2 ^ trace.shape.heights.getD t 0 := by
  intro c hc
  unfold honestColumns at hc ⊢
  rw [Array.size_map] at hc
  rw [arr_getD_map _ _ #[] #[] hc]
  exact novelK_size _ _

/-- The honest columns' polynomials take the trace's cells on `V_r`. -/
theorem honestColumns_eval (trace : Trace) (t : ℕ) (hr : trace.shape.heights.getD t 0 ≤ basisSize) {j : ℕ}
    (hj : j < 2 ^ trace.shape.heights.getD t 0) (c : ℕ) :
    (memPoly (trace.shape.heights.getD t 0) ((honestColumns trace t).getD c #[])).eval (ofK (point j)) =
      ofK (trace.cell t c j) := by
  unfold honestColumns
  by_cases hc : c < (trace.tables.getD t #[]).size
  · rw [arr_getD_map _ _ #[] #[] hc, memPoly_novelK hr _ hj]
    rfl
  · rw [arr_getD_ge _ _ (by rw [Array.size_map]; omega)]
    unfold Trace.cell
    rw [arr_getD_ge (trace.tables.getD t #[]) #[] (by omega)]
    unfold memPoly
    rw [show (fun j ↦ ofK ((#[] : Array K).getD j 0)) = fun _ ↦ (0 : E) from funext fun j ↦ ofK_zero',
      Membership.Completeness.Novel.nov_zero_fun, Polynomial.eval_zero]
    exact ofK_zero'.symm

/-- **Table `t`'s leaf numerator vanishes on `V_r`** at its block of a heap with its facts. -/
theorem tableNum_vanishes {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block} {t : ℕ}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .table t) (hbr : b.r = trace.shape.heights.getD t 0)
    (hr : trace.shape.heights.getD t 0 ≤ basisSize) :
    ∀ j < 2 ^ trace.shape.heights.getD t 0, (tableNum trace t (honestColumns trace t)
      (blockPoly (trace.shape.heights.getD t 0) heap b.position) weights beta).eval (ofK (point j)) = 0 := by
  intro j hj
  have hpos : b.position + 2 ^ trace.shape.heights.getD t 0 ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  set r := trace.shape.heights.getD t 0
  set rows := trace.shape.tableRows.getD t 0
  have hj36 : j < 2 ^ basisSize := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hr)
  have hcol : (fun c ↦ (memPoly r ((honestColumns trace t).getD c #[])).eval (ofK (point j))) =
      fun c ↦ ofK (trace.cell t c j) := funext (honestColumns_eval trace t hr hj)
  have hleaf := hH.leaf b hb j (by rw [hbr]; exact hj)
  rw [hleaves] at hleaf
  simp only [HeapProof.leafDen, HeapProof.leafNum] at hleaf
  unfold tableNum
  simp only
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, prodP_eval, prodP_eval, hcol,
    vanP_eval _ (fun ba hba ↦ (activeFactors_le _ _ ba hba).trans hr) hj36,
    vanP_eval _ (fun ba hba ↦ (paddingFactors_le _ _ ba hba).trans hr) hj36,
    blockPoly_eval hr hpos hj]
  have hrow : ∀ (tuples : List (List Form)),
      tuples.foldl (fun acc f ↦ acc * fingerprintAt f weights beta fun c ↦ ofK (trace.cell t c j)) 1 =
        HeapProof.rowProduct trace t weights beta tuples j := fun _ ↦ rfl
  rw [hrow, hrow]
  cases hact : isActive j rows r
  · rw [hact] at hleaf
    simp only [Bool.false_eq_true, if_false, mul_one] at hleaf
    rw [vanishing_padding hj hact, ofK_zero', mul_zero, mul_zero, zero_add, add_zero, hleaf, one_mul,
      CharTwo.add_self_eq_zero]
  · rw [hact] at hleaf
    simp only [if_true] at hleaf
    rw [vanishing_active hj hact, ofK_zero', add_zero, add_zero, ← mul_assoc, hleaf, ← add_mul,
      CharTwo.add_self_eq_zero, zero_mul]

/-- **Table `t`'s leaf quotient on the honest trace** (`c2Of`'s arguments, the table's block of the heap): exact, its
check holds, it fits. -/
theorem tableLeafQuotient_honest {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block} {t : ℕ}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .table t) (hbr : b.r = trace.shape.heights.getD t 0)
    (hr : 2 ≤ trace.shape.heights.getD t 0) (hr30 : trace.shape.heights.getD t 0 ≤ 30)
    (hrows : 2 ^ (trace.shape.heights.getD t 0 - 1) < trace.shape.tableRows.getD t 0 ∧
      trace.shape.tableRows.getD t 0 ≤ 2 ^ trace.shape.heights.getD t 0)
    (hpull : (Spec.KeccakVm.tables.getD t default).flushes.pull ≠ [])
    (hcnt : Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) (trace.shape.heights.getD t 0) +
      2 ^ trace.shape.heights.getD t 0 ≤ 2 ^ 32) :
    let r := trace.shape.heights.getD t 0
    let count := Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) r
    ∃ q : ℕ → E, (∀ a, count ≤ a → q a = 0) ∧
      tableNum trace t (honestColumns trace t) (blockPoly r heap b.position) weights beta =
        nov 0 basisSize q * digitPoly r ∧
      (tableLeafQuotient trace t (honestColumns trace t)
          (coefficientsE r 0 (heap.extract b.position (b.position + 2 ^ r))) weights beta count).novel =
        Array.ofFn (n := T (prefixSizes count (r - 2))) (fun a ↦ q a.val) ∧
      (tableLeafQuotient trace t (honestColumns trace t)
          (coefficientsE r 0 (heap.extract b.position (b.position + 2 ^ r))) weights beta count).holds = true ∧
      (tableLeafQuotient trace t (honestColumns trace t)
          (coefficientsE r 0 (heap.extract b.position (b.position + 2 ^ r))) weights beta count).fits = true := by
  have hr36 : trace.shape.heights.getD t 0 ≤ basisSize := by unfold basisSize; omega
  have hpos : b.position + 2 ^ trace.shape.heights.getD t 0 ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  exact tableLeafQuotient_exact hr hr30 hrows hpull hcnt (honestColumns_size trace t) hpos weights beta
    (tableNum_vanishes hH hb hleaves hbr hr36)

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.tableNum_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.tableNum_natDegree

/-- info: 'Pi1.Complete.Core.Quot.tableLeafQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.tableLeafQuotient_exact

/-- info: 'Pi1.Complete.Core.Quot.tableLeafQuotient_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.tableLeafQuotient_honest
