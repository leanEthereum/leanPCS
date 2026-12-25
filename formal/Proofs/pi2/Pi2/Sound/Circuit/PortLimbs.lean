module

public import Pi2.Sound.Circuit.Pairs
import Mathlib.Tactic.IntervalCases
public import Pi2.Circuit.Facts

/-!
# π2's compiled circuit: the ports' limbs are the public scalars

A port `J` of the layout is a hole of its row's first cells (`portsOk`), a pair of `adapt L` pushing their fingerprint
(`Spec.Pi2.portFormula`) to its tag `N + J`, where the public side gives the port's value (`Layout.Circuit.portValue`,
the same linear form on the public scalars). The copy argument at every `γ` (`SatAll`) makes the two equal
(`port_eq`), so, comparing `E`'s limbs at `γ = 0` and `γ = 1`: a zero or padding port's three limbs are zero
(`zero_limbs`), the statement port's four limbs are the first four public scalars (`statement_limbs`) and a claim
hash's five limbs its five scalars (`claimHash_limbs`).
-/

@[expose] public section

namespace Pi2.Sound

open Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Circuit
open Pi2.Piop (pairAt InPairAt pushesAt Shape omega cantorOK gammasOf)

variable {L : Layout.Circuit}

/-! ## `E`'s limbs -/

theorem fp2 (a b : K) : kE a + yE * kE b = E.ofLimbs a b 0 := by
  show E.add (ofK a) (E.mul ⟨0, 1, 0⟩ (ofK b)) = _
  simp only [E.add, E.mul, ofK]
  congr 1 <;> ring

theorem fp3 (a b c : K) : kE a + yE * kE b + yE * yE * kE c = E.ofLimbs a b c := by
  show E.add (E.add (ofK a) (E.mul ⟨0, 1, 0⟩ (ofK b))) (E.mul (E.mul ⟨0, 1, 0⟩ ⟨0, 1, 0⟩) (ofK c)) = _
  simp only [E.add, E.mul, ofK]
  congr 1 <;> ring

theorem fp2_inj {a b a' b' : K} (h : kE a + yE * kE b = kE a' + yE * kE b') : a = a' ∧ b = b' := by
  rw [fp2, fp2] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem fp3_inj {a b c a' b' c' : K} (h : kE a + yE * kE b + yE * yE * kE c = kE a' + yE * kE b' + yE * yE * kE c') :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [fp3, fp3] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `kE` is injective. -/
theorem kE_injective {a b : K} (h : kE a = kE b) : a = b := by
  have : (⟨a, 0, 0⟩ : E) = ⟨b, 0, 0⟩ := h
  cases this
  rfl

/-! ## The fingerprints -/

/-- Three limbs' linear form. -/
theorem lin3_eval (a0 a1 a2 : Nat) (cell gammas : Nat → E) :
    (Lin.mk [(Coeff.one, a0), (Coeff.e yE, a1), (Coeff.e (yE * yE), a2)] none).eval cell gammas =
      gammas 0 * (cell a0 + yE * cell a1 + yE * yE * cell a2) := by
  show 0 + 1 * gammas 0 * cell a0 + yE * gammas 0 * cell a1 + yE * yE * gammas 0 * cell a2 = _
  ring

/-- Four limbs' linear form. -/
theorem lin4_eval (a0 a1 a2 a3 : Nat) (cell gammas : Nat → E) :
    (Lin.mk [(Coeff.one, a0), (Coeff.e yE, a1), (Coeff.gammaPow 1, a2), (⟨yE, 1⟩, a3)] none).eval cell gammas =
      gammas 0 * (cell a0 + yE * cell a1) + gammas 1 * (cell a2 + yE * cell a3) := by
  show 0 + 1 * gammas 0 * cell a0 + yE * gammas 0 * cell a1 + 1 * gammas 1 * cell a2 + yE * gammas 1 * cell a3 = _
  ring

/-- Five limbs' linear form. -/
theorem lin5_eval (a0 a1 a2 a3 a4 : Nat) (cell gammas : Nat → E) :
    (Lin.mk [(Coeff.one, a0), (Coeff.e yE, a1), (Coeff.e (yE * yE), a2), (Coeff.gammaPow 1, a3), (⟨yE, 1⟩, a4)]
      none).eval cell gammas =
      gammas 0 * (cell a0 + yE * cell a1 + yE * yE * cell a2) + gammas 1 * (cell a3 + yE * cell a4) := by
  show 0 + 1 * gammas 0 * cell a0 + yE * gammas 0 * cell a1 + yE * yE * gammas 0 * cell a2 +
    1 * gammas 1 * cell a3 + yE * gammas 1 * cell a4 = _
  ring

theorem gammas_one_at (spec : VerifierSpec) (h : 1 ≤ spec.maxGamma) (γ : E) : gammasOf spec γ 1 = γ := by
  unfold gammasOf
  rw [Pi2.Piop.at_powers γ (by omega), pow_one]

/-! ## A port's push -/

/-- Public term `J` of `adapt L` is port `J`'s value at tag `N + J`. -/
theorem adapt_publicTerm {J : Nat} (hJ : J < L.ports.length) :
    (adapt L).publicTerms.getD J default =
      ⟨2 ^ L.logN + J, L.portValue L.publicCounts.1 (L.ports.getD J default).source⟩ := by
  rw [adapt_publicTerms, List.getD_eq_getElem _ _ (by simpa using hJ), List.getD_eq_getElem _ _ hJ]
  simp

/-- `adapt L` has one public term a port. -/
theorem pubJ_adapt : pubJ (adapt L) = L.ports.length := by
  unfold pubJ; rw [adapt_publicTerms]; simp

/-- Term `J`'s tag is `N + J`. -/
theorem tauAll_adapt {J : Nat} (hJ : J < L.ports.length) : tauAll (adapt L) J = 2 ^ L.logN + J := by
  unfold tauAll; rw [adapt_publicTerm hJ]

/-- Port `J`'s position's row's cell `x` is a position. -/
theorem row_cell_lt (hrN : L.logWidth ≤ L.logN) {j x : Nat} (hj : j < 2 ^ L.logN) (hx : x < 2 ^ L.logWidth) :
    j / Lay.width L * Lay.width L + x < 2 ^ L.logN := by
  unfold Lay.width
  have h1 : j / 2 ^ L.logWidth < 2 ^ (L.logN - L.logWidth) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hrN]; exact hj
  calc j / 2 ^ L.logWidth * 2 ^ L.logWidth + x < (j / 2 ^ L.logWidth + 1) * 2 ^ L.logWidth := by
        rw [Nat.add_mul, one_mul]; omega
    _ ≤ 2 ^ (L.logN - L.logWidth) * 2 ^ L.logWidth := Nat.mul_le_mul_right _ h1
    _ = 2 ^ L.logN := by rw [← pow_add, Nat.sub_add_cancel hrN]

/-- **A port's fingerprint is its public value**, at every `γ`, given the copy argument's public side. -/
theorem port_eq (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true) (hS : shapeOk (adapt L) = true)
    (hPo : portsOk L = true) (S : Shape (adapt L)) {wP : E[X]} {w : Nat → K}
    (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x)) {scalars : List E}
    (hpub : ∀ γ : E, ∀ i < 2 ^ L.logN, ∀ j < L.ports.length, L.sigma.getD i 0 = 2 ^ L.logN + j →
      pushesAt (adapt L) wP γ i = pubAll (adapt L) scalars γ j)
    {J : Nat} (hJ : J < L.ports.length) (γ : E) :
    (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x))
        (gammasOf (VerifierSpec.of (adapt L)) γ) =
      (L.portValue L.publicCounts.1 (L.ports.getD J default).source).eval (at! scalars.toArray)
        (gammasOf (VerifierSpec.of (adapt L)) γ) := by
  obtain ⟨hpos, hform, hsig⟩ := portsOk_port hPo hJ
  have hrN : L.logWidth ≤ L.logN := by
    have := shapeOk_spec hS
    rw [adapt_logRow, adapt_logN] at this
    omega
  set pos := (L.ports.getD J default).position
  obtain ⟨q, hq, hin⟩ := block_pair hP (by rw [hform]; intro h; cases h)
  obtain ⟨-, hformq, hrole⟩ := pair_block hB hP hS hq hin
  have h := hpub γ pos hpos J hJ hsig
  rw [Pi2.Piop.pushesAt_inPair (adapt L) wP S γ hq hpos hin, hformq, hform, hrole] at h
  unfold pubAll at h
  rw [adapt_publicTerm hJ] at h
  rw [← h]
  simp only [adaptFormula]
  refine Pi2.Piop.Formula_eval_congr _ (fun x hx ↦ ?_) _
  have hx' : x < 2 ^ L.logWidth := by
    have := S.inRow q hq x
    rw [hformq, hform] at this
    exact this hx
  unfold portLimb
  simp only [Lay.width]
  rw [xor_row _ _ _ hx']
  exact (hw _ (row_cell_lt hrN hpos hx')).symm

/-! ## The limbs, by source -/

/-- **A zero or padding port's limbs are zero.** -/
theorem zero_limbs {cell : Nat → E} {spec : VerifierSpec} {scalars : Array E} {src : Layout.Source}
    (hsrc : src = .zero ∨ src = .pad) (roots : Nat) (c : Layout.Circuit) {a : Nat → K} (hcell : ∀ l, cell l = kE (a l))
    (h : (portFormula (List.range src.limbs)).eval cell (gammasOf spec 0) =
      (c.portValue roots src).eval (at! scalars) (gammasOf spec 0)) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  have hl : src.limbs = 3 := by rcases hsrc with rfl | rfl <;> rfl
  have hv : (c.portValue roots src).eval (at! scalars) (gammasOf spec 0) = 0 := by
    rcases hsrc with rfl | rfl <;> rfl
  rw [hl, hv] at h
  change (Lin.mk [(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.e (yE * yE), 2)] none).eval cell (gammasOf spec 0) = 0 at h
  rw [lin3_eval, gammas_zero, one_mul, hcell, hcell, hcell] at h
  have h0 : kE (a 0) + yE * kE (a 1) + yE * yE * kE (a 2) = kE 0 + yE * kE 0 + yE * yE * kE 0 := by
    rw [h]; show (0 : E) = _; simp [show kE 0 = 0 from rfl]
  exact fp3_inj h0

/-- **The statement port's limbs are the first four public scalars.** -/
theorem statement_limbs {cell : Nat → E} {spec : VerifierSpec} (hmg : 1 ≤ spec.maxGamma) {scalars : Array E}
    (roots : Nat) (c : Layout.Circuit) {a x : Nat → K} (hcell : ∀ l, cell l = kE (a l))
    (hsc : ∀ l, at! scalars l = kE (x l))
    (h : ∀ γ, (portFormula (List.range Layout.Source.statement.limbs)).eval cell (gammasOf spec γ) =
      (c.portValue roots .statement).eval (at! scalars) (gammasOf spec γ)) :
    ∀ l < 4, a l = x l := by
  have h0 := h 0
  have h1 := h 1
  change (Lin.mk [(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.gammaPow 1, 2), (⟨yE, 1⟩, 3)] none).eval cell _ =
    (Lin.mk [(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.gammaPow 1, 2), (⟨yE, 1⟩, 3)] none).eval (at! scalars) _ at h0 h1
  rw [lin4_eval, lin4_eval, gammas_zero, gammas_one_at spec hmg] at h0 h1
  simp only [one_mul, zero_mul, add_zero] at h0 h1
  rw [h0] at h1
  have h2 := add_left_cancel h1
  rw [hcell, hcell, hsc, hsc] at h0
  rw [hcell, hcell, hsc, hsc] at h2
  obtain ⟨e0, e1⟩ := fp2_inj h0
  obtain ⟨e2, e3⟩ := fp2_inj h2
  intro l hl
  interval_cases l <;> assumption

/-- **A claim hash's port's limbs are its five public scalars.** -/
theorem claimHash_limbs {cell : Nat → E} {spec : VerifierSpec} (hmg : 1 ≤ spec.maxGamma) {scalars : Array E}
    (roots : Nat) (c : Layout.Circuit) (i : Nat) {a x : Nat → K} (hcell : ∀ l, cell l = kE (a l))
    (hsc : ∀ l, at! scalars l = kE (x l))
    (h : ∀ γ, (portFormula (List.range (Layout.Source.claimHash i).limbs)).eval cell (gammasOf spec γ) =
      (c.portValue roots (.claimHash i)).eval (at! scalars) (gammasOf spec γ)) :
    ∀ l < 5, a l = x (4 + 5 * i + l) := by
  have h0 := h 0
  have h1 := h 1
  change (Lin.mk [(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.e (yE * yE), 2), (Coeff.gammaPow 1, 3), (⟨yE, 1⟩, 4)]
      none).eval cell _ =
    (Lin.mk [(Coeff.one, 4 + 5 * i), (Coeff.e yE, 4 + 5 * i + 1), (Coeff.e (yE * yE), 4 + 5 * i + 2),
      (Coeff.gammaPow 1, 4 + 5 * i + 3), (⟨yE, 1⟩, 4 + 5 * i + 4)] none).eval (at! scalars) _ at h0 h1
  rw [lin5_eval, lin5_eval, gammas_zero, gammas_one_at spec hmg] at h0 h1
  simp only [one_mul, zero_mul, add_zero] at h0 h1
  rw [h0] at h1
  have h2 := add_left_cancel h1
  rw [hcell, hcell, hcell, hsc, hsc, hsc] at h0
  rw [hcell, hcell, hsc, hsc] at h2
  obtain ⟨e0, e1, e2⟩ := fp3_inj h0
  obtain ⟨e3, e4⟩ := fp2_inj h2
  intro l hl
  interval_cases l <;> assumption

end Pi2.Sound

/-- info: 'Pi2.Sound.port_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.port_eq

end
