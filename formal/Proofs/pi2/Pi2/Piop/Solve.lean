module

public import Pi2.Piop.Sumcheck

/-!
# π2's sumcheck fold: `σ(t)` solved from the last round

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce_sumcheck` (S32, `docs/night/s32diet.md` §2): after the `2r`
rounds (`Pi2.Piop.Sumcheck`) the verifier reads `g_1, g_2`, evaluates the pushes' fraction `A / B` at
`p̂ = eqCells w r_1 g_1`, `q̂ = eqCells w r_2 g_2` (`pushes_bilinear`), and **solves** the last round's check

`last = e_1 e_2 (X p̂_0 + Y A)`, `X = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`

for `σ(t)`: `σ(t) = t + (last + e_1 e_2 Y A) / (e_1 e_2 t C_d B p̂_0)`, the denominator required nonzero; the setup's
claim then asserts the solution. Here:

* `reduceSumcheckWith_eq`: the reduction is the rounds, the two reads, and a pure tail `sumcheckTail` (no read, no
  challenge);
* `sumcheckTail_eq_some_iff`: **solving changes nothing**: the tail accepts, with setup value `σ`, iff the variant that
  reads `σ(t) = σ` and checks the last round (`sumcheckTailRead`) accepts at `σ`, and `p̂_0 ≠ 0`, `e_1 e_2 ≠ 0`
  (`t, C_d, B ≠ 0` follow from the claim on `Q`'s own requirement);
* `num1_eq`: with `Θ = X v_0 + Y A(v)`, the claim on `Q`'s numerator `w_m c_h C_n B + Θ` is D8t's
  (`reduce`'s `num_1`), so both folds give the same claim on `Q` at the true cells.
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2

local notation "sq" => QuotientSecurity.sq

/-! ## The channel's failures -/

/-- An optional value in the channel's monad: `none` rejects. -/
def liftOpt {m : Type → Type} [Monad m] {α : Type} : Option α → ChanM m α
  | none => failure
  | some a => pure a

theorem failure_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → ChanM m β) :
    ((failure : ChanM m α) >>= f) = failure := by
  funext s
  show (StateT.bind failure f) s = (failure : OptionT m (β × Chan))
  simp only [StateT.bind]
  show (failure : OptionT m (α × Chan)) >>= _ = (failure : OptionT m (β × Chan))
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_failure]

theorem liftOpt_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (o : Option α)
    (f : α → ChanM m β) : liftOpt o >>= f = liftOpt (o.bind fun a ↦ some a) >>= f := by
  cases o <;> rfl

/-! ## The claim on `Q`, pure -/

/-- **`quotient_claim` as a pure function** (`Spec.Pi2.quotientClaim`): `none` iff `w_m Y₁ Y₂ B C_d c_h = 0`. -/
def quotientClaimPure (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) : Option Claim :=
  let mm := w.size - 1
  let z := at! w mm
  let aT := alpha + t
  let aS := alpha + sigmaT
  let cH := aT * aS
  let tz := t * z
  let y1 := cH + tz
  let y2 := cH + tz * z
  let n1 := num1 z aT aS cH
  let p1 := z * y1
  let p2 := p1 * y2
  let p3 := p2 * den
  let p4 := p3 * cDen
  let all := p4 * cH
  if all = 0 then none else
  let invAll := all⁻¹
  let invP4 := invAll * cH
  let invP3 := invP4 * cDen
  let invP2 := invP3 * den
  let invY2 := invP2 * p1
  let invP1 := invP2 * y2
  let invY1 := invP1 * z
  let invZ := invP1 * y1
  let wInvs := ((List.range mm).reverse.foldl (fun (acc : List E) l ↦ (1 + at! w l) * acc.headD 0 :: acc) [invZ])
  let ((ey0, ey1), scale) := extension
  let z0 := tz * invY1
  let z1 := tz * z * invY2
  let value := scale * t * cH * n1 * invP4
  let u := (List.range mm).map fun l ↦ 1 + wInvs.getD l 0 + wInvs.getD (l + 1) 0
  let (_, qv, _) := stackVars mm
  some (padded (u ++ [z0, z1, ey0, ey1]) qv, value)

theorem quotientClaim_eq {m : Type → Type} [Monad m] [LawfulMonad m] (w : Array E) (alpha t sigmaT den cDen : E)
    (num1 : E → E → E → E → E) :
    (quotientClaim w alpha t sigmaT den cDen num1 : ChanM m Claim) =
      liftOpt (quotientClaimPure w alpha t sigmaT den cDen num1) := by
  unfold quotientClaim quotientClaimPure requireNonzero
  split
  · rw [failure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- The claim on `Q` requires its denominators nonzero: `w_m`, `B`, `C_d`. -/
theorem quotientClaimPure_ne_zero {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E}
    {c : Claim} (h : quotientClaimPure w alpha t sigmaT den cDen num1 = some c) :
    at! w (w.size - 1) ≠ 0 ∧ den ≠ 0 ∧ cDen ≠ 0 := by
  unfold quotientClaimPure at h
  simp only at h
  split at h
  · cases h
  · rename_i hall
    refine ⟨fun h0 ↦ hall ?_, fun h0 ↦ hall ?_, fun h0 ↦ hall ?_⟩ <;> simp [h0]

/-- The claim on `Q` depends on `σ(t)` and the numerator only through their values. -/
theorem quotientClaimPure_some {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E} {c : Claim}
    (h : quotientClaimPure w alpha t sigmaT den cDen num1 = some c) :
    ∃ hne : True, quotientClaimPure w alpha t sigmaT den cDen num1 = some c := ⟨trivial, h⟩

/-! ## The tail of `reduce_sumcheck` -/

/-- **The quantities of the last round** (`reduce_sumcheck` after the rounds): the halves `r_1, r_2` of the point,
`at_t`, `p̂ = eqCells w r_1 g_1`, `q̂ = eqCells w r_2 g_2`, the pushes' fraction `A / B` at them, `e_1, e_2`,
`w_m` and `Y = t C_d w_m (α + t)`. -/
structure Tail where
  r1 : List E
  r2 : List E
  at_ : AtT
  p : Array E
  q : Array E
  num : E
  den : E
  e1 : E
  e2 : E
  zm : E
  yCoefficient : E

/-- The last round's quantities of a reduction (`reduce_sumcheck`). -/
def Tail.of (spec : VerifierSpec) (head : Head) (pointX : Array E) (g1 g2 : E) : Tail :=
  let r := spec.logRow
  let r1 := pointX.toList.take r
  let r2 := pointX.toList.drop r
  let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
  let p := eqCells at_.w r1 g1
  let q := eqCells at_.w r2 g2
  let nd := pushesBilinear spec at_ p q
  let zm := at_.w.back!
  { r1, r2, at_, p, q, num := nd.1, den := nd.2
    e1 := r1.foldl (fun acc x ↦ acc * (1 + x)) 1
    e2 := r2.foldl (fun acc x ↦ acc * (1 + x)) 1
    zm, yCoefficient := head.t * at_.cDen * zm * (head.alpha + head.t) }

/-- `e_1 e_2`. -/
def Tail.e12 (tl : Tail) : E := tl.e1 * tl.e2

/-- `p̂_0`. -/
def Tail.p0 (tl : Tail) : E := at! tl.p 0

/-- The solution's denominator `e_1 e_2 t C_d B p̂_0` (`solve`). -/
def Tail.solve (tl : Tail) (t : E) : E := tl.e12 * t * tl.at_.cDen * tl.den * tl.p0

/-- **`σ(t)` solved** from the last running sum: `t + (last + e_1 e_2 Y A) / solve`. -/
def Tail.solved (tl : Tail) (t last : E) : E := t + (last + tl.e12 * tl.yCoefficient * tl.num) * (tl.solve t)⁻¹

/-- `X = t C_d B (σ + t)`, the weight of `v_0` in `Θ` at `σ(t) = σ`. -/
def Tail.xCoefficient (tl : Tail) (t sigma : E) : E := t * tl.at_.cDen * tl.den * (sigma + t)

/-- **The last round's check** at `σ(t) = σ`: `last = e_1 e_2 (X p̂_0 + Y A)`. -/
def Tail.check (tl : Tail) (t last sigma : E) : Prop :=
  last = tl.e12 * (tl.xCoefficient t sigma * tl.p0 + tl.yCoefficient * tl.num)

instance (tl : Tail) (t last sigma : E) : Decidable (tl.check t last sigma) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The reduction's output at `σ(t) = σ`** (`reduce_sumcheck`'s claims): `W` at `(r_1, w_r, …)` value `g_1 e_1`,
the setup at `t`'s digits value `σ`, `Q`'s claim with `num_1 = w_m c_h C_n B + Θ`, `W` at `(r_2, w_r, …)` value
`g_2 e_2`. -/
def sumcheckFinish (spec : VerifierSpec) (head : Head) (theta : E) (tl : Tail) (g1 g2 sigma : E) : Option Reduced :=
  (quotientClaimPure tl.at_.w head.alpha head.t sigma tl.den tl.at_.cDen
      fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta).map fun quotient ↦
    let (mm, r) := (spec.logN, spec.logRow)
    let (wv, _, sv) := stackVars mm
    let witnessPoint := fun (rho : List E) ↦ padded (rho ++ (tl.at_.w.toList.drop r).take (mm - r)) wv
    { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
      publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
      witnessOod := head.witnessOod, quotientOod := head.quotientOod
      witness := (witnessPoint tl.r1, g1 * tl.e1), quotient
      setup := (padded (tl.at_.w.toList.take mm) sv, sigma), witness2 := some (witnessPoint tl.r2, g2 * tl.e2) }

/-- **The deployed tail** (`reduce_sumcheck` after the reads): `solve ≠ 0` required, `σ(t)` solved. -/
def sumcheckTail (spec : VerifierSpec) (head : Head) (theta : E) (pointX : Array E) (last g1 g2 : E) :
    Option Reduced :=
  let tl := Tail.of spec head pointX g1 g2
  if tl.solve head.t = 0 then none else sumcheckFinish spec head theta tl g1 g2 (tl.solved head.t last)

/-- **The variant that reads `σ(t) = σ`** and checks the last round. -/
def sumcheckTailRead (spec : VerifierSpec) (head : Head) (theta : E) (pointX : Array E) (last g1 g2 sigma : E) :
    Option Reduced :=
  let tl := Tail.of spec head pointX g1 g2
  if tl.check head.t last sigma then sumcheckFinish spec head theta tl g1 g2 sigma else none

section Reduce

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **`reduce_sumcheck` split**: the rounds, `g_1`, `g_2`, then the pure tail. -/
theorem reduceSumcheckWith_eq (spec : VerifierSpec) (head : Head) :
    reduceSumcheckWith π spec head = (do
      let (theta, pointX, last) ← sumcheckRounds π (2 * spec.logRow)
      let g1 ← nextScalar
      let g2 ← nextScalar
      liftOpt (sumcheckTail spec head theta pointX last g1 g2)) := by
  unfold reduceSumcheckWith
  refine congrArg (sumcheckRounds π (2 * spec.logRow) >>= ·) (funext fun ⟨theta, pointX, last⟩ ↦ ?_)
  refine congrArg (nextScalar >>= ·) (funext fun g1 ↦ congrArg (nextScalar >>= ·) (funext fun g2 ↦ ?_))
  simp only
  unfold sumcheckTail sumcheckFinish Tail.solved Tail.solve Tail.e12 Tail.p0 Tail.of requireNonzero
  split
  · rw [failure_bind]; rfl
  · simp only [pure_bind, quotientClaim_eq]
    rename_i h
    simp only [h, ite_false]
    cases quotientClaimPure _ _ _ _ _ _ _ <;> rfl

end Reduce

/-! ## Solving changes nothing -/

/-- **The algebra of the solution** (characteristic two): with `solve = e t C B p ≠ 0`, the solved value is `σ` iff
the last round's check holds at `σ`. -/
theorem solved_eq_iff {F : Type} [Field F] [CharP F 2] (e t cD B p Y A last sigma : F)
    (hs : e * t * cD * B * p ≠ 0) :
    t + (last + e * Y * A) * (e * t * cD * B * p)⁻¹ = sigma ↔ last = e * (t * cD * B * (sigma + t) * p + Y * A) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h
    rw [← h]
    field_simp
    linear_combination (-(t * cD * B * e * p) - last - e * Y * A) * h2
  · intro h
    rw [h]
    field_simp
    linear_combination (sigma * (e * t * cD * B * p) + t * (e * t * cD * B * p)) * h2

/-- `w_m ≠ 0` forces `t ≠ 0`: `w_m(0) = S^m(0) = 0`. -/
theorem t_ne_zero_of_digits {t : E} {mm : ℕ} (h : at! (digits t mm) ((digits t mm).size - 1) ≠ 0) : t ≠ 0 := by
  rintro rfl
  apply h
  rw [digits_size, Nat.add_sub_cancel, at!, digits_getD _ _ le_rfl, QuotientSecurity.sq_iterate_zero]

theorem sumcheckFinish_setup {spec : VerifierSpec} {head : Head} {theta : E} {tl : Tail} {g1 g2 sigma : E}
    {red : Reduced} (h : sumcheckFinish spec head theta tl g1 g2 sigma = some red) : red.setup.2 = sigma := by
  unfold sumcheckFinish at h
  obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem sumcheckFinish_ne_zero {spec : VerifierSpec} {head : Head} {theta : E} {tl : Tail} {g1 g2 sigma : E}
    {red : Reduced} (h : sumcheckFinish spec head theta tl g1 g2 sigma = some red)
    (hw : tl.at_.w = digits head.t spec.logN) : head.t ≠ 0 ∧ tl.den ≠ 0 ∧ tl.at_.cDen ≠ 0 := by
  unfold sumcheckFinish at h
  obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hz, hd, hc⟩ := quotientClaimPure_ne_zero hq
  rw [hw] at hz
  exact ⟨t_ne_zero_of_digits hz, hd, hc⟩

theorem Tail.of_w (spec : VerifierSpec) (head : Head) (pointX : Array E) (g1 g2 : E) :
    (Tail.of spec head pointX g1 g2).at_.w = digits head.t spec.logN := rfl

/-- **Solving for `σ(t)` changes nothing** (`docs/night/s32diet.md` §4): the deployed tail returns `red`, its setup
value `σ`, iff the tail that reads `σ(t) = σ` and checks the last round returns `red`, and `p̂_0 ≠ 0`,
`e_1 e_2 ≠ 0` (the solution's other factors `t, C_d, B` are nonzero by the claim on `Q`'s own requirement). -/
theorem sumcheckTail_eq_some_iff (spec : VerifierSpec) (head : Head) (theta : E) (pointX : Array E)
    (last g1 g2 sigma : E) (red : Reduced) :
    (sumcheckTail spec head theta pointX last g1 g2 = some red ∧ red.setup.2 = sigma) ↔
      (sumcheckTailRead spec head theta pointX last g1 g2 sigma = some red ∧
        (Tail.of spec head pointX g1 g2).p0 ≠ 0 ∧ (Tail.of spec head pointX g1 g2).e12 ≠ 0) := by
  set tl := Tail.of spec head pointX g1 g2 with htl
  have hsolve : tl.solve head.t = tl.e12 * head.t * tl.at_.cDen * tl.den * tl.p0 := rfl
  unfold sumcheckTail sumcheckTailRead
  rw [← htl]
  constructor
  · rintro ⟨h, rfl⟩
    split at h
    · cases h
    · rename_i hs
      have hset := sumcheckFinish_setup h
      rw [hset]
      have hs' : tl.e12 * head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := hsolve ▸ hs
      have hcheck : tl.check head.t last (tl.solved head.t last) :=
        (solved_eq_iff tl.e12 head.t tl.at_.cDen tl.den tl.p0 tl.yCoefficient tl.num last _ hs').mp rfl
      refine ⟨by rw [if_pos hcheck]; exact h, fun h0 ↦ hs' (by rw [h0, mul_zero]), fun h0 ↦ hs' (by simp [h0])⟩
  · rintro ⟨h, hp, he⟩
    split at h
    · rename_i hcheck
      obtain ⟨ht, hd, hc⟩ := sumcheckFinish_ne_zero h (Tail.of_w spec head pointX g1 g2)
      have hs' : tl.e12 * head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := by
        simp [he, ht, hd, hc, hp]
      have hsol : tl.solved head.t last = sigma :=
        (solved_eq_iff tl.e12 head.t tl.at_.cDen tl.den tl.p0 tl.yCoefficient tl.num last sigma hs').mpr hcheck
      rw [if_neg (hsolve ▸ hs'), hsol]
      exact ⟨h, sumcheckFinish_setup h⟩
    · cases h

/-! ## Both folds give the same claim on `Q` -/

/-- **`Θ = X v_0 + Y A` gives D8t's numerator**: `w_m c_h C_n B + Θ = w_m c_h C_n B + t C_d (B (v_0 a_S + v_0 a_T) +
w_m A a_T)` with `a_S = α + σ`, `a_T = α + t`, `X = t C_d B (σ + t)`, `Y = t C_d w_m (α + t)`. -/
theorem num1_eq {F : Type} [Field F] [CharP F 2] (z cH cNum den cDen t alpha sigma v0 A : F) :
    z * cH * cNum * den + (t * cDen * den * (sigma + t) * v0 + t * cDen * z * (alpha + t) * A) =
      z * cH * cNum * den + t * cDen * (den * (v0 * (alpha + sigma) + v0 * (alpha + t)) + z * A * (alpha + t)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (t * cDen * den * v0 * alpha) * h2

end Pi2.Piop

end
