module

public import Pi2.Piop.BlockForm
public import Pi2.Piop.S32
public import Pi2.Piop.Multilinear
public import Pi2.Piop.Tail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# π2's block fold: the tail, the line, the identity

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce_block` (S32, `docs/recursion.md`): after `t` the verifier reads
`P`'s four coefficients (`Θ = c₁ + c₂ + c₃`), draws `x`, reads the half row's `2^(r−1)` values `b`, draws `ρ`; it
makes the row's cells `u = blockCells w b` (both halves of `b`), `p = (1 + x) u` on the first half and `x u` on the
second (`blockAtoms`), the pushes' fraction `A / B` at `(p, u)` with the constants weighed `1 + x`
(`pushesWeighted`), and **solves** the check `P(x) = X p₀ + Y A`, `X = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`,
for `σ(t)`; `W`'s one claim folds `b` at `(ρ, ρ², …)`, at `t`'s digit `r − 1` moved by `x`. Here:

* `reduceBlockWith_eq`: the reduction is two reads, two challenges and a pure tail `blockTail`;
* `blockTail_eq_some_iff`: **solving changes nothing**: the tail accepts with setup value `σ` iff the tail that reads
  `σ(t) = σ` and checks `P(x)` (`blockTailRead`) accepts at `σ`, and `p₀ ≠ 0`;
* `blockCells_eq`, `foldCell_half`: the cells of `b` are `mleAt (r−1) b (y(c))`, and the true cells
  `mleAt r a (y(c))` are those of the line `bLine a h X = a + X (a + a_(·+h))` at `X = w_(r−1)` on the first half and
  `w_(r−1) + 1` on the second;
* `blockPoly`: **the true cubic** `P*(μ) = X p₀ + Y A` at the line's values at `w_(r−1) + μ`, of degree at most `3`
  (`blockPoly_natDegree`), whose `P*(0) + P*(1)` is `X v₀ + Y A(v)` at the true cells (`blockPoly_theta`);
* `blockTail_check`: with the true half row (`b` the line at `w_(r−1) + x`), the check at `σ` is `P(x) = P*(x)`;
* `block_theta`: `P = P*` gives `Θ = X v₀ + Y A(v)` and the tail's `B` the pushes' denominator at `v`;
* `blockFinish_quotient_value`: the tail's value on `Q` is D8t's `scale · t · c_h · num₁ / (Z Y₁ Y₂ B C_d)` at
  `Θ = X v₀ + Y A(v)`;
* `block_identity`: then the claim on `Q` is the identity at `t`, as D8t's.
-/

@[expose] public section

namespace Pi2.Piop

open Finset Polynomial LeanVM.Parameters LeanVM.Semantics Spec.Pi2

local notation "sq" => QuotientSecurity.sq

/-! ## The tail of `reduce_block` -/

/-- **The quantities after the reads** (`reduce_block`): `at_t`, the cells `u` of `b`, the atoms `p` and the
constants' weight `k`, the pushes' fraction `A / B` at `(p, u)`, and `Y = t C_d w_m (α + t)`. -/
structure BlockTail where
  at_ : AtT
  u : Array E
  p : Array E
  k : E
  num : E
  den : E
  yCoefficient : E

/-- The tail's quantities at `x` and `b` (`reduce_block`). -/
def BlockTail.of (spec : VerifierSpec) (head : Head) (x : E) (b : Array E) : BlockTail :=
  let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
  let u := blockCells at_.w b spec.logRow
  let atoms := blockAtoms u x
  let fraction := pushesWeighted spec at_ atoms.1 u atoms.2
  { at_, u, p := atoms.1, k := atoms.2, num := fraction.1, den := fraction.2
    yCoefficient := head.t * at_.cDen * at_.w.back! * (head.alpha + head.t) }

/-- `p₀`. -/
def BlockTail.p0 (tl : BlockTail) : E := at! tl.p 0

/-- The solution's denominator `t C_d B p₀` (`solve`). -/
def BlockTail.solve (tl : BlockTail) (t : E) : E := t * tl.at_.cDen * tl.den * tl.p0

/-- **`σ(t)` solved** from `P(x)`: `t + (P(x) + Y A) / solve`. -/
def BlockTail.solved (tl : BlockTail) (t last : E) : E := t + (last + tl.yCoefficient * tl.num) * (tl.solve t)⁻¹

/-- `X = t C_d B (σ + t)`. -/
def BlockTail.xCoefficient (tl : BlockTail) (t sigma : E) : E := t * tl.at_.cDen * tl.den * (sigma + t)

/-- **The check** at `σ(t) = σ`: `P(x) = X p₀ + Y A`. -/
def BlockTail.check (tl : BlockTail) (t last sigma : E) : Prop :=
  last = tl.xCoefficient t sigma * tl.p0 + tl.yCoefficient * tl.num

instance (tl : BlockTail) (t last sigma : E) : Decidable (tl.check t last sigma) :=
  inferInstanceAs (Decidable (_ = _))

/-- `Θ = c₁ + c₂ + c₃`. -/
def thetaOf (c : List E) : E := c.getD 1 0 + c.getD 2 0 + c.getD 3 0

/-- `P(x)`. -/
def lastOf (c : List E) (x : E) : E := c.getD 0 0 + x * (c.getD 1 0 + x * (c.getD 2 0 + x * c.getD 3 0))

/-- **The reduction's output at `σ(t) = σ`** (`reduce_block`'s claims): `W` folding `b` at `(ρ, …, w_(r−1) + x,
w_r, …)`, the setup at `t`'s digits value `σ`, `Q`'s claim with `num₁ = w_m c_h C_n B + Θ`. -/
def blockFinish (spec : VerifierSpec) (head : Head) (theta : E) (tl : BlockTail) (x : E) (b : Array E)
    (rho sigma : E) : Option Reduced :=
  (quotientOpt tl.at_.w head.alpha head.t sigma tl.den tl.at_.cDen
      fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta).map fun quotient ↦
    let (mm, r) := (spec.logN, spec.logRow)
    let (_, _, sv) := stackVars mm
    { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
      publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
      witnessOod := head.witnessOod, quotientOod := head.quotientOod
      witness := witnessByValues b rho (tl.at_.w.set! (r - 1) (at! tl.at_.w (r - 1) + x)) (r - 1) mm, quotient
      setup := (padded (tl.at_.w.toList.take mm) sv, sigma) }

/-- **The deployed tail** (`reduce_block` after the reads): `solve ≠ 0` required, `σ(t)` solved. -/
def blockTail (spec : VerifierSpec) (head : Head) (c : List E) (x : E) (b : Array E) (rho : E) : Option Reduced :=
  let tl := BlockTail.of spec head x b
  if tl.solve head.t = 0 then none else blockFinish spec head (thetaOf c) tl x b rho (tl.solved head.t (lastOf c x))

/-- **The tail that reads `σ(t) = σ`** and checks `P(x)`. -/
def blockTailRead (spec : VerifierSpec) (head : Head) (c : List E) (x : E) (b : Array E) (rho sigma : E) :
    Option Reduced :=
  let tl := BlockTail.of spec head x b
  if tl.check head.t (lastOf c x) sigma then blockFinish spec head (thetaOf c) tl x b rho sigma else none

section Reduce

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **`reduce_block` split**: `P`'s coefficients, `x`, the half row, `ρ`, then the pure tail. -/
theorem reduceBlockWith_eq (spec : VerifierSpec) (head : Head) :
    reduceBlockWith π spec head = (do
      let c ← nextScalars 4
      let x ← sampleWith π
      let b ← nextScalars (2 ^ (spec.logRow - 1))
      let rho ← sampleWith π
      liftOpt (blockTail spec head c x b.toArray rho)) := by
  unfold reduceBlockWith
  refine congrArg (nextScalars 4 >>= ·) (funext fun c ↦ ?_)
  refine congrArg (sampleWith π >>= ·) (funext fun x ↦ ?_)
  refine congrArg (nextScalars _ >>= ·) (funext fun b ↦ ?_)
  refine congrArg (sampleWith π >>= ·) (funext fun rho ↦ ?_)
  unfold blockTail blockFinish BlockTail.solved BlockTail.solve BlockTail.p0 BlockTail.of thetaOf lastOf
    requireNonzero
  dsimp only
  split
  · rw [failure_bind]
    rfl
  · rw [pure_bind, quotientClaim_liftOpt, ← liftOpt_bind_pure]

end Reduce

/-! ## Solving changes nothing -/

/-- **The algebra of the solution** (characteristic two): with `solve = t C B p ≠ 0`, the solved value is `σ` iff the
check holds at `σ`. -/
theorem blockSolved_eq_iff {F : Type} [Field F] [CharP F 2] (t cD B p Y A last sigma : F)
    (hs : t * cD * B * p ≠ 0) :
    t + (last + Y * A) * (t * cD * B * p)⁻¹ = sigma ↔ last = t * cD * B * (sigma + t) * p + Y * A := by
  have h := solved_eq_iff 1 t cD B p Y A last sigma (by simpa using hs)
  simp only [one_mul] at h
  exact h

theorem blockFinish_setup {spec : VerifierSpec} {head : Head} {theta : E} {tl : BlockTail} {x : E} {b : Array E}
    {rho sigma : E} {red : Reduced} (h : blockFinish spec head theta tl x b rho sigma = some red) :
    red.setup.2 = sigma := by
  unfold blockFinish at h
  obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- An accepting `blockFinish`, `w` the digits of `t`, had nonzero `t`, `den` and `cDen`. -/
theorem blockFinish_ne_zero {spec : VerifierSpec} {head : Head} {theta : E} {tl : BlockTail} {x : E}
    {b : Array E} {rho sigma : E} {red : Reduced} (h : blockFinish spec head theta tl x b rho sigma = some red)
    (hw : tl.at_.w = digits head.t spec.logN) : head.t ≠ 0 ∧ tl.den ≠ 0 ∧ tl.at_.cDen ≠ 0 := by
  unfold blockFinish at h
  obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hz, hd, hc⟩ := quotientOpt_ne_zero hq
  rw [hw] at hz
  exact ⟨t_ne_zero_of_digits hz, hd, hc⟩

theorem BlockTail.of_w (spec : VerifierSpec) (head : Head) (x : E) (b : Array E) :
    (BlockTail.of spec head x b).at_.w = digits head.t spec.logN := rfl

/-- **Solving for `σ(t)` changes nothing**: the deployed tail returns `red`, its setup value `σ`, iff the tail that
reads `σ(t) = σ` and checks `P(x)` returns `red`, and `p₀ ≠ 0` (the solution's other factors `t, C_d, B` are nonzero
by the claim on `Q`'s own requirement). -/
theorem blockTail_eq_some_iff (spec : VerifierSpec) (head : Head) (c : List E) (x : E) (b : Array E)
    (rho sigma : E) (red : Reduced) :
    (blockTail spec head c x b rho = some red ∧ red.setup.2 = sigma) ↔
      (blockTailRead spec head c x b rho sigma = some red ∧ (BlockTail.of spec head x b).p0 ≠ 0) := by
  set tl := BlockTail.of spec head x b with htl
  have hsolve : tl.solve head.t = head.t * tl.at_.cDen * tl.den * tl.p0 := rfl
  unfold blockTail blockTailRead
  rw [← htl]
  dsimp only
  constructor
  · rintro ⟨h, rfl⟩
    split at h
    · cases h
    · rename_i hs
      have hset := blockFinish_setup h
      rw [hset]
      have hs' : head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := hsolve ▸ hs
      have hcheck : tl.check head.t (lastOf c x) (tl.solved head.t (lastOf c x)) :=
        (blockSolved_eq_iff head.t tl.at_.cDen tl.den tl.p0 tl.yCoefficient tl.num (lastOf c x) _ hs').mp rfl
      exact ⟨by rw [ite_eq_left hcheck]; exact h, fun h0 ↦ hs' (by rw [h0, mul_zero])⟩
  · rintro ⟨h, hp⟩
    split at h
    · rename_i hcheck
      obtain ⟨ht, hd, hc⟩ := blockFinish_ne_zero h (BlockTail.of_w spec head x b)
      have hs' : head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := by simp [ht, hd, hc, hp]
      have hsol : tl.solved head.t (lastOf c x) = sigma :=
        (blockSolved_eq_iff head.t tl.at_.cDen tl.den tl.p0 tl.yCoefficient tl.num (lastOf c x) sigma hs').mpr
          hcheck
      rw [ite_eq_right (hsolve ▸ hs'), hsol]
      exact ⟨h, blockFinish_setup h⟩
    · cases h

/-! ## The cells of the block fold -/

/-- **The cells of `b`** (`blockCells`): both halves fold the same `2^(r−1)` values, cell `c` is
`mleAt (r−1) b (y(c))`, `y_l(c) = w_l + ω_(c >> l)`. -/
theorem blockCells_spec (w b : Array E) (r : ℕ) :
    (blockCells w b r).size = 2 * 2 ^ (r - 1) ∧ ∀ c < 2 * 2 ^ (r - 1),
      at! (blockCells w b r) c = mleAt (r - 1) (at! b) (fun l ↦ at! w l + omega (c >>> l)) := by
  obtain ⟨hlen, hval⟩ := foldCells_layers cantorOK w (r - 1) [b, b]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hlen hval
  unfold blockCells
  refine ⟨by simp only [List.size_toArray, List.length_map]; exact hlen, fun c hc ↦ ?_⟩
  rw [at!_map_toArray _ (by exact hlen ▸ hc)]
  refine (hval c hc).trans ?_
  have h2 : c >>> (r - 1) < 2 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
  generalize c >>> (r - 1) = n at h2 ⊢
  interval_cases n <;> rfl

/-- The half row's values on the line through the fold values: `b(X)_j = a_j + X (a_j + a_(j+h))`. -/
def bLine (a : ℕ → E) (h : ℕ) (X : E) (j : ℕ) : E := a j + X * (a j + a (j + h))

/-- The line's values as an array of `h`. -/
def bArray (a : ℕ → E) (h : ℕ) (X : E) : Array E := ((List.range h).map (bLine a h X)).toArray

/-- Entry `j` of the half row array is the line `bLine` at `j`. -/
theorem bArray_at (a : ℕ → E) (h : ℕ) (X : E) {j : ℕ} (hj : j < h) : at! (bArray a h X) j = bLine a h X j :=
  at!_map_range h _ hj

/-- **The true cells by halves**: `mleAt r a (y(c))` is the line's `mleAt (r−1)` at `X = y_(r−1)(c)`, which is
`w_(r−1)` on the first half and `w_(r−1) + 1` on the second. -/
theorem foldCell_half (a : ℕ → E) (w : Array E) {r c : ℕ} (hr : 1 ≤ r) (hc : c < 2 ^ r) :
    mleAt r a (fun l ↦ at! w l + omega (c >>> l)) =
      mleAt (r - 1) (bLine a (2 ^ (r - 1)) (at! w (r - 1) + if c < 2 ^ (r - 1) then 0 else 1))
        (fun l ↦ at! w l + omega (c >>> l)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [mleAt_succ]
  have hy : omega (c >>> s) = if c < 2 ^ s then 0 else 1 := by
    split
    · rename_i hlt
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt, omega_zero]
    · rename_i hge
      have h1 : c >>> s = 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hc; linarith : c < 2 ^ s * 2)
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr (by omega : 1 * 2 ^ s ≤ c)
        omega
      rw [h1, show (1 : ℕ) = 2 * 0 + 1 from rfl, omega_two_mul_add_one cantorOK, omega_zero, zero_add]
  refine mleAt_congr s (fun j _ ↦ ?_) _
  simp only [bLine, hy]
  rw [Nat.add_comm j]
  ring

/-- `mleAt` is linear in the table. -/
theorem mleAt_add_mul (r : ℕ) (f g : ℕ → E) (μ : E) (x : ℕ → E) :
    mleAt r (fun j ↦ f j + μ * g j) x = mleAt r f x + μ * mleAt r g x := by
  unfold mleAt
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- `blockAtoms`' atoms: `(1 + x) u` on the first half, `x u` on the second; the weight `1 + x`. -/
theorem blockAtoms_spec (u : Array E) (x : E) :
    (blockAtoms u x).1.size = u.size ∧ (blockAtoms u x).2 = 1 + x ∧
      ∀ c, at! (blockAtoms u x).1 c = halfWeight (u.size / 2) c x * at! u c := by
  refine ⟨by simp [blockAtoms], rfl, fun c ↦ ?_⟩
  unfold blockAtoms halfWeight
  by_cases hc : c < u.size
  · simp [at!, Array.getD_eq_getD_getElem?, hc, Array.getElem_zipIdx]
  · simp [at!, Array.getD_eq_getD_getElem?, hc]

/-- Arrays of one size with the same entries are equal. -/
theorem array_ext_at {u v : Array E} (hs : u.size = v.size) (h : ∀ c < u.size, at! u c = at! v c) : u = v := by
  refine Array.ext hs fun c h1 h2 ↦ ?_
  have := h c h1
  simp only [at!, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

/-- The tail reads `b` only below `2^(r−1)`. -/
theorem BlockTail.of_congr (spec : VerifierSpec) (head : Head) (x : E) {b b' : Array E}
    (h : ∀ j < 2 ^ (spec.logRow - 1), at! b j = at! b' j) :
    BlockTail.of spec head x b = BlockTail.of spec head x b' := by
  have hu : blockCells (digits head.t spec.logN) b spec.logRow = blockCells (digits head.t spec.logN) b' spec.logRow := by
    obtain ⟨hs, hv⟩ := blockCells_spec (digits head.t spec.logN) b spec.logRow
    obtain ⟨hs', hv'⟩ := blockCells_spec (digits head.t spec.logN) b' spec.logRow
    refine array_ext_at (hs.trans hs'.symm) fun c hc ↦ ?_
    rw [hs] at hc
    rw [hv c hc, hv' c hc]
    exact mleAt_congr _ h _
  unfold BlockTail.of
  dsimp only
  rw [show (atT spec head.scalars.toArray head.alpha head.gamma head.t).w = digits head.t spec.logN from rfl, hu]

/-! ## The true cubic -/

section Cubic

variable (spec : VerifierSpec) (head : Head) (a : ℕ → E) (sigma : E)

/-- The line's tail at `μ`: the half row the line gives at `w_(r−1) + μ`. -/
def lineTail (μ : E) : BlockTail :=
  BlockTail.of spec head μ
    (bArray a (2 ^ (spec.logRow - 1)) (at! (digits head.t spec.logN) (spec.logRow - 1) + μ))

/-- **The true cubic's value** at `μ`: `X p₀ + Y A` on the line's half row at `w_(r−1) + μ`, at `σ(t) = σ`. -/
def lineValue (μ : E) : E :=
  (lineTail spec head a μ).xCoefficient head.t sigma * (lineTail spec head a μ).p0 +
    (lineTail spec head a μ).yCoefficient * (lineTail spec head a μ).num

/-- The cells along the line: `u(μ)_c = U_c(μ)`, `U_c` of degree at most one. -/
noncomputable def lineCellPoly (c : ℕ) : E[X] :=
  let r := spec.logRow
  let w := digits head.t spec.logN
  let y := fun l ↦ at! w l + omega (c >>> l)
  C (mleAt (r - 1) (bLine a (2 ^ (r - 1)) (at! w (r - 1))) y) +
    X * C (mleAt (r - 1) (fun j ↦ a j + a (j + 2 ^ (r - 1))) y)

/-- A cell along the line has degree at most `1`. -/
theorem lineCellPoly_natDegree (c : ℕ) : (lineCellPoly spec head a c).natDegree ≤ 1 := by
  unfold lineCellPoly
  refine natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega) ?_
  exact (natDegree_mul_le_of_le natDegree_X_le (by rw [natDegree_C])).trans (by norm_num)

/-- The tail's `2^r` cells are the cell polynomials' values at `μ`. -/
theorem lineTail_u (μ : E) :
    (lineTail spec head a μ).u.size = 2 * 2 ^ (spec.logRow - 1) ∧ ∀ c < 2 * 2 ^ (spec.logRow - 1),
      at! (lineTail spec head a μ).u c = (lineCellPoly spec head a c).eval μ := by
  obtain ⟨hs, hv⟩ := blockCells_spec (digits head.t spec.logN)
    (bArray a (2 ^ (spec.logRow - 1)) (at! (digits head.t spec.logN) (spec.logRow - 1) + μ)) spec.logRow
  refine ⟨hs, fun c hc ↦ ?_⟩
  show at! (blockCells (digits head.t spec.logN) _ spec.logRow) c = _
  rw [hv c hc, mleAt_congr _ (fun j hj ↦ bArray_at a _ _ hj)]
  unfold lineCellPoly
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [← mleAt_add_mul]
  refine mleAt_congr _ (fun j _ ↦ ?_) _
  unfold bLine
  ring

variable {spec} in
/-- **The true cubic exists**: for a block-diagonal view whose groups have role `0`, `lineValue` is a polynomial of
degree at most `3` in `μ`. -/
theorem exists_blockPoly (hd : spec.blockDiagonal = true) (hrole : ∀ g ∈ spec.groups, g.role = 0)
    (hr : 1 ≤ spec.logRow) :
    ∃ P : E[X], P.natDegree ≤ 3 ∧ ∀ μ, P.eval μ = lineValue spec head a sigma μ := by
  obtain ⟨D, N, ⟨B, -, hBe⟩, hN⟩ :=
    pushesWeighted_block spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) hd hrole hr
  have hW : 2 ^ spec.logRow = 2 * 2 ^ (spec.logRow - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨Pl, hPl, hPle⟩ := B.eval_line (2 ^ spec.logRow) (2 ^ (spec.logRow - 1)) (lineCellPoly spec head a)
    (lineCellPoly_natDegree spec head a)
  -- the tail's quantities along the line
  have hparts : ∀ μ, (lineTail spec head a μ).den = D ∧
      (lineTail spec head a μ).num = B.eval (2 ^ spec.logRow)
        (fun c ↦ halfWeight (2 ^ (spec.logRow - 1)) c μ * (lineCellPoly spec head a c).eval μ)
        (fun c ↦ (lineCellPoly spec head a c).eval μ) (1 + μ) ∧
      (lineTail spec head a μ).p0 = (1 + μ) * (lineCellPoly spec head a 0).eval μ := by
    intro μ
    obtain ⟨hus, huv⟩ := lineTail_u spec head a μ
    obtain ⟨hps, -, hpv⟩ := blockAtoms_spec (lineTail spec head a μ).u μ
    have hsz : (lineTail spec head a μ).u.size = 2 ^ spec.logRow := by rw [hus, hW]
    have hhalf : (lineTail spec head a μ).u.size / 2 = 2 ^ (spec.logRow - 1) := by
      rw [hus, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hfr := hN (blockAtoms (lineTail spec head a μ).u μ).1 (lineTail spec head a μ).u (1 + μ)
      (by rw [hps, hsz]) hsz
    have hnd : ((lineTail spec head a μ).num, (lineTail spec head a μ).den) =
        pushesWeighted spec (atT spec head.scalars.toArray head.alpha head.gamma head.t)
          (blockAtoms (lineTail spec head a μ).u μ).1 (lineTail spec head a μ).u (1 + μ) := rfl
    rw [hfr] at hnd
    simp only [Prod.mk.injEq] at hnd
    refine ⟨hnd.2, ?_, ?_⟩
    · rw [hnd.1, hBe _ _ _ (by rw [hps, hsz]) hsz]
      exact B.eval_congr _ (fun c hc ↦ by rw [hpv, hhalf, huv c (hW ▸ hc)]) (fun c hc ↦ huv c (hW ▸ hc)) _
    · rw [BlockTail.p0, show (lineTail spec head a μ).p = (blockAtoms (lineTail spec head a μ).u μ).1 from rfl,
        hpv, hhalf, huv 0 (by positivity)]
      unfold halfWeight
      rw [ite_eq_left (by positivity)]
  refine ⟨C (head.t * (atT spec head.scalars.toArray head.alpha head.gamma head.t).cDen * D * (sigma + head.t)) *
      ((1 + X) * lineCellPoly spec head a 0) +
    C (head.t * (atT spec head.scalars.toArray head.alpha head.gamma head.t).cDen *
      (digits head.t spec.logN).back! * (head.alpha + head.t)) * Pl, ?_, fun μ ↦ ?_⟩
  · refine natDegree_add_le_of_degree_le ?_ ?_
    · have h1 : ((1 : E[X]) + X).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le h1
        (lineCellPoly_natDegree spec head a 0)).trans (by norm_num))
    · exact (natDegree_C_mul_le _ _).trans hPl
  · obtain ⟨hD, hnum, hp0⟩ := hparts μ
    simp only [eval_add, eval_mul, eval_C, eval_one, eval_X, hPle]
    unfold lineValue BlockTail.xCoefficient
    rw [hD, hnum, hp0]
    rfl

/-- **The true cubic** `P*` (`exists_blockPoly`; zero if the view is not block-diagonal). -/
noncomputable def blockPoly : E[X] :=
  if h : spec.blockDiagonal = true ∧ (∀ g ∈ spec.groups, g.role = 0) ∧ 1 ≤ spec.logRow then
    Classical.choose (exists_blockPoly head a sigma h.1 h.2.1 h.2.2)
  else 0

variable {spec}

/-- `blockPoly` has degree at most `3` and takes the line's values. -/
theorem blockPoly_spec (hd : spec.blockDiagonal = true) (hrole : ∀ g ∈ spec.groups, g.role = 0)
    (hr : 1 ≤ spec.logRow) :
    (blockPoly spec head a sigma).natDegree ≤ 3 ∧
      ∀ μ, (blockPoly spec head a sigma).eval μ = lineValue spec head a sigma μ := by
  unfold blockPoly
  rw [dite_eq_left ⟨hd, hrole, hr⟩]
  exact Classical.choose_spec (exists_blockPoly head a sigma hd hrole hr)

/-- `blockPoly` has degree at most `3`. -/
theorem blockPoly_natDegree : (blockPoly spec head a sigma).natDegree ≤ 3 := by
  unfold blockPoly
  split
  · rename_i h
    exact (Classical.choose_spec (exists_blockPoly head a sigma h.1 h.2.1 h.2.2)).1
  · simp

end Cubic

/-! ## The true cells -/

variable {spec : VerifierSpec}

/-- **The line's cells at `0` and `1` are the true cells**: the line's cell `c` is the true cell `mleAt r a (y(c))`
at `μ = 0` on the first half and at `μ = 1` on the second. -/
theorem lineCellPoly_eval_half (hr : 1 ≤ spec.logRow) (head : Head) (a : ℕ → E) {c : ℕ} (hc : c < 2 ^ spec.logRow) :
    (lineCellPoly spec head a c).eval (if c < 2 ^ (spec.logRow - 1) then 0 else 1) =
      mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)) := by
  rw [foldCell_half a _ hr hc]
  unfold lineCellPoly
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [← mleAt_add_mul]
  refine mleAt_congr _ (fun j _ ↦ ?_) _
  unfold bLine
  ring

/-- The line's `p₀` is its first cell weighed `1 + μ` (`halfWeight`). -/
theorem lineTail_p0_weighed (head : Head) (a : ℕ → E) (μ : E) :
    (lineTail spec head a μ).p0 = halfWeight (2 ^ (spec.logRow - 1)) 0 μ * at! (lineTail spec head a μ).u 0 := by
  obtain ⟨hus, -⟩ := lineTail_u spec head a μ
  rw [BlockTail.p0, show (lineTail spec head a μ).p = (blockAtoms (lineTail spec head a μ).u μ).1 from rfl,
    (blockAtoms_spec _ μ).2.2, hus, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- **`P*(0) + P*(1)` is `Θ` at the true cells**: `X v₀ + Y A(v)`, `v_c = mleAt r a (y(c))`, the denominator the
pushes' at `v` (the sum plan exact on the diagonal). -/
theorem blockPoly_theta (hd : spec.blockDiagonal = true) (hrole : ∀ g ∈ spec.groups, g.role = 0)
    (hr : 1 ≤ spec.logRow) (head : Head) (a : ℕ → E) (sigma : E)
    (hplan : PlanDiag spec (atT spec head.scalars.toArray head.alpha head.gamma head.t).gammas)
    (v : Array E) (hv : v.size = 2 ^ spec.logRow)
    (hcells : ∀ c < 2 ^ spec.logRow,
      at! v c = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (c >>> l))) (x : E) :
    (blockPoly spec head a sigma).eval 0 + (blockPoly spec head a sigma).eval 1 =
        (BlockTail.of spec head x v).xCoefficient head.t sigma * at! v 0 +
          (BlockTail.of spec head x v).yCoefficient *
            (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).1 ∧
      ∀ (b : Array E), (BlockTail.of spec head x b).den =
        (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 := by
  obtain ⟨D, N, ⟨B, hB, hBe⟩, hN⟩ :=
    pushesWeighted_block spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) hd hrole hr
  have hW : 2 ^ spec.logRow = 2 * 2 ^ (spec.logRow - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hdiag := pushesWeighted_diag spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) hplan v hv
  rw [hN v v 1 hv hv] at hdiag
  -- every tail's denominator is `D`
  have hden : ∀ (μ : E) (b : Array E), (BlockTail.of spec head μ b).den = D := by
    intro μ b
    obtain ⟨hs, -⟩ := blockCells_spec (digits head.t spec.logN) b spec.logRow
    have hsz : (blockCells (digits head.t spec.logN) b spec.logRow).size = 2 ^ spec.logRow := by rw [hs, hW]
    exact congrArg Prod.snd (hN (blockAtoms (blockCells (digits head.t spec.logN) b spec.logRow) μ).1
      (blockCells (digits head.t spec.logN) b spec.logRow) (1 + μ)
      (by rw [(blockAtoms_spec _ μ).1, hsz]) hsz)
  refine ⟨?_, fun b ↦ by rw [hden x b, ← hdiag]⟩
  obtain ⟨-, hev⟩ := blockPoly_spec head a sigma hd hrole hr
  rw [hev, hev]
  -- the line's cells at `μ = 0, 1` are the true ones on the first, second half
  have hline : ∀ μ, ∀ c < 2 ^ spec.logRow,
      at! (lineTail spec head a μ).u c = (lineCellPoly spec head a c).eval μ :=
    fun μ c hc ↦ (lineTail_u spec head a μ).2 c (hW ▸ hc)
  have hcell : ∀ c < 2 ^ spec.logRow,
      (lineCellPoly spec head a c).eval (if c < 2 ^ (spec.logRow - 1) then 0 else 1) = at! v c :=
    fun c hc ↦ by rw [hcells c hc, lineCellPoly_eval_half hr head a hc]
  have hnum : ∀ μ, (lineTail spec head a μ).num = B.eval (2 ^ spec.logRow)
      (fun c ↦ halfWeight (2 ^ (spec.logRow - 1)) c μ * at! (lineTail spec head a μ).u c)
      (at! (lineTail spec head a μ).u) (1 + μ) := by
    intro μ
    obtain ⟨hus, -⟩ := lineTail_u spec head a μ
    obtain ⟨hps, -, hpv⟩ := blockAtoms_spec (lineTail spec head a μ).u μ
    have hsz : (lineTail spec head a μ).u.size = 2 ^ spec.logRow := by rw [hus, hW]
    have hhalf : (lineTail spec head a μ).u.size / 2 = 2 ^ (spec.logRow - 1) := by
      rw [hus, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hnd : ((lineTail spec head a μ).num, (lineTail spec head a μ).den) =
        pushesWeighted spec (atT spec head.scalars.toArray head.alpha head.gamma head.t)
          (blockAtoms (lineTail spec head a μ).u μ).1 (lineTail spec head a μ).u (1 + μ) := rfl
    rw [hN _ _ _ (by rw [hps, hsz]) hsz, hBe _ _ _ (by rw [hps, hsz]) hsz] at hnd
    simp only [Prod.mk.injEq] at hnd
    rw [hnd.1]
    exact B.eval_congr _ (fun c _ ↦ by rw [hpv, hhalf]) (fun _ _ ↦ rfl) _
  have h0h : 0 < 2 ^ (spec.logRow - 1) := by positivity
  have hhalves := B.eval_halves (W := 2 ^ spec.logRow) (h := 2 ^ (spec.logRow - 1)) hB (at! v)
    (at! (lineTail spec head a 0).u) (at! (lineTail spec head a 1).u)
    (fun c hc ↦ by rw [hline 0 c (by omega), ← hcell c (by omega), ite_eq_left hc])
    (fun c hc hge ↦ by rw [hline 1 c hc, ← hcell c hc, ite_eq_right (by omega)])
  rw [hBe v v 1 hv hv] at hdiag
  have hd1 := congrArg Prod.fst hdiag
  dsimp only at hd1
  have hv0 : at! (lineTail spec head a 0).u 0 = at! v 0 := by
    rw [hline 0 0 (by omega), ← hcell 0 (by omega), ite_eq_left h0h]
  have hcd : ∀ μ (b : Array E), (BlockTail.of spec head μ b).at_.cDen =
      (atT spec head.scalars.toArray head.alpha head.gamma head.t).cDen := fun _ _ ↦ rfl
  have hxc : ∀ μ, (lineTail spec head a μ).xCoefficient head.t sigma =
      (BlockTail.of spec head x v).xCoefficient head.t sigma := by
    intro μ
    unfold BlockTail.xCoefficient lineTail
    rw [hden, hden, hcd, hcd]
  have hy : ∀ μ, (lineTail spec head a μ).yCoefficient = (BlockTail.of spec head x v).yCoefficient := fun _ ↦ rfl
  unfold lineValue
  rw [hxc, hxc, hy, hy, lineTail_p0_weighed head a, lineTail_p0_weighed head a, hnum, hnum, hv0, ← hd1, ← hhalves]
  unfold halfWeight
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [ite_eq_left h0h, ite_eq_left h0h, h2]
  ring

/-- **What the check binds**: with the true half row at `x` (`b` the line at `w_(r−1) + x` below `2^(r−1)`), the check
at `σ` is `P(x) = P*(x)`. -/
theorem blockTail_check (hd : spec.blockDiagonal = true) (hrole : ∀ g ∈ spec.groups, g.role = 0)
    (hr : 1 ≤ spec.logRow) (head : Head) (a : ℕ → E) (sigma : E) (c : List E) (x : E) (b : Array E)
    (hb : ∀ j < 2 ^ (spec.logRow - 1),
      at! b j = bLine a (2 ^ (spec.logRow - 1)) (at! (digits head.t spec.logN) (spec.logRow - 1) + x) j)
    (hcheck : (BlockTail.of spec head x b).check head.t (lastOf c x) sigma) :
    (cubicOf c).eval x = (blockPoly spec head a sigma).eval x := by
  rw [(blockPoly_spec head a sigma hd hrole hr).2, cubicOf_eval]
  have he : BlockTail.of spec head x b = lineTail spec head a x :=
    BlockTail.of_congr spec head x fun j hj ↦ by rw [hb j hj, bArray_at a _ _ hj]
  rw [he] at hcheck
  exact hcheck

/-- **`P = P*` gives `Θ`**: then `Θ = c₁ + c₂ + c₃ = P*(0) + P*(1) = X v₀ + Y A(v)`. -/
theorem block_theta (hd : spec.blockDiagonal = true) (hrole : ∀ g ∈ spec.groups, g.role = 0)
    (hr : 1 ≤ spec.logRow) (head : Head) (a : ℕ → E) (sigma : E)
    (hplan : PlanDiag spec (atT spec head.scalars.toArray head.alpha head.gamma head.t).gammas)
    (v : Array E) (hv : v.size = 2 ^ spec.logRow)
    (hcells : ∀ c < 2 ^ spec.logRow,
      at! v c = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)))
    (c : List E) (hP : cubicOf c = blockPoly spec head a sigma) (x : E) :
    thetaOf c = (BlockTail.of spec head x v).xCoefficient head.t sigma * at! v 0 +
      (BlockTail.of spec head x v).yCoefficient *
        (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).1 := by
  rw [thetaOf, ← cubicOf_theta, hP]
  exact (blockPoly_theta hd hrole hr head a sigma hplan v hv hcells x).1

/-! ## The identity at `t` -/

/-- **The tail's value on `Q`, computed**: if the tail returns `red` at `σ(t) = σ` (`blockFinish`), with `B` the
pushes' denominator at the cells `v = w(t + ω_x)` and `Θ = X v₀ + Y A(v)`, then `t`, `Z = Z_V(t)`, `B`, the public
side's `C_d`, `Y₁ = c_h + t Z` and `Y₂ = c_h + t Z²` are nonzero and the claim's value is D8t's
`scale · t · c_h · num₁ / (Z Y₁ Y₂ B C_d)` at `v₀ = w(t)` (`c_h = (α + t)(α + σ)`). The common step of
`block_identity` and its converse `Pi2.Complete.Alg.block_value`. -/
theorem blockFinish_quotient_value {c : Circuit} (head : Head) (x : E) (b : Array E) (rho theta sigma : E)
    (red : Reduced) (wP : E[X]) (v : Array E)
    (hfin : blockFinish (VerifierSpec.of c) head theta (BlockTail.of (VerifierSpec.of c) head x b) x b rho sigma =
      some red)
    (hcells : ∀ y < 2 ^ c.logRow, at! v y = wP.eval (head.t + omega y))
    (hden : (BlockTail.of (VerifierSpec.of c) head x b).den =
      (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
        v).2)
    (hΘ : theta = (BlockTail.of (VerifierSpec.of c) head x b).xCoefficient head.t sigma * at! v 0 +
      (BlockTail.of (VerifierSpec.of c) head x b).yCoefficient *
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
          v).1) :
    let ps := publicSide (VerifierSpec.of c) head.scalars.toArray head.alpha (gammasOf (VerifierSpec.of c) head.gamma)
    let pa := pushesAtCells (VerifierSpec.of c)
      (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t) v
    let cH := (head.alpha + head.t) * (head.alpha + sigma)
    let Zt := sq^[c.logN] head.t
    head.t ≠ 0 ∧ Zt ≠ 0 ∧ pa.2 ≠ 0 ∧ ps.2 ≠ 0 ∧ cH + head.t * Zt ≠ 0 ∧ cH + head.t * Zt * Zt ≠ 0 ∧
      red.quotient.2 = extScale * head.t * cH *
          (Zt * cH * ps.1 * pa.2 + head.t * ps.2 * (pa.2 * (wP.eval head.t * (head.alpha + sigma) +
            wP.eval head.t * (head.alpha + head.t)) + Zt * pa.1 * (head.alpha + head.t))) /
        (Zt * (cH + head.t * Zt) * (cH + head.t * Zt * Zt) * pa.2 * ps.2) := by
  dsimp only
  set tl := BlockTail.of (VerifierSpec.of c) head x b
  set t := head.t
  set α := head.alpha
  set at_ := atT (VerifierSpec.of c) head.scalars.toArray α head.gamma t
  set pa := pushesAtCells (VerifierSpec.of c) at_ v
  set ps := publicSide (VerifierSpec.of c) head.scalars.toArray α (gammasOf (VerifierSpec.of c) head.gamma)
  set w := digits t c.logN
  have hps : (at_.cNum, at_.cDen) = ps := atT_public _ _ _ _ _
  have hz : topDigit w = sq^[c.logN] t := topDigit_digits t c.logN
  set Zt := sq^[c.logN] t
  unfold blockFinish at hfin
  obtain ⟨q, hq, hred⟩ := Option.map_eq_some_iff.mp hfin
  rw [show red.quotient = q by rw [← hred]]
  unfold quotientOpt at hq
  split at hq
  · cases hq
  rename_i hall0
  cases hq
  have hall : quotientAll w α t sigma tl.den at_.cDen ≠ 0 := hall0
  have hall2 := hall
  unfold quotientAll at hall2
  simp only at hall2
  rw [show at! w (w.size - 1) = Zt from hz] at hall2
  have hcd : at_.cDen ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hall2)
  have htd : tl.den ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2))
  have hy2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2)))
  have hy1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have hZ := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have ht : t ≠ 0 := fun h0 ↦ hZ (by simp only [Zt, h0]; exact QuotientSecurity.sq_iterate_zero _)
  have hcNum : at_.cNum = ps.1 := by rw [← hps]
  have hcDen : at_.cDen = ps.2 := by rw [← hps]
  refine ⟨ht, hZ, hden ▸ htd, hcDen ▸ hcd, hy1, hy2, ?_⟩
  have hval := quotientPure_value (num1 := fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta) hall
  rw [hz] at hval
  change (quotientPure w α t sigma tl.den at_.cDen _).2 = _
  rw [hval]
  have hzm : at_.w.back! = Zt := by
    show (digits t c.logN).back! = Zt
    rw [digits_back]
  have hn1 : Zt * ((α + t) * (α + sigma)) * tl.at_.cNum * tl.den + theta = Zt * ((α + t) * (α + sigma)) * ps.1 * pa.2 +
        t * ps.2 * (pa.2 * (at! v 0 * (α + sigma) + at! v 0 * (α + t)) + Zt * pa.1 * (α + t)) := by
    have hY : tl.yCoefficient = t * at_.cDen * at_.w.back! * (α + t) := rfl
    rw [show tl.at_.cNum = at_.cNum from rfl, hΘ, hden, hcNum, hY]
    unfold BlockTail.xCoefficient
    rw [show tl.at_.cDen = at_.cDen from rfl, hcDen, hden, hzm]
    exact num1_eq _ _ _ _ _ _ _ _ _ _
  rw [hn1, hcDen, hden, hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]

/-- **S32 with the block fold: the verifier's claim on `Q`, with `Θ` the true form, is the identity at `t`.** If the
tail returns `red` at `σ(t) = σ` (`blockFinish`, which the deployed tail reaches iff the check holds:
`blockTail_eq_some_iff`), `Θ = X v_0 + Y A(v)` for the cells `v = w(t + ω_x)` (`block_theta`), `σ` is the setup's
and `Q`'s claim reads its slots at `t`, then `I(t) = 0`. -/
theorem block_identity {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (head : Head) (x : E) (b : Array E)
    (rho theta sigma : E) (red : Reduced) (wP σP H A0 A1 G : E[X]) (v : Array E)
    (hfin : blockFinish (VerifierSpec.of c) head theta (BlockTail.of (VerifierSpec.of c) head x b) x b rho sigma =
      some red)
    (hcells : ∀ x < 2 ^ c.logRow, at! v x = wP.eval (head.t + omega x))
    (hden : (BlockTail.of (VerifierSpec.of c) head x b).den =
      (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
        v).2)
    (hΘ : theta = (BlockTail.of (VerifierSpec.of c) head x b).xCoefficient head.t sigma * at! v 0 +
      (BlockTail.of (VerifierSpec.of c) head x b).yCoefficient *
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
          v).1)
    (hσ : sigma = σP.eval head.t)
    (hQ : red.quotient.2 =
      SlotsValue extScale head.t (sq^[c.logN] head.t)
        (head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t))
        (head.t * sq^[c.logN] head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t * sq^[c.logN] head.t))
        (H.eval head.t) (A0.eval head.t) (A1.eval head.t) (G.eval head.t)) :
    (iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) head.gamma)) H
      (A0 + QuotientSecurity.digitPoly c.logN * A1) G head.alpha
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha)).eval
      head.t = 0 := by
  obtain ⟨ht, hZ, hpd, hcd, hy1, hy2, hq⟩ :=
    blockFinish_quotient_value head x b rho theta sigma red wP v hfin hcells hden hΘ
  rw [hq] at hQ
  have hclaim := qClaim_of_value extScale_ne_zero ht hZ hpd hcd hy1 hy2 hQ
  rw [publicSide_cOf _ _ _ _ hcd,
    ← pushPoly_eval_rows S hrel wP head.scalars.toArray head.alpha head.gamma head.t v hcells hpd] at hclaim
  refine iPoly_eval_eq_zero_of_qClaim (vanishing_omega S) ht ?_
  rw [QuotientSecurity.digitPoly_eval, eval_add, eval_mul, QuotientSecurity.digitPoly_eval, ← hσ]
  exact hclaim

/-! ## `W`'s claim -/

/-- info: 'Pi2.Piop.blockCells_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.blockCells_spec

/-- info: 'Pi2.Piop.foldCell_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.foldCell_half

/-- info: 'Pi2.Piop.reduceBlockWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.reduceBlockWith_eq

/-- info: 'Pi2.Piop.blockPoly_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.blockPoly_theta

/-- info: 'Pi2.Piop.blockTail_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.blockTail_check

/-- info: 'Pi2.Piop.block_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.block_theta

/-- info: 'Pi2.Piop.block_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.block_identity

end Pi2.Piop

end
