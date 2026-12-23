-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Assemble

@[expose] public section

/-!
# π1-rec4's rounds' errors and the chain's counts

**`errNum j`**: round `j`'s error of `piop`, times `|E|` (`piop_err`):

| round | `errNum` |
|---|---|
| `0` | `16 N + (ncv − 1)` (the bus, the constraints' batching) `+ fl 0` (Flock's first challenge, `2^(7 + κ) − 1`) |
| `1 … 27 + κ` | `fl j`: the sizes of Flock's bad sets (`dBound3K`) |
| `28 + κ` (`C2`) | `degSum + degBad + 60` (the identities and `Z_bad` at `t`, `f_0 … f_3`) |
| `29 + κ` (values) | `max n 1 + 1 + 30` (`ρ`, `λ`, `f_4, f_5`) |
| batch | `8 · 2^32` a pair round, `2 · 2^32` the last |

**`piop_count`**: the rate answers whose challenges (read as the layout draws them, `chalsOfDraw`) turn round `j`
from lost to won number at most `errNum j · 2^896`: the chain's `B j` (`Pi1.Sound.Chain.Pr_lostWon_le`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop Pi1.Sound.Rate Finset
open scoped ENNReal

/-- **A round's challenges off its rate answer**, as the layout draws them: a wide draw of `n` the rate's first `n`,
a plain draw its first, a narrow draw its first cut. -/
def chalsOfDraw : Draw → RateAns → List E
  | .plain, a => chalsOf 1 a
  | .wide n, a => chalsOf n a
  | .narrow, a => [narrowE ((chalsOf 1 a).headD 0)]

/-- `C2`'s round is round `28 + κ`. -/
theorem c2Round_eq (S : Shape) : c2Round S = 28 + kappa S := by
  simp only [c2Round, flockRounds, zerocheckRounds, flockLogN, kappa, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, nFixedChallenges, skip, keccakR1csLogSize, lincheckRounds,
    Keccak.logSize, packing]
  omega

/-- Flock's round `j`'s error, times `|E|`. -/
def flErr (κ j : ℕ) : ℕ :=
  ∑ i ∈ range (((((UniKeccakSound.KF.kProg3 κ).rounds[j]?).map (·.ns)).getD 0) + 1), UniKeccakSound.KF.dBound3K κ j i

variable {F : _root_.KeccakVm.KeccakFlockSpec} (D : Dep) (hT : UniKeccakSound.KF.TerminalSpecK F)
  {rel : St4 → Stk → Prop} {inst : St4 → Lv42.Protocol.M3Instance}
  {stack : (s : St4) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
  (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
  {d n degBad np : ℕ} (br : Bridges4 D hT rel B P d n degBad np)
  (hr : rounds D.shape = rec4Rounds 7 D.κ valuesCount np)
  (hP : ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = 28 + D.κ → P s c1 ch (fd ++ [x]) c2 = P s c1 ch (fd ++ [y]) c2)

/-- **Round `j`'s error, times `|E|`**, at `κ`, the bus bound `N`, the constraint vectors' length `ncv`, the
identities' degrees `d`, the relations' number `n`, `Z_bad`'s degree and `np` pair rounds. -/
def errNum (κ N ncv d n degBad np j : ℕ) : ℕ :=
  if j = 0 then 16 * N + (ncv - 1) + flErr κ 0
  else if j ≤ 27 + κ then flErr κ j
  else if j = 28 + κ then d + degBad + 60
  else if j = 29 + κ then max n 1 - 1 + (3 - 1) + 30
  else if j < 30 + κ + np then 8 * 2 ^ 32 else 2 * 2 ^ 32

theorem div_add_div (a b : ℕ) :
    (a : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) + (b : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) =
      ((a + b : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [ENNReal.div_add_div_same, Nat.cast_add]

/-- **Round `j`'s error** is `errNum j / |E|`. -/
theorem piop_err (j : ℕ) :
    (piop D hT B P br hr hP).err j = (errNum D.κ B.N B.ncv d n degBad np j : ℝ≥0∞) /
      (Fintype.card E : ℝ≥0∞) := by
  change uniErrK4 hT (ids4 D hT B P br) (pairBatchRec3 np) j = _
  unfold uniErrK4 errNum
  split_ifs
  · change (B.errMainSq + (kFlockRbr3 F hT D.κ).err 0) = _
    unfold BusModelG.errMainSq
    rw [kFlockRbr3_err, div_add_div, div_add_div]
    rfl
  · rw [kFlockRbr3_err]
    rfl
  · rw [div_add_div]
    rfl
  · rw [div_add_div]
    rfl
  · rfl
  · rfl

/-- **The chain's count of round `j`**: the rate answers whose challenges, read as the layout draws them, turn round
`j` from lost to won. -/
theorem piop_count (j : ℕ) (hj : j < (rounds D.shape).length) (s : Spec.Bytes) (p : Op Pi1.Sound.Chain.Words)
    (mm : Option Pi1.Sound.Chain.Words × List E) (hp : p.length = j) :
    {a : RateAns | ¬ (piop D hT B P br hr hP).pre s p mm ∧
        (piop D hT B P br hr hP).post s p mm (chalsOfDraw ((layout D.shape).draw j) a)}.ncard ≤
      errNum D.κ B.N B.ncv d n degBad np j * 2 ^ 896 := by
  have hfit := (layout_fits D.shape j hj).2
  have hg : (rounds D.shape).getD j ⟨false, 0, 0⟩ = (rounds D.shape)[j] := List.getD_eq_getElem _ _ hj
  have herr := le_of_eq (piop_err D hT B P br hr hP j)
  have hc2 := c2Round_eq D.shape
  rcases hd : (layout D.shape).draw j with _ | _ | w
  · rw [hd] at hfit
    exact ncard_turn_le _ hj (by rw [hg, ← hfit]; rfl) (by norm_num) herr s p mm hp
  · rw [hd] at hfit
    have hj30 : 30 + D.κ ≤ j := by
      simp only [layout] at hd
      split_ifs at hd with h0 h1 h2 h3
      cases hd
      have : D.κ = kappa D.shape := rfl
      omega
    refine ncard_narrow_turn_le _ hj (by rw [hg]; simpa [Draw.count] using hfit.symm) herr s p mm hp
      fun x ↦ ?_
    change uniPostK4 hT (ids4 D hT B P br) (pairBatchRec3 np) _ (mapOp p) (mapMsg mm) [narrowE x] ↔
      uniPostK4 hT (ids4 D hT B P br) (pairBatchRec3 np) _ (mapOp p) (mapMsg mm) [x]
    exact uniPostK4_narrow hT (ids4 D hT B P br) (pairBatchRec3 np) (pairBatchRec3_narrow np) j hj30 _ (mapOp p)
      (by rw [length_mapOp, hp]) _ x
  · rw [hd] at hfit
    have hw : w ≤ 5 := by
      simp only [layout] at hd
      split_ifs at hd <;> simp only [Draw.wide.injEq] at hd <;> omega
    exact ncard_turn_le _ hj (by rw [hg, ← hfit]; rfl) hw herr s p mm hp

end Pi1.Ids

end

/-- info: 'Pi1.Ids.piop_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.piop_count
