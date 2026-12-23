-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The round-by-round form is `Rounds.lean`'s (π2v4), for
-- π2v7 (`docs/night/rlcvp.md`).
import RecPiop.Layout7
import RecPiop.Rounds

/-!
# π2's PIOP, round by round (π2v7, the linear copy argument with virtual pushes)

π2v7's rounds as the chain sees them (`pi2Rounds7`; `docs/night/rlcvp.md` §1):

| round | message | challenges |
|---|---|---|
| `0` | `W`'s root and out-of-domain answer | `α, γ` |
| `1` | `Q`'s root and out-of-domain answer | `t` |
| `2` | the `2^r` fold values `a_k`, `σ' = σ(t)`, `κ' = κ(t)` | `ρ` |

then the claims: `W`'s fold at `ρ`; the setup's `κ + ρσ` at `ρ`; **one** claim on `Q` (the identity's), no `β`, `P`,
`q_P`, `S`, `ξ`, `s`.

**The states.** before round `0`: **the relation** `Satisfies7` of `W`'s candidate (the copy constraints, the public
ports **and the holes zero**); after `α, γ`: **`LCOK`** (`h D = w (α + σ) + p (α + x)` on `V_m` with `Σ_V h = c(α)`, or
`α` a tag); before `t`: **`I = 0` as a polynomial** (`Pre1`), which gives `LCOK` by the layout lemma
(`Circuit.lcOK_of_iPoly7`); after `t`: `t ∉ V_m` and `I(t) = 0` (`Post1`); after `ρ`: the claims (`Post2`).

**The errors** (`err7`, each proved): round `0` `(2N + 2 nP − 1 + Σ_j d_j)/|F|` (`Circuit.card_lcOK_le`), round `1`
`(4N + 1)/|F|` (`Circuit.card_iPoly7_eval_eq_zero_le`), round `2` `2^r/|F|` (`W`'s fold, `2^r − 1`; the setup's pair, `1`).
ListChainU multiplies round `j`'s by the candidate lists of the roots of rounds `0..j`: `L_W`, `L_W L_Q`, `L_W L_Q`.
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset Polynomial OracleComp
open scoped ENNReal

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

/-- Two challenges counted as pairs. -/
theorem card_fin2_le [Fintype F] (P : List F → Prop) [DecidablePred P] (Q : F × F → Prop)
    [DecidablePred Q] (h : ∀ v : Fin 2 → F, P (List.ofFn v) → Q (v 0, v 1)) :
    (univ.filter fun v : Fin 2 → F => P (List.ofFn v)).card ≤ (univ.filter Q).card := by
  refine Finset.card_le_card_of_injOn (fun v => (v 0, v 1)) (fun v hv => ?_) (fun v _ w _ hvw => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, h v hv.2⟩
  · simp only [Prod.mk.injEq] at hvw
    funext i
    fin_cases i
    · exact hvw.1
    · exact hvw.2

/-- **π2v7's rounds**: `W`'s commitment then `α, γ`; `Q`'s then `t`; the `2^r` fold values, `σ(t)` and `κ(t)`, then
`ρ`. -/
def pi2Rounds7 (r : ℕ) : List Compose.RoundSpec :=
  [⟨true, 1, 1⟩, ⟨true, 1, 0⟩, ⟨false, 2 ^ r + 2, 0⟩]

/-- **What the candidates stand for** (π2v7): `W`'s candidate the witness's polynomial and its fold values, `Q`'s its
slots' polynomials `H = x h'` (below `N`), `A = A_0 + Z_V A_1` (below `2N`, `q`'s digits) and `G` (below `N`); the
limb-code-3 slots are aliases (`rlcvp.md` §3), arbitrary polynomials, so these are arbitrary. The setup's polynomials
`σ`, `κ` are fixed, and `Z_V`'s linear coefficient is `1` (a Cantor basis: `zV_coeff_one_of_cantor`). -/
structure Model7 (G : Circuit F) (ω : ℕ → F) (M : Type) where
  setup : SetupPolys G ω
  hZ : (G.zV ω).coeff 1 = 1
  wP : M → F[X]
  wP_deg : ∀ c, (wP c).natDegree < G.N
  hP : M → F[X]
  hP_deg : ∀ c, (hP c).natDegree < G.N
  qP : M → F[X]
  qP_deg : ∀ c, (qP c).natDegree < 2 * G.N
  gP : M → F[X]
  gP_deg : ∀ c, (gP c).natDegree < G.N
  fold : M → F → ℕ → F
  cells_fold : ∀ c t x, x < G.W → cellsOf G.logW ω (fold c t) t x = (wP c).eval (t + ω x)

namespace Circuit

variable (G : Circuit F) (ω : ℕ → F)

/-- **The verifier's pushes at `t`** from the cells, over every pair (the ports' too):
`P_v(t) = v_0 + Σ_p I_p(t) (E_p + v_0)`. -/
noncomputable def pvAllAt (v : ℕ → F) (γ t : F) : F :=
  G.pvAt ω v γ t + ∑ p ∈ G.portPairs, (G.ind ω p).eval t *
    ((G.regionRole p.1 p.2).value γ (v 0) (fun c => v (p.2 ^^^ c)) + v 0)

/-- **`Q`'s claim at `t`** (π2v7; the verifier's claim cleared of its denominators): `t ∉ V_m`, `c_h ≠ 0`,
`Y_1 = c_h + t Z ≠ 0`, `Y_2 = c_h + t Z² ≠ 0` and `c_h² H + t Z c_h A + t² Z³ G = t c_h R`, with `c_h = (α + t)(α +
σ')`, `R = c (Z/t) c_h + v_0 (α + σ') + (P_v(t) + κ')(α + t)` and `c = c(α)` the public side's sum. -/
def QClaim7 (c : F) (v : ℕ → F) (σ' κ' α γ t ht qt gt : F) : Prop :=
  (G.zV ω).eval t ≠ 0 ∧ (α + t) * (α + σ') ≠ 0 ∧ (α + t) * (α + σ') + t * (G.zV ω).eval t ≠ 0 ∧
    (α + t) * (α + σ') + t * (G.zV ω).eval t * (G.zV ω).eval t ≠ 0 ∧
    ((α + t) * (α + σ')) ^ 2 * ht + t * (G.zV ω).eval t * ((α + t) * (α + σ')) * qt +
        t ^ 2 * (G.zV ω).eval t ^ 3 * gt =
      t * ((α + t) * (α + σ')) * (c * ((G.zV ω).eval t / t) * ((α + t) * (α + σ')) + v 0 * (α + σ') +
        (G.pvAllAt ω v γ t + κ') * (α + t))

variable {G ω} {n : ℕ}

/-- **With the true cells, the verifier's pushes are `P_v(t)`** over every pair. -/
theorem pvAllAt_eq (hV : G.Valid) (hP : Points ω n) (wP : F[X]) (γ t : F) {v : ℕ → F}
    (hv : ∀ x < G.W, v x = wP.eval (t + ω x)) : G.pvAllAt ω v γ t = (G.pvAll ω wP γ).eval t := by
  have hW : 0 < G.W := Nat.two_pow_pos _
  have hv0 : v 0 = wP.eval t := by rw [hv 0 hW, hP.zero, add_zero]
  unfold pvAllAt pvAll
  rw [pvAt_eq hV hP wP γ t hv, eval_add]
  congr 1
  unfold tPoly
  simp only [eval_finsetSum, eval_mul, eval_add]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [value_cells_eq hV wP γ t hv hP (mem_portPairs.mp hp).1, hv0]

/-- **With the true values, `I(t)` is the claim's two sides** (`I(t) = c_h² H + t Z c_h A + t² Z³ G + t c_h R`). -/
theorem iPoly7_eval_eq (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (S : SetupPolys G ω)
    (wP HP AP GP : F[X]) (α γ c t σ' κ' : F) {v : ℕ → F} (hv : ∀ x < G.W, v x = wP.eval (t + ω x))
    (hσ : σ' = S.σP.eval t) (hκ : κ' = S.κP.eval t) (hz : (G.zV ω).eval t ≠ 0) :
    (G.iPoly7 ω S wP HP AP GP α γ c).eval t =
      ((α + t) * (α + σ')) ^ 2 * HP.eval t + t * (G.zV ω).eval t * ((α + t) * (α + σ')) * AP.eval t +
        t ^ 2 * (G.zV ω).eval t ^ 3 * GP.eval t +
        t * ((α + t) * (α + σ')) * (c * ((G.zV ω).eval t / t) * ((α + t) * (α + σ')) + v 0 * (α + σ') +
          (G.pvAllAt ω v γ t + κ') * (α + t)) := by
  have hW : 0 < G.W := Nat.two_pow_pos _
  have hv0 : v 0 = wP.eval t := by rw [hv 0 hW, hP.zero, add_zero]
  have ht0 : t ≠ 0 := fun h => hz (by rw [h]; exact zV_eval_zero hP)
  have hL : (G.lZero ω).eval t = (G.zV ω).eval t / t := by
    rw [eq_div_iff ht0, mul_comm]
    exact lZero_eval_mul hP t
  unfold iPoly7 rPoly7 dPoly7
  rw [pvAllAt_eq hV hP wP γ t hv, hv0, hσ, hκ]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, hL]

end Circuit

/-! ## The states -/

section States

variable {St M : Type} (G : Circuit F) (ω : ℕ → F) (Mo : Model7 G ω M) (pubOf : St → ℕ → List F)

/-- `(α, γ)` of round `0`'s challenges. -/
def ag (c : List F) : F × F := (c.getD 0 0, c.getD 1 0)

/-- **The relation** of `W`'s candidate. -/
def Rel7 (s : St) (c : M) : Prop := G.Satisfies7 (pubOf s) (fun i => (Mo.wP c).eval (ω i))

/-- **`I` of the candidates.** -/
noncomputable def iOf7 (s : St) (cW cQ : M) (α γ : F) : F[X] :=
  G.iPoly7 ω Mo.setup (Mo.wP cW) (Mo.hP cQ) (Mo.qP cQ) (Mo.gP cQ) α γ (G.cOf ω (pubOf s) γ α)

/-- **The state after `α, γ`**: `LCOK`. -/
def S07 (s : St) (cW : M) (c : List F) : Prop :=
  G.LCOK ω (pubOf s) (fun i => (Mo.wP cW).eval (ω i)) (ag c).1 (ag c).2

/-- **The state before `t`**: `I` zero as a polynomial. -/
def Pre17 (s : St) (cW : M) (c₀ : List F) (cQ : M) : Prop :=
  iOf7 G ω Mo pubOf s cW cQ (ag c₀).1 (ag c₀).2 = 0

/-- **The state after `t`**: `t ∉ V_m` and `I(t) = 0`. -/
def Post17 (s : St) (cW : M) (c₀ : List F) (cQ : M) (c₁ : List F) : Prop :=
  (G.zV ω).eval (c₁.getD 0 0) ≠ 0 ∧ (iOf7 G ω Mo pubOf s cW cQ (ag c₀).1 (ag c₀).2).eval (c₁.getD 0 0) = 0

/-- `σ'` of round `2`'s message. -/
def sigOf (r : ℕ) (vals : List F) : F := vals.getD (2 ^ r + 1) 0

/-- `κ'` of round `2`'s message. -/
def kapOf (r : ℕ) (vals : List F) : F := vals.getD (2 ^ r) 0

/-- **The claims** (the state after `ρ`): the setup's `κ' + ρ σ' = κ(t) + ρ σ(t)`, `Q`'s claim at `t`, `W`'s fold. -/
def Post27 (s : St) (cW : M) (c₀ : List F) (cQ : M) (c₁ vals c₂ : List F) : Prop :=
  kapOf G.logW vals + (c₂.getD 0 0) * sigOf G.logW vals =
      Mo.setup.κP.eval (c₁.getD 0 0) + (c₂.getD 0 0) * Mo.setup.σP.eval (c₁.getD 0 0) ∧
    G.QClaim7 ω (G.cOf ω (pubOf s) (ag c₀).2 (ag c₀).1) (cellsOf G.logW ω (foldVals vals) (c₁.getD 0 0))
      (sigOf G.logW vals) (kapOf G.logW vals) (ag c₀).1 (ag c₀).2 (c₁.getD 0 0)
      ((Mo.hP cQ).eval (c₁.getD 0 0)) ((Mo.qP cQ).eval (c₁.getD 0 0)) ((Mo.gP cQ).eval (c₁.getD 0 0)) ∧
    foldAt G.logW (foldVals vals) (c₂.getD 0 0) = foldAt G.logW (Mo.fold cW (c₁.getD 0 0)) (c₂.getD 0 0)

/-- **The state before a round's challenges.** -/
def pre7 (s : St) (p : Compose.Opened M F) (m : Option M × List F) : Prop :=
  if p.length = 0 then ∃ c, m.1 = some c ∧ Rel7 G ω Mo pubOf s c
  else if p.length = 1 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ ∧ Pre17 G ω Mo pubOf s cW (rd p 0).2 cQ
  else if p.length = 2 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ ∧
      Post17 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2
  else False

/-- **The state after a round's challenges.** -/
def post7 (s : St) (p : Compose.Opened M F) (m : Option M × List F) (c : List F) : Prop :=
  if p.length = 0 then ∃ cW, m.1 = some cW ∧ S07 G ω Mo pubOf s cW c
  else if p.length = 1 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ ∧ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ c
  else if p.length = 2 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ ∧
      Post27 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c
  else False

/-- **The rounds' errors** (π2v7): `(2N + 2 nP − 1 + Σ_j d_j)/|F|`, `(4N + 1)/|F|`, `2^r/|F|`. -/
noncomputable def err7 [Fintype F] (d : ℕ → ℕ) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ((2 * G.N + 2 * G.nP - 1 + ∑ i ∈ range G.nP, d i : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  else if j = 1 then ((4 * G.N + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  else ((2 ^ G.logW : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)

end States

/-! ## The rounds' soundness -/

section Sound

variable {St M : Type} {G : Circuit F} {ω : ℕ → F} (Mo : Model7 G ω M) (pubOf : St → ℕ → List F)
variable {n : ℕ}

/-- **The next round's state implies this round's after**; round `0`'s by the layout lemma
(`Circuit.lcOK_of_iPoly7`). -/
theorem pre_post7 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (s : St)
    (p : Compose.Opened M F) (m : Option M × List F) (c : List F) (m' : Option M × List F)
    (h : pre7 G ω Mo pubOf s (p ++ [(m, c)]) m') : post7 G ω Mo pubOf s p m c := by
  unfold pre7 at h
  unfold post7
  rw [List.length_append, List.length_singleton] at h
  by_cases h0 : p.length = 0
  · rw [ite_eq_left h0]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
    obtain ⟨cW, cQ, hW, -, hpre⟩ := h
    have hp : p = [] := List.eq_nil_of_length_eq_zero h0
    subst hp
    have e : rd ([] ++ [(m, c)] : Compose.Opened M F) 0 = (m, c) := rfl
    rw [e] at hW hpre
    exact ⟨cW, hW, Circuit.lcOK_of_iPoly7 hV hP hn Mo.hZ Mo.setup (pubOf s) (Mo.wP cW) (Mo.hP cQ) (Mo.qP cQ)
      (Mo.gP cQ) _ _ hpre (Mo.hP_deg cQ)⟩
  · rw [ite_eq_right h0]
    by_cases h1 : p.length = 1
    · rw [ite_eq_left h1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h
      obtain ⟨cW, cQ, hW, hQ, hpost⟩ := h
      rw [rd_append_lt p _ 0 (by omega)] at hW hpost
      have e : rd (p ++ [(m, c)]) 1 = (m, c) := by rw [← h1]; exact rd_append_self p (m, c)
      rw [e] at hQ hpost
      exact ⟨cW, cQ, hW, hQ, hpost⟩
    · rw [ite_eq_right h1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
      exact h.elim

variable [Fintype F] [SampleableType F]

/-- **Round `0`'s error**: `(2N + 2 nP − 1 + Σ_j d_j)/|F|` over `α, γ` (`Circuit.card_lcOK_le`). -/
theorem sound_zero7 (hV : G.Valid) (hP : Points ω n) (hn : G.logN + 1 ≤ n) (d : ℕ → ℕ)
    (hbind : ∀ s c, ∀ j < G.nP, G.limbVals (fun i => (Mo.wP c).eval (ω i)) j ≠ pubOf s j →
      (univ.filter fun γ : F => G.push (fun i => (Mo.wP c).eval (ω i)) γ (G.port j) =
        G.pubFp γ (pubOf s) j).card ≤ d j)
    (s : St) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (1 + 1)}[¬ pre7 G ω Mo pubOf s [] m ∧ post7 G ω Mo pubOf s [] m c] ≤
      err7 G d 0 := by
  classical
  have hω : ∀ a < G.N + G.nP, ∀ b < G.N + G.nP, ω a = ω b → a = b := by
    have h2 : 2 * G.N ≤ 2 ^ n := by
      unfold Circuit.N
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hn
    have h3 := Circuit.nP_le hV
    intro a ha b hb h
    exact hP.inj a (by omega) b (by omega) h
  unfold err7
  rw [ite_eq_left rfl]
  refine prEvent_draws_le_of_card 1 _ _ ?_
  rw [pow_one]
  by_cases hpre : pre7 G ω Mo pubOf s [] m
  · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
    exact Nat.zero_le _
  cases hm : m.1 with
  | none =>
    rw [Finset.filter_false_of_mem fun v _ h => by
      have h2 := h.2
      unfold post7 at h2
      rw [ite_eq_left List.length_nil] at h2
      obtain ⟨cW, hW, -⟩ := h2
      rw [hm] at hW
      simp at hW]
    exact Nat.zero_le _
  | some cW =>
    have hns : ¬ Rel7 G ω Mo pubOf s cW := fun h' => hpre (by
      unfold pre7
      rw [ite_eq_left List.length_nil]
      exact ⟨cW, hm, h'⟩)
    refine (card_fin2_le (fun c => ¬ pre7 G ω Mo pubOf s [] m ∧ post7 G ω Mo pubOf s [] m c)
      (fun v => G.LCOK ω (pubOf s) (fun i => (Mo.wP cW).eval (ω i)) v.1 v.2) fun v hv => ?_).trans
        (Circuit.card_lcOK_le hV hω (pubOf s) _ d (hbind s cW) hns)
    have h2 := hv.2
    unfold post7 at h2
    rw [ite_eq_left List.length_nil] at h2
    obtain ⟨cW', hW', hS⟩ := h2
    rw [hm] at hW'
    cases Option.some.inj hW'
    unfold S07 ag at hS
    rw [getD_ofFn v 0 (by norm_num), getD_ofFn v 1 (by norm_num)] at hS
    exact hS

/-- **Round `1`'s error**: `(4N + 1)/|F|` over `t`: unless `I` is zero, it vanishes at at most `4N + 1` points. -/
theorem sound_one7 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (d : ℕ → ℕ) (s : St)
    (p : Compose.Opened M F) (hp : p.length = 1) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (0 + 1)}[¬ pre7 G ω Mo pubOf s p m ∧ post7 G ω Mo pubOf s p m c] ≤
      err7 G d 1 := by
  classical
  unfold err7
  rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl]
  refine prEvent_draws_le_of_card 0 _ _ ?_
  rw [pow_zero, mul_one]
  have hpost : ∀ c, post7 G ω Mo pubOf s p m c ↔ ∃ cW cQ, (rd p 0).1.1 = some cW ∧
      m.1 = some cQ ∧ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ c := by
    intro c
    unfold post7
    rw [ite_eq_right (by omega), ite_eq_left hp]
  by_cases hex : ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ
  · obtain ⟨cW, cQ, hW, hQ⟩ := hex
    by_cases hpre : pre7 G ω Mo pubOf s p m
    · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
      exact Nat.zero_le _
    have hnp : ¬ Pre17 G ω Mo pubOf s cW (rd p 0).2 cQ := fun h => hpre (by
      unfold pre7
      rw [ite_eq_right (by omega), ite_eq_left hp]
      exact ⟨cW, cQ, hW, hQ, h⟩)
    set c₀ := (rd p 0).2
    refine (card_fin1_le (fun c => ¬ pre7 G ω Mo pubOf s p m ∧ post7 G ω Mo pubOf s p m c)
      (fun t => (iOf7 G ω Mo pubOf s cW cQ (ag c₀).1 (ag c₀).2).eval t = 0)
      fun v hv => ?_).trans
        (Circuit.card_iPoly7_eval_eq_zero_le hV hP hn Mo.setup (Mo.wP_deg cW) (Mo.hP_deg cQ) (Mo.qP_deg cQ)
          (Mo.gP_deg cQ) _ _ _ hnp)
    obtain ⟨cW', cQ', hW', hQ', h1⟩ := (hpost _).mp hv.2
    rw [hW] at hW'
    rw [hQ] at hQ'
    cases Option.some.inj hW'
    cases Option.some.inj hQ'
    have e : List.ofFn v = [v 0] := by rw [List.ofFn_succ, List.ofFn_zero]
    rw [e] at h1
    exact h1.2
  · rw [Finset.filter_false_of_mem fun v _ h => hex (by
      obtain ⟨cW, cQ, hW, hQ, -⟩ := (hpost _).mp h.2
      exact ⟨cW, cQ, hW, hQ⟩)]
    exact Nat.zero_le _

/-- A linear function of `ρ` that is not identically zero has at most one root. -/
theorem card_lin_le_one (a b : F) (hne : ¬ (a = 0 ∧ b = 0)) :
    (univ.filter fun ρ : F => a + ρ * b = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  by_cases hb : b = 0
  · exact absurd ⟨by rw [hb, mul_zero, add_zero] at hx; exact hx.2, hb⟩ hne
  · have : (x + y) * b = 0 := by
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination hx.2 + hy.2 - a * h2
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)

/-- **Round `2`'s error**: `2^r/|F|` over `ρ` (`W`'s fold, `2^r − 1`; the setup's pair, `1`; with the right fold
values, `σ'`, `κ'` the claim on `Q` is `I(t) = 0`, no `ρ` needed). -/
theorem sound_two7 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (d : ℕ → ℕ) (s : St)
    (p : Compose.Opened M F) (hp : p.length = 2) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (0 + 1)}[¬ pre7 G ω Mo pubOf s p m ∧ post7 G ω Mo pubOf s p m c] ≤
      err7 G d 2 := by
  classical
  unfold err7
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  refine prEvent_draws_le_of_card 0 _ _ ?_
  rw [pow_zero, mul_one]
  have hr1 : 1 ≤ 2 ^ G.logW := Nat.one_le_two_pow
  have hpost : ∀ c, post7 G ω Mo pubOf s p m c ↔ ∃ cW cQ, (rd p 0).1.1 = some cW ∧
      (rd p 1).1.1 = some cQ ∧ Post27 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c := by
    intro c
    unfold post7
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]
  by_cases hex : ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ
  · obtain ⟨cW, cQ, hW, hQ⟩ := hex
    by_cases hpre : pre7 G ω Mo pubOf s p m
    · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
      exact Nat.zero_le _
    have hnp : ¬ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 := fun h => hpre (by
      unfold pre7
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]
      exact ⟨cW, cQ, hW, hQ, h⟩)
    have hclaims : ∀ c, post7 G ω Mo pubOf s p m c →
        Post27 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c := by
      intro c h
      obtain ⟨cW', cQ', hW', hQ', h2⟩ := (hpost c).mp h
      rw [hW] at hW'
      rw [hQ] at hQ'
      cases Option.some.inj hW'
      cases Option.some.inj hQ'
      exact h2
    set c₀ := (rd p 0).2
    set t := (rd p 1).2.getD 0 0
    by_cases hfold : ∃ k < 2 ^ G.logW, foldVals m.2 k ≠ Mo.fold cW t k
    · refine (card_fin1_le (fun c => ¬ pre7 G ω Mo pubOf s p m ∧ post7 G ω Mo pubOf s p m c)
        (fun ρ => foldAt G.logW (foldVals m.2) ρ =
        foldAt G.logW (Mo.fold cW t) ρ) fun v hv => ?_).trans
          ((card_foldAt_eq_le G.logW hfold).trans (by omega))
      have h2 := (hclaims _ hv.2).2.2
      rw [getD_ofFn v 0 (by norm_num)] at h2
      exact h2
    · push Not at hfold
      have hv : ∀ x < G.W, cellsOf G.logW ω (foldVals m.2) t x = (Mo.wP cW).eval (t + ω x) := fun x hx => by
        rw [cellsOf_congr G.logW ω hfold _ x, Mo.cells_fold cW _ x hx]
      by_cases hok : kapOf G.logW m.2 = Mo.setup.κP.eval t ∧ sigOf G.logW m.2 = Mo.setup.σP.eval t
      · -- the sent values are right: `Q`'s claim is `I(t) = 0`
        rw [Finset.filter_false_of_mem fun v _ h => ?_]
        · exact Nat.zero_le _
        obtain ⟨-, hq, -⟩ := hclaims _ h.2
        obtain ⟨hz, -, -, -, heq⟩ := hq
        refine hnp ⟨hz, ?_⟩
        unfold iOf7
        rw [Circuit.iPoly7_eval_eq hV hP hn Mo.setup (Mo.wP cW) (Mo.hP cQ) (Mo.qP cQ) (Mo.gP cQ) _ _ _ t _ _
          hv hok.2 hok.1 hz]
        rw [heq]
        exact CharTwo.add_self_eq_zero _
      · have hne : ¬ (kapOf G.logW m.2 + Mo.setup.κP.eval t = 0 ∧ sigOf G.logW m.2 + Mo.setup.σP.eval t = 0) :=
          fun h => hok ⟨CharTwo.add_eq_zero.mp h.1, CharTwo.add_eq_zero.mp h.2⟩
        refine (card_fin1_le (fun c => ¬ pre7 G ω Mo pubOf s p m ∧ post7 G ω Mo pubOf s p m c)
          (fun ρ => (kapOf G.logW m.2 + Mo.setup.κP.eval t) + ρ * (sigOf G.logW m.2 + Mo.setup.σP.eval t) = 0)
          fun v hv' => ?_).trans ((card_lin_le_one _ _ hne).trans hr1)
        have h2 := (hclaims _ hv'.2).1
        have e : (List.ofFn v).getD 0 0 = v 0 := getD_ofFn v 0 (by norm_num)
        rw [e] at h2
        have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
        linear_combination h2 + (Mo.setup.κP.eval t + v 0 * Mo.setup.σP.eval t) * h2'
  · rw [Finset.filter_false_of_mem fun v _ h => hex (by
      obtain ⟨cW, cQ, hW, hQ, -⟩ := (hpost _).mp h.2
      exact ⟨cW, cQ, hW, hQ⟩)]
    exact Nat.zero_le _

/-- **π2v7's PIOP in `Compose.Piop`'s form**, for any chain whose rounds are π2v7's: the states `pre7`, `post7`, the
errors `err7` (round `0` `(2N + 2 nP − 1 + Σ_j d_j)/|F|`, round `1` `(4N + 1)/|F|`, round `2` `2^r/|F|`), each proved.
The hypotheses: a valid circuit, points injective on `[0, 2N)` (`n ≥ log N + 1`), `Z_V`'s linear coefficient `1` (in the
model) and the ports' binding `d_j` (`RecPiop.Ports`). -/
noncomputable def piop7 (K : Compose.ChainSpec F St) (hK : K.rounds = pi2Rounds7 G.logW)
    (hV : G.Valid) (hP : Points ω n) (hn : G.logN + 1 ≤ n) (d : ℕ → ℕ)
    (hbind : ∀ s c, ∀ j < G.nP, G.limbVals (fun i => (Mo.wP c).eval (ω i)) j ≠ pubOf s j →
      (univ.filter fun γ : F => G.push (fun i => (Mo.wP c).eval (ω i)) γ (G.port j) =
        G.pubFp γ (pubOf s) j).card ≤ d j) :
    Compose.Piop K M where
  pre := pre7 G ω Mo pubOf
  post := post7 G ω Mo pubOf
  pre_post := pre_post7 Mo pubOf hV hP (by omega)
  err := err7 G d
  sound j s p m hj hp := by
    have hlen : K.rounds.length = 3 := by rw [hK]; rfl
    rw [hlen] at hj
    interval_cases j
    · have hs : (K.spec 0).ns = 1 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds7]
      rw [hs, List.eq_nil_of_length_eq_zero hp]
      exact sound_zero7 Mo pubOf hV hP hn d hbind s m
    · have hs : (K.spec 1).ns = 0 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds7]
      rw [hs]
      exact sound_one7 Mo pubOf hV hP (by omega) d s p hp m
    · have hs : (K.spec 2).ns = 0 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds7]
      rw [hs]
      exact sound_two7 Mo pubOf hV hP (by omega) d s p hp m

end Sound

end RecPiop
