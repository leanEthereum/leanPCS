-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's PIOP round by round (`docs/night/rgas2.md` §2, §3):
-- `Rounds7.lean`'s for π2v8, whose round `2` message is the `2^r` fold values and `σ(t)` only (no `κ(t)`: the verifier computes
-- it; no setup `ρ`: the setup's claim is `σ' = σ(t)` at `t`'s digits).
import RecPiop.Rounds7

/-!
# π2's PIOP, round by round (π2v8)

π2v7's (`Rounds7.lean`) with the rounds `[⟨true,1,1⟩, ⟨true,1,0⟩, ⟨false, 2^r+1, 0⟩]` (`pi2Rounds8`), the state after `ρ`
`Post28` (the setup's `σ' = σ(t)` deterministically, `Q`'s claim at `κ(t)` computed (`κP.eval t`), `W`'s fold) and the errors
`err7`'s (round `2`'s `2^r/|F|` is loose by one: `W`'s fold alone is `2^r − 1`). `κ` is any public column (zero for the real
circuits, the formulas' constants part of it): the model is `Model7`'s.
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset Polynomial OracleComp
open scoped ENNReal

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

/-- `σ'` of π2v8's round `2` message (the `2^r` fold values, then `σ'`). -/
def sigOf8 (r : ℕ) (vals : List F) : F := vals.getD (2 ^ r) 0

/-- **π2v8's rounds**: `W`'s commitment then `α, γ`; `Q`'s then `t`; the `2^r` fold values and `σ(t)`, then `ρ`. -/
def pi2Rounds8 (r : ℕ) : List Compose.RoundSpec :=
  [⟨true, 1, 1⟩, ⟨true, 1, 0⟩, ⟨false, 2 ^ r + 1, 0⟩]

section States

variable {St M : Type} (G : Circuit F) (ω : ℕ → F) (Mo : Model7 G ω M) (pubOf : St → ℕ → List F)

/-- **The claims** (π2v8, the state after `ρ`): the setup's `σ' = σ(t)` (at `t`'s digits, no challenge), `Q`'s claim at `t`
with `κ(t)` the verifier's, `W`'s fold. -/
def Post28 (s : St) (cW : M) (c₀ : List F) (cQ : M) (c₁ vals c₂ : List F) : Prop :=
  sigOf8 G.logW vals = Mo.setup.σP.eval (c₁.getD 0 0) ∧
    G.QClaim7 ω (G.cOf ω (pubOf s) (ag c₀).2 (ag c₀).1) (cellsOf G.logW ω (foldVals vals) (c₁.getD 0 0))
      (sigOf8 G.logW vals) (Mo.setup.κP.eval (c₁.getD 0 0)) (ag c₀).1 (ag c₀).2 (c₁.getD 0 0)
      ((Mo.hP cQ).eval (c₁.getD 0 0)) ((Mo.qP cQ).eval (c₁.getD 0 0)) ((Mo.gP cQ).eval (c₁.getD 0 0)) ∧
    foldAt G.logW (foldVals vals) (c₂.getD 0 0) = foldAt G.logW (Mo.fold cW (c₁.getD 0 0)) (c₂.getD 0 0)

/-- **The state before a round's challenges.** -/
def pre8 (s : St) (p : Compose.Opened M F) (m : Option M × List F) : Prop :=
  if p.length = 0 then ∃ c, m.1 = some c ∧ Rel7 G ω Mo pubOf s c
  else if p.length = 1 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ ∧ Pre17 G ω Mo pubOf s cW (rd p 0).2 cQ
  else if p.length = 2 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ ∧
      Post17 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2
  else False

/-- **The state after a round's challenges.** -/
def post8 (s : St) (p : Compose.Opened M F) (m : Option M × List F) (c : List F) : Prop :=
  if p.length = 0 then ∃ cW, m.1 = some cW ∧ S07 G ω Mo pubOf s cW c
  else if p.length = 1 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ ∧ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ c
  else if p.length = 2 then
    ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ ∧
      Post28 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c
  else False

end States

/-! ## The rounds' soundness -/

section Sound

variable {St M : Type} {G : Circuit F} {ω : ℕ → F} (Mo : Model7 G ω M) (pubOf : St → ℕ → List F)
variable {n : ℕ}

/-- **The next round's state implies this round's after**; round `0`'s by the layout lemma
(`Circuit.lcOK_of_iPoly7`). -/
theorem pre_post8 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (s : St)
    (p : Compose.Opened M F) (m : Option M × List F) (c : List F) (m' : Option M × List F)
    (h : pre8 G ω Mo pubOf s (p ++ [(m, c)]) m') : post8 G ω Mo pubOf s p m c := by
  unfold pre8 at h
  unfold post8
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
theorem sound_zero8 (hV : G.Valid) (hP : Points ω n) (hn : G.logN + 1 ≤ n) (d : ℕ → ℕ)
    (hbind : ∀ s c, ∀ j < G.nP, G.limbVals (fun i => (Mo.wP c).eval (ω i)) j ≠ pubOf s j →
      (univ.filter fun γ : F => G.push (fun i => (Mo.wP c).eval (ω i)) γ (G.port j) =
        G.pubFp γ (pubOf s) j).card ≤ d j)
    (s : St) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (1 + 1)}[¬ pre8 G ω Mo pubOf s [] m ∧ post8 G ω Mo pubOf s [] m c] ≤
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
  by_cases hpre : pre8 G ω Mo pubOf s [] m
  · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
    exact Nat.zero_le _
  cases hm : m.1 with
  | none =>
    rw [Finset.filter_false_of_mem fun v _ h => by
      have h2 := h.2
      unfold post8 at h2
      rw [ite_eq_left List.length_nil] at h2
      obtain ⟨cW, hW, -⟩ := h2
      rw [hm] at hW
      simp at hW]
    exact Nat.zero_le _
  | some cW =>
    have hns : ¬ Rel7 G ω Mo pubOf s cW := fun h' => hpre (by
      unfold pre8
      rw [ite_eq_left List.length_nil]
      exact ⟨cW, hm, h'⟩)
    refine (card_fin2_le (fun c => ¬ pre8 G ω Mo pubOf s [] m ∧ post8 G ω Mo pubOf s [] m c)
      (fun v => G.LCOK ω (pubOf s) (fun i => (Mo.wP cW).eval (ω i)) v.1 v.2) fun v hv => ?_).trans
        (Circuit.card_lcOK_le hV hω (pubOf s) _ d (hbind s cW) hns)
    have h2 := hv.2
    unfold post8 at h2
    rw [ite_eq_left List.length_nil] at h2
    obtain ⟨cW', hW', hS⟩ := h2
    rw [hm] at hW'
    cases Option.some.inj hW'
    unfold S07 ag at hS
    rw [getD_ofFn v 0 (by norm_num), getD_ofFn v 1 (by norm_num)] at hS
    exact hS

/-- **Round `1`'s error**: `(4N + 1)/|F|` over `t`: unless `I` is zero, it vanishes at at most `4N + 1` points. -/
theorem sound_one8 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (d : ℕ → ℕ) (s : St)
    (p : Compose.Opened M F) (hp : p.length = 1) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (0 + 1)}[¬ pre8 G ω Mo pubOf s p m ∧ post8 G ω Mo pubOf s p m c] ≤
      err7 G d 1 := by
  classical
  unfold err7
  rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl]
  refine prEvent_draws_le_of_card 0 _ _ ?_
  rw [pow_zero, mul_one]
  have hpost : ∀ c, post8 G ω Mo pubOf s p m c ↔ ∃ cW cQ, (rd p 0).1.1 = some cW ∧
      m.1 = some cQ ∧ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ c := by
    intro c
    unfold post8
    rw [ite_eq_right (by omega), ite_eq_left hp]
  by_cases hex : ∃ cW cQ, (rd p 0).1.1 = some cW ∧ m.1 = some cQ
  · obtain ⟨cW, cQ, hW, hQ⟩ := hex
    by_cases hpre : pre8 G ω Mo pubOf s p m
    · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
      exact Nat.zero_le _
    have hnp : ¬ Pre17 G ω Mo pubOf s cW (rd p 0).2 cQ := fun h => hpre (by
      unfold pre8
      rw [ite_eq_right (by omega), ite_eq_left hp]
      exact ⟨cW, cQ, hW, hQ, h⟩)
    set c₀ := (rd p 0).2
    refine (card_fin1_le (fun c => ¬ pre8 G ω Mo pubOf s p m ∧ post8 G ω Mo pubOf s p m c)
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

/-- **Round `2`'s error**: `2^r/|F|` over `ρ` (`W`'s fold, `2^r − 1`; the setup's pair, `1`; with the right fold
values, `σ'`, `κ'` the claim on `Q` is `I(t) = 0`, no `ρ` needed). -/
theorem sound_two8 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (d : ℕ → ℕ) (s : St)
    (p : Compose.Opened M F) (hp : p.length = 2) (m : Option M × List F) :
    Pr{let c ← Compose.draws F (0 + 1)}[¬ pre8 G ω Mo pubOf s p m ∧ post8 G ω Mo pubOf s p m c] ≤
      err7 G d 2 := by
  classical
  unfold err7
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  refine prEvent_draws_le_of_card 0 _ _ ?_
  rw [pow_zero, mul_one]
  have hr1 : 1 ≤ 2 ^ G.logW := Nat.one_le_two_pow
  have hpost : ∀ c, post8 G ω Mo pubOf s p m c ↔ ∃ cW cQ, (rd p 0).1.1 = some cW ∧
      (rd p 1).1.1 = some cQ ∧ Post28 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c := by
    intro c
    unfold post8
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]
  by_cases hex : ∃ cW cQ, (rd p 0).1.1 = some cW ∧ (rd p 1).1.1 = some cQ
  · obtain ⟨cW, cQ, hW, hQ⟩ := hex
    by_cases hpre : pre8 G ω Mo pubOf s p m
    · rw [Finset.filter_false_of_mem fun v _ h => h.1 hpre]
      exact Nat.zero_le _
    have hnp : ¬ Post17 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 := fun h => hpre (by
      unfold pre8
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]
      exact ⟨cW, cQ, hW, hQ, h⟩)
    have hclaims : ∀ c, post8 G ω Mo pubOf s p m c →
        Post28 G ω Mo pubOf s cW (rd p 0).2 cQ (rd p 1).2 m.2 c := by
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
    · refine (card_fin1_le (fun c => ¬ pre8 G ω Mo pubOf s p m ∧ post8 G ω Mo pubOf s p m c)
        (fun ρ => foldAt G.logW (foldVals m.2) ρ =
        foldAt G.logW (Mo.fold cW t) ρ) fun v hv => ?_).trans
          ((card_foldAt_eq_le G.logW hfold).trans (by omega))
      have h2 := (hclaims _ hv.2).2.2
      rw [getD_ofFn v 0 (by norm_num)] at h2
      exact h2
    · push Not at hfold
      have hv : ∀ x < G.W, cellsOf G.logW ω (foldVals m.2) t x = (Mo.wP cW).eval (t + ω x) := fun x hx => by
        rw [cellsOf_congr G.logW ω hfold _ x, Mo.cells_fold cW _ x hx]
      by_cases hok : sigOf8 G.logW m.2 = Mo.setup.σP.eval t
      · rw [Finset.filter_false_of_mem fun v _ h => ?_]
        · exact Nat.zero_le _
        obtain ⟨-, hq, -⟩ := hclaims _ h.2
        obtain ⟨hz, -, -, -, heq⟩ := hq
        refine hnp ⟨hz, ?_⟩
        unfold iOf7
        rw [Circuit.iPoly7_eval_eq hV hP hn Mo.setup (Mo.wP cW) (Mo.hP cQ) (Mo.qP cQ) (Mo.gP cQ) _ _ _ t _ _
          hv hok rfl hz]
        rw [heq]
        exact CharTwo.add_self_eq_zero _
      · rw [Finset.filter_false_of_mem fun v _ h => hok (hclaims _ h.2).1]
        exact Nat.zero_le _
  · rw [Finset.filter_false_of_mem fun v _ h => hex (by
      obtain ⟨cW, cQ, hW, hQ, -⟩ := (hpost _).mp h.2
      exact ⟨cW, cQ, hW, hQ⟩)]
    exact Nat.zero_le _

/-- **π2v7's PIOP in `Compose.Piop`'s form**, for any chain whose rounds are π2v7's: the states `pre8`, `post8`, the
errors `err7` (round `0` `(2N + 2 nP − 1 + Σ_j d_j)/|F|`, round `1` `(4N + 1)/|F|`, round `2` `2^r/|F|`), each proved.
The hypotheses: a valid circuit, points injective on `[0, 2N)` (`n ≥ log N + 1`), `Z_V`'s linear coefficient `1` (in the
model) and the ports' binding `d_j` (`RecPiop.Ports`). -/
noncomputable def piop8 (K : Compose.ChainSpec F St) (hK : K.rounds = pi2Rounds8 G.logW)
    (hV : G.Valid) (hP : Points ω n) (hn : G.logN + 1 ≤ n) (d : ℕ → ℕ)
    (hbind : ∀ s c, ∀ j < G.nP, G.limbVals (fun i => (Mo.wP c).eval (ω i)) j ≠ pubOf s j →
      (univ.filter fun γ : F => G.push (fun i => (Mo.wP c).eval (ω i)) γ (G.port j) =
        G.pubFp γ (pubOf s) j).card ≤ d j) :
    Compose.Piop K M where
  pre := pre8 G ω Mo pubOf
  post := post8 G ω Mo pubOf
  pre_post := pre_post8 Mo pubOf hV hP (by omega)
  err := err7 G d
  sound j s p m hj hp := by
    have hlen : K.rounds.length = 3 := by rw [hK]; rfl
    rw [hlen] at hj
    interval_cases j
    · have hs : (K.spec 0).ns = 1 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds8]
      rw [hs, List.eq_nil_of_length_eq_zero hp]
      exact sound_zero8 Mo pubOf hV hP hn d hbind s m
    · have hs : (K.spec 1).ns = 0 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds8]
      rw [hs]
      exact sound_one8 Mo pubOf hV hP (by omega) d s p hp m
    · have hs : (K.spec 2).ns = 0 := by simp [Compose.ChainSpec.spec, hK, pi2Rounds8]
      rw [hs]
      exact sound_two8 Mo pubOf hV hP (by omega) d s p hp m

end Sound

end RecPiop
