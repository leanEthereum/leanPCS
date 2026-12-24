-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Bus.lean (`BusModelK`, `MainHolds`, `MainOK`, `rel_of`) and
-- `Ids3/Bus3.lean` (`errMainSq`, `mainSoundSq`): generic in the statement, the instance and the stack read off `C1`
-- (legacy: the Keccak VM's `KDeployment.inst`, `kvStack`); only π1-rec3's form with squares is kept.
module

public import Pi1.Rounds.BusSq
public import Pi1.Rounds.Prob
public import Pi1.Rounds.PiopSound

@[expose] public section

/-!
# Round `0`: the bus and the constraints' batching

**`BusModelG inst stack input`**: the heap the verifier reads off `C1` (`hd`, well formed, realizing the instance's
bus of `C1`'s stack where the copies hold), the constraint vectors (`cvec`, whose vanishing gives
`ConstraintsVanish`, `CountsNonzero`, `PublicLinesHold` and the copies), and the bus bound `N`, at a statement `s`
(the instance `inst s` at its sizes, the stack `stack s c` read off the candidate `c`, the public input `input s`).

**`MainHolds`**: `M3Holds` but for `aux`, and the copies. **`mainSoundSq`**: round `0`'s three challenges
`[c, β, γ]` (`α = (c, c², c⁴, c⁸)`, `expandCh`) turn `¬ MainHolds` into `MainOK` with probability at most
`16 N / |E| + (ncv − 1) / |E|` (`card_sat_not_balanced_le_sq`, `card_powComb_le`).
-/

namespace Pi1.Piop

open LeanVM.Parameters UniStatement UniSound Finset
open scoped ENNReal

/-- **The bus and constraint model of round `0`.** -/
structure BusModelG {St : Type} (inst : St → Lv42.Protocol.M3Instance)
    (stack : (s : St) → Stk → LeanVM.Protocol.Column (inst s).μ) (input : (s : St) → (inst s).Stmt) where
  /-- The heap the verifier reads off `C1`. -/
  hd : St → Stk → Heap.HeapData
  wf : ∀ (s : St) (c : Stk), (hd s c).WellFormed
  /-- The lanes' copies on `C1` (and the counts in range). -/
  Copies : St → Stk → Prop
  /-- With the copies, the heap realizes the instance's bus of `C1`'s stack. -/
  realizes : ∀ (s : St) (c : Stk), Copies s c → Heap.Realizes (I := inst s) (stack s c) (hd s c)
  /-- A bound on both sides' tuple counts, where the copies hold. -/
  N : ℕ
  hpush : ∀ (s : St) (c : Stk), Copies s c → Heap.busCount (inst s) .push ≤ N
  hpull : ∀ (s : St) (c : Stk), Copies s c → Heap.busCount (inst s) .pull ≤ N
  /-- The rows the constraints are checked on, and each row's constraint vector. -/
  nrows : ℕ
  cvec : St → Stk → ℕ → List E
  ncv : ℕ
  cvec_len : ∀ (s : St) (c : Stk) (x : ℕ), (cvec s c x).length ≤ ncv
  cvec_ok : ∀ (s : St) (c : Stk), (∀ x < nrows, ∀ v ∈ cvec s c x, v = 0) →
    (inst s).ConstraintsVanish (stack s c) ∧ (inst s).CountsNonzero (stack s c) ∧
      (inst s).PublicLinesHold (input s) (stack s c) ∧ Copies s c

namespace BusModelG

variable {St : Type} {inst : St → Lv42.Protocol.M3Instance}
  {stack : (s : St) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St) → (inst s).Stmt}
  (B : BusModelG inst stack input)

/-- **The relation but for `aux`**: `M3Holds` but for `aux`, and the copies. -/
def MainHolds (s : St) (c : Stk) : Prop :=
  (inst s).ConstraintsVanish (stack s c) ∧ (inst s).Balanced (stack s c) ∧ (inst s).CountsNonzero (stack s c) ∧
    (inst s).PublicLinesHold (input s) (stack s c) ∧ B.Copies s c

/-- **The state after round `0`**: the heap holds at `(α, β)`, the batched constraints vanish at `γ`. -/
def MainOK (s : St) (c : Stk) (ch : List E) : Prop :=
  (B.hd s c).Sat (fun i => ch.getD i.val 0) (ch.getD 4 0) ∧
    ∀ x < B.nrows, powComb (B.cvec s c x) (ch.getD 5 0) = 0

/-- **`MainHolds` with `aux` is the instance's relation.** -/
theorem m3Holds_of (s : St) (c : Stk) (h : B.MainHolds s c) (haux : (inst s).aux (stack s c)) :
    Lv42.Protocol.M3Holds (inst s) (input s) (stack s c) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, haux⟩

noncomputable def errMainSq : ℝ≥0∞ :=
  ((16 * B.N : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) +
    ((B.ncv - 1 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

/-- **Round `0` with squares is sound** on the Keccak VM: three challenges `[c, β, γ]`, read as the main line's six
(`expandCh`), turn `¬ MainHolds` into `MainOK` with probability at most `errMainSq`. -/
theorem mainSoundSq (s : St) (c : Stk) :
    Pr{let ch ← Compose.draws E 3}[¬ B.MainHolds s c ∧ B.MainOK s c (expandCh ch)] ≤ B.errMainSq := by
  classical
  unfold errMainSq
  by_cases hall : ∀ x < B.nrows, ∀ v ∈ B.cvec s c x, v = 0
  · obtain ⟨hcv, hcn, hpl, hcp⟩ := B.cvec_ok s c hall
    have hR := B.realizes s c hcp
    have hev : ∀ ch : List E, (¬ B.MainHolds s c ∧ B.MainOK s c (expandCh ch)) →
        ((B.hd s c).Sat (FlockSound.sqPt 4 ((ch.take 2).getD 0 0)) ((ch.take 2).getD 1 0) ∧
          ¬ (inst s).Balanced (stack s c)) ∨ False := by
      intro ch ⟨hn, hok⟩
      refine Or.inl ⟨?_, fun hb => hn ⟨hcv, hb, hcn, hpl, hcp⟩⟩
      have h1 : (ch.take 2).getD 0 0 = ch.getD 0 0 := by
        simp [List.getD_eq_getElem?_getD]
      have h2 : (ch.take 2).getD 1 0 = ch.getD 1 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [h1, h2, ← expandCh_alpha, ← expandCh_beta]
      exact hok.1
    have hb := prEvent_draws_append_le 2 1 (fun l => (B.hd s c).Sat
      (FlockSound.sqPt 4 (l.getD 0 0)) (l.getD 1 0) ∧
        ¬ (inst s).Balanced (stack s c))
      (fun _ => False)
    refine (prEvent_mono _ _ _ hev).trans (hb.trans ?_)
    rw [prEvent_eq_zero_of_forall_not _ _ (fun _ h => h), add_zero]
    refine le_trans ?_ le_self_add
    have hc := card_sat_not_balanced_le_sq (I := inst s) (B.wf s c) hR (B.hpush s c hcp)
      (B.hpull s c hcp)
    refine prEvent_draws_le_of_card 1 _ (16 * B.N) ?_
    rw [pow_one]
    have h2 := BusModel.card_fin_two_pair (fun a b => (B.hd s c).Sat (FlockSound.sqPt 4 a) b ∧
      ¬ (inst s).Balanced (stack s c))
    exact (le_of_eq h2).trans hc
  · obtain ⟨x₀, hx₀, v, hv, hv0⟩ : ∃ x < B.nrows, ∃ v ∈ B.cvec s c x, v ≠ 0 := by
      by_contra hne
      exact hall fun x hx v hv => by
        by_contra h0
        exact hne ⟨x, hx, v, hv, h0⟩
    have hev : ∀ ch : List E, (¬ B.MainHolds s c ∧ B.MainOK s c (expandCh ch)) →
        False ∨ powComb (B.cvec s c x₀) ((ch.drop 2).headD 0) = 0 := by
      intro ch ⟨_, hok⟩
      refine Or.inr ?_
      have h1 : (ch.drop 2).headD 0 = (expandCh ch).getD 5 0 := by
        rw [expandCh_gamma]
        simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
      rw [h1]
      exact hok.2 x₀ hx₀
    have hb := prEvent_draws_append_le 2 1 (fun _ => False)
      (fun l => powComb (B.cvec s c x₀) (l.headD 0) = 0)
    refine (prEvent_mono _ _ _ hev).trans (hb.trans ?_)
    rw [prEvent_eq_zero_of_forall_not _ _ (fun _ h => h), zero_add]
    refine le_trans ?_ le_add_self
    refine prEvent_draws_le_of_card 0 _ _ ?_
    rw [pow_zero, mul_one]
    convert (card_powComb_le _ ⟨v, hv, hv0⟩).trans (Nat.sub_le_sub_right (B.cvec_len s c x₀) 1)
      using 1
    convert card_filter_fin_one (fun ρ => powComb (B.cvec s c x₀) ρ = 0) using 2

/-- Round `0`'s error with squares is at most `2^35 / |E|` when `16 N + ncv ≤ 2^35`. -/
theorem errMainSq_le (h : 16 * B.N + B.ncv ≤ 2 ^ 35) :
    B.errMainSq ≤ ((2 ^ 35 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  unfold errMainSq
  rw [ENNReal.div_add_div_same, ← Nat.cast_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

end BusModelG

end Pi1.Piop

end

/-- info: 'Pi1.Piop.BusModelG.mainSoundSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Piop.BusModelG.mainSoundSq
