-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the opened leaves of the honest opening). About leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) verifier programs (`Prog`, `Statement/LeanVmVerifier.lean`, `WhirTarget.lean`) and
-- `runFrom` (`Statement/Prover/Run.lean`).

import WhirView.PrefixRun

/-!
# The opening's first query opens the table, at its level's count of positions

`Reach0 q P`: on every branch the program's first opening is of commitment `0`, at exactly `q` positions, and the
program does not end before it. WHIR's verifier program does so at its first level's query count
(`reach0_verifyStackedOpening`, `q0 n`). Then a run on a feed with a proof (`runFrom_reach0`) opened the table at
`openQ` of its path, `q` positions, and its openings begin with the table's openings there.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

/-- **The first opening is of commitment `0`, at `q` positions**, on every branch, and no branch ends before it. -/
def Reach0 {γ : Type} (q : ℕ) : Prog γ → Prop
  | .ret _ => False
  | .fail => False
  | .read k => ∀ x, Reach0 q (k x)
  | .sample k => ∀ x, Reach0 q (k x)
  | .grind _ k => Reach0 q k
  | .commit _ _ k => Reach0 q k
  | .query i ps _ => i = 0 ∧ ps.length = q

/-- **No opening, and a result in `R`**, on every branch (no branch fails). -/
def NoQ {γ : Type} (R : γ → Prop) : Prog γ → Prop
  | .ret a => R a
  | .fail => False
  | .read k => ∀ x, NoQ R (k x)
  | .sample k => ∀ x, NoQ R (k x)
  | .grind _ k => NoQ R k
  | .commit _ _ k => NoQ R k
  | .query _ _ _ => False

section Bind

variable {γ δ : Type}

theorem Reach0.bind {q : ℕ} {f : γ → Prog δ} : ∀ (P : Prog γ), Reach0 q P → Reach0 q (P.bind f)
  | .ret _, h => h.elim
  | .fail, h => h.elim
  | .read k, h => fun x ↦ Reach0.bind (k x) (h x)
  | .sample k, h => fun x ↦ Reach0.bind (k x) (h x)
  | .grind _ k, h => Reach0.bind k h
  | .commit _ _ k, h => Reach0.bind k h
  | .query _ _ _, h => h

theorem NoQ.bind {R : γ → Prop} {q : ℕ} {f : γ → Prog δ} (hf : ∀ a, R a → Reach0 q (f a)) :
    ∀ (P : Prog γ), NoQ R P → Reach0 q (P.bind f)
  | .ret a, h => hf a h
  | .fail, h => h.elim
  | .read k, h => fun x ↦ NoQ.bind hf (k x) (h x)
  | .sample k, h => fun x ↦ NoQ.bind hf (k x) (h x)
  | .grind _ k, h => NoQ.bind hf k h
  | .commit _ _ k, h => NoQ.bind hf k h
  | .query _ _ _, h => h.elim

theorem NoQ.bindQ {R : γ → Prop} {R' : δ → Prop} {f : γ → Prog δ} (hf : ∀ a, R a → NoQ R' (f a)) :
    ∀ (P : Prog γ), NoQ R P → NoQ R' (P.bind f)
  | .ret a, h => hf a h
  | .fail, h => h.elim
  | .read k, h => fun x ↦ NoQ.bindQ hf (k x) (h x)
  | .sample k, h => fun x ↦ NoQ.bindQ hf (k x) (h x)
  | .grind _ k, h => NoQ.bindQ hf k h
  | .commit _ _ k, h => NoQ.bindQ hf k h
  | .query _ _ _, h => h.elim

theorem NoQ.bind' {R : γ → Prop} {R' : δ → Prop} {P : Prog γ} {f : γ → Prog δ} (h : NoQ R P)
    (hf : ∀ a, R a → NoQ R' (f a)) : NoQ R' (P >>= f) := NoQ.bindQ hf P h

theorem Reach0.bind' {R : γ → Prop} {q : ℕ} {P : Prog γ} {f : γ → Prog δ} (h : NoQ R P)
    (hf : ∀ a, R a → Reach0 q (f a)) : Reach0 q (P >>= f) := NoQ.bind hf P h

end Bind

/-! ## The pieces -/

theorem noQ_readScalars : ∀ j, NoQ (fun _ ↦ True) (Prog.readScalars j)
  | 0 => trivial
  | j + 1 => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_readScalars j) (fun _ _ ↦ trivial))

theorem noQ_sampleChallenges : ∀ j, NoQ (fun _ ↦ True) (Prog.sampleChallenges j)
  | 0 => trivial
  | j + 1 => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_sampleChallenges j) (fun _ _ ↦ trivial))

theorem noQ_sumcheckRoundPoly (count : ℕ) (claim : E) : ∀ e, NoQ (fun _ ↦ True) (sumcheckRoundPoly count claim e)
  | none => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_readScalars _) (fun _ _ ↦ trivial))
  | some _ => NoQ.bind' (noQ_readScalars _) (fun _ _ ↦ trivial)

theorem noQ_foldRoundsT : ∀ j s lf, NoQ (fun _ ↦ True) (foldRoundsT j s lf)
  | 0, _, _ => trivial
  | j + 1, _, _ => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_sumcheckRoundPoly 3 _ none) (fun _ _ ↦ noQ_foldRoundsT j _ _))

/-- `sampleQueriesAux` returns exactly `remaining` positions when each sample yields at least one. -/
theorem noQ_sampleQueriesAux (depth : ℕ) (hd : 1 ≤ 192 / depth) :
    ∀ fuel rem, rem ≤ fuel → NoQ (fun l : List ℕ ↦ l.length = rem) (sampleQueriesAux depth fuel rem)
  | 0, rem, h => by
    show ([] : List ℕ).length = rem
    simp only [List.length_nil]
    omega
  | fuel + 1, rem, h => by
    simp only [sampleQueriesAux]
    split_ifs with h0
    · exact h0.symm
    · refine NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun b _ ↦ ?_)
      refine NoQ.bind' (noQ_sampleQueriesAux depth hd fuel _ (by omega)) (fun l hl ↦ ?_)
      simp only [Prog.pure_eq, NoQ, List.length_append, List.length_map, List.length_range]
      have := Nat.min_le_right (192 / depth) rem
      have := Nat.le_min.2 ⟨hd, Nat.one_le_iff_ne_zero.2 h0⟩
      omega

/-! ## WHIR's first level -/

/-- **WHIR's first level opens the table first**, at its query count of positions. -/
theorem reach0_whirLevelsT (logN laneFolds : ℕ) (B : List E → E) (level : Whir.Level) (rest : List Whir.Level)
    (s : WhirStateT) (hr : 1 ≤ level.logInvRate) (hb : logN + level.logInvRate ≤ 192) :
    Reach0 level.queries (whirLevelsT logN laneFolds B 0 (level :: rest) s) := by
  rw [whirLevelsT]
  refine Reach0.bind' (noQ_foldRoundsT _ _ _) (fun x _ ↦ ?_)
  rcases x with ⟨s', lf⟩
  have hd : 1 ≤ 192 / (logN - s'.folds.length + level.logInvRate) :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  rcases rest with _ | ⟨next, rest'⟩
  · dsimp only
    refine Reach0.bind' (noQ_readScalars _) (fun residual _ ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) trivial (fun y _ ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
    refine Reach0.bind' (noQ_sampleQueriesAux _ hd _ _ le_rfl) (fun qs hqs ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
    exact Reach0.bind (Prog.queryOpenings 0 qs) ⟨rfl, hqs⟩
  · dsimp only
    refine Reach0.bind' (R := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
    refine Reach0.bind' (noQ_sampleChallenges _) (fun z _ ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun v _ ↦ ?_)
    refine Reach0.bind' (noQ_sumcheckRoundPoly 3 _ none) (fun i₀ _ ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) trivial (fun y _ ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
    refine Reach0.bind' (noQ_sampleQueriesAux _ hd _ _ le_rfl) (fun qs hqs ↦ ?_)
    refine Reach0.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
    exact Reach0.bind (Prog.queryOpenings 0 qs) ⟨rfl, hqs⟩

/-- **The opening's verifier program opens the table first, at `q0 n` positions.** -/
theorem reach0_verifyStackedOpening (n : ℕ) (cl : List StackClaim) (hadm : Whir.Admissible n logInvRate)
    (hn : n ≤ 64) : Reach0 (q0 n) (verifyStackedOpening n logInvRate cl) := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  have hq : q0 n = q₀ := by unfold q0; rw [hc]
  rw [hq]
  unfold verifyStackedOpening
  refine Reach0.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
  rw [verifyWhir_eq_target]
  unfold verifyWhirT
  simp only [hc, Verifier.liftOption, Prog.bind_eq, Prog.bind]
  refine Reach0.bind' (noQ_sumcheckRoundPoly 3 _ none) (fun quad _ ↦ ?_)
  refine reach0_whirLevelsT n _ _ (⟨_, _, q₀⟩ : Whir.Level) rest _ ?_ ?_
  · exact Nat.le_refl 1
  · show n + 1 ≤ 192
    omega

/-! ## A run with a proof -/

theorem openQ_chal (c : E) (τ : List TEv) : openQ (.chal c :: τ) = openQ τ := rfl

theorem openQ_qry0 (ps : List ℕ) (τ : List TEv) : openQ (.qry 0 ps :: τ) = ps := by
  simp [openQ]

theorem option_map_some {α β : Type} {f : α → β} {x : Option α} {b : β} (h : x.map f = some b) :
    ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- **A run on a feed with a proof opened the table first**: at `openQ` of its path, `q` positions, its openings
beginning with the table's there. -/
theorem runFrom_reach0 (fuel q : ℕ) {γ β : Type} : ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge)
    (cs : List Tree) (s : FS) (tree : Tree), Reach0 q P → cs[0]? = some tree →
    ∀ str ops, ((runFrom fpop fuel P S sp cs).run s).1 = some (str, ops) →
      (openQ (traceF fuel P S sp cs s)).length = q ∧
        ∃ rest, ops = (openQ (traceF fuel P S sp cs s)).map tree.opening ++ rest := by
  intro P
  induction P with
  | ret a => intro _ _ _ _ _ h; exact h.elim
  | fail => intro _ _ _ _ _ h; exact h.elim
  | read k ih =>
    intro S sp cs s tree h hc str ops hr
    rw [runFrom_read] at hr
    obtain ⟨⟨str', ops'⟩, h1, h2⟩ := option_map_some hr
    simp only [Prod.mk.injEq] at h2
    simp only [traceF]
    rw [← h2.2]
    exact ih _ _ _ _ _ _ (h _) hc _ _ h1
  | sample k ih =>
    intro S sp cs s tree h hc str ops hr
    rw [runFrom_sample] at hr
    simp only [traceF, openQ_chal]
    exact ih _ _ _ _ _ _ (h _) hc _ _ hr
  | grind bits k ih =>
    intro S sp cs s tree h hc str ops hr
    rw [runFrom_grind] at hr
    simp only [traceF]
    revert hr
    rcases ((findNonceM fpop bits sp fuel).run s).1 with _ | n
    · intro hr
      cases hr
    · intro hr
      obtain ⟨⟨str', ops'⟩, h1, h2⟩ := option_map_some hr
      simp only [Prod.mk.injEq] at h2
      rw [← h2.2]
      exact ih _ _ _ _ _ h hc _ _ h1
  | commit ht w k ih =>
    intro S sp cs s tree h hc str ops hr
    rw [runFrom_commit] at hr
    obtain ⟨⟨str', ops'⟩, h1, h2⟩ := option_map_some hr
    simp only [Prod.mk.injEq] at h2
    simp only [traceF]
    rw [← h2.2]
    have hc' : (cs ++ [((commitF sp ht (Script.wordOf S)).run s).1.1])[0]? = some tree := by
      have : 0 < cs.length := by
        rcases cs with _ | ⟨c, cs⟩
        · cases hc
        · simp
      rw [List.getElem?_append_left this, hc]
    exact ih _ _ _ _ _ h hc' _ _ h1
  | query i ps k ih =>
    intro S sp cs s tree h hc str ops hr
    obtain ⟨rfl, hps⟩ := h
    rw [runFrom_query, hc] at hr
    obtain ⟨⟨str', ops'⟩, -, h2⟩ := option_map_some hr
    simp only [Prod.mk.injEq] at h2
    simp only [traceF, hc, openQ_qry0]
    exact ⟨hps, ops', h2.2.symm⟩

end WhirView
