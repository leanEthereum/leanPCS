-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). About leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) verifier
-- programs and executable WHIR prover; `length_oodPoint` is copied from this repository's
-- `formal/EndToEnd/Completeness/E2ECompleteness/PcsOpening.lean` (`length_oodPointWithH`).
import WhirView.Tree

/-!
# The coins of a path, and the opening as a function of the view at them

The path of one opening (`openTrace`) draws `λ`, then the six lane challenges (`openAlpha_length`: at least six
challenges follow `λ`), and opens the table once, at at most `q0 n` positions (`openQ_length`: `q0 n` the level-0
query count of WHIR's ladder). So the path's coins are a `V5zCore.OpenCoins n 1 (q0 n)` (`pathCoins`), read off the
path, and **one hybrid opening, with its path, is a function of the view at its own path's coins**
(`proveClaimWith_hybrid_path`): two tables whose views agree in (V2), (V3) and `f₁` at the coins of the first's path
give the same opening and the same path (hence the same coins). This is the form Lemma 2's adaptive coupling
(`formal/Coupling`) needs, the coins read off the opening.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient V5zCore

set_option autoImplicit false

variable (F : KeccakState → KeccakState) (fuel : ℕ)

/-! ## The lane challenges are drawn -/

/-- `j` fold rounds draw `j` challenges (unless the run stops). -/
theorem chals_lane_length {γ β : Type} (K : WhirStateT × List E → Prog γ)
    (G : WhirState × List E × Array E × Array E → Script β) (cs : List Tree) :
    ∀ (j : ℕ) (sT : WhirStateT) (s : WhirState) (lf : List E) (W g : Array E) (sp : Sponge),
      j ≤ (chals (traceRun F fuel ((foldRoundsT j sT lf).bind K) (some ((foldRoundsA j s lf W g).bind G)) sp
        cs)).length
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | j + 1, sT, s, lf, W, g, sp => by
    simp only [foldRoundsT, foldRoundsA, roundA_eq, Prog.bind_eq, Prog.bind_assoc, Prog.sampleChallenge,
      sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.bind, Script.bind_eq, Script.sampleE, Script.bind]
    simp only [traceRun, chals_chal, Script.afterSample, Script.msgOf, Script.afterSend, List.length_cons]
    exact Nat.succ_le_succ (chals_lane_length K G cs j _ _ _ _ _ _)

/-- **The path draws the six lane challenges** after `λ`. -/
theorem openAlpha_length (tree : Tree) (a : Array K) (c : Commitment) (claim : Claim)
    (hadm : Whir.Admissible claim.point.length logInvRate) :
    6 ≤ (openAlpha (openTrace F fuel tree a c claim)).length := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  unfold openTrace openAlpha
  generalize openSponge F tree.root c claim = sp
  simp only [openProgram, openScript, verifyStackedOpening, verifyWhir_eq_target, verifyWhirT, pcsOpeningScript,
    hc, Verifier.liftOption, sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.sampleChallenge,
    Prog.bind_eq, Prog.pure_eq, Prog.bind, whirLevelsT, levelsA, roundA_eq, Script.bind_eq, Script.pure_eq,
    Script.sampleE, Script.bind]
  simp only [traceRun, chals_chal, Script.afterSample, Script.msgOf, Script.afterSend, List.drop_succ_cons,
    List.drop_zero]
  exact chals_lane_length F fuel _ _ _ 6 _ _ _ _ _ _

/-! ## The table is opened at at most `q0 n` positions -/

/-- **A program's openings meet `I`, and its results `Q`**, on every branch. -/
def Wp {γ : Type} (I : ℕ → List ℕ → Prop) (Q : γ → Prop) : Prog γ → Prop
  | .ret a => Q a
  | .fail => True
  | .read f => ∀ x, Wp I Q (f x)
  | .sample f => ∀ x, Wp I Q (f x)
  | .grind _ p => Wp I Q p
  | .commit _ _ p => Wp I Q p
  | .query i ps f => I i ps ∧ ∀ rows, Wp I Q (f rows)

namespace Wp

variable {γ δ : Type} {I : ℕ → List ℕ → Prop}

theorem bind {Q : γ → Prop} {R : δ → Prop} {f : γ → Prog δ} (hf : ∀ a, Q a → Wp I R (f a)) :
    ∀ P : Prog γ, Wp I Q P → Wp I R (P.bind f)
  | .ret a, h => hf a h
  | .fail, _ => trivial
  | .read g, h => fun x ↦ bind hf (g x) (h x)
  | .sample g, h => fun x ↦ bind hf (g x) (h x)
  | .grind _ p, h => bind hf p h
  | .commit _ _ p, h => bind hf p h
  | .query _ _ g, h => ⟨h.1, fun rows ↦ bind hf (g rows) (h.2 rows)⟩

theorem bind' {Q : γ → Prop} {R : δ → Prop} {P : Prog γ} {f : γ → Prog δ} (h : Wp I Q P)
    (hf : ∀ a, Q a → Wp I R (f a)) : Wp I R (P >>= f) := bind hf P h

end Wp

open Wp

section Components

variable {I : ℕ → List ℕ → Prop}

theorem wp_readScalars : ∀ j, Wp I (fun _ ↦ True) (Prog.readScalars j)
  | 0 => trivial
  | j + 1 => bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun _ _ ↦ bind' (wp_readScalars j) (fun _ _ ↦ trivial))

theorem wp_sampleChallenges : ∀ j, Wp I (fun _ ↦ True) (Prog.sampleChallenges j)
  | 0 => trivial
  | j + 1 => bind' (Q := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ bind' (wp_sampleChallenges j) (fun _ _ ↦ trivial))

theorem wp_sumcheckRoundPoly (count : ℕ) (claim : E) : ∀ e, Wp I (fun _ ↦ True) (sumcheckRoundPoly count claim e)
  | none => bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun _ _ ↦ bind' (wp_readScalars _) (fun _ _ ↦ trivial))
  | some _ => bind' (wp_readScalars _) (fun _ _ ↦ trivial)

theorem wp_foldRoundsT : ∀ j s lf, Wp I (fun _ ↦ True) (foldRoundsT j s lf)
  | 0, _, _ => trivial
  | j + 1, _, _ => bind' (Q := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ bind' (wp_sumcheckRoundPoly 3 _ none) (fun _ _ ↦ wp_foldRoundsT j _ _))

theorem wp_tailRoundsT : ∀ j target quad, Wp I (fun _ ↦ True) (tailRoundsT j target quad)
  | 0, _, _ => trivial
  | j + 1, _, _ => by
    refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun c _ ↦ ?_)
    dsimp only
    split_ifs
    · trivial
    · exact bind' (wp_sumcheckRoundPoly 3 _ none)
        (fun _ _ ↦ bind' (wp_tailRoundsT j _ _) (fun _ _ ↦ trivial))

theorem wp_require (c : Prop) [Decidable c] : Wp I (fun _ ↦ True) (Prog.require c) := by
  unfold Prog.require; split_ifs <;> trivial

/-- `sampleQueriesAux` returns at most `remaining` positions. -/
theorem wp_sampleQueriesAux (depth : ℕ) :
    ∀ fuel rem, Wp I (fun l : List ℕ ↦ l.length ≤ rem) (sampleQueriesAux depth fuel rem)
  | 0, _ => Nat.zero_le _
  | fuel + 1, rem => by
    simp only [sampleQueriesAux]
    split_ifs with h
    · exact Nat.zero_le _
    · refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun b _ ↦ ?_)
      refine bind' (wp_sampleQueriesAux depth fuel _) (fun l hl ↦ ?_)
      simp only [Prog.pure_eq, Wp, List.length_append, List.length_map, List.length_range]
      have := Nat.min_le_right (192 / depth) rem
      omega

end Components

/-- Openings of commitment `0` at at most `q` positions. -/
def Q0 (q : ℕ) (i : ℕ) (ps : List ℕ) : Prop := i = 0 → ps.length ≤ q

/-- **WHIR's levels open commitment `0` at at most its level's query count of positions.** -/
theorem whirLevelsT_wp (q : ℕ) (logN laneFolds : ℕ) (B : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirStateT),
      (index = 0 → ∀ l ∈ levels.head?, l.queries ≤ q) →
      Wp (Q0 q) (fun _ ↦ True) (whirLevelsT logN laneFolds B index levels s)
  | [], _, _, _ => trivial
  | level :: rest, index, s, hq => by
    have hqo : ∀ qs : List ℕ, qs.length ≤ level.queries →
        Wp (Q0 q) (fun _ ↦ True) (Prog.queryOpenings index qs) := by
      intro qs hqs
      refine ⟨fun h0 ↦ ?_, fun _ ↦ trivial⟩
      have := hq h0 level (by simp)
      omega
    rw [whirLevelsT]
    refine bind' (wp_foldRoundsT _ _ _) (fun x _ ↦ ?_)
    rcases x with ⟨s', lf⟩
    rcases rest with _ | ⟨next, rest'⟩
    · dsimp only
      refine bind' (wp_readScalars _) (fun residual _ ↦ ?_)
      refine bind' (Q := fun _ ↦ True) trivial (fun y _ ↦ ?_)
      refine bind' (Q := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
      refine bind' (wp_sampleQueriesAux _ _ _) (fun qs hqs ↦ ?_)
      refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
      refine bind' (hqo qs hqs) (fun words _ ↦ ?_)
      refine bind' (wp_sumcheckRoundPoly 3 _ none) (fun intro _ ↦ ?_)
      exact bind' (wp_tailRoundsT _ _ _) (fun _ _ ↦ wp_require _)
    · dsimp only
      refine bind' (Q := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
      refine bind' (wp_sampleChallenges _) (fun z _ ↦ ?_)
      refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun v _ ↦ ?_)
      refine bind' (wp_sumcheckRoundPoly 3 _ none) (fun i₀ _ ↦ ?_)
      refine bind' (Q := fun _ ↦ True) trivial (fun y _ ↦ ?_)
      refine bind' (Q := fun _ ↦ True) trivial (fun _ _ ↦ ?_)
      refine bind' (wp_sampleQueriesAux _ _ _) (fun qs hqs ↦ ?_)
      refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
      refine bind' (hqo qs hqs) (fun words _ ↦ ?_)
      refine bind' (wp_sumcheckRoundPoly 3 _ none) (fun intro _ ↦ ?_)
      exact whirLevelsT_wp q logN laneFolds B (next :: rest') (index + 1) _ (fun h ↦ absurd h (by omega))

/-- The level-0 query count of WHIR's ladder at `n` variables (rate `1/2`). -/
def q0 (n : ℕ) : ℕ :=
  match Whir.ladder n logInvRate with
  | some (l :: _) => l.queries
  | _ => 0

/-- The opening's verifier opens the table at at most `q0 n` positions. -/
theorem openProgram_wp (c : Commitment) (claim : Claim) :
    Wp (Q0 (q0 claim.point.length)) (fun _ ↦ True) (openProgram F c claim) := by
  unfold openProgram verifyStackedOpening
  refine bind' (Q := fun _ ↦ True) (fun _ ↦ trivial) (fun lam _ ↦ ?_)
  rw [verifyWhir_eq_target]
  unfold verifyWhirT
  refine bind' (Q := fun config ↦ Whir.ladder claim.point.length logInvRate = some config) ?_ (fun config hc ↦ ?_)
  · cases h : Whir.ladder _ _ <;> simp [Verifier.liftOption, Wp]
  refine bind' (wp_sumcheckRoundPoly 3 _ none) (fun quad _ ↦ ?_)
  refine whirLevelsT_wp _ _ _ _ config 0 _ (fun _ l hl ↦ ?_)
  unfold q0
  rw [hc]
  rcases config with _ | ⟨l', rest⟩
  · simp at hl
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
    subst hl
    exact le_rfl

/-- A path's openings meet what the program promises. -/
theorem traceRun_wp {γ β : Type} (I : ℕ → List ℕ → Prop) (Q : γ → Prop) :
    ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree), Wp I Q P →
      ∀ ps ∈ queriesAt 0 (traceRun F fuel P S sp cs), I 0 ps := by
  intro P
  induction P with
  | ret _ => intros; simp_all [traceRun]
  | fail => intros; simp_all [traceRun]
  | read f ih => intro S sp cs h; exact ih _ _ _ _ (h _)
  | sample f ih => intro S sp cs h; simp only [traceRun, queriesAt_chal]; exact ih _ _ _ _ (h _)
  | grind bits p ih =>
    intro S sp cs h
    simp only [traceRun]
    cases findNonceM (m := Id) F bits sp fuel with
    | none => simp
    | some n => exact ih _ _ _ h
  | commit ht w p ih => intro S sp cs h; exact ih _ _ _ h
  | query i ps f ih =>
    intro S sp cs h
    simp only [traceRun]
    cases cs[i]? with
    | none => simp
    | some t =>
      simp only [queriesAt_qry]
      split_ifs with hi
      · subst hi
        intro ps' hps'
        rcases List.mem_cons.1 hps' with rfl | hps'
        · exact h.1
        · exact ih (rowsAt t ps) _ _ _ (h.2 _) ps' hps'
      · exact ih (rowsAt t ps) _ _ _ (h.2 _)

/-- **The path opens the table at at most `q0 n` positions.** -/
theorem openQ_length (tree : Tree) (a : Array K) (c : Commitment) (claim : Claim) :
    (openQ (openTrace F fuel tree a c claim)).length ≤ q0 claim.point.length := by
  unfold openQ
  cases h : queriesAt 0 (openTrace F fuel tree a c claim) with
  | nil => simp
  | cons ps l =>
    have := traceRun_wp F fuel _ _ _ _ _ _ (openProgram_wp F c claim) ps (by unfold openTrace at h; rw [h]; simp)
    simpa using this rfl

/-! ## The coins of a path -/

/-- The out-of-domain point has `n` coordinates. -/
theorem length_oodPoint (n : ℕ) (c : Commitment) : (oodPoint F n c).length = n := by
  show (Id.run (List.mapM _ (List.range n))).length = n
  rw [List.idRun_mapM, List.length_map, List.length_range]

/-- **The coins of a path**, as `V5zCore`'s coins: the out-of-domain point `z`, `λ`, the six lane challenges, and the
positions it opens the table at (mod `2^(n − 5)`, `0` past them). -/
def pathCoins (n nq : ℕ) (z : List E) (τ : List TEv) : OpenCoins n 1 nq where
  z _ i := z.getD i 0
  lam := openLam τ
  α i := (openAlpha τ).getD i 0
  Q j := ⟨(openQ τ).getD j 0 % 2 ^ (n - 5), Nat.mod_lt _ (by positivity)⟩

/-- The hybrid tree of a table: `treeOfLeaves` of the leaf digests `L` over the table's stack word. -/
def hybTree (n : ℕ) (t : Table n) (L : Array Digest) : Tree :=
  treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t.toArray) L

/-- **One hybrid opening is a function of the view at its own path's coins.** Two tables `t₁`, `t₂` of `n`
variables (`n` admissible), one array of leaf digests `L`, the same commitment and claim (point `P`). Let `co` be the
coins of the path of `t₁`'s opening (`pathCoins`, `q0 n` positions). If the views of `t₁` and `t₂` at `co` agree in
(V2) `rounds`, (V3) `rows` and `f₁`, the two openings are the same proof with the same path. -/
theorem proveClaimWith_hybrid_path {n : ℕ} (t₁ t₂ : Table n) (L : Array Digest) (c : Commitment) (claim : Claim)
    (hn : claim.point.length = n) (hadm : Whir.Admissible n logInvRate) (P : Fin n → E)
    (hP : List.ofFn P = claim.point)
    (hrounds : (view (pathCoins n (q0 n) (oodPoint F n c) (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim))
      P t₁).rounds = (view (pathCoins n (q0 n) (oodPoint F n c)
        (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim)) P t₂).rounds)
    (hrows : (view (pathCoins n (q0 n) (oodPoint F n c) (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim))
      P t₁).rows = (view (pathCoins n (q0 n) (oodPoint F n c)
        (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim)) P t₂).rows)
    (hf₁ : (view (pathCoins n (q0 n) (oodPoint F n c) (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim))
      P t₁).f₁ = (view (pathCoins n (q0 n) (oodPoint F n c)
        (openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim)) P t₂).f₁) :
    proveClaimWith (m := Id) F fuel (hybTree F n t₁ L) t₁.toArray c claim =
        proveClaimWith (m := Id) F fuel (hybTree F n t₂ L) t₂.toArray c claim ∧
      openTrace F fuel (hybTree F n t₁ L) t₁.toArray c claim =
        openTrace F fuel (hybTree F n t₂ L) t₂.toArray c claim := by
  have h6 : 6 ≤ n := by have := hadm.1; simp only [Whir.minLogStack] at this; omega
  have he : n - 6 + 1 = n - 5 := by omega
  unfold hybTree at hrounds hrows hf₁ ⊢
  have hα6 := openAlpha_length F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L) t₁.toArray c
    claim (by rw [hn]; exact hadm)
  have hQl := openQ_length F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L) t₁.toArray c claim
  rw [hn] at hQl
  generalize hτ : openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L) t₁.toArray c
    claim = τ at *
  rw [← hτ]
  refine proveClaimWith_hybrid F fuel t₁ t₂ L c claim hn hadm (pathCoins n (q0 n) (oodPoint F n c) τ) P hP ?_
    (by rw [hτ]; rfl) ?_ ?_ hrounds hrows hf₁
  · subst hn
    refine List.ext_getElem (by simp [length_oodPoint]) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_ofFn, pathCoins, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂,
      Option.getD_some]
  · rw [hτ]
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
    simp only [List.length_ofFn] at h₁
    simp only [List.getElem_ofFn, pathCoins, List.getElem_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (openAlpha τ).length by omega), Option.getD_some]
  · rw [hτ]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    refine ⟨⟨i, by omega⟩, ?_⟩
    simp only [pathCoins, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]

end WhirView
