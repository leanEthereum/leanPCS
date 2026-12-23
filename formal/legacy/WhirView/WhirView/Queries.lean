-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). About leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) verifier
-- programs (`Statement/LeanVmVerifier.lean`, `LeanVM/Protocol/Verifier/WhirTarget.lean`).
import WhirView.Opening

/-!
# An opening opens its table once

`AtMost0 k P`: on every branch of the verifier program `P`, at most `k` openings of commitment `0`. WHIR's levels
open commitment `index` once each (`whirLevelsT_atMost0`: level `0` once, the later levels never), so the path of
one opening opens the committed table (its tree, commitment `0`) at most once (`queriesAt_openTrace_length`): the
positions `openQ τ` are all that the tree shows.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

/-- **At most `k` openings of commitment `0`** on every branch of a program. -/
def AtMost0 {γ : Type} : ℕ → Prog γ → Prop
  | _, .ret _ => True
  | _, .fail => True
  | k, .read f => ∀ x, AtMost0 k (f x)
  | k, .sample f => ∀ x, AtMost0 k (f x)
  | k, .grind _ p => AtMost0 k p
  | k, .commit _ _ p => AtMost0 k p
  | k, .query i _ f => if i = 0 then 1 ≤ k ∧ ∀ rows, AtMost0 (k - 1) (f rows) else ∀ rows, AtMost0 k (f rows)

namespace AtMost0

variable {γ δ : Type}

theorem mono : ∀ (P : Prog γ) {k k' : ℕ}, AtMost0 k P → k ≤ k' → AtMost0 k' P
  | .ret _, _, _, _, _ => trivial
  | .fail, _, _, _, _ => trivial
  | .read f, _, _, h, hk => fun x ↦ mono (f x) (h x) hk
  | .sample f, _, _, h, hk => fun x ↦ mono (f x) (h x) hk
  | .grind _ p, _, _, h, hk => mono p (k := _) h hk
  | .commit _ _ p, _, _, h, hk => mono p (k := _) h hk
  | .query i _ f, k, k', h, hk => by
    simp only [AtMost0] at h ⊢
    split_ifs at h ⊢ with hi
    · exact ⟨by omega, fun rows ↦ mono (f rows) (h.2 rows) (by omega)⟩
    · exact fun rows ↦ mono (f rows) (h rows) hk

theorem bind : ∀ (P : Prog γ) {f : γ → Prog δ} {a b k : ℕ}, AtMost0 a P → (∀ x, AtMost0 b (f x)) → a + b ≤ k →
    AtMost0 k (P.bind f)
  | .ret x, _, _, _, _, _, hf, hk => mono _ (hf x) (by omega)
  | .fail, _, _, _, _, _, _, _ => trivial
  | .read g, _, _, _, _, h, hf, hk => fun x ↦ bind (g x) (h x) hf hk
  | .sample g, _, _, _, _, h, hf, hk => fun x ↦ bind (g x) (h x) hf hk
  | .grind _ p, _, _, _, _, h, hf, hk => bind p h hf hk
  | .commit _ _ p, _, _, _, _, h, hf, hk => bind p h hf hk
  | .query i _ g, _, a, b, k, h, hf, hk => by
    simp only [AtMost0, Prog.bind] at h ⊢
    split_ifs at h ⊢ with hi
    · exact ⟨by omega, fun rows ↦ bind (g rows) (h.2 rows) hf (by omega)⟩
    · exact fun rows ↦ bind (g rows) (h rows) hf hk

theorem bind' {P : Prog γ} {f : γ → Prog δ} {a b k : ℕ} (h : AtMost0 a P) (hf : ∀ x, AtMost0 b (f x))
    (hk : a + b ≤ k) : AtMost0 k (P >>= f) := bind P h hf hk

theorem ret (k : ℕ) (x : γ) : AtMost0 k (Prog.ret x) := trivial

end AtMost0

open AtMost0

theorem atMost0_readScalars : ∀ j, AtMost0 0 (Prog.readScalars j)
  | 0 => trivial
  | j + 1 => bind' (a := 0) (b := 0) (fun _ ↦ trivial)
      (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_readScalars j) (fun _ ↦ trivial) le_rfl) le_rfl

theorem atMost0_sampleChallenges : ∀ j, AtMost0 0 (Prog.sampleChallenges j)
  | 0 => trivial
  | j + 1 => bind' (a := 0) (b := 0) (fun _ ↦ trivial)
      (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_sampleChallenges j) (fun _ ↦ trivial) le_rfl) le_rfl

theorem atMost0_sumcheckRoundPoly (count : ℕ) (claim : E) : ∀ e, AtMost0 0 (sumcheckRoundPoly count claim e)
  | none => bind' (a := 0) (b := 0) (fun _ ↦ trivial)
      (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_readScalars _) (fun _ ↦ trivial) le_rfl) le_rfl
  | some _ => bind' (a := 0) (b := 0) (atMost0_readScalars _) (fun _ ↦ trivial) le_rfl

theorem atMost0_foldRoundsT : ∀ j s lf, AtMost0 0 (foldRoundsT j s lf)
  | 0, _, _ => trivial
  | j + 1, _, _ => bind' (a := 0) (b := 0) (fun _ ↦ trivial)
      (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_sumcheckRoundPoly 3 _ none)
        (fun _ ↦ atMost0_foldRoundsT j _ _) le_rfl) le_rfl

theorem atMost0_tailRoundsT : ∀ j target quad, AtMost0 0 (tailRoundsT j target quad)
  | 0, _, _ => trivial
  | j + 1, _, quad => by
    refine bind' (a := 0) (b := 0) (fun _ ↦ trivial) (fun c ↦ ?_) le_rfl
    dsimp only
    split_ifs
    · trivial
    · exact bind' (a := 0) (b := 0) (atMost0_sumcheckRoundPoly 3 _ none)
        (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_tailRoundsT j _ _) (fun _ ↦ trivial) le_rfl) le_rfl

theorem atMost0_sampleQueriesAux (depth : ℕ) : ∀ fuel rem, AtMost0 0 (sampleQueriesAux depth fuel rem)
  | 0, _ => trivial
  | fuel + 1, rem => by
    simp only [sampleQueriesAux]
    split_ifs
    · trivial
    · exact bind' (a := 0) (b := 0) (fun _ ↦ trivial)
        (fun _ ↦ bind' (a := 0) (b := 0) (atMost0_sampleQueriesAux depth fuel _) (fun _ ↦ trivial) le_rfl) le_rfl

theorem atMost0_require (c : Prop) [Decidable c] : AtMost0 0 (Prog.require c) := by
  unfold Prog.require; split_ifs <;> trivial

/-- **WHIR's levels open commitment `0` at most once**: level `index` opens commitment `index`. -/
theorem whirLevelsT_atMost0 (logN laneFolds : ℕ) (B : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirStateT),
      AtMost0 (if index = 0 then 1 else 0) (whirLevelsT logN laneFolds B index levels s)
  | [], _, _ => trivial
  | level :: rest, index, s => by
    have hq : ∀ qs : List ℕ, AtMost0 (if index = 0 then 1 else 0) (Prog.queryOpenings index qs) := by
      intro qs
      simp only [Prog.queryOpenings, AtMost0]
      split_ifs with h <;> simp_all
    rw [whirLevelsT]
    refine bind' (a := 0) (atMost0_foldRoundsT _ _ _) (fun x ↦ ?_) (Nat.zero_add _).le
    rcases x with ⟨s', lf⟩
    rcases rest with _ | ⟨next, rest'⟩
    · dsimp only
      refine bind' (a := 0) (atMost0_readScalars _) (fun residual ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) trivial (fun y ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) trivial (fun _ ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (atMost0_sampleQueriesAux _ _ _) (fun qs ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (fun _ ↦ trivial) (fun lam ↦ ?_) (Nat.zero_add _).le
      refine bind' (b := 0) (hq qs) (fun words ↦ ?_) (Nat.add_zero _).le
      refine bind' (a := 0) (b := 0) (atMost0_sumcheckRoundPoly 3 _ none) (fun intro ↦ ?_) (Nat.zero_le _)
      exact bind' (a := 0) (b := 0) (atMost0_tailRoundsT _ _ _) (fun _ ↦ atMost0_require _) le_rfl
    · dsimp only
      refine bind' (a := 0) trivial (fun _ ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (atMost0_sampleChallenges _) (fun z ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (fun _ ↦ trivial) (fun v ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (atMost0_sumcheckRoundPoly 3 _ none) (fun i₀ ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) trivial (fun y ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) trivial (fun _ ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (atMost0_sampleQueriesAux _ _ _) (fun qs ↦ ?_) (Nat.zero_add _).le
      refine bind' (a := 0) (fun _ ↦ trivial) (fun lam ↦ ?_) (Nat.zero_add _).le
      refine bind' (b := 0) (hq qs) (fun words ↦ ?_) (Nat.add_zero _).le
      refine bind' (a := 0) (b := 0) (atMost0_sumcheckRoundPoly 3 _ none) (fun intro ↦ ?_) (Nat.zero_le _)
      exact mono _ (whirLevelsT_atMost0 logN laneFolds B (next :: rest') (index + 1) _) (by simp)

/-- **The opening's verifier opens commitment `0` at most once.** -/
theorem openProgram_atMost0 (F : KeccakState → KeccakState) (c : Commitment) (claim : Claim) :
    AtMost0 1 (openProgram F c claim) := by
  unfold openProgram verifyStackedOpening
  refine bind' (a := 0) (b := 1) (fun _ ↦ trivial) (fun lam ↦ ?_) le_rfl
  rw [verifyWhir_eq_target]
  unfold verifyWhirT
  refine bind' (a := 0) (b := 1) ?_ (fun config ↦ ?_) le_rfl
  · cases Whir.ladder _ _ <;> trivial
  refine bind' (a := 0) (b := 1) (atMost0_sumcheckRoundPoly 3 _ none) (fun quad ↦ ?_) le_rfl
  exact whirLevelsT_atMost0 _ _ _ config 0 _

/-- A path opens commitment `0` at most as often as the program allows. -/
theorem queriesAt_traceRun_length (F : KeccakState → KeccakState) (fuel : ℕ) {γ β : Type} :
    ∀ (P : Prog γ) (k : ℕ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree), AtMost0 k P →
      (queriesAt 0 (traceRun F fuel P S sp cs)).length ≤ k := by
  intro P
  induction P with
  | ret _ => intros; simp [traceRun]
  | fail => intros; simp [traceRun]
  | read f ih => intro k S sp cs h; exact ih _ k _ _ _ (h _)
  | sample f ih => intro k S sp cs h; simp only [traceRun, queriesAt_chal]; exact ih _ k _ _ _ (h _)
  | grind bits p ih =>
    intro k S sp cs h
    simp only [traceRun]
    cases findNonceM (m := Id) F bits sp fuel with
    | none => simp
    | some n => exact ih k _ _ _ h
  | commit ht w p ih => intro k S sp cs h; exact ih k _ _ _ h
  | query i ps f ih =>
    intro k S sp cs h
    simp only [traceRun]
    cases cs[i]? with
    | none => simp
    | some t =>
      simp only [AtMost0] at h
      simp only [queriesAt_qry]
      split_ifs at h ⊢ with hi
      · simp only [List.length_cons]
        have := ih (rowsAt t ps) (k - 1) (Script.afterQuery (rowsAt t ps) S) sp cs (h.2 _)
        omega
      · exact ih (rowsAt t ps) k _ sp cs (h _)

/-- The positions at which a path opens the table (commitment `0`), the first time. -/
def openQ (τ : List TEv) : List ℕ := (queriesAt 0 τ).headD []

/-- **One opening opens its table at most once**: every position list it opens commitment `0` at is `openQ`. -/
theorem queriesAt_openTrace (F : KeccakState → KeccakState) (fuel : ℕ) (tree : Tree) (table : Array K)
    (c : Commitment) (claim : Claim) :
    ∀ ps ∈ queriesAt 0 (openTrace F fuel tree table c claim), ps = openQ (openTrace F fuel tree table c claim) := by
  have h := queriesAt_traceRun_length F fuel _ 1 (some (openScript F table c claim))
    (openSponge F tree.root c claim) [tree] (openProgram_atMost0 F c claim)
  unfold openQ openTrace
  generalize queriesAt 0 _ = l at h ⊢
  intro ps hps
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hps
  · simp_all
  · simp at h

end WhirView
