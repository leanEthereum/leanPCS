-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). `runFromC` follows leanerVM `mumbai`'s `runFrom`
-- (6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`) and this repository's `WhirView.traceRun`.
import Zk5FS.OpeningAltCProg
import WhirView.Run

/-!
# The prover's run with tracked queries (`runFromC`)

`runFromC fuel m P S sp cs` is `runFrom edgePerm fuel P S sp cs` with every permutation call of the sponge a tracked
query (a squeeze, a full queue's permutation, a proof-of-work trial), the Merkle trees a black-box step, and its path
(`WhirView.traceRun`'s events) returned along. The **mode** `m` marks the coins: the first `k` squeezes (`pre k`),
then none until a proof of work (`pre 0`), then every squeeze (`post`) until the first opening of commitment `0`,
after which the run is a black box (the rest of `runFrom`).

* **`interpR_runFromC`**: run for real, its result is `runFrom`'s.
-/

namespace Zk5FS.OpeningAlt

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.EndToEnd
open WhirView (TEv rowsAt)
open scoped ENNReal
open FProg CProg

variable {A α β γ : Type}

/-- The coin marking: `pre k`, `k` coin squeezes left before the proof of work; `post`, after it. -/
inductive Mode where
  | pre (k : ℕ)
  | post
  deriving DecidableEq

/-- A squeeze in this mode is a coin. -/
def Mode.coin : Mode → Bool
  | .pre (_ + 1) => true
  | .pre 0 => false
  | .post => true

/-- The mode after a squeeze. -/
def Mode.next : Mode → Mode
  | .pre (k + 1) => .pre k
  | .pre 0 => .pre 0
  | .post => .post

/-- A tracked query, a coin or not. -/
def qAt (c : Bool) (x : KeccakState) (k : KeccakState → CProg A α) : CProg A α :=
  if c then .qc x k else .qn x k

theorem erase_qAt (c : Bool) (x : KeccakState) (k : KeccakState → CProg A α) :
    (qAt c x k).erase = .q x fun y ↦ (k y).erase := by
  unfold qAt; cases c <;> rfl

/-- **Absorbing with tracked queries**: a full queue is permuted first (a tracked query). -/
def absorbC (sp : Sponge) (x : E) (tag : ℕ) (k : Sponge → CProg A α) : CProg A α :=
  if sp.pending.length = rateScalars then .qn (duplexInput sp) fun st ↦ k ⟨st, [(x, tag)]⟩
  else k { sp with pending := sp.pending ++ [(x, tag)] }

/-- The search with non-coin tracked trials. -/
def searchC (bits : ℕ) (sp : Sponge) (Kn : CProg A α) (Ks : E → KeccakState → CProg A α) : ℕ → ℕ → CProg A α
  | _, 0 => Kn
  | n, c + 1 => .qn (trialIn sp n) fun y ↦
      if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then Ks (LeanVM.Prover.nonceOf n) y
      else searchC bits sp Kn Ks (n + 1) c

theorem erase_searchC (bits : ℕ) (sp : Sponge) (Kn : CProg A α) (Ks : E → KeccakState → CProg A α) :
    ∀ c n, (searchC bits sp Kn Ks n c).erase = searchF bits sp Kn.erase (fun nn y ↦ (Ks nn y).erase) n c := by
  intro c
  induction c with
  | zero => intro n; rfl
  | succ c ih =>
    intro n
    simp only [searchC, searchF, erase]
    congr 1
    funext y
    split_ifs <;> simp [ih]

/-- The result type of `runFrom`. -/
abbrev RunRes : Type := Option (List E × List Opening)

/-- **`runFrom` with tracked queries**, returning its path up to the first opening of commitment `0` in mode
`post`. -/
noncomputable def runFromC (fuel : ℕ) {γ β : Type} :
    Mode → Prog γ → Option (Script β) → Sponge → List Tree → CProg A (RunRes × List TEv)
  | _, .ret _, _, _, _ => .ret (some ([], []), [])
  | _, .fail, _, _, _ => .ret (some ([], []), [])
  | m, .read k, S, sp, cs =>
    absorbC sp (Script.msgOf S) dsObserve fun sp' ↦
      (runFromC fuel m (k (Script.msgOf S)) (Script.afterSend S) sp' cs).map fun r ↦
        (r.1.map fun t ↦ (Script.msgOf S :: t.1, t.2), r.2)
  | m, .sample k, S, sp, cs =>
    qAt m.coin (duplexInput sp) fun st ↦
      (runFromC fuel m.next (k (challengeOf st)) (Script.afterSample (challengeOf st) S) ⟨st, []⟩ cs).map
        fun r ↦ (r.1, .chal (challengeOf st) :: r.2)
  | _, .grind bits k, S, sp, cs =>
    if bits ≠ 0 ∧ sp.pending.length ≠ rateScalars then
      searchC bits sp (.ret (none, [])) (fun nn y ↦
        (runFromC fuel .post k (Script.afterGrind S) ⟨y, []⟩ cs).map fun r ↦
          (r.1.map fun t ↦ (nn :: t.1, t.2), r.2)) 0 fuel
    else .step (runFrom edgePerm fuel (.grind bits k) S sp cs) fun r ↦ .ret (r, [])
  | m, .commit ht _ k, S, sp, cs =>
    .step (buildTreeM edgePerm ht (Script.wordOf S)) fun tree ↦
      absorbC sp (digestScalars tree.root).1 dsObserve fun sp0 ↦
        absorbC sp0 (digestScalars tree.root).2 dsObserve fun sp1 ↦
          (runFromC fuel m k (Script.afterCommit S) sp1 (cs ++ [tree])).map fun r ↦
            (r.1.map fun t ↦ ((digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2), r.2)
  | m, .query i ps k, S, sp, cs => match cs[i]? with
    | none => .ret (some ([], []), [])
    | some tree =>
      if m = .post ∧ i = 0 then
        .step (runFrom edgePerm fuel (k (rowsAt tree ps)) (Script.afterQuery (rowsAt tree ps) S) sp cs) fun r ↦
          .ret (r.map fun t ↦ (t.1, ps.map tree.opening ++ t.2), [.qry i ps])
      else
        (runFromC fuel m (k (rowsAt tree ps)) (Script.afterQuery (rowsAt tree ps) S) sp cs).map fun r ↦
          (r.1.map fun t ↦ (t.1, ps.map tree.opening ++ t.2), r.2)

/-! ## Run for real -/

theorem interpR_map (P : CProg A α) (f : α → β) :
    interpR (P.map f).erase = f <$> interpR P.erase := by
  rw [erase_map]
  show interpWith edgePerm _ = _
  rw [interpWith_bind]
  simp [FProg.interpWith, map_eq_bind_pure_comp]

theorem interpR_absorbC (sp : Sponge) (x : E) (tag : ℕ) (k : Sponge → CProg A α) :
    interpR (absorbC sp x tag k).erase = absorb edgePerm sp x tag >>= fun sp' ↦ interpR (k sp').erase := by
  unfold absorbC Compile.absorb
  split_ifs with h
  · simp [erase, FProg.interpWith, Compile.duplex]
  · simp

theorem powStepM_eq' {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState) (sp : Sponge)
    (h : sp.pending.length ≠ rateScalars) (x : E) :
    powStepM F sp x = (fun st ↦ (challengeOf st, (⟨st, []⟩ : Sponge))) <$>
      F (duplexInput { sp with pending := sp.pending ++ [(x, dsPowNonce)] }) := by
  simp [powStepM, Compile.absorb, Compile.squeeze, Compile.duplex, h]

/-- The search run for real, any continuations. -/
theorem interpR_searchF' (bits : ℕ) (sp : Sponge) (h : sp.pending.length ≠ rateScalars)
    (Kn : FProg A α) (Ks : E → KeccakState → FProg A α) :
    ∀ (c n : ℕ) (s : Edges × A),
      (interpR (searchF bits sp Kn Ks n c)).run s =
      (searchM edgePerm bits sp n c >>= fun o ↦ match o with
        | none => interpR Kn
        | some nn => powStepM edgePerm sp nn >>= fun r ↦ interpR (Ks nn r.2.state)).run s := by
  intro c
  induction c with
  | zero => intro n s; simp only [searchM, pure_bind, searchF]
  | succ c ih =>
    intro n s
    simp only [searchM, powStepM_eq _ sp h, searchF, FProg.interpWith, bind_map_left]
    simp only [StateT.run_bind, LawfulMonad.bind_assoc]
    refine bind_congr_of_forall_mem_support _ fun p hp ↦ ?_
    by_cases hok : powOk bits (LeanVM.Prover.nonceOf n) (challengeOf p.1) = true
    · have hl := (forwardLookup_of_mem_edgePerm hp).1
      simp only [hok, ite_true, StateT.run_pure, pure_bind, powStepM_eq _ sp h, bind_map_left,
        StateT.run_bind, edgePerm_run, lazy_run_some hl]
    · simp only [hok, Bool.false_eq_true, ite_false]
      exact ih (n + 1) p.2

/-- **`runFromC` run for real is `runFrom`.** -/
theorem interpR_runFromC (fuel : ℕ) {γ β : Type} :
    ∀ (P : Prog γ) (m : Mode) (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      Prod.fst <$> interpR (runFromC (A := A) fuel m P S sp cs).erase = runFrom edgePerm fuel P S sp cs := by
  intro P
  induction P with
  | ret a => intros; simp [runFromC, runFrom, erase, FProg.interpWith]
  | fail => intros; simp [runFromC, runFrom, erase, FProg.interpWith]
  | read k ih =>
    intro m S sp cs
    simp only [runFromC, runFrom, interpR_absorbC, interpR_map, map_bind, Functor.map_map]
    refine bind_congr fun sp' ↦ ?_
    rw [← ih _ m (Script.afterSend S) sp' cs]
    simp [bind_pure_comp, Functor.map_map]
  | sample k ih =>
    intro m S sp cs
    simp only [runFromC, runFrom, erase_qAt, Compile.squeeze, Compile.duplex]
    show Prod.fst <$> (edgePerm (duplexInput sp) >>= fun st ↦ interpR (CProg.map _ _).erase) = _
    simp only [map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr (m := StateT (Edges × A) ProbComp) fun st ↦ ?_
    rw [interpR_map, Functor.map_map, ← ih _ m.next _ _ cs]
  | grind bits k ih =>
    intro m S sp cs
    simp only [runFromC]
    split_ifs with hb
    · refine StateT.ext fun s ↦ ?_
      rw [StateT.run_map, erase_searchC]
      rw [interpR_searchF' bits sp hb.2]
      simp only [runFrom, findNonceM, hb.1, ite_false, StateT.run_bind, map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with ⟨_ | nn, s'⟩
      · simp [erase, FProg.interpWith]
      · simp only [powStepM_eq' _ sp hb.2, bind_map_left, StateT.run_bind, map_bind]
        refine bind_congr fun r ↦ ?_
        rw [interpR_map, ← ih .post (Script.afterGrind S) _ cs]
        simp [StateT.run_map, Functor.map_map, bind_pure_comp]
    · simp [erase, FProg.interpWith]
  | commit ht w k ih =>
    intro m S sp cs
    simp only [runFromC, runFrom]
    show Prod.fst <$> (buildTreeM edgePerm ht (Script.wordOf S) >>= fun tree ↦
      interpR (absorbC _ _ _ _).erase) = _
    simp only [map_bind]
    refine bind_congr (m := StateT (Edges × A) ProbComp) fun tree ↦ ?_
    rw [interpR_absorbC, map_bind]
    refine bind_congr fun sp0 ↦ ?_
    rw [interpR_absorbC, map_bind]
    refine bind_congr fun sp1 ↦ ?_
    rw [interpR_map, Functor.map_map, ← ih m _ sp1 (cs ++ [tree])]
    simp [bind_pure_comp, Functor.map_map]
  | query i ps k ih =>
    intro m S sp cs
    simp only [runFromC, runFrom]
    cases cs[i]? with
    | none => simp [erase, FProg.interpWith]
    | some tree =>
      simp only
      split_ifs with h
      · simp [erase, FProg.interpWith, rowsAt, bind_pure_comp]
      · rw [interpR_map, Functor.map_map, ← ih _ m _ sp cs]
        simp [bind_pure_comp, Functor.map_map, rowsAt]

end Zk5FS.OpeningAlt
