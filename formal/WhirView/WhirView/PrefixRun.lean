-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). Runs leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) `runFrom` (`Statement/Prover/Run.lean`) on a feed; `traceF` and `CorrF` follow
-- `WhirView.traceRun` and `WhirView.CorrRun` (`Run.lean`).

import WhirView.PrefixShape

/-!
# `runFrom` on a feed

* `traceF`: the path of a run on a feed (its challenges and the positions it opens), as `traceRun` over a function.
* **`runFrom_shape`**: programs and scripts of one shape (`TS`, `SSo`), sponges of one shape: the runs consume the
  feed alike, end without a proof together, and have the same path. With `SSo true` and one sponge
  (`runFrom_em`): the same calls too.
* `CorrF strict`: along the path of the run, the scripts send the same scalars and commit the same words, and at
  each opening either the trees open alike (then the run goes on as one), or (`strict = false`) the continuations
  are of one shape and send the same scalars (`runFrom_em` takes over). **`runFrom_corrF`**: the same calls, the same
  path, and with `strict` the same proof.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover

set_option autoImplicit false

variable (fuel : ℕ)

theorem run_bind' {α β : Type} (x : FM α) (f : α → FM β) (s : FS) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem run_pure' {α : Type} (a : α) (s : FS) : (pure a : FM α).run s = (a, s) := rfl

/-- A commitment's moves: the tree of the word, then its root's two halves absorbed. -/
def commitF (sp : Sponge) (ht : ℕ) (w : Word) : FM (Tree × Sponge) := do
  let tree ← buildTreeM fpop ht w
  let sp0 ← absorb fpop sp (digestScalars tree.root).1 dsObserve
  let sp1 ← absorb fpop sp0 (digestScalars tree.root).2 dsObserve
  pure (tree, sp1)

/-- **The path of a run on a feed**: its challenges and the positions it opens, in order. -/
def traceF {γ β : Type} : Prog γ → Option (Script β) → Sponge → List Tree → FS → List TEv
  | .ret _, _, _, _, _ => []
  | .fail, _, _, _, _ => []
  | .read k, S, sp, cs, s =>
    traceF (k (Script.msgOf S)) (Script.afterSend S) ((absorb fpop sp (Script.msgOf S) dsObserve).run s).1 cs
      ((absorb fpop sp (Script.msgOf S) dsObserve).run s).2
  | .sample k, S, sp, cs, s =>
    .chal ((squeeze fpop sp).run s).1.1 :: traceF (k ((squeeze fpop sp).run s).1.1)
      (Script.afterSample ((squeeze fpop sp).run s).1.1 S) ((squeeze fpop sp).run s).1.2 cs
      ((squeeze fpop sp).run s).2
  | .grind bits k, S, sp, cs, s =>
    match ((findNonceM fpop bits sp fuel).run s).1 with
    | none => []
    | some n => traceF k (Script.afterGrind S) ((powStepM fpop sp n).run ((findNonceM fpop bits sp fuel).run s).2).1.2
        cs ((powStepM fpop sp n).run ((findNonceM fpop bits sp fuel).run s).2).2
  | .commit ht _ k, S, sp, cs, s =>
    traceF k (Script.afterCommit S) ((commitF sp ht (Script.wordOf S)).run s).1.2
      (cs ++ [((commitF sp ht (Script.wordOf S)).run s).1.1]) ((commitF sp ht (Script.wordOf S)).run s).2
  | .query i ps k, S, sp, cs, s => match cs[i]? with
    | none => []
    | some t => .qry i ps :: traceF (k (rowsAt t ps)) (Script.afterQuery (rowsAt t ps) S) sp cs s

/-! ## The runs' equations -/

section Eqns

variable {γ β : Type}

theorem runFrom_read (k : E → Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (s : FS) :
    (runFrom fpop fuel (.read k) S sp cs).run s =
      let r := (absorb fpop sp (Script.msgOf S) dsObserve).run s
      let q := (runFrom fpop fuel (k (Script.msgOf S)) (Script.afterSend S) r.1 cs).run r.2
      (q.1.map fun t ↦ (Script.msgOf S :: t.1, t.2), q.2) := rfl

theorem runFrom_sample (k : E → Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (s : FS) :
    (runFrom fpop fuel (.sample k) S sp cs).run s =
      (runFrom fpop fuel (k ((squeeze fpop sp).run s).1.1) (Script.afterSample ((squeeze fpop sp).run s).1.1 S)
        ((squeeze fpop sp).run s).1.2 cs).run ((squeeze fpop sp).run s).2 := rfl

theorem runFrom_grind (bits : ℕ) (k : Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (s : FS) :
    (runFrom fpop fuel (.grind bits k) S sp cs).run s =
      match ((findNonceM fpop bits sp fuel).run s).1 with
      | none => (none, ((findNonceM fpop bits sp fuel).run s).2)
      | some n =>
        let r := (powStepM fpop sp n).run ((findNonceM fpop bits sp fuel).run s).2
        let q := (runFrom fpop fuel k (Script.afterGrind S) r.1.2 cs).run r.2
        (q.1.map fun t ↦ (n :: t.1, t.2), q.2) := by
  show (findNonceM fpop bits sp fuel >>= _).run s = _
  rw [run_bind']
  generalize ((findNonceM fpop bits sp fuel).run s) = r
  rcases r with ⟨_ | n, s'⟩ <;> rfl

theorem runFrom_commit (ht w : ℕ) (k : Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (s : FS) :
    (runFrom fpop fuel (.commit ht w k) S sp cs).run s =
      let r := (commitF sp ht (Script.wordOf S)).run s
      let q := (runFrom fpop fuel k (Script.afterCommit S) r.1.2 (cs ++ [r.1.1])).run r.2
      (q.1.map fun t ↦ ((digestScalars r.1.1.root).1 :: (digestScalars r.1.1.root).2 :: t.1, t.2), q.2) := rfl

theorem runFrom_query (i : ℕ) (ps : List ℕ) (k : List (List K) → Prog γ) (S : Option (Script β)) (sp : Sponge)
    (cs : List Tree) (s : FS) :
    (runFrom fpop fuel (.query i ps k) S sp cs).run s =
      match cs[i]? with
      | none => (some ([], []), s)
      | some tree =>
        let q := (runFrom fpop fuel (k (rowsAt tree ps)) (Script.afterQuery (rowsAt tree ps) S) sp cs).run s
        (q.1.map fun t ↦ (t.1, ps.map tree.opening ++ t.2), q.2) := by
  simp only [runFrom]
  cases cs[i]? <;> rfl

end Eqns

/-! ## The scripts' moves -/

section Scripts

variable {α β : Type} {e : Bool}

set_option linter.unusedSimpArgs false in
theorem SSo.afterSend {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) :
    SSo e (Script.afterSend S₁) (Script.afterSend S₂) := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.afterSend, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.afterSend]

set_option linter.unusedSimpArgs false in
theorem SSo.afterSample {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) (c : E) :
    SSo e (Script.afterSample c S₁) (Script.afterSample c S₂) := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.afterSample, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.afterSample]

set_option linter.unusedSimpArgs false in
theorem SSo.afterGrind {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) :
    SSo e (Script.afterGrind S₁) (Script.afterGrind S₂) := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.afterGrind, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.afterGrind]

set_option linter.unusedSimpArgs false in
theorem SSo.afterCommit {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) :
    SSo e (Script.afterCommit S₁) (Script.afterCommit S₂) := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.afterCommit, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.afterCommit]

set_option linter.unusedSimpArgs false in
theorem SSo.afterQuery {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) (r₁ r₂ : List (List K)) :
    SSo e (Script.afterQuery r₁ S₁) (Script.afterQuery r₂ S₂) := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.afterQuery, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.afterQuery]

set_option linter.unusedSimpArgs false in
theorem SSo.msgOf {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo true S₁ S₂) :
    Script.msgOf S₁ = Script.msgOf S₂ := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.msgOf, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.msgOf]

set_option linter.unusedSimpArgs false in
theorem SSo.wordOf_length {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo e S₁ S₂) (i : ℕ) :
    (Script.wordOf S₁ i).length = (Script.wordOf S₂ i).length := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.wordOf, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.wordOf]

set_option linter.unusedSimpArgs false in
theorem SSo.wordOf {S₁ : Option (Script α)} {S₂ : Option (Script β)} (h : SSo true S₁ S₂) :
    Script.wordOf S₁ = Script.wordOf S₂ := by
  cases S₁ <;> cases S₂ <;> simp only [SSo] at h
  · simp [Script.wordOf, SSo]
  · rename_i a b
    cases a <;> cases b <;> simp_all [SS, SSo, Script.wordOf]

end Scripts

end WhirView
