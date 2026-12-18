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

/-! ## Runs of one shape -/

theorem commitF_shape {sp₁ sp₂ : Sponge} (hsp : SpRel sp₁ sp₂) (ht : ℕ) (w₁ w₂ : Word)
    (hw : ∀ i, (w₁ i).length = (w₂ i).length) :
    ShapeEq (fun a b : Tree × Sponge ↦ a.1.root = b.1.root ∧ SpRel a.2 b.2) (commitF sp₁ ht w₁) (commitF sp₂ ht w₂) := by
  unfold commitF
  refine ShapeEq.bind' (buildTreeM_shape ht w₁ w₂ hw) fun t₁ t₂ ht₁ ↦ ?_
  have hr : t₁.root = t₂.root := by unfold Tree.root; rw [ht₁.1, ht₁.2.1]
  refine ShapeEq.bind' (absorb_shape hsp _ _ _) fun a b hab ↦ ?_
  refine ShapeEq.bind' (absorb_shape hab _ _ _) fun c d hcd ↦ ?_
  exact ShapeEq.pure' ⟨hr, hcd⟩

theorem getElem?_both {α β : Type} {l₁ : List α} {l₂ : List β} (h : l₁.length = l₂.length) (i : ℕ) :
    (l₁[i]? = none ∧ l₂[i]? = none) ∨ (∃ a b, l₁[i]? = some a ∧ l₂[i]? = some b) := by
  by_cases hi : i < l₁.length
  · exact Or.inr ⟨l₁[i], l₂[i]'(h ▸ hi), List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)⟩
  · exact Or.inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩

/-- **Runs of one shape**: programs and scripts of one shape, sponges of one shape, as many trees, one feed: the same
feed left, a proof or none in both, as many calls, the same path. -/
theorem runFrom_shape {γ γ' α β : Type} (e : Bool) : ∀ (P₁ : Prog γ) (P₂ : Prog γ') (S₁ : Option (Script α))
    (S₂ : Option (Script β)) (sp₁ sp₂ : Sponge) (cs₁ cs₂ : List Tree) (s₁ s₂ : FS),
    TS P₁ P₂ → SSo e S₁ S₂ → SpRel sp₁ sp₂ → cs₁.length = cs₂.length → s₁.1 = s₂.1 →
    ((runFrom fpop fuel P₁ S₁ sp₁ cs₁).run s₁).2.1 = ((runFrom fpop fuel P₂ S₂ sp₂ cs₂).run s₂).2.1 ∧
    ((runFrom fpop fuel P₁ S₁ sp₁ cs₁).run s₁).1.isNone = ((runFrom fpop fuel P₂ S₂ sp₂ cs₂).run s₂).1.isNone ∧
    ((runFrom fpop fuel P₁ S₁ sp₁ cs₁).run s₁).2.2.length + s₂.2.length =
      ((runFrom fpop fuel P₂ S₂ sp₂ cs₂).run s₂).2.2.length + s₁.2.length ∧
    traceF fuel P₁ S₁ sp₁ cs₁ s₁ = traceF fuel P₂ S₂ sp₂ cs₂ s₂ := by
  intro P₁
  induction P₁ with
  | ret a =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT _ _ _ hs
    cases P₂ <;> simp only [TS] at hT
    · exact ⟨hs, rfl, Nat.add_comm _ _, rfl⟩
    · exact ⟨hs, rfl, Nat.add_comm _ _, rfl⟩
  | fail =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT _ _ _ hs
    cases P₂ <;> simp only [TS] at hT
    · exact ⟨hs, rfl, Nat.add_comm _ _, rfl⟩
    · exact ⟨hs, rfl, Nat.add_comm _ _, rfl⟩
  | read k ih =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
    cases P₂ <;> simp only [TS] at hT
    rename_i k'
    obtain ⟨hsp', hs', hl'⟩ := absorb_shape hsp (Script.msgOf S₁) (Script.msgOf S₂) dsObserve s₁ s₂ hs
    obtain ⟨h1, h2, h4, h3⟩ := ih _ (k' (Script.msgOf S₂)) _ _ _ _ cs₁ cs₂ _ _ (hT _ _) hS.afterSend hsp' hcs hs'
    rw [runFrom_read, runFrom_read]
    refine ⟨h1, ?_, by simp only; omega, ?_⟩
    · simp only [Option.isNone_map]
      exact h2
    · simp only [traceF]
      exact h3
  | sample k ih =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
    cases P₂ <;> simp only [TS] at hT
    rename_i k'
    obtain ⟨hv, hs', hl'⟩ := squeeze_shape hsp s₁ s₂ hs
    rw [runFrom_sample, runFrom_sample]
    simp only [traceF]
    rw [hv]
    obtain ⟨h1, h2, h4, h3⟩ := ih _ (k' ((squeeze fpop sp₂).run s₂).1.1) _ _ _ _ cs₁ cs₂ _ _ (hT _)
      (hS.afterSample _) ⟨rfl, rfl⟩ hcs hs'
    exact ⟨h1, h2, by omega, by rw [h3]⟩
  | grind bits k ih =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
    cases P₂ <;> simp only [TS] at hT
    rename_i bits' k'
    obtain ⟨rfl, hT⟩ := hT
    obtain ⟨hn, hs', hl'⟩ := findNonceM_shape hsp bits fuel s₁ s₂ hs
    rw [runFrom_grind, runFrom_grind]
    simp only [traceF]
    revert hl'
    rw [← hn]
    rcases ((findNonceM fpop bits sp₁ fuel).run s₁).1 with _ | n
    · intro hl'
      exact ⟨hs', rfl, hl', rfl⟩
    · intro hl'
      obtain ⟨hv, hs'', hl''⟩ := powStepM_shape hsp n _ _ hs'
      simp only
      rw [hv]
      obtain ⟨h1, h2, h4, h3⟩ := ih k' _ _ _ _ cs₁ cs₂ _ _ hT hS.afterGrind ⟨rfl, rfl⟩ hcs hs''
      refine ⟨h1, ?_, by omega, h3⟩
      simp only [Option.isNone_map]
      exact h2
  | commit ht w k ih =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
    cases P₂ <;> simp only [TS] at hT
    rename_i ht' w' k'
    obtain ⟨rfl, hT⟩ := hT
    obtain ⟨⟨_, hsp'⟩, hs', hl'⟩ := commitF_shape hsp ht _ _ hS.wordOf_length s₁ s₂ hs
    rw [runFrom_commit, runFrom_commit]
    obtain ⟨h1, h2, h4, h3⟩ := ih k' (Script.afterCommit S₁) (Script.afterCommit S₂)
      ((commitF sp₁ ht (Script.wordOf S₁)).run s₁).1.2 ((commitF sp₂ ht (Script.wordOf S₂)).run s₂).1.2
      (cs₁ ++ [((commitF sp₁ ht (Script.wordOf S₁)).run s₁).1.1])
      (cs₂ ++ [((commitF sp₂ ht (Script.wordOf S₂)).run s₂).1.1]) _ _ hT hS.afterCommit hsp'
      (by simp only [List.length_append, hcs, List.length_singleton]) hs'
    refine ⟨h1, ?_, by simp only; omega, ?_⟩
    · simp only [Option.isNone_map]
      exact h2
    · simp only [traceF]
      exact h3
  | query i ps k ih =>
    intro P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
    cases P₂ <;> simp only [TS] at hT
    rename_i i' ps' k'
    obtain ⟨rfl, rfl, hT⟩ := hT
    rw [runFrom_query, runFrom_query]
    simp only [traceF]
    rcases getElem?_both hcs i with ⟨h₁, h₂⟩ | ⟨t₁, t₂, h₁, h₂⟩
    · rw [h₁, h₂]
      exact ⟨hs, rfl, Nat.add_comm _ _, rfl⟩
    · rw [h₁, h₂]
      simp only
      obtain ⟨h1, h2, h4, h3⟩ :=
        ih _ (k' (rowsAt t₂ ps)) _ _ _ _ cs₁ cs₂ _ _ (hT _ _) (hS.afterQuery _ _) hsp hcs hs
      refine ⟨h1, ?_, h4, by rw [h3]⟩
      simp only [Option.isNone_map]
      exact h2

/-- **Runs of one shape sending the same scalars**: programs of one shape, scripts sending the same scalars and words
(`SSo true`), one sponge, as many trees, one state: the same calls and feed left, a proof or none in both, the same
path. -/
theorem runFrom_em {γ γ' α β : Type} : ∀ (P₁ : Prog γ) (P₂ : Prog γ') (S₁ : Option (Script α))
    (S₂ : Option (Script β)) (sp : Sponge) (cs₁ cs₂ : List Tree) (s : FS),
    TS P₁ P₂ → SSo true S₁ S₂ → cs₁.length = cs₂.length →
    ((runFrom fpop fuel P₁ S₁ sp cs₁).run s).2 = ((runFrom fpop fuel P₂ S₂ sp cs₂).run s).2 ∧
    ((runFrom fpop fuel P₁ S₁ sp cs₁).run s).1.isNone = ((runFrom fpop fuel P₂ S₂ sp cs₂).run s).1.isNone ∧
    traceF fuel P₁ S₁ sp cs₁ s = traceF fuel P₂ S₂ sp cs₂ s := by
  intro P₁
  induction P₁ with
  | ret a =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT _ _
    cases P₂ <;> simp only [TS] at hT
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | fail =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT _ _
    cases P₂ <;> simp only [TS] at hT
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | read k ih =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT hS hcs
    cases P₂ <;> simp only [TS] at hT
    rename_i k'
    rw [runFrom_read, runFrom_read]
    simp only [traceF]
    rw [← hS.msgOf]
    obtain ⟨h1, h2, h3⟩ := ih (Script.msgOf S₁) (k' (Script.msgOf S₁)) (Script.afterSend S₁) (Script.afterSend S₂)
      _ cs₁ cs₂ _ (hT _ _) hS.afterSend hcs
    refine ⟨h1, ?_, h3⟩
    simp only [Option.isNone_map]
    exact h2
  | sample k ih =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT hS hcs
    cases P₂ <;> simp only [TS] at hT
    rename_i k'
    rw [runFrom_sample, runFrom_sample]
    simp only [traceF]
    obtain ⟨h1, h2, h3⟩ := ih _ (k' ((squeeze fpop sp).run s).1.1) _ _ _ cs₁ cs₂ _ (hT _) (hS.afterSample _) hcs
    exact ⟨h1, h2, by rw [h3]⟩
  | grind bits k ih =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT hS hcs
    cases P₂ <;> simp only [TS] at hT
    rename_i bits' k'
    obtain ⟨rfl, hT⟩ := hT
    rw [runFrom_grind, runFrom_grind]
    simp only [traceF]
    rcases ((findNonceM fpop bits sp fuel).run s).1 with _ | n
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih k' _ _ _ cs₁ cs₂ _ hT hS.afterGrind hcs
      refine ⟨h1, ?_, h3⟩
      simp only [Option.isNone_map]
      exact h2
  | commit ht w k ih =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT hS hcs
    cases P₂ <;> simp only [TS] at hT
    rename_i ht' w' k'
    obtain ⟨rfl, hT⟩ := hT
    rw [runFrom_commit, runFrom_commit]
    simp only [traceF]
    rw [← hS.wordOf]
    obtain ⟨h1, h2, h3⟩ := ih k' (Script.afterCommit S₁) (Script.afterCommit S₂) _
      (cs₁ ++ [((commitF sp ht (Script.wordOf S₁)).run s).1.1])
      (cs₂ ++ [((commitF sp ht (Script.wordOf S₁)).run s).1.1]) _ hT hS.afterCommit
      (by simp only [List.length_append, hcs, List.length_singleton])
    refine ⟨h1, ?_, h3⟩
    simp only [Option.isNone_map]
    exact h2
  | query i ps k ih =>
    intro P₂ S₁ S₂ sp cs₁ cs₂ s hT hS hcs
    cases P₂ <;> simp only [TS] at hT
    rename_i i' ps' k'
    obtain ⟨rfl, rfl, hT⟩ := hT
    rw [runFrom_query, runFrom_query]
    simp only [traceF]
    rcases getElem?_both hcs i with ⟨h₁, h₂⟩ | ⟨t₁, t₂, h₁, h₂⟩
    · rw [h₁, h₂]
      exact ⟨rfl, rfl, rfl⟩
    · rw [h₁, h₂]
      simp only
      obtain ⟨h1, h2, h3⟩ := ih _ (k' (rowsAt t₂ ps)) _ _ _ cs₁ cs₂ _ (hT _ _) (hS.afterQuery _ _) hcs
      refine ⟨h1, ?_, by rw [h3]⟩
      simp only [Option.isNone_map]
      exact h2

/-! ## Runs that agree along the path -/

/-- **Two scripts and two lists of trees agree along the path of the run on a feed**: the same scalars sent and words
committed; at each opening the trees open alike (the run goes on as one), or (`strict = false`) the continuations
are of one shape and send the same scalars. -/
def CorrF (strict : Bool) {γ α β : Type} :
    Prog γ → Option (Script α) → Option (Script β) → Sponge → List Tree → List Tree → FS → Prop
  | .ret _, _, _, _, _, _, _ => True
  | .fail, _, _, _, _, _, _ => True
  | .read k, S₁, S₂, sp, cs₁, cs₂, s =>
    Script.msgOf S₁ = Script.msgOf S₂ ∧
      CorrF strict (k (Script.msgOf S₁)) (Script.afterSend S₁) (Script.afterSend S₂)
        ((absorb fpop sp (Script.msgOf S₁) dsObserve).run s).1 cs₁ cs₂
        ((absorb fpop sp (Script.msgOf S₁) dsObserve).run s).2
  | .sample k, S₁, S₂, sp, cs₁, cs₂, s =>
    CorrF strict (k ((squeeze fpop sp).run s).1.1) (Script.afterSample ((squeeze fpop sp).run s).1.1 S₁)
      (Script.afterSample ((squeeze fpop sp).run s).1.1 S₂) ((squeeze fpop sp).run s).1.2 cs₁ cs₂
      ((squeeze fpop sp).run s).2
  | .grind bits k, S₁, S₂, sp, cs₁, cs₂, s =>
    match ((findNonceM fpop bits sp fuel).run s).1 with
    | none => True
    | some n => CorrF strict k (Script.afterGrind S₁) (Script.afterGrind S₂)
        ((powStepM fpop sp n).run ((findNonceM fpop bits sp fuel).run s).2).1.2 cs₁ cs₂
        ((powStepM fpop sp n).run ((findNonceM fpop bits sp fuel).run s).2).2
  | .commit ht _ k, S₁, S₂, sp, cs₁, cs₂, s =>
    Script.wordOf S₁ = Script.wordOf S₂ ∧
      CorrF strict k (Script.afterCommit S₁) (Script.afterCommit S₂) ((commitF sp ht (Script.wordOf S₁)).run s).1.2
        (cs₁ ++ [((commitF sp ht (Script.wordOf S₁)).run s).1.1])
        (cs₂ ++ [((commitF sp ht (Script.wordOf S₁)).run s).1.1]) ((commitF sp ht (Script.wordOf S₁)).run s).2
  | .query i ps k, S₁, S₂, sp, cs₁, cs₂, s => match cs₁[i]?, cs₂[i]? with
    | none, none => True
    | some t₁, some t₂ =>
      (ps.map t₁.opening = ps.map t₂.opening ∧
        CorrF strict (k (rowsAt t₁ ps)) (Script.afterQuery (rowsAt t₁ ps) S₁) (Script.afterQuery (rowsAt t₁ ps) S₂)
          sp cs₁ cs₂ s) ∨
      (strict = false ∧ TS (k (rowsAt t₁ ps)) (k (rowsAt t₂ ps)) ∧
        SSo true (Script.afterQuery (rowsAt t₁ ps) S₁) (Script.afterQuery (rowsAt t₂ ps) S₂) ∧
        cs₁.length = cs₂.length)
    | _, _ => False

/-- **Runs that agree along the path** make the same calls, leave the same feed, have a proof or none together and
the same path; with `strict`, the same proof. -/
theorem runFrom_corrF (strict : Bool) {γ α β : Type} : ∀ (P : Prog γ) (S₁ : Option (Script α))
    (S₂ : Option (Script β)) (sp : Sponge) (cs₁ cs₂ : List Tree) (s : FS),
    CorrF fuel strict P S₁ S₂ sp cs₁ cs₂ s →
    ((runFrom fpop fuel P S₁ sp cs₁).run s).2 = ((runFrom fpop fuel P S₂ sp cs₂).run s).2 ∧
    ((runFrom fpop fuel P S₁ sp cs₁).run s).1.isNone = ((runFrom fpop fuel P S₂ sp cs₂).run s).1.isNone ∧
    (strict = true → (runFrom fpop fuel P S₁ sp cs₁).run s = (runFrom fpop fuel P S₂ sp cs₂).run s) ∧
    traceF fuel P S₁ sp cs₁ s = traceF fuel P S₂ sp cs₂ s := by
  intro P
  induction P with
  | ret a => intros; exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
  | fail => intros; exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
  | read k ih =>
    intro S₁ S₂ sp cs₁ cs₂ s h
    obtain ⟨hm, h⟩ := h
    rw [runFrom_read, runFrom_read]
    simp only [traceF]
    rw [← hm]
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ _ h
    refine ⟨h1, ?_, fun hs ↦ ?_, h4⟩
    · simp only [Option.isNone_map]
      exact h2
    · rw [h3 hs]
  | sample k ih =>
    intro S₁ S₂ sp cs₁ cs₂ s h
    rw [runFrom_sample, runFrom_sample]
    simp only [traceF]
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ _ h
    exact ⟨h1, h2, h3, by rw [h4]⟩
  | grind bits k ih =>
    intro S₁ S₂ sp cs₁ cs₂ s h
    simp only [CorrF] at h
    rw [runFrom_grind, runFrom_grind]
    simp only [traceF]
    revert h
    rcases ((findNonceM fpop bits sp fuel).run s).1 with _ | n
    · intro _
      exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ h
      refine ⟨h1, ?_, fun hs ↦ ?_, h4⟩
      · simp only [Option.isNone_map]
        exact h2
      · simp only
        rw [h3 hs]
  | commit ht w k ih =>
    intro S₁ S₂ sp cs₁ cs₂ s h
    obtain ⟨hw, h⟩ := h
    rw [runFrom_commit, runFrom_commit]
    simp only [traceF]
    rw [← hw]
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ h
    refine ⟨h1, ?_, fun hs ↦ ?_, h4⟩
    · simp only [Option.isNone_map]
      exact h2
    · rw [h3 hs]
  | query i ps k ih =>
    intro S₁ S₂ sp cs₁ cs₂ s h
    simp only [CorrF] at h
    rw [runFrom_query, runFrom_query]
    simp only [traceF]
    revert h
    rcases h₁ : cs₁[i]? with _ | t₁ <;> rcases h₂ : cs₂[i]? with _ | t₂
    · intro _
      exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
    · intro h
      exact h.elim
    · intro h
      exact h.elim
    · simp only
      rintro (⟨ho, h⟩ | ⟨hs, hT, hS, hcs⟩)
      · have hr : rowsAt t₂ ps = rowsAt t₁ ps := by rw [rowsAt_eq_leaf, rowsAt_eq_leaf, ho]
        rw [hr]
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ _ _ _ h
        refine ⟨h1, ?_, fun hs ↦ ?_, by rw [h4]⟩
        · simp only [Option.isNone_map]
          exact h2
        · rw [h3 hs, ho]
      · obtain ⟨h1, h2, h3⟩ := runFrom_em fuel _ _ _ _ sp cs₁ cs₂ s hT hS hcs
        refine ⟨h1, ?_, (fun h' ↦ by rw [hs] at h'; cases h'), by rw [h3]⟩
        simp only [Option.isNone_map]
        exact h2

end WhirView
