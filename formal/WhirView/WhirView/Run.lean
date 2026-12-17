-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). Runs leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) `runFrom`
-- (`Statement/Prover/Run.lean`); `CorrRun` and `runFrom_corrRun` follow `Corr`, `OCorr` and `runFrom_ocorr`
-- (`lean_vm/LeanVM/Prover/Corr.lean`), indexed by the sponge so that the two scripts need agree only along the run.
import LeanVM.Prover.Corr

/-!
# A run sees its scripts and its trees only along its own path

mumbai's `runFrom F fuel P S sp cs` runs a prover's script `S` against a verifier program `P` through the
Fiat–Shamir sponge over the permutation `F`. Here `F` is a function (the monad `Id`: an eagerly sampled
permutation), so the run is deterministic and has **one path**: the challenges it squeezes, the nonces it finds,
the positions it opens.

* `traceRun`: the run's path, its challenges (`chal`) and the positions of its openings (`qry i ps`, commitment
  `i`). `queriesAt i τ`: the position lists of the openings of commitment `i` on a path.
* `CorrRun F fuel P S₁ S₂ sp cs₁ cs₂`: along the path of the run of `S₁` (sponge `sp`, trees `cs₁`), the scripts
  make the same moves (`msgOf`, `wordOf`) and the trees open to the same rows and paths at the positions opened
  (`Tree.opening`). Unlike mumbai's `Corr`, nothing is asked at a challenge the run does not draw.
* **`runFrom_corrRun`**, **`traceRun_corrRun`**: under `CorrRun` the two runs give the same proof and the same path.
* **`corrRun_trees`**: one script, two lists of trees equal but for the first, which agree at every position the
  path opens there: `CorrRun` holds.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover

set_option autoImplicit false

variable (F : KeccakState → KeccakState) (fuel : ℕ)

/-- **An event of a run's path**: a challenge squeezed, or the positions `ps` of an opening of commitment `i`. -/
inductive TEv where
  | chal (c : E)
  | qry (i : ℕ) (ps : List ℕ)

/-- The challenges of a path, in order. -/
def chals : List TEv → List E
  | [] => []
  | .chal c :: τ => c :: chals τ
  | .qry _ _ :: τ => chals τ

/-- The position lists of the openings of commitment `i` on a path, in order. -/
def queriesAt (i : ℕ) : List TEv → List (List ℕ)
  | [] => []
  | .chal _ :: τ => queriesAt i τ
  | .qry j ps :: τ => if j = i then ps :: queriesAt i τ else queriesAt i τ

@[simp] theorem chals_nil : chals [] = [] := rfl
@[simp] theorem chals_chal (c : E) (τ : List TEv) : chals (.chal c :: τ) = c :: chals τ := rfl
@[simp] theorem chals_qry (i : ℕ) (ps : List ℕ) (τ : List TEv) : chals (.qry i ps :: τ) = chals τ := rfl
@[simp] theorem queriesAt_nil (i : ℕ) : queriesAt i [] = [] := rfl
@[simp] theorem queriesAt_chal (i : ℕ) (c : E) (τ : List TEv) : queriesAt i (.chal c :: τ) = queriesAt i τ := rfl
@[simp] theorem queriesAt_qry (i j : ℕ) (ps : List ℕ) (τ : List TEv) :
    queriesAt i (.qry j ps :: τ) = if j = i then ps :: queriesAt i τ else queriesAt i τ := rfl

theorem chals_append (τ τ' : List TEv) : chals (τ ++ τ') = chals τ ++ chals τ' := by
  induction τ with
  | nil => rfl
  | cons e τ ih => cases e <;> simp [ih]

theorem queriesAt_append (i : ℕ) (τ τ' : List TEv) :
    queriesAt i (τ ++ τ') = queriesAt i τ ++ queriesAt i τ' := by
  induction τ with
  | nil => rfl
  | cons e τ ih => cases e <;> simp [ih]; split <;> simp

/-- The rows a tree gives at positions: each position's low `height` bits pick the leaf. -/
def rowsAt (t : Tree) (ps : List ℕ) : List (List K) := ps.map fun q ↦ t.word (q % 2 ^ t.height)

/-- A leaf's opening carries its row. -/
theorem rowsAt_eq_leaf (t : Tree) (ps : List ℕ) : rowsAt t ps = (ps.map t.opening).map (·.leaf) := by
  simp [rowsAt, Tree.opening]

/-- **The path of a run** (`F` a function): its challenges and the positions it opens, in order. It stops where
the run stops (a return, a rejection, a proof of work without a nonce below `fuel`, an opening of a missing
commitment). -/
def traceRun {γ β : Type} : Prog γ → Option (Script β) → Sponge → List Tree → List TEv
  | .ret _, _, _, _ => []
  | .fail, _, _, _ => []
  | .read k, S, sp, cs =>
    traceRun (k (Script.msgOf S)) (Script.afterSend S) (absorb (m := Id) F sp (Script.msgOf S) dsObserve) cs
  | .sample k, S, sp, cs =>
    let r := squeeze (m := Id) F sp
    .chal r.1 :: traceRun (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs =>
    match findNonceM (m := Id) F bits sp fuel with
    | none => []
    | some n => traceRun k (Script.afterGrind S) (powStepM (m := Id) F sp n).2 cs
  | .commit ht _ k, S, sp, cs =>
    let tree : Tree := buildTreeM (m := Id) F ht (Script.wordOf S)
    let sp0 := absorb (m := Id) F sp (digestScalars tree.root).1 dsObserve
    let sp1 := absorb (m := Id) F sp0 (digestScalars tree.root).2 dsObserve
    traceRun k (Script.afterCommit S) sp1 (cs ++ [tree])
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => []
    | some t => .qry i ps :: traceRun (k (rowsAt t ps)) (Script.afterQuery (rowsAt t ps) S) sp cs

/-- **Two scripts and two lists of trees agree along the path of the first run**: the same scalar at each read,
the same word at each commitment, and at each opening the same rows and Merkle paths. -/
def CorrRun {γ α β : Type} :
    Prog γ → Option (Script α) → Option (Script β) → Sponge → List Tree → List Tree → Prop
  | .ret _, _, _, _, _, _ => True
  | .fail, _, _, _, _, _ => True
  | .read k, S₁, S₂, sp, cs₁, cs₂ =>
    Script.msgOf S₁ = Script.msgOf S₂ ∧
      CorrRun (k (Script.msgOf S₁)) (Script.afterSend S₁) (Script.afterSend S₂)
        (absorb (m := Id) F sp (Script.msgOf S₁) dsObserve) cs₁ cs₂
  | .sample k, S₁, S₂, sp, cs₁, cs₂ =>
    let r := squeeze (m := Id) F sp
    CorrRun (k r.1) (Script.afterSample r.1 S₁) (Script.afterSample r.1 S₂) r.2 cs₁ cs₂
  | .grind bits k, S₁, S₂, sp, cs₁, cs₂ =>
    match findNonceM (m := Id) F bits sp fuel with
    | none => True
    | some n => CorrRun k (Script.afterGrind S₁) (Script.afterGrind S₂) (powStepM (m := Id) F sp n).2 cs₁ cs₂
  | .commit ht _ k, S₁, S₂, sp, cs₁, cs₂ =>
    Script.wordOf S₁ = Script.wordOf S₂ ∧
      let tree : Tree := buildTreeM (m := Id) F ht (Script.wordOf S₁)
      let sp0 := absorb (m := Id) F sp (digestScalars tree.root).1 dsObserve
      let sp1 := absorb (m := Id) F sp0 (digestScalars tree.root).2 dsObserve
      CorrRun k (Script.afterCommit S₁) (Script.afterCommit S₂) sp1 (cs₁ ++ [tree]) (cs₂ ++ [tree])
  | .query i ps k, S₁, S₂, sp, cs₁, cs₂ => match cs₁[i]?, cs₂[i]? with
    | none, none => True
    | some t₁, some t₂ =>
      ps.map t₁.opening = ps.map t₂.opening ∧
        CorrRun (k (rowsAt t₁ ps)) (Script.afterQuery (rowsAt t₁ ps) S₁) (Script.afterQuery (rowsAt t₁ ps) S₂)
          sp cs₁ cs₂
    | _, _ => False

section Theorems

variable {α β : Type}

theorem id_bind {α' β' : Type} (x : Id α') (f : α' → Id β') : x >>= f = f x := rfl
theorem id_pure {α' : Type} (a : α') : (pure a : Id α') = a := rfl

/-- **Runs that agree along the path give the same proof.** -/
theorem runFrom_corrRun {γ : Type} :
    ∀ (P : Prog γ) (S₁ : Option (Script α)) (S₂ : Option (Script β)) (sp : Sponge) (cs₁ cs₂ : List Tree),
      CorrRun F fuel P S₁ S₂ sp cs₁ cs₂ →
      runFrom (m := Id) F fuel P S₁ sp cs₁ = runFrom (m := Id) F fuel P S₂ sp cs₂ := by
  intro P
  induction P with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    obtain ⟨hm, h⟩ := h
    simp only [runFrom, id_bind, id_pure]
    rw [← hm, ih _ _ _ _ _ _ h]
  | sample k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [runFrom, id_bind]
    exact ih _ _ _ _ _ _ h
  | grind bits k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [CorrRun] at h
    simp only [runFrom, id_bind, id_pure]
    revert h
    cases findNonceM (m := Id) F bits sp fuel with
    | none => intro _; rfl
    | some n => intro h; simp only; rw [ih _ _ _ _ _ h]
  | commit ht w k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    obtain ⟨hw, h⟩ := h
    simp only [runFrom, id_bind, id_pure]
    rw [← hw, ih _ _ _ _ _ h]
  | query i ps k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [CorrRun] at h
    simp only [runFrom, id_bind, id_pure]
    revert h
    cases h₁ : cs₁[i]? <;> cases h₂ : cs₂[i]?
    · intro _; rfl
    · intro h; exact h.elim
    · intro h; exact h.elim
    · rename_i t₁ t₂
      rintro ⟨ho, h⟩
      have hr : rowsAt t₂ ps = rowsAt t₁ ps := by rw [rowsAt_eq_leaf, rowsAt_eq_leaf, ho]
      simp only [← rowsAt.eq_def] at *
      rw [hr, ih _ _ _ _ _ _ h, ho]

/-- **Runs that agree along the path have the same path.** -/
theorem traceRun_corrRun {γ : Type} :
    ∀ (P : Prog γ) (S₁ : Option (Script α)) (S₂ : Option (Script β)) (sp : Sponge) (cs₁ cs₂ : List Tree),
      CorrRun F fuel P S₁ S₂ sp cs₁ cs₂ →
      traceRun F fuel P S₁ sp cs₁ = traceRun F fuel P S₂ sp cs₂ := by
  intro P
  induction P with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    obtain ⟨hm, h⟩ := h
    simp only [traceRun]
    rw [← hm, ih _ _ _ _ _ _ h]
  | sample k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [traceRun]
    rw [ih _ _ _ _ _ _ h]
  | grind bits k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [CorrRun] at h
    simp only [traceRun]
    revert h
    cases findNonceM (m := Id) F bits sp fuel with
    | none => intro _; rfl
    | some n => intro h; exact ih _ _ _ _ _ h
  | commit ht w k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    obtain ⟨hw, h⟩ := h
    simp only [traceRun]
    rw [← hw]
    exact ih _ _ _ _ _ h
  | query i ps k ih =>
    intro S₁ S₂ sp cs₁ cs₂ h
    simp only [CorrRun] at h
    simp only [traceRun]
    revert h
    cases h₁ : cs₁[i]? <;> cases h₂ : cs₂[i]?
    · intro _; rfl
    · intro h; exact h.elim
    · intro h; exact h.elim
    · rename_i t₁ t₂
      rintro ⟨ho, h⟩
      have hr : rowsAt t₂ ps = rowsAt t₁ ps := by rw [rowsAt_eq_leaf, rowsAt_eq_leaf, ho]
      simp only
      rw [hr, ih _ _ _ _ _ _ h]

/-- **One script, two trees at commitment `0`** agreeing at every position the path opens there (the other
commitments equal): the runs agree along the path. -/
theorem corrRun_trees {γ : Type} :
    ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge) (t₁ t₂ : Tree) (L : List Tree),
      (∀ ps ∈ queriesAt 0 (traceRun F fuel P S sp (t₁ :: L)), ps.map t₁.opening = ps.map t₂.opening) →
      CorrRun F fuel P S S sp (t₁ :: L) (t₂ :: L) := by
  intro P
  induction P with
  | ret a => intros; trivial
  | fail => intros; trivial
  | read k ih =>
    intro S sp t₁ t₂ L h
    exact ⟨rfl, ih _ _ _ _ _ _ h⟩
  | sample k ih =>
    intro S sp t₁ t₂ L h
    exact ih _ _ _ _ _ _ h
  | grind bits k ih =>
    intro S sp t₁ t₂ L h
    simp only [traceRun] at h
    simp only [CorrRun]
    revert h
    cases findNonceM (m := Id) F bits sp fuel with
    | none => intro _; trivial
    | some n => intro h; exact ih _ _ _ _ _ h
  | commit ht w k ih =>
    intro S sp t₁ t₂ L h
    simp only [traceRun] at h
    refine ⟨rfl, ?_⟩
    simp only [List.cons_append] at h ⊢
    exact ih _ _ _ _ _ h
  | query i ps k ih =>
    intro S sp t₁ t₂ L h
    simp only [traceRun] at h
    simp only [CorrRun]
    rcases i with _ | j
    · simp only [List.getElem?_cons_zero] at h ⊢
      simp only [queriesAt_qry, ite_true, List.mem_cons, forall_eq_or_imp] at h
      exact ⟨h.1, ih _ _ _ _ _ _ h.2⟩
    · simp only [List.getElem?_cons_succ] at h ⊢
      revert h
      cases L[j]? with
      | none => intro _; trivial
      | some t =>
        intro h
        simp only [queriesAt_qry, Nat.succ_ne_zero, ite_false] at h
        exact ⟨rfl, ih _ _ _ _ _ _ h⟩

end Theorems

end WhirView
