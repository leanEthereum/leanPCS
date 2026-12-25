module

public import PcsUse.Zk.Stop.Defs
public import PcsUse.Zk.Step.LazyOracle
public import LeanVM.Pcs.OpenPruned
public import LeanVM.Pcs.Complete.Coupling
public import LeanVM.Pcs.Complete.Moves
import LeanVM.ToMathlib.List
import LeanVM.Protocol.KeccakHash

/-!
# The Merkle-lazy run of a script that follows the verifier's program

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/LazyWalk.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

What the Merkle-lazy run of a script that follows the verifier's program determines:

* `challengesOf`: the challenges of a history, move by move.
* `Tracks`: a predicate on the verifier's programs, of the challenges sampled so far, the widths
  of the commitments read and the value returned. `tracks_verifyWhir`: the fold challenges of
  level `0` that the opening's program returns are its challenges `1` to `6`.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_sumcheckRoundPoly moves_sumcheck
  moves_sampleQueriesAux)
open LeanVM.Prover (Script findNonceBelow)
open LeanPcs.Prover
open OracleComp OracleSpec

variable {α β : Type}

/-! ## The challenges of a history -/

/-- A `send` move adds no challenge. -/
theorem challengesOf_snoc_send (h : History) (x : E) :
    challengesOf (h ++ [⟨.send x, ()⟩]) = challengesOf h := by simp [challengesOf]

/-- A `sample` move adds its answer to the challenges. -/
theorem challengesOf_snoc_sample (h : History) (c : E) :
    challengesOf (h ++ [⟨.sample, c⟩]) = challengesOf h ++ [c] := by simp [challengesOf]

/-- A `grind` move adds no challenge. -/
theorem challengesOf_snoc_grind (h : History) :
    challengesOf (h ++ [⟨.grind, ()⟩]) = challengesOf h := by simp [challengesOf]

/-- A `commit` move adds no challenge. -/
theorem challengesOf_snoc_commit (h : History) (word : Word) :
    challengesOf (h ++ [⟨.commit word, ()⟩]) = challengesOf h := by simp [challengesOf]

/-- A `query` move adds no challenge. -/
theorem challengesOf_snoc_query (h : History) (r : ℕ × List ℕ) :
    challengesOf (h ++ [⟨.query, r⟩]) = challengesOf h := by simp [challengesOf]

/-- A `rows` move adds no challenge. -/
theorem challengesOf_snoc_rows (h : History) (opened : List (List K)) :
    challengesOf (h ++ [⟨.rows opened, ()⟩]) = challengesOf h := by simp [challengesOf]

/-! ## What a program returns of its challenges -/

section Tracks

variable {A B : Type} {p : ℕ → Prop}

/-- **The program returns values that `Q` relates to its challenges, and reads commitments of
widths in `p`**: from the challenges `cs` sampled so far, every value returned satisfies `Q` with
the challenges sampled by then, in order. -/
def Tracks (p : ℕ → Prop) (Q : List E → A → Prop) : List E → VerifierProgram A → Prop
  | cs, .ret a => Q cs a
  | _, .fail => True
  | cs, .read k => ∀ x, Tracks p Q cs (k x)
  | cs, .sample k => ∀ c, Tracks p Q (cs ++ [c]) (k c)
  | cs, .grind _ k => Tracks p Q cs k
  | cs, .commit _ w _ k => p w ∧ Tracks p Q cs k
  | cs, .query _ _ k => ∀ rows, Tracks p Q cs (k rows)

/-- **Sequencing.** -/
theorem Tracks.bind {Q' : List E → A → Prop} {Q : List E → B → Prop} {f : A → VerifierProgram B}
    (hf : ∀ cs a, Q' cs a → Tracks p Q cs (f a)) :
    ∀ (P : VerifierProgram A) (cs : List E), Tracks p Q' cs P → Tracks p Q cs (P.bind f) := by
  intro P
  induction P with
  | ret a => intro cs h; exact hf cs a h
  | fail => intro cs _; trivial
  | read k ih => intro cs h x; exact ih x cs (h x)
  | sample k ih => intro cs h c; exact ih c _ (h c)
  | grind b k ih => intro cs h; exact ih cs h
  | commit ht w r k ih => intro cs h; exact ⟨h.1, ih cs h.2⟩
  | query i ps k ih => intro cs h rows; exact ih rows cs (h rows)

/-- A weaker relation. -/
theorem Tracks.mono {Q Q' : List E → A → Prop} (hQ : ∀ cs a, Q cs a → Q' cs a) :
    ∀ (P : VerifierProgram A) (cs : List E), Tracks p Q cs P → Tracks p Q' cs P := by
  intro P
  induction P with
  | ret a => intro cs h; exact hQ cs a h
  | fail => intro cs _; trivial
  | read k ih => intro cs h x; exact ih x cs (h x)
  | sample k ih => intro cs h c; exact ih c _ (h c)
  | grind b k ih => intro cs h; exact ih cs h
  | commit ht w r k ih => intro cs h; exact ⟨h.1, ih cs h.2⟩
  | query i ps k ih => intro cs h rows; exact ih rows cs (h rows)

/-- **A program that reads no commitment only adds challenges**, and returns what its moves
say. -/
theorem tracks_of_moves {g : ℕ → Prop} {R G : A → Prop} :
    ∀ (P : VerifierProgram A) (cs₀ cs : List E), Moves g False R G P → cs₀ <+: cs →
      Tracks p (fun cs' a ↦ cs₀ <+: cs' ∧ R a) cs P := by
  intro P
  induction P with
  | ret a => intro cs₀ cs h hc; exact ⟨hc, h⟩
  | fail => intro cs₀ cs _ _; trivial
  | read k ih => intro cs₀ cs h hc x; exact ih x cs₀ cs (h x) hc
  | sample k ih =>
    intro cs₀ cs h hc c
    exact ih c cs₀ _ (h c) (hc.trans (List.prefix_append _ _))
  | grind b k ih => intro cs₀ cs h hc; exact ih cs₀ cs h.2.2 hc
  | commit ht w r k ih => intro cs₀ cs h; exact h.1.elim
  | query i ps k ih => intro cs₀ cs h hc rows; exact ih rows cs₀ cs (h rows) hc

/-- A commitment of a width in `p` adds no challenge. -/
theorem tracks_readCommitment {w : ℕ} (hw : p w) (ht r : ℕ) {cs₀ cs : List E} (hc : cs₀ <+: cs) :
    Tracks p (fun cs' (_ : Unit) ↦ cs₀ <+: cs' ∧ True) cs
      (VerifierProgram.readCommitment ht w r) :=
  ⟨hw, hc, trivial⟩

/-- A challenge sampled is the next challenge. -/
theorem tracks_sample (cs : List E) :
    Tracks p (fun cs' c ↦ cs' = cs ++ [c]) cs VerifierProgram.sampleChallenge :=
  fun _ ↦ rfl

/-- A proof of work adds no challenge. -/
theorem tracks_grind (bits : ℕ) (cs : List E) :
    Tracks p (fun cs' (_ : Unit) ↦ cs' = cs) cs (VerifierProgram.grindProofOfWork bits) := by
  by_cases h : bits = 0 <;> simp [Tracks, VerifierProgram.grindProofOfWork, h]

/-- A round polynomial read adds no challenge. -/
theorem tracks_roundPoly (claim : E) (cs : List E) :
    Tracks p (fun cs' (_ : List E) ↦ cs' = cs) cs (sumcheckRoundPoly 3 claim none) := by
  simp [Tracks, sumcheckRoundPoly, VerifierProgram.readScalar, VerifierProgram.readScalars,
    VerifierProgram.bind_eq, VerifierProgram.bind]

/-- **The fold rounds add their challenges**, in order, and return them. -/
theorem tracks_foldRounds (bits : ℕ) : ∀ (n : ℕ) (claim : E) (cs : List E),
    Tracks p (fun cs' (r : List E × E) ↦ cs' = cs ++ r.1 ∧ r.1.length = n) cs
      (LeanPcs.foldRounds bits n claim)
  | 0, claim, cs => by simp [LeanPcs.foldRounds, Tracks]
  | n + 1, claim, cs => by
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq]
    refine Tracks.bind (fun cs₁ m h₁ ↦ ?_) _ _ (tracks_roundPoly claim cs)
    subst h₁
    refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _ (tracks_grind bits cs₁)
    subst h₂
    refine Tracks.bind (fun cs₃ c h₃ ↦ ?_) _ _ (tracks_sample cs₂)
    subst h₃
    refine Tracks.bind (fun cs₄ r h₄ ↦ ?_) _ _ (tracks_foldRounds bits n _ _)
    obtain ⟨pt, fin⟩ := r
    obtain ⟨rfl, hl⟩ := h₄
    exact ⟨by simp, by simp [hl]⟩

/-- **The levels return fold challenges that start with those they were given, then the head
level's, which are the next challenges.** Every commitment they read is three times a power of
two wide. -/
theorem tracks_whirLevels (hp : ∀ f, p (3 * 2 ^ f)) (logN lf : ℕ) (basis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState) (cs : List E),
      Tracks p (fun cs' a ↦ ∃ αs : List E, (cs ++ αs) <+: cs' ∧ (s.alphas ++ αs) <+: a ∧
          αs.length = (levels.head?.map (·.whir.fold)).getD 0) cs
        (LeanPcs.whirLevels logN lf basis index levels s)
  | [], _, _, _ => trivial
  | ⟨level, bits⟩ :: rest, index, s, cs => by
    unfold LeanPcs.whirLevels
    simp only [VerifierProgram.bind_eq]
    refine Tracks.bind (fun cs₁ r h ↦ ?_) _ _ (tracks_foldRounds bits level.fold s.claim cs)
    obtain ⟨αs, claim'⟩ := r
    obtain ⟨rfl, hl⟩ := h
    refine Tracks.mono (Q := fun cs' a ↦ (cs ++ αs) <+: cs' ∧ (s.alphas ++ αs) <+: a)
      (fun cs' a h ↦ ⟨αs, h.1, h.2, by simpa using hl⟩) _ _ ?_
    cases rest with
    | nil =>
      dsimp only
      refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.readN (g := fun _ ↦ True) _) (List.prefix_refl _))
      refine Tracks.bind (fun cs₃ _ h₃ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial) h₂.1)
      refine Tracks.bind (fun cs₄ _ h₄ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sampleQueriesAux (g := fun _ ↦ True) _ _ _) h₃.1)
      refine Tracks.bind (fun cs₅ _ h₅ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.queryP (g := fun _ ↦ True) _ _) h₄.1)
      refine Tracks.bind (fun cs₆ _ h₆ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.require (g := fun _ ↦ True) _) h₅.1)
      refine Tracks.bind (fun cs₇ b h₇ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sumcheck (g := fun _ ↦ True) _ _ _) h₆.1)
      obtain ⟨tail, claim''⟩ := b
      refine Tracks.bind (fun cs₈ _ h₈ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.require (g := fun _ ↦ True) _) h₇.1)
      exact ⟨h₈.1, List.prefix_refl _⟩
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _
        (tracks_readCommitment (hp _) _ _ (List.prefix_refl _))
      refine Tracks.bind (fun cs₃ _ h₃ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.sampleN (g := fun _ ↦ True) _) h₂.1)
      refine Tracks.bind (fun cs₄ _ h₄ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.readE (g := fun _ ↦ True) (G := fun _ ↦ False)) h₃.1)
      refine Tracks.bind (fun cs₅ _ h₅ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial) h₄.1)
      refine Tracks.bind (fun cs₆ _ h₆ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sampleQueriesAux (g := fun _ ↦ True) _ _ _) h₅.1)
      refine Tracks.bind (fun cs₇ _ h₇ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.sampleE (g := fun _ ↦ True) (G := fun _ ↦ False)) h₆.1)
      refine Tracks.bind (fun cs₈ _ h₈ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.queryP (g := fun _ ↦ True) _ _) h₇.1)
      refine Tracks.mono (fun cs' a h ↦ ?_) _ _
        (tracks_whirLevels hp logN lf basis (⟨next, nextBits⟩ :: rest') (index + 1) _ cs₈)
      obtain ⟨βs, h1, h2, -⟩ := h
      exact ⟨h₈.1.trans ((List.prefix_append _ _).trans h1), (List.prefix_append _ _).trans h2⟩

/-- **The fold challenges of level `0` that the opening's program returns are its challenges `1`
to `6`**: the first is the batching challenge. Every commitment it reads is three times a power
of two wide. -/
theorem tracks_verifyWhir (hp : ∀ f, p (3 * 2 ^ f)) (first : Level) (rest : List Level)
    (hfold : first.whir.fold = Whir.initialFold) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    Tracks p (fun cs a ↦ a.take Whir.initialFold = (cs.drop 1).take Whir.initialFold) []
      (LeanPcs.verifyWhir (first :: rest) n point value oodPoint oodValue) := by
  unfold LeanPcs.verifyWhir
  simp only [VerifierProgram.bind_eq]
  refine Tracks.bind (fun cs ε h ↦ ?_) _ _ (tracks_sample [])
  subst h
  refine Tracks.mono (fun cs' a h ↦ ?_) _ _ (tracks_whirLevels hp _ _ _ (first :: rest) 0 _ _)
  obtain ⟨αs, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, hl⟩ := h
  have hα : αs.length = Whir.initialFold := by simpa [hfold] using hl
  show List.take Whir.initialFold (αs ++ t₂) = List.take Whir.initialFold (αs ++ t₁)
  rw [List.take_left' hα, List.take_left' hα]

end Tracks

end LeanPcs.Zk.Masked

end
