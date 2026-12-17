-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). Runs leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) monadic sponge, nonce search and Merkle tree (`Statement/Prover/Run.lean`,
-- `Statement/LeanVmVerifier.lean`, `Statement/Keccak.lean`) on a feed of answers.

import WhirView.Path

/-!
# A run on a feed of answers

The history game answers the honest prover's calls of `π` from a **feed** (the answers it was given, in order),
whatever the call's input: a table other than the run's makes other calls and gets the same answers. Here mumbai's
code runs in the **feed monad** `FM` (state: the feed left, and the calls made so far, the log), `π` answered by the
next answer of the feed (`fpop`, `default` once the feed is spent).

* `ShapeEq R x₁ x₂`: two runs from the same feed (any logs) end with related values and the same feed left. The
  sponge's moves over the feed (`absorb`, `squeeze`, the nonce search, the Merkle tree) keep it when the sponges
  agree in their state and their queue's length (`SpRel`): a run's answers are the feed's, whatever it asks.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover

set_option autoImplicit false

/-! ## The feed monad -/

/-- The feed monad's state: the answers left, and the calls made so far. -/
abbrev FS : Type := List KeccakState × List KeccakState

/-- **The feed monad.** -/
abbrev FM : Type → Type := StateM FS

/-- **`π` answered by the feed**: the call logged, the next answer (`default` once the feed is spent). -/
def fpop (x : KeccakState) : FM KeccakState :=
  modifyGet fun s ↦ (s.1.headD default, (s.1.tail, s.2 ++ [x]))

theorem fpop_run (x : KeccakState) (s : FS) :
    (fpop x).run s = (s.1.headD default, (s.1.tail, s.2 ++ [x])) := rfl

/-! ## Runs of one shape -/

/-- **Two runs of one shape**: from one feed (any logs), related values, the same feed left and as many calls. -/
def ShapeEq {α β : Type} (R : α → β → Prop) (x₁ : FM α) (x₂ : FM β) : Prop :=
  ∀ s₁ s₂ : FS, s₁.1 = s₂.1 → R (x₁.run s₁).1 (x₂.run s₂).1 ∧ (x₁.run s₁).2.1 = (x₂.run s₂).2.1 ∧
    (x₁.run s₁).2.2.length + s₂.2.length = (x₂.run s₂).2.2.length + s₁.2.length

namespace ShapeEq

variable {α β γ δ : Type}

theorem pure' {R : α → β → Prop} {a : α} {b : β} (h : R a b) : ShapeEq R (pure a) (pure b) :=
  fun s₁ s₂ hs ↦ ⟨h, hs, Nat.add_comm s₁.2.length s₂.2.length⟩

theorem bind' {R : α → β → Prop} {R' : γ → δ → Prop} {x₁ : FM α} {x₂ : FM β} {f₁ : α → FM γ}
    {f₂ : β → FM δ} (hx : ShapeEq R x₁ x₂) (hf : ∀ a b, R a b → ShapeEq R' (f₁ a) (f₂ b)) :
    ShapeEq R' (x₁ >>= f₁) (x₂ >>= f₂) := by
  intro s₁ s₂ hs
  obtain ⟨h₁, h₂, h₃⟩ := hx s₁ s₂ hs
  obtain ⟨g₁, g₂, g₃⟩ := hf _ _ h₁ _ _ h₂
  refine ⟨g₁, g₂, ?_⟩
  show ((f₁ (x₁.run s₁).1).run (x₁.run s₁).2).2.2.length + s₂.2.length =
    ((f₂ (x₂.run s₂).1).run (x₂.run s₂).2).2.2.length + s₁.2.length
  omega

theorem fpop' (x y : KeccakState) : ShapeEq Eq (fpop x) (fpop y) := by
  intro s₁ s₂ hs
  refine ⟨by simp [fpop_run, hs], by simp [fpop_run, hs], ?_⟩
  simp only [fpop_run, List.length_append, List.length_singleton]
  omega

theorem mono {R R' : α → β → Prop} {x₁ : FM α} {x₂ : FM β} (h : ShapeEq R x₁ x₂) (hR : ∀ a b, R a b → R' a b) :
    ShapeEq R' x₁ x₂ := fun s₁ s₂ hs ↦ ⟨hR _ _ (h s₁ s₂ hs).1, (h s₁ s₂ hs).2.1, (h s₁ s₂ hs).2.2⟩

theorem map' {R : α → β → Prop} {R' : γ → δ → Prop} {x₁ : FM α} {x₂ : FM β} {f : α → γ} {g : β → δ}
    (hx : ShapeEq R x₁ x₂) (hf : ∀ a b, R a b → R' (f a) (g b)) : ShapeEq R' (f <$> x₁) (g <$> x₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind' hx fun a b h ↦ pure' (hf a b h)

theorem listMapM {f₁ : α → FM γ} {f₂ : β → FM γ} :
    ∀ (l₁ : List α) (l₂ : List β), List.Forall₂ (fun a b ↦ ShapeEq Eq (f₁ a) (f₂ b)) l₁ l₂ →
      ShapeEq Eq (l₁.mapM f₁) (l₂.mapM f₂)
  | [], [], _ => pure' rfl
  | a :: l₁, b :: l₂, .cons h hl => by
    simp only [List.mapM_cons]
    refine bind' h fun c c' hc ↦ ?_
    subst hc
    refine bind' (listMapM l₁ l₂ hl) fun d d' hd ↦ ?_
    subst hd
    exact pure' rfl

theorem arrayMapM {f₁ : α → FM γ} {f₂ : β → FM γ} (a₁ : Array α) (a₂ : Array β)
    (h : List.Forall₂ (fun a b ↦ ShapeEq Eq (f₁ a) (f₂ b)) a₁.toList a₂.toList) :
    ShapeEq Eq (a₁.mapM f₁) (a₂.mapM f₂) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact map' (listMapM _ _ h) fun l l' hl ↦ by rw [hl]

end ShapeEq

open ShapeEq

/-! ## Keccak-256 and the Merkle tree over the feed -/

/-- Absorbing the same number of blocks: the last answer, whatever the data. -/
theorem absorbWith_shape : ∀ (blocks : ℕ) (st₁ st₂ : KeccakState) (d₁ d₂ : List UInt8),
    ShapeEq Eq (absorbWith fpop blocks st₁ d₁) (absorbWith fpop blocks st₂ d₂)
  | 0, _, _, _, _ => fpop' _ _
  | blocks + 1, _, _, _, _ => by
    simp only [absorbWith]
    exact bind' (fpop' _ _) fun a b _ ↦ absorbWith_shape blocks a b _ _

/-- **Keccak-256 over the feed** of data with as many blocks: the same digest. -/
theorem keccak256With_shape (d₁ d₂ : List UInt8) (h : d₁.length / rate = d₂.length / rate) :
    ShapeEq Eq (keccak256With fpop d₁) (keccak256With fpop d₂) := by
  unfold keccak256With
  rw [h]
  exact bind' (absorbWith_shape _ _ _ _ _) fun a b hab ↦ by subst hab; exact pure' rfl

theorem parentsM_shape (level : Array Digest) (n : ℕ) :
    ShapeEq Eq (parentsM fpop level n) (parentsM fpop level n) := by
  unfold parentsM
  refine arrayMapM _ _ (List.forall₂_same.2 fun j _ ↦ keccak256With_shape _ _ rfl)

theorem levelsM_shape : ∀ (k : ℕ) (level : Array Digest), ShapeEq Eq (levelsM fpop k level) (levelsM fpop k level)
  | 0, _ => pure' rfl
  | k + 1, level => by
    simp only [levelsM]
    exact bind' (parentsM_shape level _) fun a b hab ↦ by
      subst hab
      exact bind' (levelsM_shape k a) fun c d hcd ↦ by subst hcd; exact pure' rfl

theorem length_flatMap_kBytes (l : List K) : (l.flatMap kBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have : (kBytes a).length = 8 := by simp [kBytes, wordBytes]
    omega

/-- **The Merkle tree over the feed** of two words with rows of the same lengths: the same levels. -/
theorem buildTreeM_shape (ht : ℕ) (w₁ w₂ : Word) (hw : ∀ i, (w₁ i).length = (w₂ i).length) :
    ShapeEq (fun t₁ t₂ : Tree ↦ t₁.height = t₂.height ∧ t₁.levels = t₂.levels ∧ t₁.word = w₁ ∧ t₂.word = w₂)
      (buildTreeM fpop ht w₁) (buildTreeM fpop ht w₂) := by
  unfold buildTreeM leafDigestsM
  refine bind' (arrayMapM _ _ (List.forall₂_same.2 fun i _ ↦ keccak256With_shape _ _ ?_)) fun a b hab ↦ ?_
  · rw [length_flatMap_kBytes, length_flatMap_kBytes, hw]
  · subst hab
    exact bind' (levelsM_shape _ _) fun c d hcd ↦ by subst hcd; exact pure' ⟨rfl, rfl, rfl, rfl⟩

/-! ## The sponge over the feed -/

/-- **Sponges of one shape**: the same state, queues of the same length. -/
def SpRel (sp₁ sp₂ : Sponge) : Prop := sp₁.state = sp₂.state ∧ sp₁.pending.length = sp₂.pending.length

theorem duplex_run (sp : Sponge) (s : FS) :
    (duplex fpop sp).run s = (⟨s.1.headD default, []⟩, (s.1.tail, s.2 ++ [duplexInput sp])) := rfl

theorem absorb_run (sp : Sponge) (x : E) (tag : ℕ) (s : FS) :
    (absorb fpop sp x tag).run s =
      if sp.pending.length = rateScalars then (⟨s.1.headD default, [(x, tag)]⟩, (s.1.tail, s.2 ++ [duplexInput sp]))
      else ({ sp with pending := sp.pending ++ [(x, tag)] }, s) := by
  unfold Compile.absorb
  split <;> rfl

theorem squeeze_run (sp : Sponge) (s : FS) :
    (squeeze fpop sp).run s =
      ((challengeOf (s.1.headD default), ⟨s.1.headD default, []⟩), (s.1.tail, s.2 ++ [duplexInput sp])) := rfl

theorem absorb_shape {sp₁ sp₂ : Sponge} (h : SpRel sp₁ sp₂) (x₁ x₂ : E) (tag : ℕ) :
    ShapeEq SpRel (absorb fpop sp₁ x₁ tag) (absorb fpop sp₂ x₂ tag) := by
  intro s₁ s₂ hs
  rw [absorb_run, absorb_run]
  rw [h.2]
  split
  · refine ⟨⟨by simp [hs], rfl⟩, by simp [hs], ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  · exact ⟨⟨h.1, by simp [h.2]⟩, hs, Nat.add_comm _ _⟩

theorem squeeze_shape {sp₁ sp₂ : Sponge} (_ : SpRel sp₁ sp₂) :
    ShapeEq Eq (squeeze fpop sp₁) (squeeze fpop sp₂) := by
  intro s₁ s₂ hs
  rw [squeeze_run, squeeze_run, hs]
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.length_append, List.length_singleton]
  omega

theorem powStepM_shape {sp₁ sp₂ : Sponge} (h : SpRel sp₁ sp₂) (n : E) :
    ShapeEq Eq (powStepM fpop sp₁ n) (powStepM fpop sp₂ n) := by
  unfold powStepM
  exact bind' (absorb_shape h n n _) fun a b hab ↦ squeeze_shape hab

theorem searchM_shape {sp₁ sp₂ : Sponge} (h : SpRel sp₁ sp₂) (bits : ℕ) :
    ∀ n count, ShapeEq Eq (searchM fpop bits sp₁ n count) (searchM fpop bits sp₂ n count)
  | _, 0 => pure' rfl
  | n, count + 1 => by
    simp only [searchM]
    refine bind' (powStepM_shape h _) fun a b hab ↦ ?_
    subst hab
    split
    · exact pure' rfl
    · exact searchM_shape h bits (n + 1) count

theorem findNonceM_shape {sp₁ sp₂ : Sponge} (h : SpRel sp₁ sp₂) (bits fuel : ℕ) :
    ShapeEq Eq (findNonceM fpop bits sp₁ fuel) (findNonceM fpop bits sp₂ fuel) := by
  unfold findNonceM
  split
  · exact pure' rfl
  · exact searchM_shape h bits 0 fuel

end WhirView
