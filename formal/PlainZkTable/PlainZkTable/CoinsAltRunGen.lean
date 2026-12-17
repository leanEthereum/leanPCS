-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the run's coins are the coins over its edges).
import PlainZkTable.CoinsAltDefs

/-!
# Computations over one function, along recorded answers

A computation `c` over `π : S → S` (an `OracleComp (S →ₒ S)`), replayed along answers `ys` (`advance`, `head`):

* **`FollowsL E c ys`**: the run of `c` with the answers `ys` asks each call at an input the edges `E` answer by
  the next answer, and ends; **`Follows F c ys`**: the same with a function `F`.
* **`heads F c`**: the run of `c` over `F`, its calls and its output, in order; **`replayHeads c ys`**: the next
  call (or the output) after each prefix of `ys`. A computation `F` follows along `ys` has `heads F c =
  replayHeads c ys` (`heads_eq_replayHeads`); one with the same replay heads follows too
  (`follows_of_replayHeads`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Prover
open OracleComp OracleSpec Common

noncomputable section

namespace CoinsAlt

variable {S α : Type}

/-- **The run of `c` with the answers `ys`** asks each call at an input the edges `E` answer by the next answer,
and ends. -/
def FollowsL [DecidableEq S] (E : PermutationEdges S) : OracleComp (S →ₒ S) α → List S → Prop
  | c, [] => ∃ o, head c = .inr o
  | c, y :: ys => ∃ x, head c = .inl x ∧ forwardLookup E x = some y ∧ FollowsL E (feed c y) ys

/-- The run of `c` over `F` follows the answers `ys`. -/
def Follows (F : S → S) : OracleComp (S →ₒ S) α → List S → Prop
  | c, [] => ∃ o, head c = .inr o
  | c, y :: ys => ∃ x, head c = .inl x ∧ F x = y ∧ Follows F (feed c y) ys

theorem follows_of_followsL [DecidableEq S] {E : PermutationEdges S} {F : S → S}
    (hF : ∀ x y, forwardLookup E x = some y → F x = y) :
    ∀ (ys : List S) (c : OracleComp (S →ₒ S) α), FollowsL E c ys → Follows F c ys
  | [], _, h => h
  | y :: ys, _c, ⟨x, hx, hl, h⟩ => ⟨x, hx, hF x y hl, follows_of_followsL hF ys _ h⟩

theorem followsL_mono [DecidableEq S] {E E' : PermutationEdges S}
    (hE : ∀ x y, forwardLookup E x = some y → forwardLookup E' x = some y) :
    ∀ (ys : List S) (c : OracleComp (S →ₒ S) α), FollowsL E c ys → FollowsL E' c ys
  | [], _, h => h
  | y :: ys, _c, ⟨x, hx, hl, h⟩ => ⟨x, hx, hE x y hl, followsL_mono hE ys _ h⟩

/-- The run's calls and output, in order. -/
def heads (F : S → S) : OracleComp (S →ₒ S) α → List (S ⊕ α)
  | .pure a => [.inr a]
  | .queryBind t k => .inl t :: heads F (k (F t))

/-- The replay heads along the answers `ys`: the next call (or output) after each prefix. -/
def replayHeads (c : OracleComp (S →ₒ S) α) (ys : List S) : List (S ⊕ α) :=
  (List.range (ys.length + 1)).map fun k ↦ head (advance c (ys.take k))

theorem replayHeads_cons (c : OracleComp (S →ₒ S) α) (y : S) (ys : List S) :
    replayHeads c (y :: ys) = head c :: replayHeads (feed c y) ys := by
  simp only [replayHeads, List.length_cons]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

theorem heads_eq_replayHeads (F : S → S) :
    ∀ (ys : List S) (c : OracleComp (S →ₒ S) α), Follows F c ys → heads F c = replayHeads c ys
  | [], c, ⟨o, ho⟩ => by
    cases c with
    | pure a => simp [heads, replayHeads, advance]; rfl
    | queryBind t k => simp [head] at ho
  | y :: ys, c, ⟨x, hx, hFx, h⟩ => by
    cases c with
    | pure a => simp [head] at hx
    | queryBind t k =>
      simp only [head, Sum.inl.injEq] at hx
      subst hx
      rw [replayHeads_cons, ← heads_eq_replayHeads F ys _ h]
      simp only [heads, head, feed, hFx]

/-- **Same replay heads along answers `F` gives**: `c'` follows them too. -/
theorem follows_of_replayHeads (F : S → S) :
    ∀ (ys : List S) (c c' : OracleComp (S →ₒ S) α), Follows F c ys → replayHeads c' ys = replayHeads c ys →
      Follows F c' ys
  | [], c, c', ⟨o, ho⟩, he => ⟨o, by simpa [replayHeads, advance, ho] using he⟩
  | y :: ys, c, c', ⟨x, hx, hFx, h⟩, he => by
    rw [replayHeads_cons, replayHeads_cons] at he
    obtain ⟨h1, h2⟩ := List.cons.inj he
    exact ⟨x, h1.trans hx, hFx, follows_of_replayHeads F ys _ _ h h2⟩

end CoinsAlt

end

end V5zCore.PlainZkTable
