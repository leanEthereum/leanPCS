-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): the opening's histories at which the unopened leaves stay hidden (WP-H's
-- unpredictability, (V5) on the opening's classes; `PlainZkTable.histView`'s `block`, `PrefixWhir.lean`).
import ZK5End.AdaptCutRel

/-!
# The histories that hide the unopened leaves: `GoodV`, `badV`

At the opening's answers `h` (the committed levels and point of `w`, the commitment `c`, the claim), the class of a
table `t₀` is its out-of-domain answer and its moves along `h` (`clsO`). **`GoodV L rev w c claim h`**: for every
table `t₀` and every leaf `i` that `t₀`'s state at `h` has not revealed (`revAt`: `rev` of the output once `t₀`'s
opening has output, none before), there are coins with (V5) at `i` (`BlockFree`) whose view's classes refine `t₀`'s
class. Then the first block of `i` is uniform on that class (`card_class_firstBlock`), so WP-H's Merkle hybrid may
leave `i` unprogrammed. **`GoodVD`**: the same for the tables of the data `D` only (`goodVD_of_goodV`).
**`badV L rev w c claim h := ¬ GoodV L rev w c claim h`**.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The leaves a state of the opening has revealed** at its move: `rev` of the output, none before it. -/
def revAt (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) :
    KeccakState ⊕ Option Compile.Proof → Finset (Fin (PlainZkTable.nLeaves L))
  | .inr o => rev w.levels.toArray (c, claim) o
  | .inl _ => ∅

/-- **The class of a table at the answers `h`**, with the out-of-domain answer: its answer at `w.z` and its moves
along `h`. -/
def clsV (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) (t : Table L.n) :
    E × List (KeccakState ⊕ Option Compile.Proof) :=
  (tableEval t.toArray w.z, clsO L w c claim t.toArray h)

/-- **The unopened leaves hidden at the answers `h`**: for every table `t₀` and every leaf its state has not
revealed, coins with (V5) at the leaf whose view's classes refine `t₀`'s class. -/
def GoodV (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  ∀ (t₀ : Table L.n) (i : Fin (PlainZkTable.nLeaves L)),
    i ∉ revAt L rev w c claim (nxtT L w c claim t₀.toArray h) →
    ∃ (q : Fin L.dv → E) (m nq : ℕ) (cs : OpenCoins L.n m nq), L.BlockFree cs q i.val ∧
      ∀ t t' : Table L.n, view cs (L.point q) t = view cs (L.point q) t' →
        (clsV L w c claim h t = clsV L w c claim h t₀ ↔ clsV L w c claim h t' = clsV L w c claim h t₀)

/-- **`GoodV` at the tables of the data `D`.** -/
def GoodVD (rev : RevF L) (D : Fin L.dataDim → K) (w : SimPre) (c : Commitment) (claim : Claim)
    (h : List KeccakState) : Prop :=
  ∀ (r₀ : Fin L.maskDim → K) (i : Fin (PlainZkTable.nLeaves L)),
    i ∉ revAt L rev w c claim (nxtT L w c claim (L.table D r₀).toArray h) →
    ∃ (q : Fin L.dv → E) (m nq : ℕ) (cs : OpenCoins L.n m nq), L.BlockFree cs q i.val ∧
      ∀ t t' : Table L.n, view cs (L.point q) t = view cs (L.point q) t' →
        (clsV L w c claim h t = clsV L w c claim h (L.table D r₀) ↔
          clsV L w c claim h t' = clsV L w c claim h (L.table D r₀))

theorem goodVD_of_goodV (rev : RevF L) (D : Fin L.dataDim → K) (w : SimPre) (c : Commitment) (claim : Claim)
    (h : List KeccakState) (hg : GoodV L rev w c claim h) : GoodVD L rev D w c claim h :=
  fun r₀ i hi ↦ hg (L.table D r₀) i hi

/-- **The histories that may show an unopened leaf.** -/
def badV (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  ¬ GoodV L rev w c claim h

end

end V5z.StepWT
