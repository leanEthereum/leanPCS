-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`): the two middle hybrids of the cut experiments, between `adaptCut false` and
-- `adaptCut true` (`ZK5End.AdaptOneCut`), in the simulator's world (`progOracle`, `simCommit` of `ZK5End.Defs`).
-- The hybrid's programming of the opened leaves only is WP-H's (`MerkleHide.hybImpl`, `formal/MerkleHide`).
import ZK5End.AdaptOneCut

/-!
# The middle hybrids of `CutCore`: `adaptHyb`

`CutCore L good ε Qpre` compares the cut experiments `adaptCut L false` (WHIR's commitment and opening of the table
`L.table D r`) and `adaptCut L true` (`simCommit`, then `simOpen`: a fresh table of the fake data, every leaf
programmed). It goes through two hybrids, **`adaptHyb L fake good rev D mid post E₀`**, run as `adaptCut true` is:
the same prefix **`preOne L true D mid`** (the mask `r`, `simCommit` with the table's own out-of-domain answer, `mid`),
a bad or long claim cut (`flagOf`, verdict `false`), then at a good claim (`hybCont`, `hybOpen`):

* the opened table (`hybTable`): **the real one** `L.table D r` if `fake = false` (C1); **the fake one** if
  `fake = true` (C2): the fake data `D' = fakeData L claim.point claim.value` at the claim chosen after the
  commitment, its mask `fixMask L D' z o r` the commitment's own mask moved onto the answer `o = c.ood` at the
  commitment's out-of-domain point `z` (at a good claim `c` is the commitment, so `o = tableEval (L.table D r) z`);
* mumbai's honest prover on that table with the **committed levels** (`proveClaimWith` on
  `⟨height μ, word, levels⟩`, as `simOpen` proves);
* then **only the opened leaves** programmed (`programOpened` on `revList L (rev levels (c, claim) o)`: each opened leaf's
  Keccak-256 chain of the opened table's word onto the committed chain answers), WP-H's hybrid (`hybImpl` programs the
  revealed leaves only, once the opening has output: `adaptOracle`'s `revealed`);
* `post` on the opening.

`rev` is the set of leaves an opening reveals (`adaptTGame`'s parameter, at the input `(c, claim)` of `claimOp`).

**The chain** `adaptCut false ≈ C1 ≈ C2 ≈ adaptCut true`, all four runs from `(E₀, [])` in `StateT SimState ProbComp`:

* `adaptCut false ≈ adaptHyb false` (C0 ≈ C1): the Merkle hybrid (fresh chain answers, the opened leaves
  programmed) and the bad coins;
* `adaptHyb false ≈ adaptHyb true` (C1 ≈ C2): the mask bijection `r ↦ fixMask` at good coins (Theorems 1 and 5
  conditioned on the answer, `ZK_PLAIN_WHIR.md` §4);
* `adaptHyb true ≈ adaptCut true` (C2 ≈ C3): every leaf programmed (`programLeaves N = programOpened (List.range N)`,
  `programLeaves_eq`) instead of the opened ones, and `simOpen`'s fresh mask instead of `fixMask` of the
  commitment's.

`adaptHyb_eq` and `adaptCut_eq` give both experiments as the common prefix bound to a continuation, so neighbouring
hybrids compare continuations pointwise.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The leaves an opening reveals**: at the committed tree's levels, the input `(c, claim)` and the opening's
output (`adaptTGame`'s `rev` at `claimOp`'s input). A proof's openings carry the rows and authentication paths, not
the positions (WHIR samples them from the transcript), so the leaves are read off the paths against the levels
(`revOpen`, `AdaptCutRevOpen`). -/
abbrev RevF : Type :=
  Array (Array Digest) → Commitment × Claim → Option Compile.Proof → Finset (Fin (PlainZkTable.nLeaves L))

/-- **Program the chains of the leaves `R`** of the word `word` onto the chain answers `ys` (the first of `R`
first). -/
def programOpened (word : Compile.Word) (ys : Array (Array KeccakState)) (R : List ℕ) : StateT SimState ProbComp Unit :=
  modify fun s ↦ (s.1, R.flatMap
    (fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word i) (ysAt ys i)) ++ s.2)

/-- `simOpen`'s programming of every leaf is `programOpened` on all of them. -/
theorem programLeaves_eq (N : ℕ) (word : Compile.Word) (ys : Array (Array KeccakState)) :
    programLeaves N word ys = programOpened word ys (List.range N) := rfl

/-- **The leaves of a set**, in increasing order, as indices. -/
def revList (R : Finset (Fin (PlainZkTable.nLeaves L))) : List ℕ :=
  ((List.finRange (PlainZkTable.nLeaves L)).filter (· ∈ R)).map Fin.val

/-- **The opened table**: the real `L.table D r` (`fake = false`), or the fake data at the claim with the mask
`r` moved onto the answer `o` at `z` (`fake = true`, `fixMask`). -/
def hybTable (fake : Bool) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) (o : E) (claim : Claim) :
    Array K :=
  if fake = true then
    (L.table (fakeData L claim.point claim.value)
      (fixMask L (fakeData L claim.point claim.value) z o r)).toArray
  else (L.table D r).toArray

/-- **The hybrid's opening** of a simulated handle: the opened table (`hybTable`, the commitment's mask `r`, the
handle's out-of-domain point, the claimed commitment's answer), mumbai's honest prover with the committed levels,
then the opened leaves (`rev`) programmed. A real handle is opened by the real prover (not reached). -/
def hybOpen (fake : Bool) (rev : RevF L) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (h : Hd5)
    (c : Commitment) (claim : Claim) : StateT SimState ProbComp (Option Compile.Proof) :=
  match h with
  | .real tree table => proveClaimWith simPerm nonceFuel tree table c claim
  | .sim μ ys levels z => do
    let table := hybTable L fake D r z c.ood claim
    let word := stackWordFast μ logInvRate table
    let o ← proveClaimWith simPerm nonceFuel ⟨height μ, word, levels.toArray⟩ table c claim
    programOpened word ys (revList L (rev levels.toArray (c, claim) o))
    return o

/-- **The hybrid's continuation** after the prefix `preOne`: a bad or long claim cut (`false`), a verdict kept, a
good claim opened by `hybOpen` at the prefix's mask and handle, then `post`. -/
def hybCont (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (x : (Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp Bool :=
  if flagOf L good D x = true then pure false
  else
    match x.2.2 with
    | .inl b => pure b
    | .inr (st, c, claim) => do
      let o ← hybOpen L fake rev D x.1 x.2.1.1 c claim
      liftSim (post st o)

/-- **The middle hybrids of `CutCore`**: C1 (`fake = false`, the real table opened) and C2 (`fake = true`, the fake
table), the commitment simulated (`preOne L true`), the opened leaves only programmed; from the edges `E₀` and no
programmed edge. -/
def adaptHyb (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) : ProbComp Bool :=
  (preOne L true D mid >>= hybCont L fake good rev D post).run' (E₀, [])

/-! ### The experiments as the prefix's run bound to a continuation -/

/-- `adaptHyb` is the prefix's run bound to the hybrid's continuation. -/
theorem adaptHyb_eq (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) :
    adaptHyb L fake good rev D mid post E₀ =
      (preOne L true D mid).run (E₀, []) >>= fun p ↦ (hybCont L fake good rev D post p.1).run' p.2 :=
  run'_bind_eq _ _ _

/-- `adaptCut` is the prefix's run bound to the cut continuation. -/
theorem adaptCut_eq (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) :
    adaptCut L simX good D mid post E₀ =
      (preOne L simX D mid).run (E₀, []) >>= fun p ↦ (cutCont L good D post p.1).run' p.2 :=
  run'_bind_eq _ _ _

/-- At `fake = false` the opened table is the committed one. -/
@[simp] theorem hybTable_false (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) (o : E)
    (claim : Claim) : hybTable L false D r z o claim = (L.table D r).toArray := rfl

/-- At `fake = true` the opened table is the fake data's, with the mask moved onto the answer. -/
@[simp] theorem hybTable_true (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) (o : E)
    (claim : Claim) : hybTable L true D r z o claim = (L.table (fakeData L claim.point claim.value)
      (fixMask L (fakeData L claim.point claim.value) z o r)).toArray := rfl

end

end V5z.StepWT

/-- info: 'V5z.StepWT.adaptHyb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.adaptHyb_eq
