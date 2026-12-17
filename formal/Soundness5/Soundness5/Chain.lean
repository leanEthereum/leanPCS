-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsChain.lean` of this repository (`pcsWire2`, `label_eq2`,
-- `rootProofOf2`, `reduceWithH_eq_chain2`) to v5z; the byte lemmas (`halfWords_eq_scalars`, …) are today's.
import Soundness5.VH
import Soundness.PcsChain
import ComposePcs5.Defs
import Kc5Circuit.Deployed

/-!
# v5z's reduction is the two-root chain

* **the wire** (`pcsWire5 I`): the statement's 64 bytes read as the eleven pinned values
  (`Kc5Deployed.stmtOf` of `SoundPcs.stmtOf`: `y`'s and `root`'s eight `K`-words, then `0`, `1`, `3`), a field
  element held as its three limbs (`Soundness.eLimbs`), `Y³ = PcsQuotient5.y3`, the index `I`;
* **the bytes**: the label (`label_eq5`), a scalar's word (`word_eq5`), a state's challenge (`chal_eq5`);
* **`reduceWithH5_eq_chain5`**: on a proof whose two roots' scalars name digests, v5z's reduction with
  Keccak-256 `H` (any lawful monad) hashes exactly what `ComposePcs5.chainWith5` hashes, in order, and returns the
  commitments and `claimsAt5` at its challenges.
-/

set_option linter.unusedSectionVars false

namespace PcsKS5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open QuotientRpm Compose ComposePcs ComposePcs5 PcsQuotient PcsQuotient.Transcript PcsQuotient5 PcsKS

/-! ## The wire -/

/-- **The deployed wire** for the index `I`: the statement's bytes read as their pinned values, the limbs
`eLimbs`, `Y³ = y3`. -/
def pcsWire5 (I : Kc5.Index Kc5Deployed.deployedParams5) : Wire5 Kc5Deployed.deployedParams5 E :=
  ⟨fun sb => Kc5Deployed.stmtOf (SoundPcs.stmtOf sb), Soundness.eLimbs, y3, I⟩

theorem tag5_eq : protocolName5 = ComposePcs5.tag5 := by decide +kernel

variable (I : Kc5.Index Kc5Deployed.deployedParams5)

/-- A scalar's word: the Statement's `scalarBytes`. -/
theorem word_eq5 (x : E) : (pcsWire5 I).word x = scalarBytes x := rfl

/-- A state's challenge: the Statement's `challengeOf`. -/
theorem chal_eq5 (st : Digest) : (pcsWire5 I).chal (toB st) = challengeOf st :=
  (Bridge.challengeOf_eq st).symm

theorem drop8_word5 (x : E) : ((pcsWire5 I).word x).drop 8 = elementBytes x := rfl

/-- **The label** (`label5`), transcribed twice. -/
theorem label_eq5 (index : Commitment) (stmt : Statement) :
    label5 index stmt = labelOf5 (pcsWire5 I) (toB index.root, index.ood, stmt.y ++ stmt.root) := by
  simp only [label5, labelOf5, tag5_eq, Bridge.toB_toList, drop8_word5, Vector.toList_append,
    List.append_assoc]

/-! ## The reduction -/

/-- **The two-root chain's proof** of a v5z reduction proof: the statement's bytes `y ‖ root`, the two roots the
proof's scalars name (zero if none: the Statement rejects such a proof) with their out-of-domain answers, the six
values, and the index commitment `index`. -/
def rootProofOf5 (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) : RootProof5 E :=
  ⟨stmt.y ++ stmt.root, toB ((rootOfHalves p.witness.root).getD default), p.witness.ood,
    toB ((rootOfHalves p.table.root).getD default), p.table.ood, (p.vals, p.nextU, p.nextV),
    toB index.root, index.ood⟩

/-- **v5z's reduction is the two-root chain, then the Statement's claims**: for every lawful monad and
Keccak-256 `H`, on a proof whose two roots' scalars name digests, `reduceWithH5 H 22` hashes exactly what
`chainWith5` hashes over `toB ∘ H`, in the same order, and returns the two commitments and `claimsAt5` at its
challenges. -/
theorem reduceWithH5_eq_chain5 {m : Type → Type} [Monad m] [LawfulMonad m] (H : List UInt8 → m Digest)
    (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) (rW rT : Digest)
    (hW : rootOfHalves p.witness.root = some rW) (hT : rootOfHalves p.table.root = some rT) :
    PcsKS5.VH.reduceWithH5 H 22 index stmt p =
      (fun ch : Chals5 E => (claimsAt5 22 stmt ch.α ch.s ch.c0 ch.c23 ch.r p.vals p.nextU p.nextV).map
          fun cl => (⟨⟨⟨rW, p.witness.ood⟩, ⟨rT, p.table.ood⟩⟩, cl⟩ : Reduced)) <$>
        chainWith5 (pcsWire5 I) (fun l => toB <$> H l) (rootProofOf5 index stmt p) := by
  have hS : Supported 22 := by decide
  rcases p with ⟨⟨⟨w0, w1⟩, wo⟩, ⟨⟨t0, t1⟩, to'⟩, vals, nU, nV⟩
  simp only at hW hT
  simp only [PcsKS5.VH.reduceWithH5, hS, not_true_eq_false, ↓reduceIte,
    PcsKS.VH.startWithH, PcsKS.VH.squeezeWithH, readCommitment, hW, hT,
    Option.map_some, chainWith5, rootProofOf5, Option.getD_some, map_bind, bind_assoc, pure_bind,
    bind_map_left, map_pure, label_eq5 I]
  simp only [Chain.absorb, afterC5, commitWords5, Wire5.afterValues, Wire5.valueWords,
    Bridge.toB_toList, chal_eq5, word_eq5, halfWords_eq_scalars _ _ hW, halfWords_eq_scalars _ _ hT,
    RootProof5.pre, RootProof5.comW, RootProof5.comT, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc, List.ofFn_succ, List.ofFn_zero, List.foldl_cons,
    List.foldl_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rfl

end PcsKS5
