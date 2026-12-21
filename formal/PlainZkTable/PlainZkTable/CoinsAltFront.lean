-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltCore
import Zk5FS.OpeningAltCost

/-!
# `coinsC` cut at the Merkle trees' top calls

`coinPrefixC` is: level 0's lower levels (a step), its top call, then **`midC`** (the out-of-domain point, the
claim's sponge, `λ`, the lane rounds, level 1's leaves and lower levels), level 1's top call, then **`postC`** (the
root's halves absorbed, `tailC`). `coinPrefixC_eq` states it.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-- What `midC` hands on: the out-of-domain point, `λ`'s sample, the lane rounds' result, level 1's lower levels. -/
abbrev MidOut : Type :=
  List E × (E × Sponge × Option (Script Unit)) × (List E × Sponge × Option (Script Unit)) ×
    (List (Array Digest) × Array Digest)

/-- Level 0's tree from its lower levels and its root's top answer. -/
def tree0 (n : ℕ) (t : Array K) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) : Tree :=
  ⟨n - 6 + 1, stackWordFast n 1 t, (r0.1 ++ [r0.2, #[PcsQuotient.EndToEnd.digestOf yT]]).toArray⟩

/-- **The middle**: from level 0's top answer to level 1's lower levels. -/
def midC (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    CProg A MidOut :=
  (oodC n (tree0 n t r0 yT).root (List.range n)).bind fun zo ↦
  (ofF (Zk5FS.spongeF ⟨(tree0 n t r0 yT).root, tableEval t zo⟩ ⟨point, tableEval t point⟩)).bind fun sp ↦
  absorbC sp (digestScalars (tree0 n t r0 yT).root).1 dsObserve fun sp ↦
  absorbC sp (digestScalars (tree0 n t r0 yT).root).2 dsObserve fun sp ↦
  (sampleC true sp (some (pcsOpeningScript n t zo ⟨(tree0 n t r0 yT).root, tableEval t zo⟩
      ⟨point, tableEval t point⟩))).bind fun r1 ↦
  (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦
  (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦
  .step (leafDigestsM edgePerm (n - 7 + 1) (Script.wordOf r3.2.2)) fun leaves₁ ↦
  .step (Coins.lowM edgePerm (n - 7) leaves₁) fun r₁ ↦
  .ret (zo, r1, r3, r₁)

/-- Level 1's tree from its lower levels and its root's top answer. -/
def tree1 (n : ℕ) (o : MidOut) (y₁ : KeccakState) : Tree :=
  ⟨n - 7 + 1, Script.wordOf o.2.2.1.2.2, (o.2.2.2.1 ++ [o.2.2.2.2, #[PcsQuotient.EndToEnd.digestOf y₁]]).toArray⟩

/-- **The end**: level 1's root absorbed, then the tail. -/
def postC (n : ℕ) (o : MidOut) (y₁ : KeccakState) : CProg A (List E × Coins.CoinTail) :=
  absorbC o.2.2.1.2.1 (digestScalars (tree1 n o y₁).root).1 dsObserve fun sp ↦
  absorbC sp (digestScalars (tree1 n o y₁).root).2 dsObserve fun sp ↦
  tailC n sp (Script.afterCommit o.2.2.1.2.2) o.1 o.2.1.1 o.2.2.1.1

theorem absorbC_bind (sp : Sponge) (x : E) (tag : ℕ) (k : Sponge → CProg A α) (g : α → CProg A β) :
    (absorbC sp x tag k).bind g = absorbC sp x tag fun sp' ↦ (k sp').bind g := by
  unfold absorbC; split_ifs <;> rfl

/-- **`coinPrefixC` cut at the two top calls.** -/
theorem coinPrefixC_eq (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) :
    coinPrefixC (A := A) n t point dg =
      .step (Coins.lowM edgePerm (n - 6) dg) fun r0 ↦ .qn (topIn r0.2) fun yT ↦
        (midC n t point r0 yT).bind fun o ↦ .qn (topIn o.2.2.2.2) fun y₁ ↦ postC n o y₁ := by
  unfold coinPrefixC midC postC tree0 tree1
  simp only [cbind_assoc, absorbC_bind, CProg.bind]

end

end V5zCore.PlainZkTable.CoinsAlt
