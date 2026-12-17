-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the honest prover's moves on a feed do not depend on the table).
import PlainZkTable.FlagPost
import WhirView.PrefixWhirShape

/-!
# The honest prover's moves on a feed do not depend on the table

On one feed, the honest prover (with its path, `postA` over the feed) of any two tables leaves the same feed, makes
as many calls, computes the same out-of-domain points, has a proof or none together and has **the same path**
(`postA_shape`): its answers are the feed's whatever it asks, and its program and script have one shape for every
table (`ts_pcsOpening`, `ss_pcsOpeningScript`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open PcsQuotient E2ECompleteness.Pcs WhirView
open LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

noncomputable section

/-! ## Runs on the feed -/

/-- Keccak-256 over the feed. -/
abbrev Hf : Bytes → FM Digest := KeccakHash.keccak256With fpop

/-- A traced run on the feed: its proof and feed as `runFrom`'s, its path `traceF`. -/
theorem runFromTH_run_feed {α β : Type} (fuel : ℕ) (P : Prog α) (S : Option (Script β)) (sp : Sponge)
    (cs : List Tree) (s : FS) :
    (runFromTH Hf fpop fuel P S sp cs).run s =
      ((((runFrom fpop fuel P S sp cs).run s).1, traceF fuel P S sp cs s), ((runFrom fpop fuel P S sp cs).run s).2) := by
  have h := congrArg (fun x ↦ x.run s) (fst_runFromTH Hf fpop fuel P S sp cs)
  simp only [StateT.run_map, ← LeanVM.Prover.runFrom_eq_withHash] at h
  rw [← snd_runFromTH_feed fuel P S sp cs s, ← h]
  rfl

variable (L : Layout)

/-- **The honest prover with its path on the feed**, step by step. -/
theorem postA_run (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) (s : FS) :
    (postA Hf fpop L p t arr).run s =
      let r0 := (levelsWithHash Hf (L.n - laneFold + logInvRate) arr).run s
      let tree : Tree := ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, r0.1.toArray⟩
      let r1 := (oodPointWithH Hf L.n tree.root).run r0.2
      let com : Commitment := ⟨tree.root, tableEval t.toArray r1.1⟩
      let claim : Claim := ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩
      let r2 := (pcsSpongeWithH Hf fpop com claim).run r1.2
      let r3 := (Compile.absorb fpop r2.1 (digestScalars tree.root).1 dsObserve).run r2.2
      let r4 := (Compile.absorb fpop r3.1 (digestScalars tree.root).2 dsObserve).run r3.2
      let r5 := (oodPointWithH Hf claim.point.length com.root).run r4.2
      let r6 := (runFromTH Hf fpop nonceFuel (verifyStackedOpening claim.point.length logInvRate
        (pcsStackClaims r5.1 com claim)) (some (pcsOpeningScript claim.point.length t.toArray r5.1 com claim))
        r4.1 [tree]).run r5.2
      (((com, r6.1.1.map fun u ↦ ⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: u.1, u.2⟩),
        r1.1, r5.1, r6.1.2), r6.2) := rfl

/-! ## The pieces' shapes -/

theorem length_elementBytes (x y : E) : (elementBytes x).length = (elementBytes y).length := by
  simp [elementBytes, Transcript.beBytes, wordBytes]

theorem oodPointWithH_shape (n : ℕ) (root : Digest) :
    ShapeEq Eq (oodPointWithH Hf n root) (oodPointWithH Hf n root) := by
  unfold oodPointWithH
  refine ShapeEq.listMapM _ _ (List.forall₂_same.2 fun j _ ↦ ?_)
  exact ShapeEq.bind' (keccak256With_shape _ _ rfl) fun a b hab ↦ by subst hab; exact ShapeEq.pure' rfl

theorem pcsSpongeWithH_shape (c₁ c₂ : Commitment) (claim₁ claim₂ : Claim) (hr : c₁.root = c₂.root)
    (hp : claim₁.point = claim₂.point) :
    ShapeEq Eq (pcsSpongeWithH Hf fpop c₁ claim₁) (pcsSpongeWithH Hf fpop c₂ claim₂) := by
  unfold pcsSpongeWithH
  refine ShapeEq.bind' (keccak256With_shape _ _ ?_) fun a b _ ↦
    ShapeEq.bind' (ShapeEq.fpop' _ _) fun u v huv ↦ by subst huv; exact ShapeEq.pure' rfl
  simp only [pcsClaimBytes, List.length_append, hr, hp, length_elementBytes c₁.ood c₂.ood,
    length_elementBytes claim₁.value claim₂.value, List.length_cons]

end

end V5zCore.PlainZkTable
