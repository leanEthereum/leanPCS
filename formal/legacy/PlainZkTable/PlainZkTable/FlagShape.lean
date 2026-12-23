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

set_option linter.concreteInstances false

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

/-- A tree's root does not read its word. -/
theorem root_word (ht : ℕ) (w w' : Word) (lv : Array (Array Digest)) :
    (⟨ht, w, lv⟩ : Tree).root = (⟨ht, w', lv⟩ : Tree).root := rfl

theorem oodPointWithH_shape' (n : ℕ) (r₁ r₂ : Digest) (h : r₁ = r₂) :
    ShapeEq Eq (oodPointWithH Hf n r₁) (oodPointWithH Hf n r₂) := by
  subst h
  exact oodPointWithH_shape n r₁

theorem levelsWithHash_shape (k : ℕ) (arr : Array Digest) :
    ShapeEq Eq (levelsWithHash Hf k arr) (levelsWithHash Hf k arr) := by
  rw [← LeanVM.Prover.levelsM_eq_withHash]
  exact levelsM_shape k arr

/-- Traced runs of one shape. -/
theorem runFromTH_shape {γ γ' α β : Type} (e : Bool) (fuel : ℕ) (P₁ : Prog γ) (P₂ : Prog γ')
    (S₁ : Option (Script α)) (S₂ : Option (Script β)) (sp₁ sp₂ : Sponge) (cs₁ cs₂ : List Tree)
    (hT : TS P₁ P₂) (hS : SSo e S₁ S₂) (hsp : SpRel sp₁ sp₂) (hcs : cs₁.length = cs₂.length) :
    ShapeEq (fun a b ↦ a.1.isNone = b.1.isNone ∧ a.2 = b.2) (runFromTH Hf fpop fuel P₁ S₁ sp₁ cs₁)
      (runFromTH Hf fpop fuel P₂ S₂ sp₂ cs₂) := by
  intro s₁ s₂ hs
  rw [runFromTH_run_feed, runFromTH_run_feed]
  obtain ⟨h1, h2, h4, h3⟩ := runFrom_shape fuel e P₁ P₂ S₁ S₂ sp₁ sp₂ cs₁ cs₂ s₁ s₂ hT hS hsp hcs hs
  exact ⟨⟨h2, h3⟩, h1, h4⟩

/-- **The honest prover's moves on a feed do not depend on the table**: from one feed, the same feed left, as many
calls, a proof or none together, the same out-of-domain points and the same path. -/
theorem postA_shape (p : Fin L.dv → E) (t₁ t₂ : Table L.n) (arr : Array Digest) :
    ShapeEq (fun a b : OpenOut × List E × List E × List TEv ↦
        a.1.2.isNone = b.1.2.isNone ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2)
      (postA Hf fpop L p t₁ arr) (postA Hf fpop L p t₂ arr) := by
  unfold postA
  refine ShapeEq.bind' (levelsWithHash_shape _ arr) fun l l' hl ↦ ?_
  subst hl
  refine ShapeEq.bind' (oodPointWithH_shape' _ _ _ (root_word _ _ _ _)) fun z z' hz ↦ ?_
  subst hz
  refine ShapeEq.bind' (pcsSpongeWithH_shape _ _ _ _ (root_word _ _ _ _) rfl) fun a b hab ↦ ?_
  subst hab
  refine ShapeEq.bind' (absorb_shape ⟨rfl, rfl⟩ _ _ _) fun c d hcd ↦ ?_
  refine ShapeEq.bind' (absorb_shape hcd _ _ _) fun e f hef ↦ ?_
  refine ShapeEq.bind' (oodPointWithH_shape' _ _ _ (root_word _ _ _ _)) fun y y' hy ↦ ?_
  subst hy
  refine ShapeEq.bind' (runFromTH_shape false _ _ _ _ _ _ _ _ _ (ts_pcsOpening _ _ _ _ _ _ _)
    (ss_pcsOpeningScript _ _ _ _ _ _ _ _ _) hef (by simp)) fun r r' hr ↦ ?_
  exact ShapeEq.pure' ⟨by simp only [Option.isNone_map]; exact hr.1, rfl, rfl, hr.2⟩
/-! ## The run in two parts -/

/-- The tree of the table over leaf levels. -/
def treeA (t : Table L.n) (lv : Array (Array Digest)) : Tree :=
  ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, lv⟩

/-- The commitment. -/
def comA (t : Table L.n) (lv : Array (Array Digest)) (z : List E) : Commitment :=
  ⟨(treeA L t lv).root, tableEval t.toArray z⟩

/-- The claim. -/
def claimA (p : Fin L.dv → E) (t : Table L.n) : Claim :=
  ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩

/-- The first part, before the table: the levels and the out-of-domain point. -/
def pre0 (arr : Array Digest) (s : FS) : Array (Array Digest) × List E × FS :=
  let r0 := (levelsWithHash Hf (L.n - laneFold + logInvRate) arr).run s
  let r1 := (oodPointWithH Hf L.n (⟨L.n - laneFold + logInvRate, fun _ ↦ [], r0.1.toArray⟩ : Tree).root).run r0.2
  (r0.1.toArray, r1.1, r1.2)

/-- The second part, from the commitment and the claim: the opening's sponge and out-of-domain point. -/
def pre1 (σ : FS) (com : Commitment) (claim : Claim) : List E × Sponge × FS :=
  let r2 := (pcsSpongeWithH Hf fpop com claim).run σ
  let r3 := (Compile.absorb fpop r2.1 (digestScalars com.root).1 dsObserve).run r2.2
  let r4 := (Compile.absorb fpop r3.1 (digestScalars com.root).2 dsObserve).run r3.2
  let r5 := (oodPointWithH Hf claim.point.length com.root).run r4.2
  (r5.1, r4.1, r5.2)

/-- **The run in parts**: what precedes the opening reads the table only through the commitment and the claim. -/
theorem postA_run' (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) (s : FS) :
    (postA Hf fpop L p t arr).run s =
      let q := pre0 L arr s
      let com := comA L t q.1 q.2.1
      let cl := claimA L p t
      let u := pre1 q.2.2 com cl
      let r6 := (runFromTH Hf fpop nonceFuel (verifyStackedOpening cl.point.length logInvRate
        (pcsStackClaims u.1 com cl)) (some (pcsOpeningScript cl.point.length t.toArray u.1 com cl))
        u.2.1 [treeA L t q.1]).run u.2.2
      (((com, r6.1.1.map fun v ↦ ⟨(digestScalars com.root).1 :: (digestScalars com.root).2 :: v.1, v.2⟩),
        q.2.1, u.1, r6.1.2), r6.2) := rfl

end

end V5zCore.PlainZkTable
