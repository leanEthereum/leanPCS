-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Inst.Parts
public import Pi1.Ids.Checks.Errors
public import Pi1.Sound.Link.Bound
import Pi1.Sound.Link.Shapes

/-!
# The rounds' bound from π1-rec4's identity model

**`Pieces deployment`**: what π1-rec4's PIOP is built from at a deployment (the Keccak-f block's terminal, the bus
model, the identities as polynomials, the identity model's bridges, the rounds' cut, the last link's bridges), with
its numbers (`nums`: the bus bound, the constraint vectors' length, the identities' degree, the relations' number,
`Z_bad`'s degree, the batch's pair rounds) fixed by the shape. **`roundsBound_of_pieces`**: with the code link's result
facts (`OutFacts`) at the reference shapes and the verifier's calls `Qv`, the rounds' bound (`RoundsBound`) holds
with the capacity-bad steps' term and the chain theorem's, at the lists `listsOf` (two words at
`C1`'s and `C2`'s rounds, the out-of-domain answer's sole candidate in each of two readings) and the counts
`errNum … j · 2^896` (`Pi1.Ids.piop_count`).
-/

@[expose] public section

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 Spec.Field Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Link Security.Pi1 Pi1.Ids Pi1.Piop LeanPcs.Field

/-- The identity model's numbers: the bus bound `N`, the constraint vectors' length, the identities' degree `d`,
the relations' number `n`, `Z_bad`'s degree, the batch's pair rounds. -/
structure Nums where
  N : ℕ
  ncv : ℕ
  d : ℕ
  n : ℕ
  degBad : ℕ
  np : ℕ

/-- **What π1-rec4's PIOP is built from** at a deployment, at the numbers `nums`. -/
structure Pieces (deployment : Deployment) (nums : Nums) where
  F : _root_.KeccakVm.KeccakFlockSpec
  hT : Pi1.Flock.Keccak.TerminalSpecK F
  inst : St4 → Lv42.Protocol.M3Instance
  stack : (s : St4) → Stk → LeanPcs.Protocol.Column (inst s).μ
  input : (s : St4) → (inst s).Stmt
  B : BusModelG inst stack input
  hN : B.N = nums.N
  hncv : B.ncv = nums.ncv
  P : St4 → Stk → List E → Done → Stk → List (Polynomial E)
  br : Bridges4 (depOf deployment) hT (rel4 deployment) B P nums.d nums.n nums.degBad nums.np
  hr : rounds deployment.shape = rec4Rounds 7 (depOf deployment).κ valuesCount nums.np
  hP : ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = 28 + (depOf deployment).κ → P s c1 ch (fd ++ [x]) c2 = P s c1 ch (fd ++ [y]) c2
  fb : FinalBridges (depOf deployment)

/-- π1's instance of the chain from its pieces. -/
noncomputable def Pieces.parts {deployment : Deployment} {nums : Nums} (pc : Pieces deployment nums)
    (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (hout : OutFacts deployment.shape) :
    Parts deployment :=
  partsOf deployment pc.hT pc.B pc.P pc.br pc.hr pc.hP pc.fb hd hval hout

/-- **The chain's choices**: two words under `C1`'s and `C2`'s commitments (`Chain.survOf_facts`), one elsewhere. -/
def listsOf (shape : Shape) (k : ℕ) : ℕ :=
  if k = 0 then 2 else if k = c2Round shape then 2 else 1

/-- **The chain's counts**: round `j`'s error numerator over the rate's other bits. -/
def countsOf' (shape : Shape) (nums : Nums) (j : ℕ) : ℕ :=
  errNum (kappa shape) nums.N nums.ncv nums.d nums.n nums.degBad nums.np j * 2 ^ 896

theorem listsOf_bound {deployment : Deployment} {nums : Nums} (pc : Pieces deployment nums)
    (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (hout : OutFacts deployment.shape) :
    Chain.ListBound (pc.parts hd hval hout).spec (listsOf deployment.shape) := by
  have hc2 := c2Round_ne_zero deployment.shape
  refine ⟨fun k ↦ ?_, fun k chunk sh cm h ↦ ?_⟩
  · unfold listsOf
    split_ifs <;> omega
  · change (shapesOf deployment.shape k).map (fun sh ↦ (sh, chunkCommitment _ k chunk)) = some (sh, cm) at h
    obtain ⟨sh', hsh, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    unfold shapesOf at hsh
    unfold listsOf
    split_ifs at hsh ⊢ <;> omega

/-- `C1`'s level-`0` list is at most `171`. -/
theorem listMax0_c1 {S : Shape} (hd : S ∈ shapes) : LeanPcs.listMax0 (c1Shape S) ≤ 171 := by
  rcases shape_cases hd with rfl | rfl
  · unfold c1Shape; rw [c1Vars_reference]; decide +kernel
  · unfold c1Shape; rw [c1Vars_bench8]; decide +kernel

/-- `C2`'s level-`0` list is at most `171`. -/
theorem listMax0_c2 {S : Shape} (hd : S ∈ shapes) : LeanPcs.listMax0 (c2Shape S) ≤ 171 := by
  rcases shape_cases hd with rfl | rfl
  · unfold c2Shape; rw [c2Vars_reference]; decide +kernel
  · unfold c2Shape; rw [c2Vars_bench8]; decide +kernel

/-- **The chain's shapes**: `C1`'s and `C2`'s, valid, of at most `171` candidates and `32` variables. -/
theorem shapes_bound {deployment : Deployment} {nums : Nums} (pc : Pieces deployment nums)
    (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (hout : OutFacts deployment.shape) :
    Chain.ShapesBound (pc.parts hd hval hout).spec 171 32 := by
  refine ⟨fun k hk chunk sh cm h ↦ ?_, fun sh hsh ↦ ?_⟩
  · change (shapesOf deployment.shape k).map (fun sh ↦ (sh, chunkCommitment _ k chunk)) = some (sh, cm) at h
    obtain ⟨sh', hsh, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, hsh⟩
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hsh
    change shapesOf deployment.shape k = some sh at hk
    unfold shapesOf at hk
    have h32 : ∀ {s : Spec.LeanPcs.Shape}, s.Valid → s.n ≤ 32 := fun h ↦ h.2.1
    split_ifs at hk <;> cases hk
    · exact ⟨c1Shape_valid hd, listMax0_c1 hd, h32 (c1Shape_valid hd)⟩
    · exact ⟨c2Shape_valid hd, listMax0_c2 hd, h32 (c2Shape_valid hd)⟩

/-- The chain's shapes are at most its rounds. -/
theorem shapes_length_le {deployment : Deployment} {nums : Nums} (pc : Pieces deployment nums)
    (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (hout : OutFacts deployment.shape) :
    (pc.parts hd hval hout).spec.shapes.length ≤ (rounds deployment.shape).length :=
  (List.length_filterMap_le _ _).trans (le_of_eq (by rw [List.length_range]; rfl))

theorem counts_bound {deployment : Deployment} {nums : Nums} (pc : Pieces deployment nums)
    (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (hout : OutFacts deployment.shape) :
    ∀ j < (pc.parts hd hval hout).rounds.length, ∀ s p mm, p.length = j →
      {a : PcsUse.Rate.RateAns | ¬ (pc.parts hd hval hout).R.pre s p mm ∧
        (pc.parts hd hval hout).R.post s p mm ((pc.parts hd hval hout).spec.chals j a)}.ncard ≤
        countsOf' deployment.shape nums j := by
  intro j hj s p mm hp
  have h := piop_count (depOf deployment) pc.hT pc.B pc.P pc.br pc.hr pc.hP j hj s p mm hp
  rw [pc.hN, pc.hncv] at h
  exact h

/-- **The rounds' bound from π1-rec4's pieces** at the reference shapes. -/
theorem roundsBound_of_pieces {Qv : ℕ} (hv : VerifierCost Qv) (nums : Shape → Nums)
    (pieces : ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
      Pieces deployment (nums deployment.shape))
    (hout : ∀ shape ∈ shapes, OutFacts shape) {err : ℕ → ℚ}
    (herr : ∀ shape ∈ shapes, ∀ Q, capTerm (2 ^ 40 + Q + Qv) + (Chain.chainBound (listsOf shape)
      (countsOf' shape (nums shape)) (rounds shape).length (2 ^ 40 + Q + Qv) +
        Chain.oodChainBound (rounds shape).length (rounds shape).length 171 32 (2 ^ 40 + Q + Qv)) ≤ err Q) :
    RoundsBound decode err :=
  roundsBound_of hv decode (fun d hd hval ↦ (pieces d hd hval).parts hd hval (hout _ hd)) (fun _ _ _ ↦ rfl)
    listsOf (fun s ↦ countsOf' s (nums s)) (fun _ hd hval ↦ listsOf_bound _ hd hval (hout _ hd)) 171 32
    (fun _ hd hval ↦ shapes_bound _ hd hval (hout _ hd)) (fun s ↦ (rounds s).length)
    (fun _ hd hval ↦ shapes_length_le _ hd hval (hout _ hd))
    (fun _ hd hval ↦ counts_bound _ hd hval (hout _ hd)) (fun s ↦ (rounds s).length) (fun _ _ _ ↦ rfl) herr

end Pi1.Sound.Inst

end
