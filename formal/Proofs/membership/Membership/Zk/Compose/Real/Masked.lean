-- New here: `W`'s environment's prover (hybrid `hybW1`) in any monad, and `hybW1` as a game of the transfer's oracles.
module

public import Membership.Zk.Compose.Real.Transfer

/-!
# The masked prover of `hybW1`, in any monad

`hybW1` (`romWorldE (envWWith start)`) proves the first phase's statement with `W` and `T` committed in their masked
layouts (`maskedCommitH`, retrying a refused attempt) and opened by the stopped openings (`zkProveStopH`). Written
over a tree hash `H`, a permutation `π` and a lift of the model's computations (`maskedProverWith`), it is:

* in the game (`H`, `π`, coins the game's), the prover of `hybW1` (`realGameE_envWWith`): `hybW1With start` is the
  first phase, `maskedProverWith`, then `false` if a commitment is refused (`none`) or the decision on its proof;
* in the transfer's oracles (`maskedZ`), what the game runs (`embedZ_maskedZ`);
* in the random-permutation model at SHAKE256-320 over `π` (`maskedRpm`), the same (`toOracleComp_maskedRpm`).
-/

@[expose] public section

open Security

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (ZSpec askZ callH callPi chain embedZ embedZ_bind embedZ_pure liftZ toModel)
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α)

/-- `prefixE` in any monad. -/
def prefixWith (witness : Witness) : m (Option (Prover.Committed indexShapeD) × Columns) := do
  let index ← Prover.commitH H π indexShapeD (toWords (deployedIndex ()).vars (deployedIndex ()).table)
  let padding ← lift (Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount)
  return (index, columnsFrom witness padding.toArray)

/-- `alphaE` in any monad. -/
def alphaWith (statement : Statement) (indexCom wCom : Commitment) : m (E × Chain) := do
  let chain ← Chain.initWith π (label indexCom statement)
  (chain.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes wCom.root)).1, (rootHalves (Spec.LeanPcs.digestBytes
    wCom.root)).2,
    wCom.oodValue]).sampleWith π

/-- `claimsE` in any monad. -/
def claimsWith (statement : Statement) (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    m (List E × Option (Commitments × Claims)) := do
  let (s, _) ← (chain.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes tCom.root)).1, (rootHalves
    (Spec.LeanPcs.digestBytes tCom.root)).2,
    tCom.oodValue]).sampleWith π
  let revealed := revealedAt (deployedIndex ()) cols.uC cols.vC s
  let r ← verifyWith π indexCom statement (streamOf wCom tCom revealed) (deployedIndex ()).circuit.logRows
  return (revealed, r)

/-- `indexOpenE` in any monad. -/
def indexOpenWith (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    m (Option Spec.Bytes) :=
  match index, r with
  | some idx, some (_, claims) => Prover.proveH H π idx (toPoint _ claims.wiring.point) grindTries
  | _, _ => pure none

/-- **`hybW1`'s prover** in any monad: the index, the padding and the columns; `W` in its masked layout; `α`; `T` in
its; `s`, the revealed values and the claims; the stopped openings of `W`, the index's opening, `T`'s. `none` if a
masked commitment is refused at every attempt (after `W`'s opening at the default point, if `T` is refused),
otherwise the proof made (`proofOfAll`). -/
noncomputable def maskedProverWith (statement : Statement) (witness : Witness) : m (Option (Option Proof)) := do
  let (index, cols) ← prefixWith H π lift witness
  let wMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  match ← @maskedCommitH wZkLayout _ _ H π wDataVars Spec.Frame.logInvRate (wDataOf cols) wMasks with
  | none => pure none
  | some wC =>
    let (alpha, ch) ← alphaWith π statement (indexComOf index) wC.commitment
    let data := tDataAt statement cols alpha
    let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
    match ← @maskedCommitH tZkLayout _ _ H π tDataVars Spec.Frame.logInvRate (tWordsOf data) tMasks with
    | none =>
      let _ ← @zkProveStopH wZkLayout _ _ H π _ _ wC default grindTries
      pure none
    | some tC =>
      let (revealed, r) ← claimsWith π statement (indexComOf index) wC.commitment tC.commitment ch cols
      let wO ← @zkProveStopH wZkLayout _ _ H π _ _ wC
        (match r with
          | some (_, claims) => wPointOf claims.witness.point
          | none => default) grindTries
      let iO ← indexOpenWith H π index r
      let tO ← @zkProveStopH tZkLayout _ _ H π _ _ tC
        (match r with
          | some (_, claims) => tPointOf claims.copy.point
          | none => default) grindTries
      pure (some (proofOfAll index data wC.commitment tC.commitment revealed r wO iO tO))

end With

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)

include hpure hbind

theorem prefixWith_natural (witness : Witness) :
    φ (prefixWith H π lift witness) =
      prefixWith (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) witness := by
  simp only [prefixWith, hbind, hpure, LeanPcs.Prover.commitH_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- `alphaWith` commutes with a monad morphism applied to the permutation. -/
theorem alphaWith_natural (statement : Statement) (indexCom wCom : Commitment) :
    φ (alphaWith π statement indexCom wCom) = alphaWith (fun x ↦ φ (π x)) statement indexCom wCom := by
  simp only [alphaWith, hbind, Membership.Completeness.initWith_natural φ hpure hbind,
    Membership.Completeness.sampleWith_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem claimsWith_natural (statement : Statement) (indexCom wCom tCom : Commitment) (chain : Chain)
    (cols : Columns) :
    φ (claimsWith π statement indexCom wCom tCom chain cols) =
      claimsWith (fun x ↦ φ (π x)) statement indexCom wCom tCom chain cols := by
  simp only [claimsWith, hbind, hpure, Membership.Completeness.sampleWith_natural φ hpure hbind,
    Membership.Completeness.verifyWith_natural φ hpure hbind]

theorem indexOpenWith_natural (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    φ (indexOpenWith H π index r) = indexOpenWith (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) index r := by
  unfold indexOpenWith
  split
  · exact LeanPcs.Prover.proveH_natural φ hpure hbind _ _ _ _ _
  · exact hpure _

/-- **A monad morphism commutes with `hybW1`'s prover.** -/
theorem maskedProverWith_natural (statement : Statement) (witness : Witness) :
    φ (maskedProverWith H π lift statement witness) =
      maskedProverWith (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) statement witness := by
  have hW : ∀ data masks, φ (@maskedCommitH wZkLayout _ _ H π wDataVars Spec.Frame.logInvRate data masks) =
      @maskedCommitH wZkLayout _ _ (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) wDataVars Spec.Frame.logInvRate data
        masks :=
    fun data masks ↦ @maskedCommitH_natural wZkLayout _ _ _ _ _ _ φ hpure hbind H π _ _ data masks
  have hT : ∀ data masks, φ (@maskedCommitH tZkLayout _ _ H π tDataVars Spec.Frame.logInvRate data masks) =
      @maskedCommitH tZkLayout _ _ (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) tDataVars Spec.Frame.logInvRate data
        masks :=
    fun data masks ↦ @maskedCommitH_natural tZkLayout _ _ _ _ _ _ φ hpure hbind H π _ _ data masks
  have hWo : ∀ (c : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) p,
      φ (@zkProveStopH wZkLayout _ _ H π _ _ c p grindTries) =
        @zkProveStopH wZkLayout _ _ (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) _ _ c p grindTries :=
    fun c p ↦ @zkProveStopH_natural wZkLayout _ _ _ _ _ _ φ hpure hbind H π _ _ c p _
  have hTo : ∀ (c : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) p,
      φ (@zkProveStopH tZkLayout _ _ H π _ _ c p grindTries) =
        @zkProveStopH tZkLayout _ _ (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) _ _ c p grindTries :=
    fun c p ↦ @zkProveStopH_natural tZkLayout _ _ _ _ _ _ φ hpure hbind H π _ _ c p _
  unfold maskedProverWith
  simp only [hbind, prefixWith_natural φ hpure hbind, hW]
  refine bind_congr fun x ↦ bind_congr fun wm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | wC
  · exact hpure _
  simp only [hbind, alphaWith_natural φ hpure hbind, hT]
  refine bind_congr fun a ↦ bind_congr fun tm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | tC
  · simp only [hbind, hpure, hWo]
  simp only [hbind, hpure, claimsWith_natural φ hpure hbind, hWo, hTo, indexOpenWith_natural φ hpure hbind]

end Natural

/-- `false` where no proof is made (`none`), the decision on the proof otherwise. -/
def orFalse {m : Type → Type} [Monad m] (d : Option Proof → m Bool) : Option (Option Proof) → m Bool
  | none => pure false
  | some p => d p

/-- `orFalse` of the decision that is always `false` is always `false`. -/
theorem orFalse_false {m : Type → Type} [Monad m] : orFalse (m := m) (fun _ ↦ pure false) = fun _ ↦ pure false := by
  funext r
  rcases r with _ | p <;> rfl

/-! ## In the game, the transfer's oracles and the model -/

/-- **`hybW1`'s prover in the transfer's oracles.** -/
noncomputable def maskedZ (statement : Statement) (witness : Witness) : OracleComp ZSpec (Option (Option Proof)) :=
  maskedProverWith callH callPi liftZ statement witness

/-- **`hybW1`'s prover in the random-permutation model**, SHAKE256-320 the sponge over `π`. -/
noncomputable def maskedRpm (statement : Statement) (witness : Witness) : Rpm.Comp (Option (Option Proof)) :=
  maskedProverWith (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c) statement
    witness

/-- In the game, the transfer's prover is the game's. -/
theorem embedZ_maskedZ (statement : Statement) (witness : Witness) :
    embedZ (maskedZ statement witness) =
      maskedProverWith lazyOps.hash lazyOps.perm lazyOps.lift statement witness := by
  have _ : ZkLayout := wZkLayout
  rw [maskedZ, maskedProverWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash, lazyOps_perm]
  congr 1
  funext α c
  exact (lazyOps_lift c).symm

/-- In an environment's oracles, the prover is the game's. -/
theorem embedE_maskedProverWith (statement : Statement) (witness : Witness) :
    embedE (maskedProverWith envOps.hash envOps.perm (fun c ↦ liftE c) statement witness) =
      maskedProverWith lazyOps.hash lazyOps.perm lazyOps.lift statement witness := by
  rw [maskedProverWith_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash,
    embedE_envOps_perm]
  congr 1
  funext α c
  exact embedE_liftE' c

/-- **The model's prover, read in VCVio, is the transfer's with SHAKE256-320 the sponge.** -/
theorem toOracleComp_maskedRpm (statement : Statement) (witness : Witness) :
    Rpm.toOracleComp (maskedRpm statement witness) = simulateQ toModel (maskedZ statement witness) := by
  rw [maskedRpm, maskedZ, maskedProverWith_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    maskedProverWith_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _)]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ simulateQ toModel (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ Rpm.toOracleComp c := by
    funext α c
    rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec)
      (n := OracleComp Common.RandomPermutationOracles) (fun x ↦ simulateQ toModel x)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), Rpm.toOracleComp]
    congr 1
    funext q
    rcases q with n | x | y <;> simp [askZ, toModel, Rpm.askOracle]
  have hH : (fun x ↦ simulateQ toModel (callH x)) = Spec.LeanPcs.shake256_320With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  have hS : (fun x ↦ Rpm.toOracleComp (Spec.LeanPcs.shake256_320With Rpm.queryPermutation x)) =
      Spec.LeanPcs.shake256_320With Common.queryPermutation := by
    funext x
    rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl)
      Rpm.toOracleComp_bind]
    simp only [Rpm.toOracleComp_queryPermutation]
  rw [hL, hH, hF, hS]
  simp only [Rpm.toOracleComp_queryPermutation]

theorem embedE_prefixE (witness : Witness) :
    embedE (prefixE witness) = prefixWith lazyOps.hash lazyOps.perm lazyOps.lift witness := by
  show embedE (prefixWith envOps.hash envOps.perm (fun c ↦ liftE c) witness) = _
  rw [prefixWith_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm]
  congr 1
  funext α c
  exact embedE_liftE' c

theorem embedE_alphaE (statement : Statement) (indexCom wCom : Commitment) :
    embedE (alphaE statement indexCom wCom) = alphaWith lazyOps.perm statement indexCom wCom := by
  show embedE (alphaWith envOps.perm statement indexCom wCom) = _
  rw [alphaWith_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_perm]

theorem embedE_claimsE (statement : Statement) (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    embedE (claimsE statement indexCom wCom tCom chain cols) =
      claimsWith lazyOps.perm statement indexCom wCom tCom chain cols := by
  show embedE (claimsWith envOps.perm statement indexCom wCom tCom chain cols) = _
  rw [claimsWith_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_perm]

theorem embedE_indexOpenE (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    embedE (indexOpenE index r) = indexOpenWith lazyOps.hash lazyOps.perm index r := by
  show embedE (indexOpenWith envOps.hash envOps.perm index r) = _
  rw [indexOpenWith_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm]

/-- **`hybW1`'s game is the first phase, the masked prover, and `false` or the decision.** -/
theorem realGameE_envWWith (start : OracleComp ESpec Start) :
    @realGameE wZkLayout (envWWith start) =
      embedE start >>= fun s ↦ maskedProverWith lazyOps.hash lazyOps.perm lazyOps.lift s.1 s.2.1 >>=
        orFalse fun p ↦ embedE (s.2.2 p) := by
  have _ : ZkLayout := wZkLayout
  have hv : @ZkLayout.Valid wZkLayout wDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [realGameE, lazyOps_env, envWWith, maskedProverWith, prefixWith, embedE_bind', embedE_pure',
    bind_assoc, pure_bind, embedE_liftE', hv, ↓reduceIte, embedE_prefixE, embedE_alphaE, embedE_maskedCommitH]
  refine bind_congr fun s ↦ bind_congr fun i ↦ bind_congr fun pad ↦ bind_congr fun wm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | wC
  · simp only [pure_bind, orFalse]
  simp only [bind_assoc]
  refine bind_congr fun a ↦ bind_congr fun tm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | tC
  · simp only [embedE_pure', pure_bind, bind_assoc, orFalse]
  simp only [embedE_bind', embedE_pure', bind_assoc, pure_bind, embedE_claimsE, embedE_indexOpenE,
    embedE_zkProveStopH]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨rev, _ | ⟨cm, cl⟩⟩ <;> rfl

end Membership.Zk.Compose

end
