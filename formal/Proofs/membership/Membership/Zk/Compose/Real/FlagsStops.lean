-- New here: the flags `ws`, `ts` (a stopped opening at a point that hides the data) are rare, in the random-oracle
-- model: environments that count the refusals of `W`'s and `T`'s openings.
module

public import Membership.Zk.Compose.Real.Stops
public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.Cost
public import Membership.Zk.Compose.End.Cost
public import Membership.Zk.Compose.EndClose.FreshSRun

/-!
# The flags `ws` and `ts` in the random-oracle model

The masked prover raises `ws` (`ts`) when `W`'s (`T`'s) stopped opening gives none at a point that hides the data.
Cut around that opening, the masked prover is an environment of leanPCS's one-opening game whose choices count the
refusals (`CountsRefusals`): its point is the opening's, and it decides `false` exactly at a refusal at a point that
hides the data (`countPoint`). `romFalse_le` (`romFalse_le_t`) bounds such a `false`.

* `envWs pre sel`: the first phase and the statement (`sel`), the index committed and the padding drawn, `W`'s data;
  from `W`'s commitment, `α`, `T`'s honest commitment, `s` and the claims (`cpW`), `W`'s point.
* `envTs pre sel`: as `envWs`, then `W`'s masks, its honest commitment, `α`, `T`'s data; from `T`'s commitment, `s`
  and the claims, `W`'s stopped opening and the index's opening (`cpT`), `T`'s point.
* Each counts the refusals (`envWs_counts`, `envTs_counts`), makes at most `N + 2^33` calls for a first phase of `N`
  (`envWs_callsAtMost`, `envTs_callsAtMost`), and says `false` rarely (`envWs_false_le`, `envTs_false_le`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (LSpec ZSpec RomCache RomSim plainBase runS callH callPi liftZ embedZ embedZ_pure embedZ_bind
  length_of_mem_support_draws)
open LeanPcs.Zk.Calls (blocks cost_bind cost_pure)
open Spec.Prover (grindTries)
open Spec.Keccak (KeccakState)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## A choice that counts the refusals -/

/-- **A point and the decision that counts the refusals**: none decides `true` whatever the opening; a point `p`
decides `false` exactly at no opening, `p` hiding the data. -/
def countPoint (L : ZkLayout) {n : Nat} :
    Option (Vector E n) → Vector E n × (Option Spec.Verifier.Compile.Proof → OracleComp ESpec Bool)
  | none => (default, fun _ ↦ pure true)
  | some p => (p, fun proof ↦ pure (!(L.hides p && proof.isNone)))

theorem countPoint_decides (L : ZkLayout) {n : Nat} (o : Option (Vector E n)) :
    RefusalDecides L (countPoint L o).1 (countPoint L o).2 := by
  rcases o with _ | p
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **A choice of no statement**: admitted, deciding `true` whatever the opening. -/
def constChoice (L : ZkLayout) (n logInvRate : Nat) : EnvChoice L :=
  ⟨n, logInvRate, default, fun _ ↦ pure (default, fun _ ↦ pure true)⟩

/-! ## The points, in any monad -/

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α)

/-- **`W`'s point from `W`'s commitment**: `α`, `T`'s data, its masks and its honest commitment, `s` and the claims;
none if `T` is refused at every attempt or the verifier gives no claims. -/
noncomputable def cpW (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns) (wCom : Commitment) :
    m (Option (Vector E wDataVars)) := do
  let (alpha, ch) ← alphaWith π statement (indexComOf index) wCom
  let data := tDataAt statement cols alpha
  let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
  match ← maskedCommitH tZkLayout H π (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks with
  | none => pure none
  | some tC => do
    let (_, r) ← claimsWith π statement (indexComOf index) wCom tC.commitment ch cols
    pure (r.map fun rc ↦ wPointOf rc.2.witness.point)

/-- **`T`'s point from `T`'s commitment**: `s` and the claims, `W`'s stopped opening and the index's opening; none if
the verifier gives no claims. -/
noncomputable def cpT (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    m (Option (Vector E tDataVars)) := do
  let (_, r) ← claimsWith π statement (indexComOf index) wC.commitment tCom ch cols
  match r with
  | none => pure none
  | some (cm, claims) => do
    let _ ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
    let _ ← indexOpenWith H π index (some (cm, claims))
    pure (some (tPointOf claims.copy.point))

end With

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)

include hpure hbind

/-- A monad morphism commutes with `cpW`. -/
theorem cpW_natural (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    φ (cpW H π lift statement index cols wCom) =
      cpW (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) statement index cols wCom := by
  unfold cpW
  simp only [hbind, alphaWith_natural φ hpure hbind]
  refine bind_congr fun a ↦ bind_congr fun tm ↦ ?_
  rw [maskedCommitH_natural (L := tZkLayout) φ hpure hbind H π]
  refine bind_congr fun c ↦ ?_
  rcases c with _ | tC
  · exact hpure _
  · simp only [hbind, hpure, claimsWith_natural φ hpure hbind]

/-- A monad morphism commutes with `cpT`. -/
theorem cpT_natural (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    φ (cpT H π statement index cols wC ch tCom) =
      cpT (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) statement index cols wC ch tCom := by
  unfold cpT
  simp only [hbind, claimsWith_natural φ hpure hbind]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨_, _ | ⟨cm, cl⟩⟩
  · exact hpure _
  · simp only [hbind, hpure, zkProveStopH_natural (L := wZkLayout) φ hpure hbind H π,
      indexOpenWith_natural φ hpure hbind]

end Natural

/-- **An environment's `cpW` is a computation of the transfer's oracles** in the game. -/
theorem embedE_cpW (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    embedE (cpW envOps.hash envOps.perm (fun c ↦ liftE c) statement index cols wCom) =
      embedZ (cpW callH callPi (fun c ↦ liftZ c) statement index cols wCom) := by
  rw [cpW_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm,
    cpW_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash, lazyOps_perm]
  congr 1
  funext α c
  rw [embedE_liftE', lazyOps_lift]

/-- **An environment's `cpT` is a computation of the transfer's oracles** in the game. -/
theorem embedE_cpT (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    embedE (cpT envOps.hash envOps.perm statement index cols wC ch tCom) =
      embedZ (cpT callH callPi statement index cols wC ch tCom) := by
  rw [cpT_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm,
    cpT_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash, lazyOps_perm]

/-- **A choice whose point is `countPoint` of a computation of the transfer's oracles counts the refusals.** -/
theorem counts_of_isZ {L : ZkLayout} {n logInvRate : Nat} (hv : L.Valid n logInvRate) (data : Vector K (L.dataLen n))
    (X : Commitment → OracleComp ESpec (Option (Vector E n)))
    (hX : ∀ com, ∃ Z : OracleComp ZSpec (Option (Vector E n)), embedE (X com) = embedZ Z) :
    CountsRefusals (⟨n, logInvRate, data, fun com ↦ countPoint L <$> X com⟩ : EnvChoice L) := by
  refine ⟨hv, fun com σ c y hy ↦ ?_⟩
  simp only [lazyOps_env, embedE_map] at hy
  obtain ⟨z, hz, rfl⟩ := mem_support_runS_map hy
  obtain ⟨Z, hZ⟩ := hX com
  rw [hZ] at hz
  exact ⟨countPoint_decides L _, runS_cache_le ⟨Z, rfl⟩ σ c z hz⟩

/-- **The choice of no statement counts the refusals.** -/
theorem constChoice_counts {L : ZkLayout} {n logInvRate : Nat} (hv : L.Valid n logInvRate) :
    CountsRefusals (constChoice L n logInvRate) := by
  refine ⟨hv, fun com σ c y hy ↦ ?_⟩
  simp only [constChoice, lazyOps_env, embedE_pure'] at hy
  rw [LeanPcs.Zk.runS_pure, support_pure] at hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨Or.inr rfl, le_rfl⟩

end Membership.Zk.Compose

end
