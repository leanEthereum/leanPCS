-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): v5z's prover (`formal/Statement5/PcsQuotient5/Prover.lean`, `proveWithPcs5`)
-- cut at `W`'s commitment and opening.
import ZK5End.StepWTHom

/-!
# v5z's prover cut at `W`'s commitment and opening

`proveWithPcs5_splitW`: the honest prover is, in any lawful monad, the index's commitment, `W`'s commitment,
**`midW`** (`α`, `T`'s commitment, `s`, the values, the reduction: `W`'s claim), `W`'s opening, then **`postW`**
(the index's and `T`'s openings). `midW` and `postW` take `T`'s commitment and opening as functions; changing
`T`'s handles by a map changes nothing (`midW_mapH`, `postW_mapH`), and both are parametric in the monad
(`midW_hom`, `postW_hom`).
-/

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5

set_option autoImplicit false

namespace V5z.StepWT

/-- **The prover's state at `W`'s claim**: the reduction's proof, the reduction (claims and commitments), `T`'s
handle. -/
structure MidW (Hd : Type) where
  proof : V5zCore.ReductionProof5
  red : Reduced
  tTree : Hd

/-- `T`'s handle changed by `f`. -/
def MidW.mapH {Hd Hd' : Type} (f : Hd → Hd') (s : MidW Hd) : MidW Hd' := ⟨s.proof, s.red, f s.tTree⟩

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **From `W`'s commitment to `W`'s claim** (`proveWithPcs5`'s middle): `α`, `T`'s commitment by `tCommit`, `s`,
the values, the reduction; `none` where the prover stops. -/
def midW {Hd : Type} (tCommit : Array K → m (Hd × Commitment)) (c : HalfCircuit) (stmt : Statement)
    (coins : RunCoins) (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    m (Option (MidW Hd)) := do
  let mv := c.cellVars
  let np := 2 ^ (mv - 1)
  let ch ← Chain.startWith F (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith F
  let hC := hCoeffs c cells α
  let (qC, ddC) := quotientRaw c stmt cells uC vC hC α
  let (suC, svC) := c.sigmaCoeffs
  let some dt := tableData np qC ddC hC (suC.getD (np - 1) 0 * svC.getD (np - 1) 0) | return none
  let (tTree, tCom) ← tCommit (MaskKer.embed mv dt coins)
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith F
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨wS, tS, vals, nextU, nextV⟩
  let some r ← reduceWith5 F c.logRows index stmt proof | return none
  return some ⟨proof, r, tTree⟩

/-- **After `W`'s opening** (`proveWithPcs5`'s end): the index's opening (WHIR), `T`'s by `tOpen`, the proof. -/
def postW {Hd : Type} (fuel : ℕ) (tOpen : Hd → Commitment → Claim → m (Option Compile.Proof))
    (indexTree : Tree) (sigmaHat : Array K) (index : Commitment) (st : MidW Hd) (oW : Option Compile.Proof) :
    m (Option Proof5) :=
  match oW with
  | none => pure none
  | some oW => do
    let some oσ ← proveClaimWith F fuel indexTree sigmaHat index st.red.claims.wiring | return none
    let some oT ← tOpen st.tTree st.red.commitments.table st.red.claims.copy | return none
    return some ⟨st.proof, ⟨oW, oσ, oT⟩⟩

end With

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- **The prover cut at `W`'s commitment and opening.** -/
theorem proveWithPcs5_splitW {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement)
    (cells₀ : Array K) (coins : RunCoins) :
    proveWithPcs5 F pcs fuel c stmt cells₀ coins = (do
      let (indexTree, index) ← commitmentWith F c.cellVars c.wiringTable5
      let cells := padCells c cells₀ coins
      let (uC, vC) := columnCoeffs c cells
      let (wTree, wCom) ← pcs.commit (c.cellVars + 2) (witnessTable5 uC vC coins)
      let some st ← midW F (pcs.commit (c.cellVars + 4)) c stmt coins index cells uC vC wCom | return none
      let oW ← pcs.openClaim wTree st.red.commitments.witness st.red.claims.witness
      postW F fuel pcs.openClaim indexTree c.wiringTable5 index st oW) := by
  unfold proveWithPcs5 midW postW
  simp only [bind_assoc]
  congr 1; funext ⟨indexTree, index⟩
  congr 1; funext ⟨wTree, wCom⟩
  simp only [bind_assoc]
  congr 1; funext ch
  congr 1; funext ⟨α, ch'⟩
  dsimp only
  simp only [Array.getD_eq_getD_getElem?]
  split
  · rename_i hdt
    simp only [hdt, bind_assoc]
    congr 1; funext ⟨tTree, tCom⟩
    simp only [bind_assoc]
    congr 1; funext ⟨s, ch''⟩
    simp only [bind_assoc]
    congr 1; funext r
    rcases r with _ | r
    · simp
    · simp only [pure_bind, bind_assoc]
      congr 1; funext oW
      rcases oW with _ | oW
      · simp
      · rfl
  · rename_i hnone
    rcases hdt : tableData _ _ _ _ _ with _ | dt
    · simp [hdt]
    · exact absurd hdt (hnone dt)

/-- **`T`'s handles changed by a map** in `midW`. -/
theorem midW_mapH {Hd Hd' : Type} (f : Hd → Hd') (tC : Array K → m (Hd × Commitment))
    (tC' : Array K → m (Hd' × Commitment)) (h : ∀ t, tC' t = (fun p ↦ (f p.1, p.2)) <$> tC t)
    (c : HalfCircuit) (stmt : Statement) (coins : RunCoins) (index : Commitment) (cells uC vC : Array K)
    (wCom : Commitment) :
    midW F tC' c stmt coins index cells uC vC wCom =
      Option.map (MidW.mapH f) <$> midW F tC c stmt coins index cells uC vC wCom := by
  unfold midW
  simp only [map_bind, h, bind_map_left]
  congr 1; funext ch
  congr 1; funext ⟨α, ch'⟩
  split
  · simp only [map_bind]
    congr 1; funext a
    congr 1; funext x
    congr 1; funext r
    rcases r with _ | r <;> simp [MidW.mapH]
  · simp

omit [LawfulMonad m] in
/-- **`T`'s handles changed by a map** in `postW`. -/
theorem postW_mapH {Hd Hd' : Type} (f : Hd → Hd') (fuel : ℕ)
    (tO : Hd → Commitment → Claim → m (Option Compile.Proof))
    (tO' : Hd' → Commitment → Claim → m (Option Compile.Proof)) (h : ∀ x c cl, tO' (f x) c cl = tO x c cl)
    (indexTree : Tree) (sigmaHat : Array K) (index : Commitment) (st : MidW Hd) (oW : Option Compile.Proof) :
    postW F fuel tO' indexTree sigmaHat index (st.mapH f) oW = postW F fuel tO indexTree sigmaHat index st oW := by
  unfold postW
  rcases oW with _ | oW
  · rfl
  · simp only [MidW.mapH, h]

end Lawful

section Hom

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MH m n)
  (F : KeccakState → m KeccakState)

theorem midW_hom {Hd : Type} (tC : Array K → m (Hd × Commitment)) (c : HalfCircuit) (stmt : Statement)
    (coins : RunCoins) (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    φ.app (midW F tC c stmt coins index cells uC vC wCom) =
      midW (fun x ↦ φ.app (F x)) (fun t ↦ φ.app (tC t)) c stmt coins index cells uC vC wCom := by
  unfold midW
  simp only [φ.app_bind, startWith_hom, squeezeWith_hom]
  congr 1; funext ch
  congr 1; funext ⟨α, ch'⟩
  split
  · simp only [φ.app_bind]
    congr 1; funext a
    simp only [φ.app_bind, squeezeWith_hom]
    congr 1; funext x
    simp only [φ.app_bind, reduceWith5_hom]
    congr 1; funext r
    rcases r with _ | r <;> simp only [φ.app_pure]
  · simp only [φ.app_pure]

theorem postW_hom {Hd : Type} (fuel : ℕ) (tO : Hd → Commitment → Claim → m (Option Compile.Proof))
    (indexTree : Tree) (sigmaHat : Array K) (index : Commitment) (st : MidW Hd) (oW : Option Compile.Proof) :
    φ.app (postW F fuel tO indexTree sigmaHat index st oW) =
      postW (fun x ↦ φ.app (F x)) fuel (fun h c cl ↦ φ.app (tO h c cl)) indexTree sigmaHat index st oW := by
  unfold postW
  rcases oW with _ | oW
  · simp only [φ.app_pure]
  · simp only [φ.app_bind, proveClaimWith_hom]
    congr 1; funext oσ
    rcases oσ with _ | oσ
    · simp only [φ.app_pure]
    · simp only [φ.app_bind]
      congr 1; funext oT
      rcases oT with _ | oT <;> simp only [φ.app_pure]

end Hom

end V5z.StepWT
