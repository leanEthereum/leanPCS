-- New here: `hybW1`'s masked prover with the flags of the runs where it parts from the deployed prover.
module

public import Membership.Zk.Compose.Real.Unif
public import Membership.Zk.Compose.Real.Hides

/-!
# The masked prover's flags

`hybW1`'s masked prover (`maskedG`) parts from the deployed one only at a reported run (`unifCoupling_at`). Where the
report is not one of `α ∈ alphaBad` or `t = 1`, the masked prover's own run shows it (`KFlags`):

* `w1`, `t1`: `W`'s or `T`'s first attempt is refused (`maskedCommitHF`, the masked prover then draws new masks);
* `sn`: the challenge `s` is in `sNear`;
* `ws`, `ts`: `W`'s or `T`'s stopped opening gives none at a point that hides the data.

`maskedFl` is the masked prover's run up to its openings, giving the flags; at a monad morphism it commutes
(`maskedFl_natural`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

/-! ## The first attempt -/

section First

variable {L : ZkLayout} {M : Type → Type} [Monad M] (H : List UInt8 → M Digest320) (π : KeccakState → M KeccakState)

variable (L) in
/-- **`maskedCommitH` and whether its first attempt is refused**: made, with an out-of-domain coordinate in `K`. -/
def maskedCommitHF {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) :
    List (Vector K (2 ^ (n + 2))) → M (Option (Committed ⟨n + 2, logInvRate⟩) × Bool)
  | [] => pure (none, false)
  | masks :: rest => do
    if n + 2 < Spec.LeanPcs.Zk.minVariables then return (none, false)
    let some committed ← LeanPcs.Prover.commitH H π ⟨n + 2, logInvRate⟩ (L.table data masks)
      | pure (none, false)
    let oodPoint ← oodPointWith π ⟨n + 2, logInvRate⟩ committed.commitment.root
    if oodPoint.all fun x ↦ !inK x then return (some committed, false)
    (fun r ↦ (r, true)) <$> maskedCommitH L H π logInvRate data rest

variable [LawfulMonad M]

/-- **The commitment of `maskedCommitHF` is `maskedCommitH`'s.** -/
theorem fst_maskedCommitHF {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) :
    ∀ ms : List (Vector K (2 ^ (n + 2))),
      Prod.fst <$> maskedCommitHF L H π logInvRate data ms = maskedCommitH L H π logInvRate data ms
  | [] => by simp [maskedCommitHF, maskedCommitH]
  | m :: rest => by
    simp only [maskedCommitHF, maskedCommitH]
    split
    · simp
    · simp only [map_bind]
      refine bind_congr fun c ↦ ?_
      rcases c with _ | c
      · simp
      · simp only [map_bind]
        refine bind_congr fun z ↦ ?_
        split <;> simp

end First

section Natural

variable {L : ZkLayout} {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with `maskedCommitHF`. -/
theorem maskedCommitHF_natural {k : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen k)) :
    ∀ ms : List (Vector K (2 ^ (k + 2))),
      φ (maskedCommitHF L H π logInvRate data ms) =
        maskedCommitHF L (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) logInvRate data ms
  | [] => hpure _
  | masks :: rest => by
    simp only [maskedCommitHF]
    split
    · exact hpure _
    · simp only [hbind, LeanPcs.Prover.commitH_natural φ hpure hbind]
      refine bind_congr fun c ↦ ?_
      rcases c with _ | committed
      · exact hpure _
      · simp only [hbind, LeanPcs.Natural.oodPointWith_natural φ hpure hbind]
        refine bind_congr fun z ↦ ?_
        split
        · exact hpure _
        · rw [map_eq_bind_pure_comp, hbind, maskedCommitH_natural φ hpure hbind]
          simp only [Function.comp_apply, hpure, bind_pure_comp]

end Natural

/-! ## The flags -/

/-- **The flags of a run of the masked prover**: `W`'s or `T`'s first attempt refused, `s ∈ sNear`, `W`'s or `T`'s
stopped opening none at a point that hides the data. -/
structure KFlags where
  w1 : Bool
  t1 : Bool
  sn : Bool
  ws : Bool
  ts : Bool

/-- Some flag is raised. -/
def KFlags.any (f : KFlags) : Bool := f.w1 || f.t1 || f.sn || f.ws || f.ts

/-- No flag. -/
def KFlags.none : KFlags := ⟨false, false, false, false, false⟩

section G

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α) (index : Index)

/-- **The masked prover's run after `T`'s commitment, with its flags**: `s` (`sn`), the verifier's claims, the
stopped openings of `W` and `T` (`ws`, `ts`) and the index's opening between them. -/
noncomputable def tailFl (statement : Statement) (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (cols : Columns) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩)
    (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) : m KFlags := do
  let (s, _) ← (ch.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).1,
    (rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).2, tC.commitment.oodValue]).sampleWith π
  let revealed := revealedAt index cols.uC cols.vC s
  (fun f ↦ { f with sn := decide (s ∈ sNear) || f.sn }) <$>
    match ← verifyWith π (indexComOfG index idx) statement (streamOf wC.commitment tC.commitment revealed)
      index.circuit.logRows with
    | none => pure KFlags.none
    | some (cm, claims) => do
      let wO ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
      let _ ← indexOpenG H π index idx (some (cm, claims))
      let tO ← zkProveStopH tZkLayout H π tC (tPointOf claims.copy.point) grindTries
      pure ⟨false, false, false, wHides (wPointOf claims.witness.point) && wO.isNone,
        wHides (tPointOf claims.copy.point) && tO.isNone⟩

/-- **The masked prover's run up to its openings, with its flags** (`maskedG`'s steps, the commitments with
`maskedCommitHF`, `s` drawn in sight). Each flag is raised where its event happens (`w1 || ·` and so on), whatever
follows. -/
noncomputable def maskedFl (statement : Statement) (cells : Array K) : m KFlags := do
  let (idx, cols) ← prefixG H π lift index cells
  let wMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  let (wres, w1) ← maskedCommitHF wZkLayout H π (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols) wMasks
  (fun f ↦ { f with w1 := w1 || f.w1 }) <$> match wres with
  | none => pure KFlags.none
  | some wC => do
    let (alpha, ch) ← alphaWith π statement (indexComOfG index idx) wC.commitment
    let data := tDataAtG index statement cols alpha
    let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
    let (tres, t1) ← maskedCommitHF tZkLayout H π (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks
    (fun f ↦ { f with t1 := t1 || f.t1 }) <$> match tres with
    | none => pure KFlags.none
    | some tC => do
      let (s, _) ← (ch.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).1,
        (rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).2, tC.commitment.oodValue]).sampleWith π
      let revealed := revealedAt index cols.uC cols.vC s
      (fun f ↦ { f with sn := decide (s ∈ sNear) || f.sn }) <$>
        match ← verifyWith π (indexComOfG index idx) statement (streamOf wC.commitment tC.commitment revealed)
          index.circuit.logRows with
        | none => pure KFlags.none
        | some (cm, claims) => do
          let wO ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
          let _ ← indexOpenG H π index idx (some (cm, claims))
          let tO ← zkProveStopH tZkLayout H π tC (tPointOf claims.copy.point) grindTries
          pure ⟨false, false, false, wHides (wPointOf claims.witness.point) && wO.isNone,
            wHides (tPointOf claims.copy.point) && tO.isNone⟩

end G

end Membership.Zk.Compose

end
