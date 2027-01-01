module

public import LeanPCS.Security.Middle.Protocol
public import LeanPCS.Security.Recursion
public import LeanPCS.Spec.Pi2.Prover

/-! # π2 on M: the frame, and M's stream by straight-line extraction -/

@[expose] public section

namespace LeanPCS.Security.Middle

open Spec Spec.LeanIsa

/-- The compiler outputs for the recording of M at F's root. -/
structure Compiled where
  /-- π2's witness plan of the compiled circuit. -/
  plan : Spec.Pi2.Plan
  /-- Where π2's witness holds each byte of M's stream. -/
  cells : List Spec.Pi2.StreamCell

/-- M as deployed, with the address of π2's PIOP contract on M and π2's compiler of M's recording. -/
structure Deployment extends Protocol where
  /-- The address of π2's PIOP contract on M. -/
  address : Vector UInt8 20
  /-- The address has a nonzero byte. -/
  nonzero : address.toList.any (· != 0) = true
  /-- π2's compiler of M's recording, at a fold, the root of `F` and M's IV. -/
  compile : Spec.Pi2.Fold → Root → Bytes → Compiled
  /-- The WHIR rate exponent of the honest stock prover, the base-2 logarithm of the inverse rate. -/
  rate : Nat

/-- The key of the PIOP contract, its address then 12 zero bytes (`frame::empty_key`). -/
def Deployment.key (d : Deployment) := Spec.Frame.emptyKey d.address.toList

/-- The compiler's outputs at the fold and the root `f` of `F`, at M's IV for `f`. -/
def Deployment.compiled (d : Deployment) (fold : Spec.Pi2.Fold) (f : Root) :=
  d.compile fold f (d.iv f)

/-- π2's instance at the setups `s`, from the compiled layout, the root of `σ` and M's IV. -/
def Deployment.instanceAt (d : Deployment) (fold : Spec.Pi2.Fold) (s : Recursion.Setup) :
    Spec.Pi2.Instance :=
  let layout := (d.compiled fold s.fixed).plan.layout
  ⟨Spec.Pi2.adapt layout, s.pi2, d.iv s.fixed, layout.calls⟩

/-- The chain's setups in the model, the commitments of `F` and of `σ` for the compiled circuit, with their calls. -/
def chainSetup (d : Deployment) (fold : Spec.Pi2.Fold) : Rpm.Comp (Option Recursion.Setup) := do
  let (some f, log) ← d.setup | return none
  let c := Spec.Pi2.adapt (d.compiled fold f).plan.layout
  let (sigma, log') ← Frame.honestCommitment c.setupShape (Spec.Pi2.setupWords c)
  return sigma.map fun root ↦ ⟨f, root, log ++ log'⟩

/-- M's public input that a frame names, the 32-byte message of its resolved claim if the key is the deployment's. -/
def inputOf (d : Deployment) (data : Bytes) : Option Input := do
  let claim ← Spec.Frame.resolvedClaim data
  guard (claim.key = d.key)
  if h : claim.msg.length = 32 then return ⟨claim.msg.toArray, by simpa using h⟩ else none

/-- π2's verifier over the random permutation on `claim ‖ transcript`, split after the resolved claim. -/
def reduceFrame (inst : Spec.Pi2.Instance) (data : Bytes) : Rpm.Comp (Option Spec.Pi2.Reduced) :=
  inst.verifyWith Rpm.queryPermutation (data.take Spec.Pi2.claimBytesLen) (data.drop Spec.Pi2.claimBytesLen)

/-- A frame accepted in the model, with π2 on M as the PIOP contract and `pcs_statement` at Keccak-f[1600]. A frame
that names no input of M is rejected. -/
def frameAccepts (d : Deployment) (inst : Spec.Pi2.Instance) (a : Frame.Attempt) : Rpm.Comp Bool := do
  if (inputOf d a.data).isNone then return false
  let contract := fun input ↦ (·.map (Recursion.statementOf inst)) <$> reduceFrame inst input
  Frame.frameAccepts contract Frame.concretePcsStatement a.data a.openings

/-- M's stream as π2's witness holds it, from the words that `pcs` extracts under `W`'s commitment in the transcript. -/
def extractStream (d : Deployment) (fold : Spec.Pi2.Fold) (s : Recursion.Setup)
    (pcs : LeanPcs.CommitmentExtractor) (data : Bytes) (log : Rpm.Log) : Option Bytes := do
  let inst := d.instanceAt fold s
  let transcript ← Spec.Frame.transcript data
  let root ← inst.witnessCommitment transcript
  let w ← pcs inst.circuit.witnessShape root log
  return Spec.Pi2.innerStreamOf (d.compiled fold s.fixed).cells (Spec.Pi2.positionValues inst.circuit.logN w.toList)

/-- M's attempt from the input, the stream and the first three openings, or none with fewer than three openings. -/
def middleAttempt (i : Input) (stream : Bytes) (openings : List Opening) : Option Attempt := do
  let first := openings.take 3
  if h : first.length = 3 then return ⟨⟨stream, ⟨first.toArray, by simpa using h⟩⟩, i⟩ else none

/-- All events are measured on one run. Only the setups' and the adversary's log reaches the extractor. -/
structure Outcome where
  /-- The frame is accepted. -/
  frame : Bool := false
  /-- M's recorded reading accepts the extracted stream with the frame's first three openings. -/
  middle : Bool := false
  /-- The candidate `h40` collisions, each a tag and two inputs. -/
  collisions : List (Bytes × Bytes × Bytes) := []
  deriving Inhabited

/-- An adversary of π2 on M, which gives a frame from the setups. -/
abbrev FrameAdversary := Recursion.Setup → Rpm.Comp Frame.Attempt

/-- The game of π2 on M. It records the adversary's frame, gives π2's verdict on it, runs M's recorded reading at
Keccak-f[1600] on the extracted stream, and collects the candidate `h40` collisions. -/
def chainGame (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : LeanPcs.CommitmentExtractor) (a : FrameAdversary) :
    Rpm.Comp Outcome := do
  let some s ← chainSetup d fold | return {}
  let inst := d.instanceAt fold s
  let (attempt, calls) ← Frame.recorded (a s)
  let log := s.log ++ calls
  let frame ← frameAccepts d inst attempt
  let some i := inputOf d attempt.data | return { frame }
  let stream := extractStream d fold s pcs attempt.data log
  let claims := stream.bind fun stream ↦ Id.run (d.claimsWith .recorded Spec.keccakPerm s.fixed i stream)
  let reduced ← match Spec.Frame.piopInput attempt.data with
    | some input => reduceFrame inst input
    | none => pure none
  let collisions := (reduced.map fun r ↦ Recursion.h40Inputs inst r (attempt.openings.map Prod.fst)
    ((claims.map Vector.toList).getD [])).getD []
  let some stream := stream | return { frame, collisions }
  let middle ← match middleAttempt i stream attempt.openings with
    | some m => checked d.toProtocol .recorded Spec.Frame.keccakPermutation s.fixed m
    | none => pure false
  return ⟨frame, middle, collisions⟩

/-- An `h40` collision is among the outcome's candidates. -/
def Collision (o : Outcome) : Prop := ∃ c ∈ o.collisions, Recursion.H40Collision c

/-- **π2 on M.** An accepted frame gives, by the extraction of M's stream, three openings and a stream that M's recorded
reading accepts at Keccak-f[1600], or an `h40` collision. -/
def OuterReduction (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : LeanPcs.CommitmentExtractor) : Prop :=
  ∀ a q, Budget a q →
    let game := chainGame d fold pcs a
    probability game (fun o ↦ o.frame = true ∧ o.middle = false) ≤
      Recursion.pi2Bound fold q + probability game Collision

end LeanPCS.Security.Middle
end
