module

public import LeanPCS.Spec.Frame.Claim

/-!
# The proof frame

`crates/evm_link/src/frame.rs`: a leanPCS proof frame's `data` is `claim ‖ statement ‖ transcript`, the resolved claim
`k ‖ m ‖ key ‖ msg`; the PIOP contract runs on `claim ‖ transcript` and must return the 40-byte statement; the block
proves the statement (`blockProves`).
-/

@[expose] public section

namespace LeanPCS.Spec.Frame

/-- The key's lengths the draft allows (`KEY_LENGTHS`): the address and a `piop_key` of 12 (zero bytes: none), 32 or
40 bytes. -/
def keyLengths : List Nat := [32, 52, 60]

/-- The bytes of a PIOP contract's address (`PIOP_BYTES`). -/
def piopBytes : Nat := 20

/-- The bytes of a statement, the proof's first (`STATEMENT_BYTES`). -/
def statementLen : Nat := h40Bytes

/-- The PCS gas of a proof frame (`PCS_GAS`). -/
def pcsGas : Nat := 5000

/-- **A resolved claim** `k ‖ m ‖ key ‖ msg`: the key (the PIOP contract's address, then its `piop_key`) and the
message. -/
structure ResolvedClaim where
  key : Bytes
  msg : Bytes
  deriving Inhabited, DecidableEq

/-- The resolved claim's bytes `k ‖ m ‖ key ‖ msg` (`frame::claim`). -/
def ResolvedClaim.bytes (c : ResolvedClaim) : Bytes :=
  [c.key.length.toUInt8, c.msg.length.toUInt8] ++ c.key ++ c.msg

/-- The key of a PIOP contract that needs no `piop_key`: its address, then 12 zero bytes (`frame::empty_key`). -/
def emptyKey (piop : Bytes) : Bytes := piop ++ List.replicate 12 0

/-- A proof frame's `data` (`frame::proof_frame`). -/
def proofFrame (c : ResolvedClaim) (statement transcript : Bytes) : Bytes := c.bytes ++ statement ++ transcript

/-- The draft's `proof_start(data)`: where the proof starts, or `none` where its assertion fails (`frame::proof_start`). -/
def proofStart (data : Bytes) : Option Nat :=
  match data with
  | k :: m :: _ =>
    let e := 2 + k.toNat + m.toNat
    if keyLengths.contains k.toNat && decide (32 ≤ m.toNat) && decide (m.toNat ≤ 64) &&
        decide (e + statementLen ≤ data.length) && ((data.drop 2).take k.toNat).any (· != 0) then
      some e
    else none
  | _ => none

/-- The frame's resolved claim. -/
def resolvedClaim (data : Bytes) : Option ResolvedClaim := do
  let e ← proofStart data
  let k := (data.headD 0).toNat
  return ⟨(data.drop 2).take k, (data.drop (2 + k)).take (e - 2 - k)⟩

/-- The frame's statement (`frame::statement`). -/
def statement (data : Bytes) : Option Bytes := do
  let e ← proofStart data
  return (data.drop e).take statementLen

/-- The frame's transcript: what follows the statement. -/
def transcript (data : Bytes) : Option Bytes := do
  let e ← proofStart data
  return data.drop (e + statementLen)

/-- What the PIOP contract runs on: `claim ‖ transcript`. -/
def piopInput (data : Bytes) : Option Bytes := do
  let e ← proofStart data
  return data.take e ++ data.drop (e + statementLen)

/-- What the block proves of a statement (`frame::block_proves`): `1 ≤ k ≤ 64` claims, each well-formed and verified
(`claimVerifies`, given the claim's index and bytes), and `pcs_statement(claims) = statement`. -/
def blockProves (statement : Bytes) (claims : List Bytes) (claimVerifies : Nat → Bytes → Bool) : Bool :=
  decide (1 ≤ claims.length) && decide (claims.length ≤ maxPcsClaimsPerStatement) &&
    (claims.zipIdx.all fun (c, i) ↦ wellFormed c && claimVerifies i c) && pcsStatement claims == statement

end LeanPCS.Spec.Frame

end
