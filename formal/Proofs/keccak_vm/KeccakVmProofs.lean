module

public import Spec.KeccakVm.Holds
public import Spec.KeccakVm.Tables
public import KeccakVmProofs.KeccakArith.ABus
public import KeccakVmProofs.KeccakArith.AComplete
public import KeccakVmProofs.KeccakArith.ARelation
public import KeccakVmProofs.KeccakArith.ASound
public import KeccakVmProofs.KeccakArith.BusBasics
public import KeccakVmProofs.KeccakArith.CBus
public import KeccakVmProofs.KeccakArith.CSatisfied
public import KeccakVmProofs.KeccakArith.CSkel
public import KeccakVmProofs.KeccakArith.CTheorem
public import KeccakVmProofs.KeccakArith.CWitness
public import KeccakVmProofs.KeccakArith.Ensemble
public import KeccakVmProofs.KeccakArith.RowSound
public import KeccakVmProofs.KeccakArith.Rows
public import KeccakVmProofs.KeccakArith.SBcChannel
public import KeccakVmProofs.KeccakArith.SBus
public import KeccakVmProofs.KeccakArith.SMemChannel
public import KeccakVmProofs.KeccakArith.SStateWalk
public import KeccakVmProofs.KeccakArith.Sha3Table
public import KeccakVmProofs.KeccakArith.Walk
public import KeccakVmProofs.Bridge
public import KeccakVmProofs.End
public import KeccakVmProofs.KeccakArith.WitnessOf
public import KeccakVmProofs.KeccakFlock.Bits
public import KeccakVmProofs.KeccakFlock.Block
public import KeccakVmProofs.KeccakFlock.Complete
public import KeccakVmProofs.KeccakFlock.Sound
public import KeccakVmProofs.KeccakFlock.Terminal
public import KeccakVmProofs.KeccakFlock.TerminalCore
public import KeccakVmProofs.KeccakFlock.TerminalEq
public import KeccakVmProofs.KeccakFlock.TerminalFront
public import KeccakVmProofs.KeccakFlock.TerminalMain
public import KeccakVmProofs.KeccakFlock.TerminalShifts
public import KeccakVmProofs.KeccakFlock.TerminalStruct
public import KeccakVmProofs.KeccakFlock.TerminalWalk
public import KeccakVmProofs.KeccakVm.Block
public import KeccakVmProofs.KeccakVm.Instance
public import KeccakVmProofs.KeccakVm.Isa
public import KeccakVmProofs.KeccakVm.Lemmas
public import KeccakVmProofs.Lv42.Arithmetization.Boundary
public import KeccakVmProofs.Lv42.Arithmetization.Bytecode
public import KeccakVmProofs.Lv42.Arithmetization.Channels
public import KeccakVmProofs.Lv42.Arithmetization.Completeness.Balance
public import KeccakVmProofs.Lv42.Arithmetization.Completeness.BasicsBase
public import KeccakVmProofs.Lv42.Arithmetization.Completeness.MessagesBase
public import KeccakVmProofs.Lv42.Arithmetization.Completeness.RowsBase
public import KeccakVmProofs.Lv42.Arithmetization.Flat
public import KeccakVmProofs.Lv42.Arithmetization.Soundness.Lookup
public import KeccakVmProofs.Lv42.Arithmetization.Soundness.RowsBase
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Basic
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Deref
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Jump
public import KeccakVmProofs.Lv42.Arithmetization.Tables.MulNative
public import KeccakVmProofs.Lv42.Arithmetization.Tables.SetConstant
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Xor
public import KeccakVmProofs.Lv42.Parameters.Field
public import KeccakVmProofs.Lv42.Parameters.Flock
public import KeccakVmProofs.Lv42.Parameters.Isa
public import KeccakVmProofs.Lv42.Protocol.FixedColumns
public import KeccakVmProofs.Lv42.Protocol.LeanIsaBase
public import KeccakVmProofs.Lv42.Protocol.Spine.Instance
public import KeccakVmProofs.Lv42.Protocol.Stack
public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.BlockR1CS
public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.Builder
public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.Circuit
public import KeccakVmProofs.Lv42.Protocol.ToCompPoly.AmbientStacking
public import KeccakVmProofs.Lv42.Protocol.ToCompPoly.Stacking
public import KeccakVmProofs.Lv42.Semantics.Lemmas
public import KeccakVmProofs.Lv42.Spec.Isa
public import KeccakVmProofs.Prelude
public import KeccakVmProofs.UniStatement.Basic
public import KeccakVmProofs.UniStatement.BasicFacts
public import KeccakVmProofs.UniStatement.FlockBase
public import KeccakVmProofs.UniStatement.FlockFacts
public import KeccakVmProofs.Tables

/-!
# KeccakVmProofs

The Keccak VM (π1's statement, `Spec.KeccakVm`): leanVM `42422001`'s instruction set with leanVM `9d50c92a3`'s `SHA3`.

* `KeccakVmProofs.End`: the arithmetization against the statement. `soundness`: a stack satisfying the relation π1
  proves knowledge of (`KeccakVm.KvHolds flock …`) gives a witness of `Spec.KeccakVm.KvHolds`; `completeness`: a
  witness gives a stack satisfying `KeccakVm.KvHonest flock …`. `flock` is the Keccak-f block,
  `KeccakFlock.keccakFlockSpec`.
* `KeccakVmProofs.Bridge`: the proofs' machine (`KeccakVm.Program`, `Trace`, `ValidExecution`, on Lv42's) is
  `Spec.KeccakVm`'s (`validExecution_iff`, `count_eq`, `sentinelSafe_iff`).
* `KeccakVmProofs.Tables`: the Spec's six tables (`Spec.KeccakVm.tables`) are the instance's: their flush forms, in
  order and by side (`flushes_eq`), their constraints (`constraints_eq`), count columns and widths, on every row.
* `KeccakVmProofs.Lv42`: leanVM `42422001`'s instruction set without its hash, its tables as Clean components, the
  M3 model of the stacked relation (`Lv42.Protocol`), and the arithmetization's shared lemmas; `Lv42.Flat` reads a
  witness as tables of rows over Clean `b41c196b`'s components.
* `KeccakVmProofs.KeccakVm`: the proofs' Keccak VM (`Isa`), the Keccak-f block's interface (`Block`,
  `KeccakFlockSpec`), the relation (`Instance`: `keccakIsaInstance`, `KvHolds`, `KvHonest`).
* `KeccakVmProofs.KeccakArith`: the `SHA3` table, the relation's soundness `kvSoundness` and completeness
  `kvCompleteness`.
* `KeccakVmProofs.KeccakFlock`: the Keccak-f block's R1CS (`r1cs`), its soundness `step_of_holds`, its honest column
  (`holds_gen`, `in_gen`), the inhabitant `keccakFlockSpec`, and its lincheck terminal (`structuredTerminal_eq_walked`,
  `walkedTerminal_eq_bilinear`), on the terminal's pure transcription (`KeccakFlock.Terminal`) and the pure helpers of
  `KeccakVmProofs.UniStatement` (`eqKernel`, `lagrangeWeights`, …).
* `KeccakVmProofsTest` (a separate library): the block's rows against the Rust's walk, and its honest column,
  evaluated.
-/

/-- info: 'KeccakVm.KvHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVm.KvHolds

/-- info: 'KeccakArith.sha3M3_flushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.sha3M3_flushes

/-- info: 'KeccakArith.sha3_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.sha3_row_sound

/-- info: 'KeccakArith.sha3Relation_stackRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.sha3Relation_stackRow

/-- info: 'KeccakArith.constraintSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.constraintSoundness

/-- info: 'KeccakArith.kvSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.kvSoundness

/-- info: 'KeccakArith.constraintCompleteness_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.constraintCompleteness_rows

/-- info: 'KeccakArith.kvHonest_stackOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.kvHonest_stackOf

/-- info: 'KeccakArith.kvCompleteness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakArith.kvCompleteness

/-- info: 'KeccakFlock.step_of_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.step_of_holds

/-- info: 'KeccakFlock.holds_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.holds_gen

/-- info: 'KeccakFlock.in_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.in_gen

/-- info: 'KeccakFlock.keccakFlockSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.keccakFlockSpec

/-- info: 'KeccakFlock.keccakF_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.keccakF_bits

/-- info: 'KeccakFlock.Terminal.walkedTerminal_eq_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.Terminal.walkedTerminal_eq_bilinear

/-- info: 'KeccakFlock.Core.structuredTerminal_eq_walked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.Core.structuredTerminal_eq_walked

/-- info: 'KeccakFlock.Core.structuredTerminal_eq_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakFlock.Core.structuredTerminal_eq_bilinear
