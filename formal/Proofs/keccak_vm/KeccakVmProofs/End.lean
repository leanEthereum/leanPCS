-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.Bridge
public import KeccakVmProofs.KeccakArith.ASound
public import KeccakVmProofs.KeccakArith.AComplete
public import KeccakVmProofs.KeccakFlock.Complete

/-!
# The Keccak VM's arithmetization against the statement

The relation π1 proves knowledge of is `KeccakVm.KvHolds flock prog s input q`: a stack `q` of the Keccak VM's
instance (`KeccakVm.keccakIsaInstance`: the memory, bytecode and Flock columns, the six opcode tables at the announced
sizes `s`) whose constraints hold, whose bus balances, whose read counts are nonzero, whose public lines hold, and whose
Flock column satisfies the Keccak-f block (`flock`, `KeccakFlock.keccakFlockSpec`, at the `SHA3` rows' lanes). The
statement is `Spec.KeccakVm.KvHolds program publicInput witness`: a valid execution of the program.

* `soundness`: at admissible sizes and for a program whose last instruction is not a `JUMP`, a stack satisfying the
  relation gives a witness of the statement (`KeccakArith.kvSoundness`, through `Bridge`);
* `completeness`: a witness of the statement whose instruction counts fit the tables gives a stack satisfying the
  relation, `KvHonest` (padding rows zero), at sizes announcing the witness's memory and counts
  (`KeccakArith.kvCompleteness`, through `Bridge`).
-/

@[expose] public section

namespace KeccakVmProofs

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode

/-- **The Keccak-f block** of the Keccak VM's relation: `crates/leanvm/flock/src/keccak.rs`'s, one Keccak-f[1600] in
`2^17` positions. -/
abbrev flock : KeccakVm.KeccakFlockSpec := KeccakFlock.keccakFlockSpec

/-- The opcode of table `j` of the instance: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `SHA3` (`Opcode.index`). -/
def opcodeAt (j : Fin 6) : Spec.KeccakVm.Opcode :=
  [.xor, .mulNative, .setConstant, .deref, .jump, .sha3].getD j .xor

theorem index_opcodeAt (j : Fin 6) : (opcodeAt j).index = j := by
  fin_cases j <;> rfl

theorem opcodeOf_opcodeAt (j : Fin 6) : opcodeOf (opcodeAt j) = KeccakArith.tableOpcode j := by
  fin_cases j <;> rfl

theorem opcodeOf_surjective : Function.Surjective opcodeOf := by
  intro op; cases op
  exacts [⟨.xor, rfl⟩, ⟨.mulNative, rfl⟩, ⟨.setConstant, rfl⟩, ⟨.deref, rfl⟩, ⟨.jump, rfl⟩, ⟨.sha3, rfl⟩]

/-- **Soundness of the arithmetization**: a stack satisfying the Keccak VM's relation for a program (at admissible
sizes, its last instruction not a `JUMP`) and a public input is a valid execution of it. -/
theorem soundness {p : Spec.KeccakVm.Program} (hp : p.Valid) (hsafe : Spec.KeccakVm.SentinelSafe p)
    {publicInput : Spec.Bytes} {s : Lv42.Protocol.LeanIsa.Sizes}
    {q : LeanVM.Protocol.Column (KeccakVm.KeccakIsa.keccakIsaμ (progOf p hp) s)}
    (hs : KeccakArith.Admissible (progOf p hp) s)
    (h : KeccakVm.KvHolds flock (progOf p hp) s (inputOf publicInput) q) :
    ∃ w, Spec.KeccakVm.KvHolds p publicInput w := by
  obtain ⟨t, -, ht⟩ :=
    KeccakArith.kvSoundness (progOf p hp) s q flock hs ((sentinelSafe_iff p hp).mp hsafe) h
  exact ⟨witnessOf t, kvHolds_of_validExecution p hp publicInput ht⟩

/-- **Completeness of the arithmetization**: a valid execution whose instruction counts fit the tables
(`2^maxLogRows` rows) gives a stack satisfying the relation with zero padding rows, at sizes announcing its memory
and its counts, table `j` that of the opcode of index `j`. -/
theorem completeness {p : Spec.KeccakVm.Program} {publicInput : Spec.Bytes} {w : Spec.KeccakVm.Witness}
    (h : Spec.KeccakVm.KvHolds p publicInput w)
    (hcount : ∀ op, w.count p op ≤ 2 ^ Lv42.Parameters.maxLogRows) :
    ∃ (s : Lv42.Protocol.LeanIsa.Sizes) (q : LeanVM.Protocol.Column (KeccakVm.KeccakIsa.keccakIsaμ (progOf p h.1) s)),
      KeccakVm.KvHonest flock (progOf p h.1) s (inputOf publicInput) q ∧ s.logMem = w.logMemory ∧
        ∀ j : Fin 6, s.rows j = w.count p (opcodeAt j) := by
  obtain ⟨t, ht, hw, hc⟩ := validExecution_of_kvHolds h
  have hcount' : ∀ op, t.count op ≤ 2 ^ Lv42.Parameters.maxLogRows := fun op ↦ by
    obtain ⟨op', rfl⟩ := opcodeOf_surjective op
    rw [hc]; exact hcount op'
  obtain ⟨s, q, hq, hκ, hrows⟩ := KeccakArith.kvCompleteness flock ht hcount'
  refine ⟨s, q, hq, hκ.trans (congrArg Spec.KeccakVm.Witness.logMemory hw), fun j ↦ ?_⟩
  rw [hrows, ← opcodeOf_opcodeAt, hc]

end KeccakVmProofs

end

/-- info: 'KeccakVmProofs.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.soundness

/-- info: 'KeccakVmProofs.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.completeness
