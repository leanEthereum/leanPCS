module

public import Pi1.Proof.SetupSizes
import VerifierCircuit.Proof.BusOffsetsRange
import VerifierCircuit.Proof.ComposeStock
import VerifierCircuit.Proof.WhirRun
public import Spec.Inner.Data
public import EipFormal.Statement

/-!
# Capacity and circuit sizes

At maximum capacity, every program of at most `2^27` instructions is admitted (`admittedMax`), and each accepted
stock proof fits (`fitsMax`).

The circuit of each deployment (`Spec.Inner.Data.classes`) has the sizes that π1's setup takes
(`Pi1.Statement.Counts`), from the layout that `Setup.new` gives at one root (`counts_data`). The kernel decides the
sizes of the deployed layouts.
-/

@[expose] public section

namespace EipFormal

open Spec
open Spec.VerifierCircuit (Circuit)

/-- The program's bytecode has `2^(logSize + 4)` lanes, sixteen slots for each instruction. -/
theorem bytecodeOf_length (p : LeanVM.Semantics.LeanIsaProgram) : (bytecodeOf p).length = 2 ^ (p.logSize + 4) := by
  simp only [bytecodeOf, LeanVM.bytecodeWords, List.length_map, List.length_flatMap, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

section Capacity

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierCircuit.Proof
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (minLogMem)
open LeanVM (bytecodeWords)
open Security.Pi1 (acceptsU fits)

private theorem floor_bounds :
    ∀ n ∈ List.range 28, log2Strict (2 ^ (n + 4)) = some (n + 4) ∧
      let heights := List.zipWith (fun rows floor ↦ max (LeanVM.log2Ceil rows) floor)
        (tableLogFloors.map (2 ^ ·)) tableLogFloors
      max Whir.minLogStack (LeanVM.bitLength
        (((stackGroups minLogMem n heights).map fun g ↦ g.1 * 2 ^ g.2).sum - 1)) ≤ Whir.maxLogStack := by
  decide +kernel

/-- The smallest stock class of every bounded guest fits the maximum capacity. -/
theorem admittedMax (p : LeanIsaProgram) (size : p.logSize ≤ 27) :
    VerifierCircuit.Statement.Admitted p Whir.maxLogStack := by
  obtain ⟨log, bound⟩ := floor_bounds p.logSize (List.mem_range.mpr (by omega))
  have len : (bytecodeWords p).length = 2 ^ (p.logSize + 4) := by
    simpa only [bytecodeOf, List.length_map] using bytecodeOf_length p
  have built : ∃ l, buildLayout (bytecodeWords p) minLogMem (tableLogFloors.map (2 ^ ·)) = some l := by
    unfold buildLayout
    rw [len, log]
    simp only [busBits, Nat.add_sub_cancel]
    rw [ite_eq_left ⟨by omega, le_rfl, by decide, by decide, p.logSize_le, by decide⟩]
    exact ⟨_, rfl⟩
  obtain ⟨l, hl⟩ := built
  obtain ⟨n, hlog, -, -, -, -, -, -, heights, stack, -⟩ := buildLayout_parts hl
  rw [len, log, Option.some_inj] at hlog
  refine ⟨le_rfl, ?_⟩
  rw [hl, Option.map_some, Option.some_inj, decide_eq_true_eq, stack, (placementsOf_stack _ _ _).1, heights,
    ← hlog, busBits, Nat.add_sub_cancel]
  exact bound

private def SizesAgree (v : VerifierProgram (LeanVM.Protocol.Verifier.Layout × Nat)) : Prop :=
  ∀ (s t u : VerifierProgramState) out, s.proof = t.proof → t.sponge.ground = none → stockRun v s = some (out, u) →
    (runPure v t).map Prod.fst = some out ∧ out.1.stackLog ≤ Whir.maxLogStack

private theorem sizes_read {k : E → VerifierProgram (LeanVM.Protocol.Verifier.Layout × Nat)}
    (next : ∀ x, SizesAgree (k x)) : SizesAgree (.read k) := by
  intro s t u out bytes ground stock
  rw [stockRun, LeanVM.Protocol.Compile.run] at stock
  split at stock
  · rename_i x rest read _
    rw [runPure, LeanVM.Protocol.Compile.run, ← bytes, read, ground]
    let step (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState) (q : VerifierProgramState) :=
      { q with
        sponge := absorb π q.sponge x dsObserve
        proof := rest
        read := { q.read with scalars := q.read.scalars ++ [x] } }
    refine next x (step LeanVM.Semantics.keccakF1600 s) (step (fun _ ↦ default) t) u out rfl ?_ stock
    change (absorb (m := Id) (fun _ ↦ default) t.sponge x dsObserve).ground = none
    unfold absorb duplex
    split <;> exact ground
  · contradiction

private theorem sizes_reads (n : Nat) {k : List E → VerifierProgram (LeanVM.Protocol.Verifier.Layout × Nat)}
    (next : ∀ xs, SizesAgree (k xs)) : SizesAgree (VerifierProgram.readScalars n >>= k) := by
  induction n generalizing k with
  | zero => exact next []
  | succ n ih =>
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_assoc']
    exact sizes_read fun x ↦ ih (k := fun xs ↦ k (x :: xs)) fun xs ↦ next _

private theorem sizes_require {p : Prop} [Decidable p] {k : Unit → VerifierProgram (LeanVM.Protocol.Verifier.Layout ×
                                                                                     Nat)}
    (next : p → SizesAgree (k ())) : SizesAgree (VerifierProgram.require p >>= k) := by
  unfold VerifierProgram.require
  split
  · exact next ‹p›
  · intro _ _ _ _ _ _ stock
    contradiction

private theorem announced_agree (code : List K) : SizesAgree (readAnnouncedSizes code) := by
  unfold readAnnouncedSizes
  apply sizes_reads
  intro xs
  apply sizes_require
  intro _
  apply sizes_require
  intro _
  cases buildLayout code (kToNat ((xs.headD 0).limb 0))
      (((xs.drop 1).take tables.length).map fun v ↦ kToNat (v.limb 0)) with
  | none =>
    intro _ _ _ _ _ _ stock
    contradiction
  | some l =>
    apply sizes_require
    intro stack s t u out _ _ stock
    cases stock
    exact ⟨rfl, stack.2⟩

-- Keep the rest of the verifier opaque when splitting off its size reads.
attribute [local irreducible] readAnnouncedSizes in
/-- Every accepted stock proof announces a layout within the maximum capacity. -/
theorem fitsMax (p : LeanIsaProgram) (i : Security.Pi1.Input) (u : Spec.Bytes) (accept : acceptsU p i u = true) :
    fits p Whir.maxLogStack u = true := by
  obtain ⟨_, _, _, front, -⟩ := stock_phases_of_acceptance p i u accept
  rw [stockFront, stockRun_bind] at front
  obtain ⟨⟨⟨l, rate⟩, mid⟩, read, -⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨eq, bound⟩ := announced_agree (bytecodeWords p) (initialStock (bytecodeWords p) (Security.Pi1.digest i) u)
    ⟨⟨default, [], none⟩, u, [], {}⟩ mid (l, rate) rfl rfl read
  rw [fits, announcedLayoutAndRate, eq]
  exact decide_eq_true bound

end Capacity

open Spec.Pi1 Pi1.Statement Pi1.Proof

section Published

variable {k : Spec.Inner.Data.Class} (hk : k ∈ Spec.Inner.Data.classes) {p : LeanVM.Semantics.LeanIsaProgram}
  {c : Circuit} {x : Bytes} {st : Setup} (hwf : WellFormed c) (hnew : Setup.new c (bytecodeOf p) k.shape x = some st)
  (hlay : st.layout = layoutAt k x)
include hk hwf hnew hlay

private theorem published_sizes :
    (p.logSize ≤ 27 ∧ Counts c (p.logSize + 4) ∧ k.shape.length ≤ 2 ^ 16) ∧
    c.gates.size ≤ 2 ^ 20 ∧ (packedOf c).length ≤ 2 ^ 20 ∧ (constantsOf c).length ≤ 2 ^ 20 := by
  obtain ⟨hlog, hG, hm, hbytecode, hshape⟩ := (by decide : ∀ k ∈ Spec.Inner.Data.classes,
    k.layout.packs.log ≤ 12 ∧ k.layout.gateVars ≤ 20 ∧ k.layout.records.vars ≤ 19 ∧ k.layout.bytecode.vars ≤ 31 ∧
      k.shape.length ≤ 2 ^ 16) k hk
  obtain ⟨-, hports, hshuffles, rfl⟩ := setup_new c _ hnew
  have hlen := bytecodeOf_length p
  rw [hlen, bits_two_pow] at hports
  rw [setupOf_layout] at hlay
  replace hlog : (packsOf c).log ≤ 12 := by
    rw [← layoutOf_packs c (bytecodeOf p) x, hlay]
    exact hlog
  replace hG : gateVarsOf c ≤ 20 := by
    rw [← layoutOf_gateVars c (bytecodeOf p) x, hlay]
    exact hG
  replace hm : recordVars c ≤ 19 := by
    rw [← layoutOf_records_vars c (bytecodeOf p) x, hlay]
    exact hm
  replace hbytecode : p.logSize + 4 ≤ 31 := by
    rw [← layoutOf_bytecode_vars hlen x, hlay]
    exact hbytecode
  have hpow {n v : ℕ} (h : bits n ≤ v) : n ≤ 2 ^ v :=
    (le_two_pow_bits n).trans (Nat.pow_le_pow_right (by norm_num) h)
  have hcalls : (c.permutations.size + Keccak.pack - 1) / Keccak.pack ≤ 2 ^ 12 := by
    rw [packsOf, forCalls_log_eq] at hlog
    exact hpow ((le_max_left _ _).trans hlog)
  simp only [Keccak.pack] at hcalls
  have gates := hpow ((le_max_left _ _).trans ((gateFloor_le_gateVars c).trans hG))
  have packed := hpow ((le_max_left _ _).trans ((packVars_le_gateVars c).trans hG))
  have constants := hpow ((le_max_left _ _).trans ((constantVars_le_gateVars c).trans hG))
  have widen {n v : ℕ} (h : n ≤ 2 ^ 20) (hv : 20 ≤ v) : n ≤ 2 ^ v :=
    h.trans (Nat.pow_le_pow_right (by decide) hv)
  exact ⟨⟨by omega, ⟨hports, hshuffles, hwf, by omega, widen gates (by decide), hpow ((le_max_left _ _).trans hm),
    widen packed (by decide), widen constants (by decide)⟩, hshape⟩, gates, packed, constants⟩

/-- **The circuit of each deployment has the sizes that π1's setup takes**, from its layout at one root. -/
theorem counts_data : p.logSize ≤ 27 ∧ Counts c (p.logSize + 4) ∧ k.shape.length ≤ 2 ^ 16 :=
  (published_sizes hk hwf hnew hlay).1

end Published

/-- The published layouts also give the tighter bounds of `Pi1Counts`. -/
theorem pi1Counts_of {k : Class} {p : LeanVM.Semantics.LeanIsaProgram} {c : Circuit}
    {e : Spec.VerifierCircuit.Universal.PoolEncoding} (facts : Pi1Facts k p c e) : Pi1Counts k p c e := by
  obtain ⟨st, hnew, hlay⟩ := facts.setup
  obtain ⟨⟨size, -, length⟩, gates, packed, constants⟩ :=
    published_sizes k.mem facts.wellFormed hnew (by rw [hlay])
  exact ⟨facts.circuit, facts.admitted, size, facts.wellFormed.2.1, gates, packed, constants, length⟩

end EipFormal

end
