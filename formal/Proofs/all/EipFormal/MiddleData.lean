module

public import Middle
public import Chain
public import LeanPCS.Spec.Inner.Data
public import EipFormal.Statement

/-!
# M's deployed layout

The circuit of each deployment (`Spec.Inner.Data.classes`) has the sizes that M's setup takes
(`Middle.Statement.Counts`), from the layout that `Setup.new` gives at one root (`counts_data`). The kernel decides the
sizes of the deployed layouts.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

open Spec Spec.Middle Middle.Statement Middle.Proof
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- The program's bytecode has `2^(logSize + 4)` lanes, sixteen slots for each instruction. -/
theorem bytecodeOf_length (p : LeanIsa.LeanIsaProgram) : (bytecodeOf p).length = 2 ^ (p.logSize + 4) := by
  simp only [bytecodeOf, LeanIsa.bytecodeWords, List.length_map, List.length_flatMap, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- **The circuit of each deployment has the sizes that M's setup takes**, from its layout at one root. -/
theorem counts_data {k : Spec.Inner.Data.Class} (hk : k ∈ Spec.Inner.Data.classes) {p : LeanIsa.LeanIsaProgram}
    {c : Circuit} {x : Bytes} {st : Setup} (hwf : WellFormed c) (hnew : Setup.new c (bytecodeOf p) k.shape x = some st)
    (hlay : st.layout = layoutAt k x) :
    p.logSize ≤ 27 ∧ Counts c (p.logSize + 4) ∧ k.shape.length ≤ 2 ^ 16 := by
  obtain ⟨hlog, hG, hm, hblocks, hbytecode, hshape⟩ := (by decide : ∀ k ∈ Spec.Inner.Data.classes,
    k.layout.packs.log ≤ 12 ∧ k.layout.gateVars ≤ 20 ∧ k.layout.records.vars ≤ 19 ∧
      (∀ block ∈ k.layout.blocks, block.vars ≤ k.layout.gateVars) ∧ k.layout.bytecode.vars ≤ 31 ∧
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
  have hvars (y : ℕ) (hy : y < 61) : varsAt c y ≤ gateVarsOf c := by
    have hmem : blockAt c (bytecodeOf p) y ∈ (layoutAt k x).blocks := by
      rw [← hlay, layoutOf_blocks]
      exact (mem_blocksOf c _).mpr ⟨y, hy, rfl⟩
    have h := hblocks _ hmem
    rw [blockAt_vars c _ hy] at h
    rw [← layoutOf_gateVars c (bytecodeOf p) x, hlay]
    exact h
  have hpacked : varsAt c 57 = packVars c := by simp [varsAt]
  have hconstants : varsAt c 58 = constantVars c := by simp [varsAt]
  have hpow {n v : ℕ} (h : bits n ≤ v) : n ≤ 2 ^ v :=
    (le_two_pow_bits n).trans (Nat.pow_le_pow_right (by norm_num) h)
  have hcalls : (c.permutations.size + Keccak.pack - 1) / Keccak.pack ≤ 2 ^ 12 :=
    hpow ((le_max_left _ _).trans hlog)
  simp only [Keccak.pack] at hcalls
  exact ⟨by omega, ⟨hports, hshuffles, hwf, by omega, hpow ((le_max_left _ _).trans hG),
    hpow ((le_max_left _ _).trans hm), hpow ((le_max_left _ _).trans (hpacked ▸ hvars 57 (by norm_num))),
    hpow ((le_max_left _ _).trans (hconstants ▸ hvars 58 (by norm_num)))⟩, hshape⟩

end EipFormal

end
