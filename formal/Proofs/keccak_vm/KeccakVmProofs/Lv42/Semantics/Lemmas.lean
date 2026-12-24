-- Ported from `formal/Lv42/Lv42/Semantics/Lemmas.lean` (the leanerVM-`mumbai`-based tree) onto leanVM
-- `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Semantics.Lemmas

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Semantics/Lemmas.lean. MIT OR Apache-2.0; see AGENTS.md. `LeanVM`
  renamed `Lv42`.

  The lemmas about the definitions of `Lv42.Spec.Isa`: addressing, fetching, the step, and the
  execution loop.
-/

module

public import KeccakVmProofs.Lv42.Spec.Isa
public import KeccakVmProofs.Lv42.Parameters.Isa

/-!
# Lemmas about leanISA

The load-bearing lemmas of `Lv42.Semantics`, by section: the memory reader, the program's
fetch, the step, and the execution loop (`run`), with the register
sequence of a trace (`Trace.regs`).
-/

namespace Lv42.Semantics

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Parameters

@[expose] public section

/-! ## Addressing -/

/-- The specification of `gLog?`: on an address space of at most `2 ^ 63` cells, so that
`2 ^ κ ≤ orderOf g`, `gLog? κ a = some i` exactly when `a = g ^ i`. -/
theorem gLog?_spec {κ : ℕ} (hκ : κ < 64) {a : K} {i : Fin (2 ^ κ)} :
    gLog? κ a = some i ↔ a = addressOfIndex i := by
  unfold gLog?
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro hi
      obtain rfl := Option.some.inj hi
      exact hc
    · intro hi
      have hbound : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hj : ((Classical.choose h : Fin (2 ^ κ)) : ℕ) < 2 ^ 64 - 1 := by
        have := (Classical.choose h).isLt; omega
      have hi' : (i : ℕ) < 2 ^ 64 - 1 := by have := i.isLt; omega
      exact congrArg some (Fin.ext (gpow_injOn hj hi' (hc.symm.trans hi)))
  · exact ⟨fun hi ↦ (nomatch hi), fun hi ↦ absurd ⟨i, hi⟩ h⟩

/-- `gLog?` fails exactly on the addresses that are no power below `2 ^ κ`; no size bound is
needed. -/
theorem gLog?_eq_none_iff {κ : ℕ} {a : K} :
    gLog? κ a = none ↔ ∀ i : Fin (2 ^ κ), a ≠ addressOfIndex i := by
  unfold gLog?
  split_ifs with h
  · exact ⟨fun hn ↦ (nomatch hn), fun hn ↦ absurd h (not_exists.mpr hn)⟩
  · exact ⟨fun _ ↦ not_exists.mp h, fun _ ↦ rfl⟩

/-! ## Readers and decision procedures -/

/-- Register equality is decided field by field. Not derived: the derived instance decides the
second field under `h ▸` for the first, whose `Eq.rec` makes the kernel compare two register
values by definitional unfolding instead of evaluation, and `g * 1 = g ^ 1` then never
decides. -/
instance {F : Type} [DecidableEq F] : DecidableEq (Regs F) := fun x y ↦
  decidable_of_iff (x.pc = y.pc ∧ x.fp = y.fp) (by cases x; cases y; simp)

/-! ## Memory -/

/-! ### Load-bearing lemmas -/

/-- Reading at the address of index `i` gives word `i`. -/
theorem MemImage.read_gpow {κ : ℕ} (hκ : κ < 64) (L : MemImage κ) (i : Fin (2 ^ κ)) :
    L.read (addressOfIndex i) = some (L i) := by
  rw [MemImage.read, (gLog?_spec hκ).mpr rfl, Option.map_some]

end
end Lv42.Semantics
