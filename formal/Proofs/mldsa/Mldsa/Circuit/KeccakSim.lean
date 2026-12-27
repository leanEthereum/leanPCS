-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Circuit.Sim
public import Membership.F0.Chi.BridgeKeccak
public import Spec.Mldsa.Circuit.Keccak

@[expose] public section

/-!
# Keccak-f[1600] on wires: the Statement's gadgets and `Mldsa.Shake`'s build the same rows

`sim_keccakF`: the Statement's Keccak-f[1600] on wires (`Spec.Mldsa.Circuit.Gb.keccakF`, membership's
`Spec.Membership.Gates.keccakF` on `Gb.gates` written out, `keccakF_eq`) and `Mldsa.Shake.Gb.keccakF` make the same
rows, in the same order, and return the same wires (read by `srcTr`): membership's simulation of Keccak-f
(`Membership.F0.ChiBridge.GatesSim.keccakF`) at `gatesSim`.
-/

namespace Mldsa.Circuit

open Membership.F0.ChiBridge (srcTr)
open Spec.Membership.Build (WireState)

/-- The Statement's Keccak-f[1600], written out, is membership's on `Gb.gates`. -/
theorem keccakF_eq : Spec.Mldsa.Circuit.Gb.keccakF = Spec.Mldsa.Circuit.Gb.gates.keccakF := rfl

/-- **Keccak-f[1600] on wires**: the Statement's and `Mldsa.Shake`'s make the same rows and return the same wires. -/
theorem sim_keccakF (a : WireState) (ha : a.size = 1600) :
    SimG (Spec.Mldsa.Circuit.Gb.keccakF a) (Mldsa.Shake.Gb.keccakF (a.map srcTr))
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  rw [keccakF_eq]
  exact gatesSim.keccakF a ha

end Mldsa.Circuit

end
