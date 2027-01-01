module

public import Pi1.Proof.Parts.Copy
public import Spec.Pi1.Setup
public import Spec.VerifierCircuit.Builder

/-!
# The cells' witness

The last step of π1's argument before the transcript (`docs/pi1.md` §11, step 3). If `F` is the setup of the
circuit `c` and the tables of `C1` meet every relation that the identities test, the cells have a witness of `c`. The
relations are the copy constraints and the shuffle (`CopyHolds`), the gate and the masks on the rows of the gate table
(`GateHolds`), the lanes in basis `B` against the raw lanes (`LanesHold`), and Keccak-f[1600] on the raw lanes.

* **`WitnessSound`** says this for a circuit whose cells are in range, whose pins agree and whose shuffles are fewer
  than `2^64`, with one public value for each port.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit words)

variable (layout : Layout) (S : ℕ → ℕ → E)

/-- **The gate table's relations hold on its rows.** `A B + C + D = 0`, and a masked operand has zero second and third
limbs. -/
def GateHolds : Prop :=
  ∀ i < 2 ^ layout.gateVars,
    let z := ofK (tag i)
    let op (x : ℕ) := layout.operands.getD x []
    limbsAt S (op 0) z * limbsAt S (op 1) z + limbsAt S (op 2) z + limbsAt S (op 3) z = 0 ∧
      ∀ x < 4, ∀ j ∈ [1, 2], polyAt S (layout.masks.getD x default) z * polyAt S ((op x).getD j default) z = 0

/-- **The lanes in basis `B` are the raw lanes** on the rows of the Keccak table. -/
def LanesHold : Prop :=
  ∀ l < layout.lanes.length, ∀ i < 2 ^ (layout.packs.log + 4),
    polyAt S (layout.lanes.getD l default) (ofK (tag i)) =
      S (layout.raw.getD l default).stack ((layout.raw.getD l default).offset + i)

/-- The public words of the ports, a word for each of the four input ports and three for each element after them. -/
def portWords (ports : List E) : Array UInt64 :=
  ((ports.take inputPorts).map (fun e ↦ (words e)[0]) ++
    (ports.drop inputPorts).flatMap fun e ↦ (words e).toList).toArray

/-- **The cells have a witness.** If `F` holds the words of the setup of `c`, `σ` is a permutation of the positions
that `F` holds, and the words `W` of the stacks meet the copy constraints, the shuffle, the gate table, the lanes and
Keccak-f[1600] on every call, then a witness of `c` has the ports' words as its public values. -/
def WitnessSound : Prop :=
  ∀ (c : Circuit) (bytecode : List UInt64) (shape root : Spec.Bytes) (s : Setup), WellFormed c →
    Setup.new c bytecode shape root = some s →
    ∀ (W : ℕ → ℕ → K) (ports : List E) (σ : ℕ → ℕ), ports.length = s.layout.ports.length →
      let S (g x : ℕ) : E := ofK (W g x)
      (∀ x < s.fixed.size, W f x = s.fixed[x]!) → CopyLayout s.layout S σ → CopyHolds s.layout S ports σ →
      GateHolds s.layout S → LanesHold s.layout S →
      (∀ call < s.layout.packs.tableCalls,
        output s.layout.packs (W c1) call = keccakF1600 (input s.layout.packs (W c1) call)) →
      ∃ w : Array UInt64, c.Satisfied w (portWords ports)

end Pi1.Statement

end
