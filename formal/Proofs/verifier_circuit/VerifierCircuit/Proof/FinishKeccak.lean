module

public import VerifierCircuit.Proof.FinishBus
public import Spec.VerifierCircuit.Keccak
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

local macro "arithmetic_geometry" : tactic => `(tactic|
  repeat first
    | assumption | exact Mirrors.pure rfl | with_reducible apply add_topology | with_reducible apply mul_topology
    | with_reducible apply sum_topology | with_reducible apply dot_topology | with_reducible apply powers_topology
    | with_reducible apply kernel_topology | apply Mirrors.mapListEq | apply Mirrors.foldEq | apply Mirrors.forInEq
    | apply Mirrors.bindEq | intro x | split)

private theorem shifts_geometry (lanes scale : List Val) : FixedBuild (shifts lanes scale) := by
  simp only [shifts,Std.Legacy.Range.forIn_eq_forIn_range']
  arithmetic_geometry

private theorem correlation_geometry (fs : List (Array Val)) (n : Nat) : FixedBuild (correlation fs n) := by
  simp only [correlation,Std.Legacy.Range.forIn_eq_forIn_range']
  arithmetic_geometry

theorem keccakRow_topology (w : Weights) (scale : List Val) : FixedBuild (w.row scale) := by
  cases w with
  | dense => unfold Weights.row; arithmetic_geometry
  | transposed =>
    unfold Weights.row
    apply (shifts_geometry ..).bindEq; intro ts
    arithmetic_geometry

theorem keccakWeight_topology (w : Weights) (localPt laneEq zEq : List Val) :
    FixedBuild (w.atPoint localPt laneEq zEq) := by
  cases w with
  | dense => unfold Weights.atPoint; exact (keccakRow_topology ..).bindEq (fun _ => dot_topology ..)
  | transposed lanes point z =>
    unfold Weights.atPoint
    have parity (p : Val) (k : Nat) : FixedBuild (if k = 1 then pure p else (Val.constant 1).add p) := by
      split
      · exact .pure rfl
      · apply add_topology
    apply Mirrors.bindEq
    · apply Mirrors.mapListEq; rintro ⟨a,b⟩
      apply Mirrors.bindEq
      · apply Mirrors.mapListEq; intro i
        exact (parity a (i/2)).bindEq fun x => (parity b (i%2)).bindEq fun y => mul_topology x y
      · intro terms; exact .pure rfl
    · intro factors
      apply (shifts_geometry lanes laneEq).bindEq; intro ts
      apply Mirrors.bindEq
      · apply Mirrors.forInEq; rintro ⟨c,k⟩ ⟨cache,total⟩
        cases lookup : cache[k]! with
        | none =>
          simp only [lookup]
          exact (correlation_geometry factors k).bindEq fun v => (mul_topology c v).bindEq fun m =>
            (add_topology total m).bindEq fun _ => .pure rfl
        | some v =>
          simp only [lookup,pure_bind]
          exact (mul_topology c v).bindEq fun m => (add_topology total m).bindEq fun _ => .pure rfl
      · intro _; exact .pure rfl

theorem keccakWindows_topology (windows : Nat → List LeanVM.Protocol.Verifier.Window) (ws : List Val) (n : Nat) :
    FixedBuild (weightsOf windows ws n) := by
  simp only [weightsOf,Std.Legacy.Range.forIn_eq_forIn_range']
  arithmetic_geometry

end VerifierCircuit.Proof
