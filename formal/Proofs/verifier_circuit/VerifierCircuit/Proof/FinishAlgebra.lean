module

public import VerifierCircuit.Proof.FinishTranscript
public import Spec.VerifierCircuit.RingSwitch
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

abbrev FixedBuild {α : Type} (f : Build α) := Mirrors f f Eq

theorem fixed_option {α : Type} (o : Option α) : FixedBuild (liftM o) := by
  cases o with
  | none => constructor; intro _ _ _ _ _ run; contradiction
  | some a => exact .pure rfl

private theorem fixed_fail {α : Type} : FixedBuild (failure : Build α) := by
  constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run

theorem foldPairs_topology {f : Val → Val → Build Val} (h : ∀ x y, FixedBuild (f x y)) (vs : List Val) :
    FixedBuild (foldPairs f vs) := by
  cases vs with
  | nil => exact .pure rfl
  | cons v vs =>
    cases vs with
    | nil => exact fixed_fail
    | cons u vs =>
      exact (h v u).bindEq (fun _ => (foldPairs_topology h vs).bindEq (fun _ => .pure rfl))
termination_by vs.length

theorem sum_topology (xs : List Val) : FixedBuild (sum xs) := Mirrors.foldEq _ _ (fun _ _ => add_topology ..)
theorem product_topology (xs : List Val) : FixedBuild (product xs) := Mirrors.foldEq _ _ (fun _ _ => mul_topology ..)

theorem polyEval_topology (xs : List Val) (r : Val) : FixedBuild (polyEval xs r) :=
  Mirrors.foldEq _ _ (fun _ _ => (mul_topology ..).bindEq (fun _ => add_topology ..))

theorem dot_topology (xs ys : List Val) : FixedBuild (dot xs ys) := by
  unfold dot
  exact (Mirrors.guard _).bindEq (fun _ => Mirrors.foldEq _ _
    (fun (x,y) acc => (mul_topology x y).bindEq (fun _ => add_topology ..)))

theorem mle_topology (xs p : List Val) : FixedBuild (multilinearEval xs p) := by
  unfold multilinearEval
  apply (Mirrors.guard _).bindEq; intro _
  apply Mirrors.bindEq
  · apply Mirrors.foldEq; intro r vs
    exact foldPairs_topology (fun a b => (add_topology a b).bindEq
        (fun t => (mul_topology r t).bindEq (fun _ => add_topology ..))) vs
  · intro result; exact fixed_option _

theorem eqEval_topology (xs ys : List Val) : FixedBuild (eqEval xs ys) := by
  unfold eqEval
  exact (Mirrors.guard _).bindEq (fun _ => Mirrors.foldEq _ _
    (fun (x,_) _ => (add_topology _ x).bindEq (fun _ => (add_topology ..).bindEq (fun _ => mul_topology ..))))

theorem kernel_topology (xs : List Val) : FixedBuild (eqKernel xs) := by
  unfold eqKernel
  apply Mirrors.foldEq; intro r low
  apply Mirrors.bindEq
  · apply Mirrors.mapListEq; intro v
    exact (mul_topology v r).bindEq (fun hi => (add_topology v hi).bindEq (fun _ => .pure rfl))
  · intro _; exact .pure rfl

theorem powers_topology (v : Val) (n : Nat) : FixedBuild (powers v n) := by
  simp only [powers,Std.Legacy.Range.forIn_eq_forIn_range']
  repeat first | apply mul_topology | exact Mirrors.pure rfl | apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

theorem padding_topology (xs bs : List Val) : FixedBuild (paddingWeight xs bs) := by
  unfold paddingWeight
  repeat first | apply Mirrors.guard | apply add_topology | apply mul_topology | exact Mirrors.pure rfl |
    apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

theorem index_topology (xs : List Val) : FixedBuild (indexMle xs) := by
  unfold indexMle
  repeat first | apply add_topology | apply mul_topology | exact Mirrors.pure rfl |
    apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

private theorem frobenius_topology (v : Val) (n : Nat) : FixedBuild (frobenius8 v n) :=
  Mirrors.foldEq _ _ (fun _ v => mul_topology v v)

private theorem psi_topology (v : Val) (g : List Val) : FixedBuild (ringPsi v g) := by
  unfold ringPsi
  repeat first | apply add_topology | apply mul_topology | exact Mirrors.pure rfl |
    apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

private theorem target_topology (s f g : List Val) : FixedBuild (ringTarget s f g) := by
  unfold ringTarget
  apply (Mirrors.mapListEq _ (fun v => psi_topology v g)).bindEq; intro _
  repeat first | apply frobenius_topology | apply polyEval_topology | apply add_topology | apply mul_topology |
    exact Mirrors.pure rfl | apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

private theorem coefficients_topology (f g : List Val) : FixedBuild (ringCoefficients f g) := by
  unfold ringCoefficients
  repeat first | apply frobenius_topology | apply mul_topology | exact Mirrors.pure rfl |
    apply Mirrors.bindEq | apply Mirrors.forInEq | apply Mirrors.mapListEq | intro x

theorem ringWeight_topology (r p cs : List Val) : FixedBuild (ringWeight r p cs) := by
  unfold ringWeight
  repeat first | apply Mirrors.guard | apply add_topology | apply mul_topology | exact Mirrors.pure rfl |
    apply Mirrors.bindEq | apply Mirrors.forInEq | intro x

theorem ringSwitch_topology (p s : List Val) : FixedWalk (ringSwitch p s) := by
  unfold ringSwitch Transcript.samples
  repeat first | apply sample_topology | apply FixedWalk.lift (coefficients_topology ..) |
    apply FixedWalk.lift (target_topology ..) | apply FixedWalk.pure | apply FixedWalk.mapList |
    apply FixedWalk.bind | intro x

end VerifierCircuit.Proof
