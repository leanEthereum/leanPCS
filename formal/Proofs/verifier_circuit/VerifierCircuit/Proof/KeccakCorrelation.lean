module

public import VerifierCircuit.Proof.KeccakCarry
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem round_zero (u v : E) (f : List E) : carryRoundValues 0 [u,v] f =
    [u * f.getD 0 0 + u * f.getD 3 0 + v * f.getD 1 0,v * f.getD 2 0] := by
  simp [carryRoundValues,carryUpdate,List.range_succ,List.getD]

private theorem round_one (u v : E) (f : List E) : carryRoundValues 1 [u,v] f =
    [u * f.getD 1 0,u * f.getD 2 0 + v * f.getD 0 0 + v * f.getD 3 0] := by
  simp [carryRoundValues,carryUpdate,List.range_succ,List.getD]

/-- Enumerate the two choices of the input bit. The low output bit is that bit plus the
shift modulo two; the remaining shift is the quotient after the carry. -/
def shiftedProducts : List (List E) → Nat → E
  | [], _ => 1
  | f :: fs, s =>
    f.getD (s%2) 0 * shiftedProducts fs (s/2) +
    f.getD (2+(s+1)%2) 0 * shiftedProducts fs ((s+1)/2)

private def runCarries : List (List E) → Nat → List E → List E
  | [], _, cs => cs
  | f :: fs, s, cs => runCarries fs (s/2) (carryRoundValues (s%2) cs f)

private theorem carry_index (fs : List (List E)) (shift j : Nat) (cs : List E) :
    (fs.zipIdx j).foldl (fun a (f,k) => carryRoundValues ((shift/2^k)%2) a f) cs =
      runCarries fs (shift/2^j) cs := by
  induction fs generalizing cs j with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.zipIdx_cons,List.foldl_cons,runCarries,ih,Nat.div_div_eq_div_mul,pow_succ]

private theorem run_combinations (fs : List (List E)) (s : Nat) (u v : E) :
    let cs := runCarries fs s [u,v]
    cs.getD 0 0 + cs.getD 1 0 = u * shiftedProducts fs s + v * shiftedProducts fs (s+1) := by
  induction fs generalizing s u v with
  | nil => simp [runCarries,shiftedProducts,List.getD]
  | cons f fs ih =>
    rcases Nat.mod_two_eq_zero_or_one s with he | he
    · have h₁ : (s+1)%2 = 1 := by omega
      have h₂ : (s+1)/2 = s/2 := by omega
      have h₃ : (s+1+1)%2 = 0 := by omega
      have h₄ : (s+1+1)/2 = s/2+1 := by omega
      simp only [runCarries,he,round_zero,ih,shiftedProducts,h₁,h₂,h₃,h₄,Nat.reduceAdd]
      ring
    · have h₁ : (s+1)%2 = 0 := by omega
      have h₂ : (s+1)/2 = s/2+1 := by omega
      have h₃ : (s+1+1)%2 = 1 := by omega
      have h₄ : (s+1+1)/2 = s/2+1 := by omega
      simp only [runCarries,he,round_one,ih,shiftedProducts,h₁,h₂,h₃,h₄,Nat.reduceAdd]
      ring

theorem carryValues_shifted (fs : List (List E)) (shift : Nat) : carryValues fs shift = shiftedProducts fs shift := by
  simp only [carryValues,carry_index,pow_zero,Nat.div_one,run_combinations,one_mul,zero_mul,add_zero]

theorem correlation_shifted (w : Word → UInt64) (h : BaseWords w) (fs : List (Array Val)) (shift : Nat) :
    Reads w (correlation fs shift) (fun y => eval w y = shiftedProducts (fs.map (arrayValues w)) shift) := by
  simpa only [carryValues_shifted] using correlation_reads w h fs shift

end VerifierCircuit.Proof
