module

public import Pi1.Proof.HonestSpecRounds
public import Pi1.Proof.HonestSpecRoundsStacks
public import Pi1.Proof.HonestStream
public import Pi1.Proof.Pi1Setup

/-!
# The Spec prover's stream is the honest stream

The Spec prover of π1 (`Prover.streamWith`) commits the model's `C1` and `C2` (`c1Words_getD_eq`,
`secondStack_getD_eq`) and writes the model's front and draws. Its tail is the honest tail (`sumcheck_eq`). So it
writes the honest prover's stream with the same commitments (**`streamWith_eq`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)

/-- **The Spec prover writes the honest stream** of every witness, with the same commitments of `C1` and `C2`. -/
theorem streamWith_eq {m : Type → Type} [Monad m] [LawfulMonad m] (fs π : KeccakState → m KeccakState)
    {c : Circuit} {bytecode : List UInt64} {shape root : Bytes} {s : Setup}
    (hnew : Setup.new c bytecode shape root = some s) (hfits : SetupFits s) (w : Array UInt64)
    (iv publicInput : Bytes) :
    Spec.Pi1.Prover.streamWith fs π s c w iv publicInput =
      Pi1.Proof.Honest.streamWith π fs s c w iv publicInput := by
  have hv1 : Prover.stackVector (Prover.stackShape s.layout c1) (Prover.c1Words s c w) =
      stackVector _ (c1Words s c w) :=
    congrArg Vector.ofFn (funext fun x ↦ c1Words_getD_eq hnew w x)
  unfold Prover.streamWith streamWith frontWith
  simp only [bind_assoc]
  refine congrArg₂ (· >>= ·) (congrArg (Spec.LeanPcs.Prover.commit π _) hv1) (funext fun o ↦ ?_)
  rcases o with _ | first
  · simp only [pure_bind]
    rfl
  simp only [bind_assoc]
  refine bind_congr fun seed ↦ drawWith_bind_congr fs (.wide 5) _ fun front ch hfront ↦ ?_
  simp only [pure_bind]
  have hv2 : Prover.stackVector (Prover.stackShape s.layout c2)
      (Prover.secondStack s (Prover.c1Words s c w) (front.getD 0 0) (front.getD 1 0) (front.getD 2 0)) =
      stackVector _ (c2At s c w front) :=
    congrArg Vector.ofFn (funext fun x ↦ secondStack_getD_eq hnew hfits w _ _ _ x.isLt)
  refine congrArg₂ (· >>= ·) (congrArg (Spec.LeanPcs.Prover.commit π _) hv2) (funext fun o ↦ ?_)
  rcases o with _ | second
  · rfl
  refine congrArg₂ (· >>= ·) (by simp only [writeRound, drawWith, List.flatMap_nil, List.append_nil]; rfl)
    (funext fun tw ↦ ?_)
  have hc1 : s.layout.packs.rowVars + 3 ≤ s.layout.stacks.getD c1 0 := by
    have hb : 5 * 2 ^ s.layout.packs.rowVars ≤ s.layout.packs.bWords := by
      unfold Keccak.Packs.bWords Keccak.Packs.rowVars Keccak.Packs.tables
      split <;> simp
    have h := trace_le_stack hnew
    have hlt : 2 ^ (s.layout.packs.rowVars + 2) < 2 ^ s.layout.stacks.getD c1 0 := by
      have := Nat.two_pow_pos s.layout.packs.rowVars
      rw [pow_add]
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  refine (congrArg (· >>= _) (sumcheck_eq fs hfits (packs_log_of_new hnew) hc1 (portsOf c w)
    (wordsAt s (c1Words s c w) (c2At s c w) ((front ++ tw.1).take 5)) _ ?_ ?_ (front ++ tw.1)
    [((some (rootHalves (LeanPcs.digestBytes first.commitment.root)), (portsOf c w).drop inputPorts), front),
      ((some (rootHalves (LeanPcs.digestBytes second.commitment.root)), []), tw.1)] rfl rfl tw.2)).trans ?_
  · intro g hg y hy
    rw [List.take_left' (show front.length = 5 from hfront)]
    interval_cases g
    · exact c1Words_getD_eq hnew w y
    · exact secondStack_getD_eq hnew hfits w _ _ _ hy
    · rfl
  · exact (c1Words_size hnew w).le
  rw [bind_assoc]
  exact bind_congr fun x ↦ by rw [pure_bind]; rfl

end Pi1.Proof.Honest

end
