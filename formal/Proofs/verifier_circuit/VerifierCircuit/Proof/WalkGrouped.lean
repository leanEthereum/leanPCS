module

public import VerifierCircuit.Proof.WalkRelation
public import VerifierCircuit.Proof.ComposeStock
public import VerifierCircuit.Proof.WalkStackBounds
public import VerifierCircuit.Proof.RingSwitchBounds
public import VerifierCircuit.Proof.KeccakPhase
public import VerifierCircuit.Proof.BusPrerequisites
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open LeanVM.Parameters.Whir (Level)

theorem recordedLayout {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code=some l) :
    l.tableLogHeights = sh.tableLogHeights ∧ ∃ a as', LeanVM.Parameters.Whir.ladder l.stackLog sh.logInvRate = some
    (a::as') := by
  unfold Shape.layout at fixed
  by_cases rate : 1 ≤ sh.logInvRate ∧ sh.logInvRate ≤ 4
  · cases built : LeanVM.Protocol.Verifier.buildLayout code sh.logMemory (sh.tableLogHeights.map (2^·)) with
    | none => simp [rate,built] at fixed
    | some x =>
      by_cases same : x.tableLogHeights=sh.tableLogHeights
      · cases lad : LeanVM.Parameters.Whir.ladder x.stackLog sh.logInvRate with
        | none => simp [rate,built,same,lad,discard] at fixed; contradiction
        | some ls =>
          simp [rate,built,same,lad,discard] at fixed
          change some x=some l at fixed
          cases fixed
          refine ⟨same,?_⟩
          cases ls with
          | cons a as' => exact ⟨a,as',lad⟩
          | nil =>
            unfold LeanVM.Parameters.Whir.ladder at lad
            split at lad <;> try contradiction
            dsimp only at lad
            split at lad <;> try contradiction
            rename_i sameSize
            have len := congrArg (Option.map List.length) lad
            simp only [Option.map_some,Option.some.injEq,List.length_zipWith,List.length_nil,← sameSize,
                Nat.min_self] at len
            simp [LeanVM.Parameters.Whir.ladderShape] at len
      · simp [rate,built,same] at fixed
  · simp [rate] at fixed

end VerifierCircuit.Proof
