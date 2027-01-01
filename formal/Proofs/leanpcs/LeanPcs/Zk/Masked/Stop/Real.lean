module

public import LeanPcs.Zk.Masked.WithHash
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Zk.Masked.Step.MerkleWalk
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Masked.Step.LazyOracle
public import LeanPcs.OpenPruned
public import LeanPcs.Complete.Coupling
public import LeanPcs.Complete.Moves
public import LeanVM.ToMathlib.List
public import LeanVM.Protocol.KeccakHash
public import LeanPcs.Zk.Step.LazyWalk
public import LeanPcs.Zk.Masked.Calls
public import LeanPcs.Zk.Masked.Hybrids
public import LeanPcs.Zk.Shapes
public import LeanPcs.RandomPermutationEager
public import LeanPcs.Zk.Stop.Real
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec

/-!
# The real world with the stopped opening

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Stop.Real`'s, which this module imports.

The honest prover of the layout, with the opening stopped at the first fold challenge of level
`0` in `K` (`zkProveStopH`), gives the proof the honest prover gives, for every tree hash and
every permutation fixed from the start (`zkProveH_eq_stop`): where a fold challenge is in `K`
both give none.

* `runFromH_stop_cases`: the prover's run on the stopped program and script is the run on the
  program and script, or its bytes start every proof of that run and the verifier's run of the
  stopped program rejects whatever follows them.
* `runH_stopInK_of_tracks`: where the verifier's run of a program returns a value whose reported
  challenges (`Tracks`) are outside `K`, its run of the stopped program returns the same.
* `zkProveH_eq_stop`: the honest prover's proof with the opening stopped is its proof.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open LeanVM.Prover (Script)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## For every permutation, the same proof -/

section Fixed

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)

/-- **For every tree hash and every permutation, the honest prover and the stopped one give the
same proof**, on an admitted layout: where no fold challenge of level `0` is in `K` the two runs
are one, and where one is both give none. -/
theorem zkProveH_eq_stop {n logInvRate : ℕ} (hvalid : L.Valid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : ℕ) :
    maskedProveH L (M := Id) H π committed p fuel =
      zkProveStopH L (M := Id) H π committed p fuel := by
  obtain ⟨first, rest, hl, hfold, -, -, -⟩ := ladder_zkValid hvalid.zk
  unfold maskedProveH zkProveStopH
  split
  · rfl
  · simp only [Prover.proveH, proveStopH, verifyFoldsH, hl, id_bind_eq]
    generalize Spec.LeanPcs.claimSeedWith π _ _ _ = seed
    have hT := tracks_verifyWhir (p := fun _ ↦ True) (fun _ ↦ trivial) first rest hfold (n + 2)
      (L.point p).toList (committed.claimAt (L.point p)).value
    rcases runFromH_stop_cases H π fuel (Spec.LeanPcs.verifyWhir (first :: rest) (n + 2)
      (L.point p).toList (committed.claimAt (L.point p)).value) 0 LeanVM.Parameters.Whir.initialFold
      (some (proveWhir (first :: rest) (n + 2) committed.words.toArray (L.point p).toList))
      ⟨seed, [], none⟩ [committed.tree] with
      h | ⟨front, hf, hp, hb⟩
    · simp only [Option.map_some] at h
      rw [h]
      rfl
    · simp only [Option.map_some] at hf hp
      rw [hf]
      dsimp only
      have e := endOf_none H π (Spec.LeanPcs.verifyWhir (first :: rest) (n + 2) (L.point p).toList
        (committed.claimAt (L.point p)).value) hT
        ⟨seed, [], none⟩
        [(committed.commitment.root, levelHeight (n + 2) first.whir, Shape.lanes ⟨n + 2, logInvRate⟩)]
        front (fun back roots ↦ hb back roots {})
      have e0 := e []
      rw [List.append_nil] at e0
      split
      · next proof hR1 =>
        obtain ⟨back, rfl⟩ := hp proof hR1
        exact (e back).trans e0.symm
      · exact e0.symm

end Fixed

end LeanPcs.Zk.Masked

end