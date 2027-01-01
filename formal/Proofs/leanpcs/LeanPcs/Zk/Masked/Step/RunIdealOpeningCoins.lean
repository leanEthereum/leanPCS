module

public import LeanPcs.Zk.Masked.Step.RunIdealOpening
public import LeanPcs.Zk.Masked.Step.MerkleWalk
public import LeanPcs.Complete.Levels
public import LeanVM.Prover.Mle
public import LeanPcs.Zk.Step.MerkleFollows
public import LeanPcs.Zk.Masked.WithHash
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Zk.Masked.Step.LazyOracle
public import LeanPcs.OpenPruned
public import LeanPcs.Complete.Coupling
public import LeanPcs.Complete.Moves
public import LeanVM.ToMathlib.List
public import LeanVM.Protocol.KeccakHash
public import LeanPcs.Zk.Step.LazyWalk
public import LeanPcs.Zk.Masked.Stop.IdealEvent
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Step.RunIdealOpeningCoins
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec

/-!
# The ideal driver's challenges of level `0`

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.RunIdealOpeningCoins`'s, which this module imports.

`idealDriver_coins_le_proved`, step S4c of the opening from a fresh start
(`RunIdealOpening.lean`): in the ideal driver's run of the script of an
opening, the challenges of level `0` are six uniform fold challenges and positions of the law
`zkQueries`.

* **The bound of a program** (`walkBound`): the probability of an event of the challenges and of
  the positions opened in the committed matrix `0`, along the verifier's program, over uniform
  challenges and every scalar and row read. It composes along `bind` (`walkBound_bind`).
* **The ideal driver's run is within the bound of its program** (`idealRun_le_walkBound`), for a
  script that follows the program until the program ends (`WeakFollows`): a challenge is a
  uniform draw of its own, whether a proof of work left it or not.
* **The bound of the levels** (`walkBound_stop_whirLevels_le`): the fold challenges of the first
  level, the positions that `sampleQueries` gives on uniform challenges, and no opening of the
  committed matrix `0` after that level (`noZero_whirLevels`). The program is worth, at its end,
  one if more challenges make the event hold and zero otherwise (`endValue`).
-/

@[expose] public section

open Security Spec.LeanPcs.Zk

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
  LeanPcs.Protocol.Rpm
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open LeanVM.Prover (Script stackWordFast)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] LeanVM.Prover.stackWordFast

/-! ## The opening -/

/-- The first state of the opening's run. -/
theorem openDriver_eq (n logInvRate : Nat) (levels : Array (Array Digest320)) (p : Vector E n)
    (v : E) (seed : KeccakState) :
    openDriver L n logInvRate levels p v seed =
      ⟨stopInK 0 LeanVM.Parameters.Whir.initialFold
          (Spec.LeanPcs.whirLevels (n + 2) (((zkLevels n logInvRate).head?.map (·.whir.fold)).getD 0)
            (fun x ↦ eqEval (L.point p).toList x) 0 (zkLevels n logInvRate) ⟨v, [], []⟩),
        ⟨seed, [], none⟩,
        [⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩],
        [], [], [], false, false, false⟩ := rfl

/-- **The challenges read are a view**: if the fold challenges `a` first meet `K` at `j`, the
event read at the first `j + 1` of `a` and any later challenges, with no position; otherwise read
at `a` and any later challenges with the positions `qs`: either way the event holds at a view
(`StopView`) of `a` and `qs`. -/
theorem exists_stopView_of_read (B : Level0Coins → Prop)
    (a : Fin LeanVM.Parameters.Whir.initialFold → E) (qs : List Nat)
    (h : match (List.ofFn a).findIdx? (fun x ↦ inK x) with
      | none => ∃ cs', coinsEvent B ([] ++ List.ofFn a ++ cs') qs
      | some j => ∃ cs', coinsEvent B ([] ++ (List.ofFn a).take (j + 1) ++ cs') []) :
    ∃ c, StopView ⟨List.ofFn a, qs⟩ c ∧ B c := by
  split at h
  · rename_i hfind
    obtain ⟨cs', h⟩ := h
    rw [List.nil_append, coinsEvent_append] at h
    exact ⟨_, stopView_of_none hfind, h⟩
  · rename_i j hfind
    obtain ⟨cs', h⟩ := h
    have hj : j < LeanVM.Parameters.Whir.initialFold := by
      have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      rwa [List.length_ofFn] at this
    have h' : B ⟨((List.ofFn a).take (j + 1) ++ cs').take LeanVM.Parameters.Whir.initialFold, []⟩ := h
    refine ⟨⟨((List.ofFn a).take (j + 1) ++ cs').take LeanVM.Parameters.Whir.initialFold, []⟩,
      stopView_of_some (coins := ⟨List.ofFn a, _⟩) hfind ?_ rfl, h'⟩
    show (((List.ofFn a).take (j + 1) ++ cs').take LeanVM.Parameters.Whir.initialFold).take (j + 1) =
      (List.ofFn a).take (j + 1)
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact List.take_left' (by rw [List.length_take, List.length_ofFn]; omega)

/-- **The ideal driver's challenges of level `0`**: the challenges of the history are a view
(`StopView`) of six uniform fold challenges and positions of the law `zkQueries`. -/
theorem idealDriver_coins_le_proved {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) (levels : Array (Array Digest320))
    (p : Vector E choice.n) (v : E) (seed : KeccakState) (table : Vector K (2 ^ (choice.n + 2)))
    (B : Vector E choice.n → Level0Coins → Prop) :
    Pr{let w ← ((tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
          choice.logInvRate (L.point p).toList table).interp (driveIdeal fun _ ↦ (0, []))).run
        (openDriver L choice.n choice.logInvRate levels p v seed)}[B p (coinsOf w.2.heard)] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p coins ↦ ∃ c, StopView coins c ∧ B p c) p}[b] := by
  obtain ⟨first, tail, hl, hfold, -, -, htail⟩ := ladder_zkValid hvalid.zk
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = LeanVM.Parameters.Whir.initialFold := hfold
  have hzl : zkLevels choice.n choice.logInvRate =
      ⟨⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩, bits⟩ :: tail := by
    simp only [zkLevels, hl, Option.getD_some]
  have hheight : zkHeight choice.n choice.logInvRate =
      levelHeight (choice.n + 2) ⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩ := by
    simp only [zkHeight, hzl, List.head?_cons, Option.map_some, Option.getD_some]
  -- the script follows the program until it ends
  have hwf : WeakFollows
      (stopScript 0 LeanVM.Parameters.Whir.initialFold
        (proveWhir (⟨⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          table.toArray (L.point p).toList))
      (stopInK 0 LeanVM.Parameters.Whir.initialFold
        (Spec.LeanPcs.verifyWhir (⟨⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩, bits⟩ :: tail)
          (choice.n + 2) (L.point p).toList v))
      [(levelHeight (choice.n + 2) ⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate 64 table.toArray)] :=
    weakFollows_stopScript _ _ _ _ _
      (proveWhir_weakFollows (shape := ⟨choice.n + 2, choice.logInvRate⟩) hvalid.zk.1 hl table _
        (by simp) v)
  -- the run is within the bound of the levels
  have key := idealRun_le_walkBound (coinsEvent (B p)) (endValue (coinsEvent (B p)))
    (one_le_endValue _) _ _ _ seed [] _ [] [] [] false (pure none) hwf (.inl rfl)
    (show [(levelHeight (choice.n + 2) ⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate 64 table.toArray)].map (·.1) =
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩ : Tree)].map (·.height) by
      simp [hheight])
  rw [pure_bind] at key
  rw [openDriver_eq, tableMoves, hzl]
  refine (key.trans (walkBound_stop_whirLevels_le _ _ _ _
    ⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩ _ _ htail _ rfl _ _)).trans ?_
  -- the positions are those of `zkQueries`, and the challenges read are a view
  have hzq : zkQueries choice.n choice.logInvRate =
      (fun r : Option (List Nat) ↦ (r.getD []).map
          (· % 2 ^ levelHeight (choice.n + 2) ⟨LeanVM.Parameters.Whir.initialFold, rate, queries⟩)) <$>
        sampleRun (sampleQueries (choice.n + 2 - LeanVM.Parameters.Whir.initialFold + rate) queries) := by
    simp only [zkQueries, hzl, List.head?_cons, hheight]
  rw [idealCoins, hzq]
  simp only [bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono _ _ _ fun a ↦ prEvent_mono _ _ _ fun r ↦ ?_
  exact exists_stopView_of_read (B p) a _

end LeanPcs.Zk.Masked

end
