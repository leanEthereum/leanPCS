module

public import Pi1.Proof.HonestCore
public import Pi1.Proof.Parts.Deployment
public import Pi1.Statement.Protocol
public import PcsUse.Opening
public import PcsUse.Cost
import Base.Facts

/-!
# The completeness experiment, staged

`Security.Pi1.honestGame` returns the choice and the verdict. **`expI`** is the same experiment with π1's honest
prover staged and its stop named (`IOut.fail`). It runs the setup and the adversary's choice (`stage0`), then the
honest tail over a permutation in any monad (`tailG`). The honest tail is the staged prover (`proveG`) and the verdict
of the two readings (`frameG`). On a deployment of π1 (`IsPi1`) whose prover is the Lean prover (`IsHonest`), the
experiment is `expI`, read (**`honestGame_eq`**).

**`BadBound`** is the bound of the poles that the residual takes.
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest Security
open Security.Pi1
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open PcsUse.Honest (AlwaysE someOr mergeE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw alwaysE_someOr
  run_someOr_bind bind_congr_always)

/-- A stop of the honest run. -/
inductive Stop where
  /-- The setup makes no commitment. -/
  | setup
  /-- The prover stops before its openings. -/
  | prover
  /-- The prover refuses opening `k` (`0` of `C1`, `1` of `C2`, `2` of `F`). -/
  | opening (k : Fin 3)
  deriving DecidableEq

/-- **The outcome with the stop named**, `none` when the proof is made and checked. -/
structure IOut where
  root : Root
  choice : Choice
  fail : Option Stop
  verdict : Bool

/-- The outcome of a stop. -/
def stopAt (root : Root) (choice : Choice) (e : Stop) : IOut := ⟨root, choice, some e, false⟩

/-- **Opening `k` refused.** -/
def Refused (k : Fin 3) (o : IOut) : Prop := o.fail = some (.opening k)

/-- The three values of a list of three. -/
def three {α : Type} : Option (List α) → Option (α × α × α)
  | some [a, b, c] => some (a, b, c)
  | _ => none

section Run

variable {M : Type → Type} [Monad M] (fs : KeccakState → M KeccakState) (wit : Input → Bytes → Option (Array UInt64))
  (c : Circuit)
  (bytecode : List UInt64) (shape : Bytes)

/-- **The honest prover, staged** over `fs`. It computes the IV, the setup at the root, a witness, the stream, `F`'s
commitment, the claims that the verifier reads and one opening of each, and it names each stop. -/
noncomputable def proveG (root : Root) (choice : Choice) : ExceptT IOut M Security.Pi1.Proof := do
  let iv ← (Spec.Chain.chainStateWith fs (ivInput c shape root) : M _)
  let some s := Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) | throw (stopAt root choice .prover)
  let some w := wit choice.1 choice.2 | throw (stopAt root choice .prover)
  let (stream, first, second) ← someOr (streamWith fs fs s c w iv choice.1.toList) (stopAt root choice .prover)
  let fixed ← someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout f) (stackVector _ (s.fixed.getD · 0)))
    (stopAt root choice .prover)
  let (k1, k2, k3) ← someOr (three <$> claimsOf fs s.layout iv choice.1.toList stream) (stopAt root choice .prover)
  let o1 ← someOr (openingWith fs first k1.point) (stopAt root choice (.opening 0))
  let o2 ← someOr (openingWith fs second k2.point) (stopAt root choice (.opening 1))
  let o3 ← someOr (openingWith fs fixed k3.point) (stopAt root choice (.opening 2))
  pure ⟨stream, #v[o1, o2, o3]⟩

/-- `checked` after the claims, over `fs`. -/
def checkClaimsG (a : Attempt) : Option (List Bytes) → M Bool
  | none => pure false
  | some claims => do
    if a.openings.toList.map Prod.fst != claims || !claims.all Spec.Frame.wellFormed then
      return false
    let verdicts ← a.openings.toList.mapM fun (cl, o) ↦ Spec.LeanPcs.verifyBytesWith fs cl o
    return verdicts.all id

/-- **The verdict of the two readings** on an attempt over `fs`. The verifier reading and the run of the recorded
graph at the setup's layout each start from the IV, and each is checked as `checked` checks it. -/
def frameG (root : Root) (a : Attempt) : M Bool :=
  match Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with
  | none => pure false
  | some s => do
    let native ← (Spec.Chain.chainStateWith fs (ivInput c shape root) >>= fun iv ↦
      claimsWith fs s.layout iv a.input.toList a.stream) >>= checkClaimsG fs a
    let recorded ← (Spec.Chain.chainStateWith fs (ivInput c shape root) >>= fun iv ↦
      (Spec.Inner.record s.layout).runWith fs iv a.input.toList a.stream) >>= checkClaimsG fs a
    pure (native && recorded)

/-- The verdict of a proof as the honest tail's outcome. -/
def frameS (root : Root) (choice : Choice) (proof : Security.Pi1.Proof) : ExceptT IOut M IOut := do
  let v ← (frameG fs c bytecode shape root ⟨proof, choice.1⟩ : M _)
  pure ⟨root, choice, none, v⟩

/-- **The honest tail** over `fs` is the staged prover, then the verdict. Its outcome is that of its stop or of the
verdict. -/
noncomputable def tailG (root : Root) (choice : Choice) : M IOut :=
  mergeE <$> (proveG fs wit c bytecode shape root choice >>= frameS fs c bytecode shape root choice).run

end Run

/-! ## The experiment -/

/-- **The setup and the adversary's choice**, a stop if the setup makes no commitment. -/
def stage0 (m : Protocol) (a : Root → Rpm.Comp Choice) : ExceptT IOut Rpm.Comp (Root × Choice) := do
  let (setup, _) ← (m.setup : Rpm.Comp _)
  match setup with
  | none =>
    let choice ← (a default : Rpm.Comp _)
    throw (stopAt default choice .setup)
  | some root =>
    let choice ← (a root : Rpm.Comp _)
    pure (root, choice)

/-- **The staged experiment.** -/
noncomputable def expS (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) (a : Root → Rpm.Comp Choice) : ExceptT IOut Rpm.Comp IOut := do
  let b ← stage0 m a
  let proof ← proveG Rpm.queryPermutation wit c bytecode shape b.1 b.2
  frameS Rpm.queryPermutation c bytecode shape b.1 b.2 proof

/-- **The experiment with its stop named.** -/
noncomputable def expI (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) (a : Root → Rpm.Comp Choice) : Rpm.Comp IOut :=
  mergeE <$> (expS m c bytecode shape wit a).run

/-! ## The staged prover is the prover -/

section Prover

variable {M : Type → Type} [Monad M] [LawfulMonad M] (fs : KeccakState → M KeccakState)
  (wit : Input → Bytes → Option (Array UInt64))
  (c : Circuit) (bytecode : List UInt64) (shape : Bytes)

/-- **The staged prover, read as an option, is the prover** from the IV. -/
theorem toOption_proveG (root : Root) (choice : Choice) :
    Except.toOption <$> (proveG fs wit c bytecode shape root choice).run =
      Spec.Chain.chainStateWith fs (ivInput c shape root) >>= fun iv ↦
        proveWith c bytecode shape wit fs fs iv root choice.1 choice.2 := by
  unfold proveG proveWith
  rw [Base.run_lift_bind, map_bind]
  refine bind_congr fun iv ↦ ?_
  rcases Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · simp only [ExceptT.run_throw, map_pure]
    rfl
  rcases wit choice.1 choice.2 with _ | w
  · simp only [ExceptT.run_throw, map_pure]
    rfl
  simp only [run_someOr_bind, bind_map_left]
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨stream, first, second⟩
  · simp only [map_pure]
    rfl
  dsimp only
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | fixed
  · simp only [map_pure]
    rfl
  dsimp only
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, l⟩⟩⟩⟩⟩ <;>
    try (simp only [three, map_pure]; rfl)
  dsimp only [three]
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o1
  · simp only [map_pure]
    rfl
  dsimp only
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o2
  · simp only [map_pure]
    rfl
  dsimp only
  rw [map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o3
  · simp only [map_pure]
    rfl
  simp only [ExceptT.run_pure, map_pure]
  rfl

end Prover

/-- **Every stop of the staged prover is the choice's**, with the verdict `false`. -/
theorem alwaysE_proveG (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit) (bytecode : List UInt64)
    (shape : Bytes) (root : Root) (choice : Choice) :
    AlwaysE (proveG Rpm.queryPermutation wit c bytecode shape root choice) fun z ↦ ∃ e, z = stopAt root choice e := by
  unfold proveG
  refine alwaysE_bind (alwaysE_lift _ _) fun iv ↦ ?_
  split
  swap
  · exact alwaysE_throw ⟨_, rfl⟩
  split
  swap
  · exact alwaysE_throw ⟨_, rfl⟩
  refine alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun x ↦ ?_
  refine alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun fixed ↦ ?_
  refine alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun k ↦ ?_
  refine alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun o1 ↦ ?_
  refine alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun o2 ↦ ?_
  exact alwaysE_bind (alwaysE_someOr _ ⟨_, rfl⟩) fun o3 ↦ alwaysE_pure _ _

/-! ## The readings on a deployment of π1 -/

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {wit : Input → Bytes → Option (Array UInt64)}

/-- `checked` reads the claims as a list. -/
theorem checked_eq' (r : Reading) (root : Root) (a : Attempt) :
    checked m r Rpm.queryPermutation root a =
      m.claimsWith r Rpm.queryPermutation root a.input a.stream >>= fun o ↦
        checkClaimsG Rpm.queryPermutation a (o.map Vector.toList) := by
  unfold checked
  refine bind_congr fun o ↦ ?_
  cases o <;> rfl

/-- **The two readings' verdict is `frameG`'s** on a deployment of π1. -/
theorem checked_checked (hm : IsPi1 m c bytecode shape) (root : Root) (a : Attempt) :
    (do
      let native ← checked m .verifier Rpm.queryPermutation root a
      let recorded ← checked m .recorded Rpm.queryPermutation root a
      pure (native && recorded)) = frameG Rpm.queryPermutation c bytecode shape root a := by
  obtain ⟨s, hs, -, -, -, hver, hrec⟩ := hm.setup root
  unfold frameG
  rw [hs]
  dsimp only
  simp only [checked_eq', Protocol.claimsWith, hm.iv root, bind_assoc, ← hver, ← hrec, bind_map_left]

/-- **The experiment is the staged one, read**, on a deployment of π1 whose prover is the Lean prover. -/
theorem honestGame_eq (hm : IsPi1 m c bytecode shape) (hh : ProvesWith m c bytecode shape wit)
    (a : Root → Rpm.Comp Choice) :
    honestGame m a = (fun o ↦ (o.choice, o.verdict)) <$> expI m c bytecode shape wit a := by
  unfold honestGame expI expS stage0
  simp only [bind_assoc, Base.run_lift_bind, map_bind]
  refine bind_congr fun x ↦ ?_
  obtain ⟨setup, log⟩ := x
  rcases setup with _ | root
  · simp only [liftM, bind_assoc, Base.run_lift_bind, map_bind, ExceptT.run_throw, Base.throw_bind', map_pure]
    rfl
  simp only [liftM, Base.run_lift_bind, map_bind, pure_bind, bind_assoc]
  refine bind_congr fun choice ↦ ?_
  have hK : (fun o ↦ (o.choice, o.verdict)) <$> mergeE <$>
      (proveG Rpm.queryPermutation wit c bytecode shape root choice >>=
        frameS Rpm.queryPermutation c bytecode shape root choice).run =
      (Except.toOption <$> (proveG Rpm.queryPermutation wit c bytecode shape root choice).run) >>= fun o ↦
        match o with
        | none => pure (choice, false)
        | some proof =>
          (fun v ↦ (choice, v)) <$> frameG Rpm.queryPermutation c bytecode shape root ⟨proof, choice.1⟩ := by
    rw [ExceptT.run_bind, Functor.map_map, map_bind, bind_map_left]
    refine bind_congr_always (alwaysE_proveG _ _ _ _ _ _) fun r hr ↦ ?_
    rcases r with e | proof
    · obtain ⟨e', rfl⟩ := hr _ rfl
      rfl
    · simp only [frameS, liftM, Base.run_lift_bind, ExceptT.run_pure, map_bind, map_pure]
      rfl
  rw [hK, toOption_proveG, bind_assoc]
  unfold Protocol.honest
  simp only [hm.iv root, bind_assoc]
  refine bind_congr fun iv ↦ ?_
  rw [hh]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof
  · rfl
  · dsimp only
    rw [← checked_checked hm]
    simp only [map_bind, map_pure]

/-! ## The poles -/

/-- **The honest `α` at `g` is a pole** of the setup at the root, with the witness of the choice and the IV at `g`. -/
def PoleAt (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (g : KeccakState → KeccakState) (root : Root) (choice : Choice) : Prop :=
  ∃ s w, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧ wit choice.1 choice.2 = some w ∧
    alphaAt g s c w (Id.run (Spec.Chain.chainStateWith (permOf g) (ivInput c shape root))) choice.1.toList ∈
      poles s.layout

end Pi1.Proof.Game

namespace Pi1.Proof

open OracleComp
open Spec Spec.Pi1 Pi1.Statement Security Security.Pi1
open Spec.VerifierCircuit (Circuit)

/-- **The bound of the poles.** In the completeness experiment, staged (`Game.expI`) and run against the lazily
sampled permutation, a choice in scope whose honest `α` at the function of the final edges is a pole
(`Game.PoleAt`) has probability at most `(Q + 2^34)/2^160 + (Q + 2^34)^2/2^316`. -/
def BadBound (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) : Prop :=
  ∀ (a : Root → Rpm.Comp Choice) (Q : ℕ), Budget a Q → Q < 2 ^ 200 →
    Pr{let r ← (simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (Game.expI m c bytecode shape wit a))).run []}[InScope m r.1.choice ∧
          Game.PoleAt wit c bytecode shape (LeanPcs.Complete.gOf r.2) r.1.root r.1.choice] ≤
      ENNReal.ofReal (((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 316)

end Pi1.Proof

end
