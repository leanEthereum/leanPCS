-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import LeanPcs
import LeanVM.Parameters.CleanField
import LeanPcs.Sponge320
import Common.DigestBytes
import Common.FieldBridge
import Common.FieldBridgeK
import Common.FieldLaws
import Common.FieldModulus
import Common.Fold
import Common.Game2
import Common.Indiff
import Common.Indiff2.Bound
import LeanPcs.Interactive
import Common.KBits
import LeanPcs.Protocol.Rpm.Lanes
import Common.Lemmas
import Common.MonadMorphism
import Common.Prob
import Common.Probability
import Common.QueryCost
import Common.RandomPermutation
import LeanPcs.RandomPermutationEager
import Common.RomComm
import Common.SimDefs
import Common.Transfer
import Common.TwoHash.Defs
import Common.TwoHash.Indiff.Games
import Common.TwoHash.Indiff.Main
import Common.TwoHash.Indiff.Support
import Common.TwoHash.Sponge
import LeanPcs.Weight
import LeanPcs.Complete.Cost
import LeanPcs.Complete.CostCalls
import LeanPcs.Complete.CostProgram
import LeanPcs.Complete.CostRun
import LeanPcs.Complete.Coupling
import LeanPcs.Complete.Deterministic
import LeanPcs.Complete.ExpReplay
import LeanPcs.Complete.ExpTools
import LeanPcs.Complete.Experiment
import LeanPcs.Complete.Honest
import LeanPcs.Complete.Levels
import LeanPcs.Complete.Moves
import LeanPcs.Complete.Potential
import LeanPcs.Complete.Run
import LeanPcs.Complete.Theorem
import LeanPcs.Complete.ZkExperiment
import LeanPcs.Complete.ZkInner
import LeanPcs.Complete.ZkRefusal
import LeanPcs.Complete.ZkRefusalEmbed
import LeanPcs.Complete.ZkRefusalLazy
import LeanPcs.Complete.ZkTheorem
import LeanPcs.Complete.ZkUnfold
import LeanVM.Facts.Lanes
import LeanVM.Facts.Verifier
import LeanPcs.Field
import LeanVM.Generated
import LeanVM.Parameters.Generator
import LeanVM.GetElemDecide
import LeanPcs.Kit
import LeanPcs.Ladder
import LeanVM.Parameters.MulN
import LeanVM.Parameters.MulNBits
import LeanVM.Parameters.MulNPoly
import LeanPcs.Natural
import LeanPcs.OpenPruned
import LeanPcs.Params.Check
import LeanPcs.Params.Deployed
import LeanPcs.Params.Table
import LeanVM.Parameters.PohligHellman
import LeanVM.Parameters.PowN
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Compile.Cost
import LeanPcs.Protocol.Compile.Prog
import LeanPcs.Protocol.Compile.Prover
import LeanPcs.Protocol.Compile.Rom.Complete
import LeanPcs.Protocol.Compile.Rom.Encoding
import LeanPcs.Protocol.Compile.Rom.Extract
import LeanPcs.Protocol.Compile.Rom.Final
import LeanPcs.Protocol.Compile.Rom.History
import LeanPcs.Protocol.Compile.Rom.Potential
import LeanPcs.Protocol.Compile.Rom.Prover
import LeanPcs.Protocol.Compile.Rom.RunBind
import LeanPcs.Protocol.Compile.Rom.RunC
import LeanPcs.Protocol.Compile.Rom.SoundG
import LeanPcs.Protocol.Compile.Rom.Step
public import LeanVM.Protocol.Compile.Spec
public import LeanVM.Protocol.Compile.SpecRules.Basic
public import Mathlib.Tactic.GCongr
public import LeanVM.Protocol.Compile.SpecRules.Bind
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanVM.Protocol.Compile.SpecRules.Cert
import LeanPcs.Protocol.Compile.SpecRules.Grind
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanVM.Protocol.Compile.SpecRules.Leaves
import LeanVM.Protocol.EndToEnd.Candidates
import LeanVM.Protocol.EndToEnd.Claims
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Protocol.EndToEnd.Complete.Sumcheck
import LeanVM.Protocol.EndToEnd.Complete.TableMath
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.EndToEnd.Front.LayoutStack
import LeanPcs.Protocol.EndToEnd.Front.RingWeight
public import LeanVM.Protocol.ToArkLib.Whir.Ood
public import LeanVM.Protocol.Whir.Sound.Prob
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Data.Set.Card
public import LeanVM.Protocol.EndToEnd.Front.OodBind
import LeanVM.Protocol.EndToEnd.Sound.Moves
import LeanPcs.Protocol.EndToEnd.Sound.Transport
import LeanVM.Protocol.Errors
import LeanVM.Protocol.ExperimentBridge
import LeanVM.Protocol.ExperimentRpm
import LeanVM.Protocol.ExperimentVcv
import LeanVM.Protocol.Field
import LeanVM.Protocol.FieldOracle
import LeanPcs.Protocol.HashKit
import LeanVM.Protocol.Keccak.Bits
import LeanVM.Protocol.Keccak.Linear
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.KeccakHash
public import LeanPcs.Protocol.OpenWithHash
public import Spec.Prover.Run
public import LeanVM.Semantics.Lemmas
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import LeanVM.Protocol.OpenPruned
public import LeanVM.Facts.LanesOf
import LeanPcs.Protocol.OpenWithHashC
import LeanVM.Protocol.RingFields
import LeanVM.Protocol.RingMap
import LeanVM.Protocol.RingVerifier
import LeanPcs.Protocol.Rpm.CostBase
import LeanPcs.Protocol.Rpm.Discipline
import LeanPcs.Protocol.Rpm.Duplex
import LeanPcs.Protocol.Rpm.Game
import LeanPcs.Protocol.Rpm.Generic
import LeanPcs.Protocol.Rpm.Kit
import LeanPcs.Protocol.Rpm.KitTransfer
import LeanPcs.Protocol.Rpm.RomRelabel
import LeanPcs.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.ToArkLib.FrobeniusMap
import LeanVM.Protocol.ToArkLib.Whir.Counting
import LeanVM.Protocol.ToArkLib.Whir.Fold
import LeanPcs.Protocol.ToArkLib.Whir.FoldInterleaved
import LeanVM.Protocol.ToArkLib.Whir.Interleaved
import LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount
import LeanPcs.Protocol.ToClean.ComponentPolynomial
import LeanVM.Protocol.ToCompPoly.BitProductTable
import LeanVM.Protocol.ToCompPoly.Multilinear
import LeanVM.Protocol.ToCompPoly.PowerBatching
import LeanPcs.Protocol.ToVCVio.Rom.FreshEvent
import LeanPcs.Protocol.ToVCVio.Rom.LoggedOracle
import LeanPcs.Protocol.ToVCVio.Rom.Potential
import LeanVM.Protocol.Verifier.Cost
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.ColumnWeight
import LeanVM.Protocol.Whir.Complete.Encoding
import LeanPcs.Protocol.Whir.Complete.Levels
import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Protocol.Whir.Complete.Rounds
import LeanVM.Protocol.Whir.Complete.Script
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.Protocol.Whir.NovelCode
import LeanVM.Protocol.Whir.NovelSpan
import LeanPcs.Protocol.Whir.Params.Cert
import LeanPcs.Protocol.Whir.Params.Deployed
import LeanPcs.Protocol.Whir.Params.Unique
import LeanVM.Protocol.Whir.Sound.Candidates
import LeanPcs.Protocol.Whir.Sound.Descent
import LeanPcs.Protocol.Whir.Sound.FoldRound
import LeanVM.Protocol.Whir.Sound.Lanes
import LeanPcs.Protocol.Whir.Sound.Novel
import LeanVM.Protocol.Whir.Sound.Queries
import LeanPcs.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Whir.Sound.Sumcheck
import LeanPcs.Protocol.Whir.Sound.Tuple
import LeanPcs.Protocol.Whir.Sound.Weights
import LeanVM.Protocol.Whir.Subspace
import LeanVM.Protocol.Whir.SubspaceAt
import LeanPcs.RomCalls
import LeanPcs.RpmCalls
import LeanPcs.Sound.AnyProgram
import LeanPcs.Sound.Bound
import LeanPcs.Sound.Break
import LeanPcs.Sound.Calls
import LeanPcs.Sound.Cert
import LeanPcs.Sound.Engine
import LeanPcs.Sound.EngineBound
import LeanPcs.Sound.Extractor
import LeanPcs.Sound.FoldGrind
import LeanPcs.Sound.Levels
import LeanPcs.Sound.Main
import LeanPcs.Sound.Moves
import LeanPcs.Sound.Natural
import LeanPcs.Sound.PcsExtractor
import LeanPcs.Sound.RootHit
import LeanPcs.Sound.Rpm.Commit
import LeanPcs.Sound.Rpm.Det
import LeanPcs.Sound.Rpm.Experiment
import LeanPcs.Sound.Rpm.Rom
import LeanPcs.Sound.Rpm.Transfer
import LeanPcs.Sound.Seedings
import LeanPcs.Sound.StackClaim
import LeanPcs.Sound.Verifier
import LeanPcs.Sound.VerifierCost
import LeanPcs.Sound.VerifierDuplex
import LeanPcs.Sound.VerifierPack
import LeanPcs.Sound.VerifierReal
import LeanPcs.Sound.VerifierRun
import LeanVM.ToMathlib.Array
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import LeanVM.ToMathlib.Nat
import LeanPcs.WhirProver.Keccak.Reduction
import LeanVM.Prover.Mle
import LeanPcs.WhirProver.Ntt
import LeanPcs.WhirProver.WeightTable
import LeanVM.Prover.WhirTables
import LeanPcs.WithHash
import LeanPcs.Zk.Alg.Bad
import LeanPcs.Zk.Alg.BadConds
import LeanPcs.Zk.Alg.BadCount
import LeanPcs.Zk.Alg.Cancel
import LeanPcs.Zk.Alg.Conds
import LeanPcs.Zk.Alg.Count
import LeanPcs.Zk.Alg.Cube
import LeanPcs.Zk.Alg.Frobenius
import LeanPcs.Zk.Alg.Interp
import LeanPcs.Zk.Alg.Layout
import LeanPcs.Zk.Alg.Lines
import LeanPcs.Zk.Alg.Sep
import LeanPcs.Zk.Alg.Steer
import LeanPcs.Zk.Alg.View
import LeanPcs.Zk.AlgFacts
import LeanPcs.Zk.AlgInterface
import LeanPcs.Zk.Calls
import LeanPcs.Zk.Coupling
import LeanPcs.Zk.ExistsData
import LeanPcs.Zk.FirstMessage
import LeanPcs.Zk.Hybrids
import LeanPcs.Zk.IdealWorld
import LeanPcs.Zk.Invisible
import LeanPcs.Zk.Lanes320
import LeanPcs.Zk.Main
import LeanPcs.Zk.Masked.AlgInterface
import LeanPcs.Zk.Masked.Calls
import LeanPcs.Zk.Masked.Coupling
import LeanPcs.Zk.Masked.Hybrids
import LeanPcs.Zk.Masked.Instance
import LeanPcs.Zk.Masked.Layout
import LeanPcs.Zk.Masked.Main
import LeanPcs.Zk.Masked.RefusalHeard
import LeanPcs.Zk.Masked.RefusalRare
import LeanPcs.Zk.Masked.Simulator
import LeanPcs.Zk.Masked.Step.BadSplit
import LeanPcs.Zk.Masked.Step.EnvLift
import LeanPcs.Zk.Masked.Step.EnvNatural
import LeanPcs.Zk.Masked.Step.EverBad
import LeanPcs.Zk.Masked.Step.FirstCoeff
import LeanPcs.Zk.Masked.Step.FixedAnswer
import LeanPcs.Zk.Masked.Step.HashedLe
import LeanPcs.Zk.Masked.Step.LazyAccept
import LeanPcs.Zk.Masked.Step.LazyCloseFake
import LeanPcs.Zk.Masked.Step.LazyCosts
import LeanPcs.Zk.Masked.Step.LazyOracle
import LeanPcs.Zk.Masked.Step.LazyRun
import LeanPcs.Zk.Masked.Step.LazyTrees
import LeanPcs.Zk.Masked.Step.LazyWalk
import LeanPcs.Zk.Masked.Step.LeafBad
import LeanPcs.Zk.Masked.Step.LeafEnv
import LeanPcs.Zk.Masked.Step.LeafHiding
import LeanPcs.Zk.Masked.Step.LeafOpen
import LeanPcs.Zk.Masked.Step.M1Defs
import LeanPcs.Zk.Masked.Step.M1Env
import LeanPcs.Zk.Masked.Step.M1Hits
import LeanPcs.Zk.Masked.Step.M1Le
import LeanPcs.Zk.Masked.Step.M1Leaf
import LeanPcs.Zk.Masked.Step.M1Plain
import LeanPcs.Zk.Masked.Step.M1Quiet
import LeanPcs.Zk.Masked.Step.M1World
import LeanPcs.Zk.Masked.Step.M2Defs
import LeanPcs.Zk.Masked.Step.M2Le
import LeanPcs.Zk.Masked.Step.M2Planted
import LeanPcs.Zk.Masked.Step.MerkleCoupled
import LeanPcs.Zk.Masked.Step.MerkleDefs
import LeanPcs.Zk.Masked.Step.MerkleGame
import LeanPcs.Zk.Masked.Step.MerkleRel
import LeanPcs.Zk.Masked.Step.MerkleUntilBad
import LeanPcs.Zk.Masked.Step.MerkleWalk
import LeanPcs.Zk.Masked.Step.RomCloseLazy
import LeanPcs.Zk.Masked.Step.RunIdeal
import LeanPcs.Zk.Masked.Step.RunIdealAnnounce
import LeanPcs.Zk.Masked.Step.RunIdealChoice
import LeanPcs.Zk.Masked.Step.RunIdealDefs
import LeanPcs.Zk.Masked.Step.RunIdealDriver
import LeanPcs.Zk.Masked.Step.RunIdealHit
import LeanPcs.Zk.Masked.Step.RunIdealOpening
import LeanPcs.Zk.Masked.Step.RunIdealOpeningCoins
import LeanPcs.Zk.Masked.Step.RunIdealOpeningStep
import LeanPcs.Zk.Masked.Step.RunIdealPlant
import LeanPcs.Zk.Masked.Step.RunIdealQueries
import LeanPcs.Zk.Masked.Step.RunIdealStart
import LeanPcs.Zk.Masked.Step.RunIdealSteps
import LeanPcs.Zk.Masked.Step.Strategy
import LeanPcs.Zk.Masked.Stop.IdealEvent
import LeanPcs.Zk.Masked.Stop.LazyWalk
import LeanPcs.Zk.Masked.Stop.Real
import LeanPcs.Zk.Masked.Transfer
import LeanPcs.Zk.Masked.WithHash
import LeanPcs.Zk.Masks
import LeanPcs.Zk.Moves
import LeanPcs.Zk.Refusal
import LeanPcs.Zk.RefusalFit
import LeanPcs.Zk.Shapes
import LeanPcs.Zk.Simulator
import LeanPcs.Zk.Step.BadSplit
import LeanPcs.Zk.Step.EverBad
import LeanPcs.Zk.Step.FirstCoeff
import LeanPcs.Zk.Step.FixedAnswer
import LeanPcs.Zk.Step.Fresh
import LeanPcs.Zk.Step.HashedLe
import LeanPcs.Zk.Step.IdealOpening
import LeanPcs.Zk.Step.LazyCloseFake
import LeanPcs.Zk.Step.LazyOracle
import LeanPcs.Zk.Step.LazyWalk
import LeanPcs.Zk.Step.LeafEnv
import LeanPcs.Zk.Step.LeafHiding
import LeanPcs.Zk.Step.LeafOpen
import LeanPcs.Zk.Step.M1Defs
import LeanPcs.Zk.Step.M1Env
import LeanPcs.Zk.Step.M1Hits
import LeanPcs.Zk.Step.M1Le
import LeanPcs.Zk.Step.M1Leaf
import LeanPcs.Zk.Step.M1Plain
import LeanPcs.Zk.Step.M1Quiet
import LeanPcs.Zk.Step.M1World
import LeanPcs.Zk.Step.M2Defs
import LeanPcs.Zk.Step.M2Rows
import LeanPcs.Zk.Step.MerkleCoupled
import LeanPcs.Zk.Step.MerkleDefs
import LeanPcs.Zk.Step.MerkleFollows
import LeanPcs.Zk.Step.MerkleLog
import LeanPcs.Zk.Step.MerkleRel
import LeanPcs.Zk.Step.MerkleWalk
import LeanPcs.Zk.Step.RunIdeal
import LeanPcs.Zk.Step.RunIdealChoice
import LeanPcs.Zk.Step.RunIdealDefs
import LeanPcs.Zk.Step.RunIdealDriver
import LeanPcs.Zk.Step.RunIdealHit
import LeanPcs.Zk.Step.RunIdealInv
import LeanPcs.Zk.Step.RunIdealOpening
import LeanPcs.Zk.Step.RunIdealOpeningCoins
import LeanPcs.Zk.Step.RunIdealPlant
import LeanPcs.Zk.Step.RunIdealQueries
import LeanPcs.Zk.Step.RunIdealSeed
import LeanPcs.Zk.Step.Strategy
import LeanPcs.Zk.Stop.Defs
import LeanPcs.Zk.Stop.IdealEvent
import LeanPcs.Zk.Stop.Program
import LeanPcs.Zk.Stop.Real
import LeanPcs.Zk.Transfer
import LeanPcs.Zk.WithHash
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `LeanPcs`

Every declaration of `LeanPcs`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`LeanPcs` library, so `lake build LeanPcs` runs the audit; it pins the axioms of the end theorem.
-/

#audit_axioms LeanPcs

/-- info: 'LeanPcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_hold
