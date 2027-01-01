module

public import LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount
import LeanPcs.Field
public import LeanVM.Protocol.Whir.NovelBasis
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.OracleReduction.OracleInterface
public import CompPoly.Multilinear.Basic
import VCVio.OracleComp.Constructions.SampleableType
public import LeanVM.Protocol.Whir.ColumnWeight
public import LeanVM.Protocol.EndToEnd.Claims
public import Spec.Verifier.Whir
import Spec.Verifier.Transcript
import LeanVM.Protocol.Whir.SubspaceAt
public import LeanVM.Protocol.Whir.Sound.Sumcheck
import Mathlib.Tactic
import LeanVM.ToMathlib.List
public import LeanVM.Protocol.Whir.Sound.Weights

/-!
# The code of a level and the verifier's weights

The code of a level and the facts on the verifier's weights are upstream's, in
`LeanVM.Protocol.Whir.Sound`. This module adds the list bound of a level's rounds
(`LevelCode.listMax`).
-/

namespace LeanPcs.Protocol.Whir.Sound
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-!
## The code of a level

Annex B of leanVM's specification,
`sec:soundness`, "Thresholds", for the deployed code: level `i` commits `2^ℓ` lanes, each the
encoding `enc κ R` of a message on `κ` variables (`κ` the variables left after the level's
folds), on the domain `D_{κ,R}` of `n = 2^(κ+R)` points (`domain κ R`). Its rounds, and the list
it starts on, are analysed at the degree `d = 2^κ − 1` and the one threshold `A`: a plain fold
keeps a tuple's agreement set exactly outside few challenges
(`exists_pair_of_lineExact_interleaved`), so no round loses a column.

The code is upstream's `LeanVM.Protocol.Whir.Sound.LevelCode` (`κ`, `R`, `ℓ`, `A`, with
`κ + R ≤ 64`), and `listMax` is its list bound.
-/

section

open LeanVM.Parameters Finset LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)

namespace LevelCode

variable (P : LevelCode)

/-- The list bound of the level's rounds, `listBound(n, A, d)`: one in the unique-decoding regime
`n + d < 2 A`, the Johnson count `jl(n, A, d)` otherwise. -/
abbrev listMax : ℕ := listBound P.n P.A P.deg

end LevelCode

end

end

end LeanPcs.Protocol.Whir.Sound
