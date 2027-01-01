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
(`LevelCode.listMax`) and the product loop of `induced_weight` (`foldl_colFactor`).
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

/-!
## The verifier's weights

The deployed verifier (`LeanPcs.Protocol.Verifier`, transcribing `verify_whir`,
`crates/verifier/src/whir.rs`) evaluates three kinds of weights at the terminal point. The facts
on them are upstream's, for example `LeanVM.Protocol.Whir.Sound.isMultiaffine_inducedWeight` and
`LeanVM.Protocol.Whir.Sound.sum_inducedWeight_mul`. The loop of `induced_weight` over the
coordinates is a product of column factors (`foldl_colFactor`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanPcs.Field Finset CompPoly CMlPolynomialEval
open LeanVM.Protocol.KeccakHash (digestHalves)

/-! ### The induced weight -/

/-- The product loop of `induced_weight` over the coordinates from `s`. -/
private theorem foldl_colFactor (q : ℕ) : ∀ (l : List E) (s k : ℕ) (w : E), l.length ≤ k →
    (List.zip l ((List.range' s k).map fun i ↦ normVanishingAt i (K.ofBits q))).foldl
        (fun product (cv : E × K) ↦ product * (1 + cv.1 * ofK (1 + cv.2))) w =
      w * ∏ i ∈ Finset.range l.length, colFactor q (s + i) (l.getD i 0)
  | [], _, _, w, _ => by simp
  | c :: l, s, k + 1, w, h => by
    rw [List.range'_succ, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      foldl_colFactor q l (s + 1) k _ (by simpa using h), List.length_cons,
      Finset.prod_range_succ']
    simp only [List.getD_cons_zero, Nat.add_zero, List.getD_cons_succ, colFactor, ofK_add]
    rw [show (ofK 1 : E) = 1 from map_one (algebraMap K E)]
    have : ∀ i : ℕ, s + 1 + i = s + (i + 1) := fun i ↦ by omega
    simp only [this]
    ring
  | _ :: _, _, 0, _, h => by simp at h

end

end

end LeanPcs.Protocol.Whir.Sound
