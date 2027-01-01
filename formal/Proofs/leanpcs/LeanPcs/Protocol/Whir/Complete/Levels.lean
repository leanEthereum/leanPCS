/-
  LeanPcs.Protocol.Whir.Complete.Levels

  The honest WHIR levels follow the verifier's: the fold rounds, a non-final level's commitment,
  out-of-domain value, queries and glue, and the final level's check and tail sumcheck.
-/

module

public import LeanVM.Protocol.Whir.Complete.Rounds
public import LeanVM.Protocol.Whir.Complete.Script
public import LeanVM.Protocol.Whir.Complete.Encoding
public import LeanVM.Prover.WhirTables
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Prover.Mle
import LeanPcs.WhirProver.Ntt
import Mathlib.Algebra.CharP.Two
public import LeanVM.Protocol.Whir.Complete.Levels
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Prog

/-!
# The honest levels

A level's fold rounds and the final level's tail are the same prover, a sumcheck on the product of
the weight table and the polynomial's table, each round folding both at the low coordinate
(`follows_prodSumcheck`). A level starts from `LevelInv`: the running claim is the tables' pairing,
the verifier's weight is the weight table's extension, and every opened row holds the polynomial
table's lanes at its point. The fold rounds fold the rows as they fold the table
(`foldRow_laneVal`), so a folded row is the folded polynomial at its point; the glued claims are
the out-of-domain table and the query table (`levelInv_next`); `follows_levelsA` walks the levels.
-/

namespace LeanPcs.Protocol.Whir.Complete
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover
  LeanPcs.Field LeanPcs.WhirProver LeanPcs.WhirProver.Enc Finset

@[expose] public section

/-! ## The product sumcheck -/





/-! ## The invariant of a level -/





/-! ## The queries -/



/-! ## Reading the honest words -/










/-! ## Gluing a level's claims -/









/-! ## A level's query batch -/





/-! ## The levels -/


/-- The rows the verifier reads at level `index`. -/
def lanesOfV (index : ℕ) (row : List K) : List E :=
  if index = 0 then row.map ofK else extRow row



end
end LeanPcs.Protocol.Whir.Complete
