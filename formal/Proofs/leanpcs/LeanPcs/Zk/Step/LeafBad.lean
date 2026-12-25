module

public import LeanPcs.Zk.Step.LeafHiding
public import LeanPcs.Zk.Step.EverBad
public import LeanPcs.Zk.Step.M1Le

/-!
# A leaf of a planted tree stops being hidden rarely

`leafBad_le_proved : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadError Q)`: in the run of the
honest table's strategy in the environment, after the choice of a distinguisher of at most `Q`
calls, the history turns bad for a leaf (`LeafBad`) with probability at most `leafBadError Q`.

The distinguisher is replaced by one whose point always hides the data, which turns the history
bad at least as often (`turnsLeafBadPlain_le_hiding`). Its histories answer each `announce` by a
point and open the matrix `0` at leaves only (`hiding_run_ok`), so one that turns bad has a
mismatch or an opening whose challenges leave a leaf not hidden (`everBad_leafBad`). The
run is compared with the ideal opening (`run_le_ideal`), which leaves a leaf not hidden with
probability at most `goodError + leafError` (`idealOpening_leafOpen_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## The error terms -/

/-! ## The bound -/

end LeanPcs.Zk

end
