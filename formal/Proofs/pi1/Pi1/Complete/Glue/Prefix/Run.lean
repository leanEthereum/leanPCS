-- New here: the honest writer's phases as the bytes they write and the draws they make.
module

public import Pi1.Complete.Glue.Prefix.Steps

/-!
# The honest writer's phases, written out

`frontA` writes the row counts, `C1`'s root and out-of-domain answer, then draws four challenges (`frontA_run`);
`backPre` writes `C2`'s root and out-of-domain answer, draws five, writes the values at `t`, draws four
(`backPre_run`). Each written in the nested form the verifier's reads consume (`Pi1.Complete.Glue.Prefix.Steps`).
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code

variable (g : KeccakState → KeccakState)

/-- A wide draw of the writer, in `Id`. -/
abbrev drawW (c : KeccakChannel) (n : Nat) : List E × KeccakChannel := Id.run (c.sampleWideWith (permOf g) n)

/-- **`frontA`, run.** -/
theorem frontA_run (trace : Trace) (c1 : LeanPcs.Commitment) (c : KeccakChannel) :
    (frontA (permOf g) trace c1).run c =
      drawW g (((c.write (countsBytes trace.shape.tableRows)).write (LeanPcs.digestBytes c1.root)).write
        (scalarBytes c1.oodValue)) 4 := by
  unfold frontA
  simp only [StateT.run_bind, forIn_sendInteger_run, sendRoot_run, send_run, sampleWideW_run, pure_bind]
  rfl

/-- **`backPre`, run**: the point draw from `C2`'s root and out-of-domain answer, the values at `t` (at the point
draw's first challenge), the late draw. -/
theorem backPre_run (trace : Trace) (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (c2com : LeanPcs.Commitment) (c : KeccakChannel) :
    (backPre (permOf g) trace c1w fw c2 alphas beta c2com).run c =
      let p := drawW g ((c.write (LeanPcs.digestBytes c2com.root)).write (scalarBytes c2com.oodValue)) 5
      let q := drawW g (p.2.write (scalarsBytes (valuesAt trace c1w fw c2 alphas beta (p.1.getD 0 0)))) 4
      ((p.1, q.1), q.2) := by
  unfold backPre
  simp only [StateT.run_bind, sendRoot_run, send_run, sampleWideW_run, pure_bind]
  have hs : ∀ (xs : List E) (d : KeccakChannel), (sendAll xs : WriterM Id Unit).run d = ((), d.write (scalarsBytes xs)) :=
    fun xs d ↦ sendAll_run xs d
  simp only [hs, StateT.run_pure]
  rfl

/-- `squares(c, 4)`, the prover's and the verifier's. -/
theorem busSquares_four (c : E) : busSquares c 4 = squaresE c 4 := rfl

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.backPre_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.backPre_run
