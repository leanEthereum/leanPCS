-- New here: the bus draw bound to the honest trace at the deployment's sizes.
module

public import Pi1.Complete.Bad.Bus.Unique.Bound
public import Pi1.Complete.Bad.Bus.Ordered

/-!
# The bus draw bound to the honest trace

**`busBound_of`**: `BusBound bind (fun _ ↦ BindColl)` from the tree's calls first answered before the bus draw
(`TreeFirst`), given the honest calls recorded (`honestRecorded`), the tree before the bus draw
(`treeOrdered_of_first`) and one trace a bus message at the deployment's sizes (`treeUniqueKeyed`: the honest trace has
the deployment's memory and bytecode sizes, `C1`'s shape valid, at most `31` variables, `shapes_small`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM LeanVM.Parameters LeanVM.Semantics
open Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs.Complete Pi1.Complete.Glue

/-- The deployed shapes' memory and bytecode sizes are of at most `31` variables. -/
theorem shapes_small {s : Shape} (hs : s ∈ shapes) : s.logMemory ≤ 31 ∧ s.logBytecode ≤ 31 := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **The bus draw is bound to the honest trace** at the deployment's sizes, given the tree's calls first answered
before it. -/
theorem busBound_of (hfirst : TreeFirst) : BusBound bind fun _ ↦ BindColl := by
  intro deployment hd adversary Q hQ hQs r hr hv trace bus hb
  have ht := busAt_trace hb
  obtain ⟨hkv, hfit, -⟩ := id hv
  have hval := validate_of hd
  obtain ⟨-, hlen, -⟩ := Core.Trace.traceSizes_of hkv hfit hval ht
  have hr6 : trace.shape.tableRows.length = 6 := hlen
  obtain ⟨c1, f, seed, hs, hseed, hbus⟩ := busAt_eq hb hr6
  obtain ⟨hcalls, y, hy⟩ := honestRecorded deployment hd adversary Q hQ hQs r hr hv trace c1 f seed ht hs
  set msg := busMsg seed trace c1.commitment with hmsg
  have hml : msg.length = 120 := length_busMsg hseed hr6 c1.commitment
  obtain ⟨A, E', hsplit⟩ := split_of_forwardLookup r.2 _ y hy
  -- `C1`'s commitment at the final edges' function is `c1`
  have hc1 : Id.run (LeanPcs.Prover.commit (M := Id) (gOf r.2) (c1Shape trace.shape)
      (c1Words trace (qflockOf trace))) = some c1 := by
    unfold startAt at hs
    split at hs
    · rename_i a b ha hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [ha, hs.1]
    · cases hs
  have hin : TreeIn r.2 trace (busRoot msg) :=
    ⟨hcalls, c1, hc1, (busRoot_busMsg hseed hr6 c1.commitment).symm⟩
  rw [hsplit] at hin
  rcases treeOrdered_of_first hfirst A E' _ y trace msg hml rfl hin with hbad | hin'
  · exact Or.inl (hsplit ▸ hbad)
  have hfacts := Core.Trace.traceFacts_honest _ _ _ _ _ hkv hfit hval ht
  obtain ⟨hlm, hlb, -⟩ := traceOf_shape ht
  have hsmall := shapes_small hd
  have hkey : BoundAt deployment E' msg trace :=
    ⟨⟨sized_of_facts hfacts, (busCounts_busMsg hseed hr6 c1.commitment).symm, hin'⟩, hlm, hlb,
      (c1Shape_traceOf ht).symm ▸ c1Shape_valid hd, hlm ▸ hsmall.1, hlb ▸ hsmall.2⟩
  have hex : ∃ T, BoundAt deployment E' msg T := ⟨trace, hkey⟩
  have hbind : bind deployment E' msg = some (Classical.choose hex) := by
    unfold bind
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hB', hlm', hlb', -⟩ := Classical.choose_spec hex
  rcases treeUniqueKeyed E' msg trace (Classical.choose hex) deployment.program hkey.1 hB' (hlm.trans hlm'.symm)
      (hlb.trans hlb'.symm) hkey.2.2.2.1 hkey.2.2.2.2 with hbad | hbeq
  · exact Or.inl (hsplit ▸ someBad_append_cons _ hbad A)
  · refine Or.inr ⟨A, _, y, E', hsplit, ?_, ⟨Classical.choose hex, ?_, hbeq.symm⟩, ?_⟩
    · show blockOf msg = blockOf (blockData 120 (blockOf msg))
      rw [← hml, blockData_blockOf (by rw [hml]; decide)]
    · rw [← hml, blockData_blockOf (by rw [hml]; decide)]
      exact hbind
    · have hg : gOf r.2 (blockOf msg) = y := gOf_agrees r.2 _ y hy
      rw [hbus, hg, chalsOfState_two]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.busBound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.busBound_of
