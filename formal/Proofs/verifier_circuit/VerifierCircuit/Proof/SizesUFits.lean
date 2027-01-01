module

public import VerifierCircuit.Proof.ComposeReadSizes
public import VerifierCircuit.Proof.SizesUCapacity

/-! # A proof within the capacity

A proof whose announced sizes the stock verifier admits with a stack log at most the capacity gives a class of the
range of the capacity (`fitsU_prefix`). The class has the announced memory log, table log heights and rate, the stock
layout of the proof is the layout of the class at the announced row counts, and the proof starts with those sizes.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)

private def sizeNat (v : E) := kToNat (v.limb 0)

/-- The checks of `readAnnouncedSizes` after the scalars. -/
private def sizeChecks (code : List K) (vs : List E) : VerifierProgram (Layout × Nat) := do
  VerifierProgram.require (vs.all fun v => v.limb 1 = 0 ∧ v.limb 2 = 0)
  let rate := sizeNat (vs.getLastD 0)
  VerifierProgram.require (1 ≤ rate ∧ rate ≤ 4)
  let l ← LeanVM.Protocol.Verifier.liftOption (buildLayout code (sizeNat (vs.headD 0))
      (((vs.drop 1).take tables.length).map sizeNat))
  VerifierProgram.require (Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ Whir.maxLogStack)
  return (l, rate)

/-- A run of the checks gives scalars in the base field, the layout of the sizes, the rate and the stack window. -/
private theorem checked {code vs l rate st q} (run : runPure (sizeChecks code vs) st = some ((l, rate), q)) :
    (∀ v ∈ vs, v.limb 1 = 0 ∧ v.limb 2 = 0) ∧
      buildLayout code (sizeNat (vs.headD 0)) (((vs.drop 1).take tables.length).map sizeNat) = some l ∧
      rate = sizeNat (vs.getLastD 0) ∧ (1 ≤ rate ∧ rate ≤ 4) ∧
      Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ Whir.maxLogStack := by
  let k := sizeNat (vs.getLastD 0)
  by_cases base : vs.all fun v => decide (v.limb 1 = 0 ∧ v.limb 2 = 0)
  · by_cases rateOk : 1 ≤ k ∧ k ≤ 4
    · cases layout : buildLayout code (sizeNat (vs.headD 0)) (((vs.drop 1).take tables.length).map sizeNat) with
      | none =>
        simp only [sizeChecks, base, k, rateOk, VerifierProgram.require, ite_true, layout,
          LeanVM.Protocol.Verifier.liftOption] at run
        contradiction
      | some c =>
        simp only [sizeChecks, base, show 1 ≤ sizeNat (vs.getLastD 0) ∧ sizeNat (vs.getLastD 0) ≤ 4 from rateOk,
          VerifierProgram.require, ite_true, layout, LeanVM.Protocol.Verifier.liftOption] at run
        change runPure (do (if Whir.minLogStack ≤ c.stackLog ∧ c.stackLog ≤ Whir.maxLogStack
          then VerifierProgram.ret () else VerifierProgram.fail); pure (c, k)) st = _ at run
        by_cases stack : Whir.minLogStack ≤ c.stackLog ∧ c.stackLog ≤ Whir.maxLogStack
        · rw [ite_eq_left stack] at run
          change some ((c, k), st) = some ((l, rate), q) at run
          obtain ⟨same, rates⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj run)).1
          subst same rates
          exact ⟨fun v h => of_decide_eq_true (List.all_eq_true.mp base _ h), rfl, rfl, rateOk, stack⟩
        · rw [ite_eq_right stack] at run
          contradiction
    · simp only [sizeChecks, base, VerifierProgram.require, ite_true,
        show ¬(1 ≤ sizeNat (vs.getLastD 0) ∧ sizeNat (vs.getLastD 0) ≤ 4) from rateOk, ite_false] at run
      contradiction
  · simp only [sizeChecks, VerifierProgram.require, ite_eq_right base] at run
    contradiction

private theorem decode_base {v : E} (h : v.limb 1 = 0 ∧ v.limb 2 = 0) : eOfNat (sizeNat v) = v := by
  apply E.ext_c
  · apply congrArg K.ofLane
    exact UInt64.ofNat_toNat
  · exact h.1.symm
  · exact h.2.symm

/-- A proof whose announced sizes the stock verifier admits with a stack log at most `cap` gives a class `c` of the
range of `cap`. The class is admitted with a stack log at most `cap`, the stock layout of the proof is the layout of
`c` at the announced row counts `ns`, and the proof starts with the scalars of the memory log, the row counts and the
rate of `c`. -/
theorem fitsU_prefix (p : LeanIsaProgram) {cap : Nat} {r : Universal.Range}
    (hr : Universal.Range.ofCapacity (bytecodeWords p) cap = some r) {u : Bytes} {layout : Layout} {rate : Nat}
    (announced : announcedLayoutAndRate (bytecodeWords p) u = some (layout, rate)) (stack : layout.stackLog ≤ cap) :
    ∃ c lc ns stop, r.has c = true ∧ c.layout (bytecodeWords p) = some lc ∧ lc.stackLog ≤ cap ∧
      layout = withRows lc ns ∧ c.logInvRate = rate ∧ ns.length = tables.length ∧ rowHeights ns = c.tableLogHeights ∧
      ScalarPrefix (eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])) u stop := by
  let code := bytecodeWords p
  let start : VerifierProgramState := ⟨⟨default, [], none⟩, u, [], {}⟩
  obtain ⟨⟨⟨layout', rate'⟩, last⟩, e, same⟩ := Option.map_eq_some_iff.mp announced
  cases same
  obtain ⟨vs, mid, length, raw, rest⟩ := scalar_prefix_then (fun _ => default) (2 + tables.length) (sizeChecks code)
    start e
  obtain ⟨base, built, rateEq, rateOk, lo, hi⟩ := checked rest
  obtain ⟨mem, rows, rr, rfl, len⟩ := size_fields _ length
  let ns := rows.map sizeNat
  have cropped : ((mem :: (rows ++ [rr])).drop 1).take tables.length = rows := by
    change (rows ++ [rr]).take tables.length = _
    rw [← len, List.take_left]
  rw [cropped] at built
  obtain ⟨_, _, _, _, _, _, _, _, heights, _, memory, _, _⟩ := buildLayout_parts built
  let c : Shape := ⟨layout.logMemory, layout.tableLogHeights, rate⟩
  have builtRows : buildLayout code c.logMemory ns = some layout := by
    change buildLayout code layout.logMemory ns = _
    rw [memory]
    exact built
  have classes : rowHeights ns = c.tableLogHeights := heights.symm
  obtain ⟨lc, admitted, _⟩ := admitted_layout (p := p) (s := c)
    ⟨ns, layout, builtRows, rfl, ladder_admissible ⟨lo, hi, rateOk.1, rateOk.2⟩⟩
  have lengthRows : ns.length = tables.length := by simpa [ns] using len
  have withRowsEq := layout_of_row_classes admitted ns lengthRows classes
  rw [builtRows] at withRowsEq
  have sameLayout : layout = withRows lc ns := Option.some.inj withRowsEq
  have stackSame : lc.stackLog = layout.stackLog := by rw [sameLayout]; rfl
  refine ⟨c, lc, ns, mid.proof, ofCapacity_has hr admitted (stackSame ▸ stack), admitted, stackSame ▸ stack,
    sameLayout, rfl, lengthRows, classes, ?_⟩
  have first : eOfNat c.logMemory = mem := by
    change eOfNat layout.logMemory = mem
    rw [memory]
    exact decode_base (base mem (by simp))
  have final : eOfNat c.logInvRate = rr := by
    change eOfNat rate = rr
    rw [rateEq, show (mem :: (rows ++ [rr])).getLastD 0 = rr from List.getLastD_concat (l := mem :: rows)]
    exact decode_base (base rr (by simp))
  have values : ns.map eOfNat = rows := by
    rw [show ns = rows.map sizeNat from rfl, List.map_map]
    exact (List.map_congr_left (g := id) (fun v hv => decode_base (base v (by simp [hv])))).trans (List.map_id _)
  rw [first, final, values]
  exact raw

end VerifierCircuit.Proof
