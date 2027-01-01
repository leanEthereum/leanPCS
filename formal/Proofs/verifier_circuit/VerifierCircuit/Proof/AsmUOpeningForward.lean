module

public import VerifierCircuit.Proof.AsmUWalkForward
public import VerifierCircuit.Proof.AsmUFrontFacts
public import VerifierCircuit.Proof.WhirOpeningUPoolReplay
public import VerifierCircuit.Proof.AsmUOpeningChecked
public import VerifierCircuit.Proof.WhirOpeningUReplay
public import VerifierCircuit.Proof.WhirLevelUQueriesForward
public import VerifierCircuit.Proof.WhirOpeningUOpen

/-! # The honest WHIR on the pool of a range

From the honest front of a range, an accepting stock opening has an honest recording of WHIR on the pool of hash
units. Its raw tokens serialize to the proof, and it consumes the proof (`recordedOpeningU_replay`, the twin of
`opening_replay_finished`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout)
open LeanPCS.Security.Middle (Input)

/-- The honest WHIR on the pool after an honest front, the twin of `opening_replay`. An accepting stock opening from
the stock state at the entry gives a recording of WHIR that is honest, whose hints agree with the front, and whose raw
tokens serialize to the proof. -/
theorem recordedOpeningU_replay {code : List K} {cap : Nat} {r : Universal.Range}
    {l : Layout} (hc : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input}
    {u : Bytes} {f : FrontTraceU} {cut : StockBoundary} {mid last : VerifierProgramState}
    (front : recordedFrontU l r code i u f) (honest : Honest f.builder)
    (entry : ∀ w, Agrees w f.builder → OpeningInputU f w cut mid ∧
      u = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ mid.proof ∧
      f.transcript.cursor.proof = mid.proof ∧ f.transcript.cursor.exhausted = false)
    (opening : stockRun cut.opening mid = some ((), last)) (done : last.proof = []) :
    ∃ o ts, recordedOpeningU f o ∧ Honest o.builder ∧ Agrees (hints o.builder) f.builder ∧
      rawTokensPool (encodedU f o) (hints o.builder) = some ts ∧ serializeTokens ts = u ∧
        o.transcript.cursor.finish = true := by
  -- O0 the facts of the front recording (`recordedFrontU_facts`, rows F1 to F17).
  have facts := recordedFrontU_facts hc hr front
  -- O1 the entry is synchronized with the stock state.
  obtain ⟨input, -, cursor, live⟩ := entry (hints f.builder) (fun _ _ => rfl)
  have sync : Synchronized f.builder f.transcript mid :=
    ⟨facts.allocated, facts.ready, honest, cursor.symm, live, fun w hw => (entry w hw).1.sponge⟩
  -- O2 the class that the hints read: the config of `OpeningInputU`.
  obtain ⟨c, lanes, logN, ladder, ladderReads, lanesReads, lanesFit, roots⟩ := input.config
  -- O3 the stock opening is the WHIR levels of the class.
  have levelsRun : stockRun (Spec.Verifier.whirLevels c.logN c.folds[0]! cut.basis 0 c.levels
      ⟨eval (hints f.builder) f.result.opening.target, [], []⟩) mid = some ((), last) := by
    have stockOpening : cut.opening = Spec.Verifier.whirLevels c.logN c.folds[0]! cut.basis 0 c.levels
        ⟨eval (hints f.builder) f.result.opening.target, [], []⟩ := by
      rw [StockBoundary.opening, Spec.Verifier.verifyWhir, ladder, input.target, ← logN, ← headFold_eq]
      rfl
    exact stockOpening ▸ opening
  -- O4 the readings at each assignment that agrees with the front: its config is `c` with `lanes`, since the ladder
  -- of the stock boundary fixes the levels and the roots of the stock state fix the lanes.
  have readings : ∀ w, Agrees w f.builder → LadderReads w f.result.opening.ladder c ∧
      OneHotReads w f.result.opening.ladder.lanes lanes ∧
      WeightReadsAtU w f.result.opening.ladder.stack.high c.logN f.result.opening.basis cut.basis ∧
      mid.roots = [(f.result.opening.root.map w, classHeight c 0, classLeaf c 0, lanes)] := by
    intro w hw
    obtain ⟨c', lanes', logN', ladder', ladderReads', lanesReads', -, roots'⟩ := (entry w hw).1.config
    obtain rfl : c' = c := by
      obtain ⟨n, levels⟩ := c
      obtain ⟨n', levels'⟩ := c'
      obtain rfl : levels' = levels := Option.some.inj (ladder'.symm.trans ladder)
      obtain rfl : n' = n := logN'.trans logN.symm
      rfl
    obtain rfl : lanes' = lanes :=
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (List.cons.inj (roots'.symm.trans roots)).1).2).2).2
    exact ⟨ladderReads', lanesReads', logN ▸ (entry w hw).1.basis, roots'⟩
  -- O5 the honest levels: S2-C2b's `levelsAndLast_forward` with `queriesForward` (G-C11) and the Merkle opening.
  -- O6 the honest close of the pool and the bytes of the opened trees: S2-C2b H5's `verifyWhir_forwardU`.
  obtain ⟨res, tr, b, back, run, synced, prefixU, poolBytes⟩ := verifyWhir_forwardU
    (levelsAndLast_forward queriesForward openForward ⟨fun hs => LeafClaims.open_kept hs, open_keepsUnits⟩)
    (s := f.builder) (t := f.transcript) (q := mid) (q' := last) f.result.opening c lanes cut.basis sync facts.empty
    facts.reads facts.zero facts.target facts.root facts.cells facts.shape facts.active facts.inK facts.heights
    facts.lanesFit facts.lanesPositive facts.basis readings (facts.lanesValue lanes lanesReads)
    (facts.heightValues c ladderReads) lanesFit levelsRun
  have agrees : Agrees (hints b) f.builder := prefixU.agrees _ (fun _ _ => rfl)
  obtain ⟨trees, poolTokens, backEq⟩ := poolBytes (hints b) (fun _ _ => rfl)
  -- O7 the tokens: `rawTokensPool_bytes` with no back token of the front, then the bytes of the walk, of WHIR and of
  -- the opened trees in the order of the proof.
  obtain ⟨ts, tokens, bytes⟩ := rawTokensPool_bytes (e := encodedU f ⟨res.1, res.2, tr, b⟩) (back := []) rfl poolTokens
  have empty : tr.cursor.proof = [] := by rw [← synced.proof, done]
  refine ⟨⟨res.1, res.2, tr, b⟩, ts, run, synced.honest, agrees, tokens, ?_,
    by simp [Cursor.finish, synced.live, empty]⟩
  obtain ⟨cells, units, frontEq, unitsEq, unitsIn, proofEq⟩ := prefixU.bytes
  have walkWithin : ∀ x ∈ f.transcript.units.toList, x.2.1 ≤ 0 + f.transcript.front.toList.length := fun x hx => by
    simpa using facts.unitsWithin x hx
  have whirAfter : ∀ x ∈ units, 0 + f.transcript.front.toList.length ≤ x.1 := fun x hx => by
    simpa using (unitsIn x hx).1
  obtain ⟨-, walkBytes, -, -⟩ := entry (hints b) agrees
  rw [bytes, walkBytes, ← cursor, proofEq (hints b) (fun _ _ => rfl), empty, backEq]
  change frontBytes _ (activeWords _ tr.units.toList 0 tr.front.toList) ++ _ = _
  rw [frontEq, unitsEq, activeWords_append _ walkWithin whirAfter]
  simp [frontBytes]

end VerifierCircuit.Proof
