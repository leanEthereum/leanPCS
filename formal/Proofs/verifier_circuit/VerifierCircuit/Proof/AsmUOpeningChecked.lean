module

public import VerifierCircuit.Proof.AsmUWalkChecked
public import VerifierCircuit.Proof.WhirOpeningUPool
public import VerifierCircuit.Proof.WhirOpeningUKept
public import VerifierCircuit.Proof.LeafClaimsOpen
public import VerifierCircuit.Proof.LeafClaimsUnits

/-! # The extract direction of WHIR on the pool

A satisfying assignment of the recorded front and of the recorded WHIR on the pool gives the raw tokens of the pool
encoding. Their bytes are the active front words of the walk and a rest, and the stock opening of each boundary that the
walk reads runs over the rest to the end of the proof (the twin of `OpeningPhases.extract`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The raw tokens of the pool encoding are the active front words of the walk and a rest, and the stock opening of
each boundary that the walk reads runs over the rest to the end of the proof (the twin of `OpeningExtraction`). -/
def OpeningExtractionU (f : FrontTraceU) (o : OpeningTraceU) (w : Word → UInt64) : Prop :=
  Holds w f.builder ∧ ∃ ts rest, rawTokensPool (encodedU f o) w = some ts ∧
    serializeTokens ts = frontBytesU w f ++ rest ∧ ∀ (cut : StockBoundary) (mid : VerifierProgramState),
      mid.proof = rest → OpeningInputU f w cut mid → ∃ last, stockRun cut.opening mid = some ((),last) ∧ last.proof = []

/-- The fold of level 0 of a class, as the stock `verifyWhir` reads it from its ladder. -/
theorem headFold_eq (c : Universal.Whir.Config) :
    (c.levels.head?.map (·.fold)).getD 0 = c.folds[0]! := by
  obtain ⟨_, _ | ⟨_, _⟩⟩ := c <;> rfl

/-- The extract direction of WHIR on the pool after a recorded front (the twin of `OpeningPhases.extract`). -/
theorem recordedOpeningU_extract {l r code i u f o} {cap : Nat}
    (capacity : Universal.Range.ofCapacity code cap = some r) (layout : r.layout code = some l)
    (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) (w : Word → UInt64) (base : BaseWords w)
    (holds : Holds w o.builder) : OpeningExtractionU f o w := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pubRun,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seedRun,walkRun⟩ := Option.bind_eq_some_iff.mp run
  -- The start of the walk: `initial_prefix` at the ports of the start builder.
  obtain ⟨alloc,ready,bounded,-,-⟩ := initial_prefix pubRun seedRun rfl
  -- The seed of the transcript has no unit, by unfolding `Transcript.new`.
  have noUnits : t.units = #[] := by
    change ((Sponge.new _ ws).run b).bind _ = _ at seedRun
    obtain ⟨⟨sp,d⟩,-,finish⟩ := Option.bind_eq_some_iff.mp seedRun
    cases finish
    rfl
  -- The walk: `walkU_stock` gives the bounds that WHIR takes and, under `Holds`, a class of the witness.
  obtain ⟨frontAlloc,-,frontReady,bound,read⟩ := walkU_stock alloc ready w base capacity layout ws bounded walkRun
  -- The level loop: `levelsAndLast_kept` with the Merkle opening of a level.
  have openKept : OpenKept := ⟨fun hs => LeafClaims.open_kept hs, open_keepsUnits⟩
  -- WHIR on the pool: `verifyWhir_keptU` at the bounds of the front.
  obtain ⟨-,-,-,whir⟩ := (verifyWhir_keptU (levelsAndLast_kept openKept) frontAlloc frontReady
    f.result.opening bound.target bound.root bound.cells bound.shape bound.lanes bound.basis).check opening
  obtain ⟨frontHolds,levels⟩ := whir w base holds
  -- The class of the witness and the units of the walk: the stock side of `walkU_stock`.
  obtain ⟨-,full⟩ := read frontHolds
  obtain ⟨cut₀,c₀,lanes₀,-,walkUnits,-,logN₀,-,ladder₀,lanesRead₀,lanesFit₀,-,basis₀,-,-,walkUnitsEq,walkUnitsIn,-⟩ :=
    full
  -- The back tokens of the pool and the stock run of the class, at the basis of the front.
  -- `verifyWhir_keptU` reads the basis at the length of the ladder.
  obtain ⟨trees,raw,runs⟩ := levels c₀ lanes₀ ladder₀ lanesRead₀ lanesFit₀
  obtain ⟨-,cells,units,frontEq,unitsEq,unitsIn,-⟩ := runs cut₀.basis (logN₀ ▸ basis₀)
  -- The raw tokens: `rawTokensPool_bytes`; the encoding has no front opening.
  obtain ⟨ts,tokens,bytes⟩ := rawTokensPool_bytes (e := encodedU f o) (back := []) rfl raw
  refine ⟨frontHolds,ts,frontBytes w (activeWords w units f.transcript.front.size cells) ++
    serializeTokens trees.flatten,tokens,?_,fun cut mid proof entry => ?_⟩
  · -- The split of the active front words: `activeWords_append`, the units of the walk inside its words.
    have walkWithin : ∀ x ∈ f.transcript.units.toList, x.2.1 ≤ 0 + f.transcript.front.toList.length := by
      rw [walkUnitsEq, noUnits]
      intro x hx
      simpa using (walkUnitsIn x (by simpa using hx)).2
    have whirAfter : ∀ x ∈ units, 0 + f.transcript.front.toList.length ≤ x.1 := fun x hx => by
      simpa using (unitsIn x hx).1
    change serializeTokens ts = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ _
    rw [bytes]
    change frontBytes w (activeWords w o.transcript.units.toList 0 o.transcript.front.toList) ++ _ = _
    rw [frontEq,unitsEq,activeWords_append w walkWithin whirAfter]
    simp [frontBytes]
  · -- The stock opening of the boundary: the class of `entry`, the same tokens and words, `verifyWhir` of the
    -- ladder.
    obtain ⟨c,lanes,logN,ladder,ladderRead,lanesRead,lanesFit,roots⟩ := entry.config
    obtain ⟨trees',raw',runs'⟩ := levels c lanes ladderRead lanesRead lanesFit
    obtain rfl : trees = trees' := Option.some.inj (raw.symm.trans raw')
    obtain ⟨added,cells',units',frontEq',unitsEq',-,run⟩ := runs' cut.basis (logN ▸ entry.basis)
    obtain rfl : cells = cells' := List.append_cancel_left (frontEq.symm.trans frontEq')
    obtain rfl : units = units' := List.append_cancel_left (unitsEq.symm.trans unitsEq')
    obtain ⟨log,stock⟩ := run [] mid.read
    have stockOpening : cut.opening = LeanVM.Protocol.Verifier.whirLevels c.logN c.folds[0]! cut.basis 0 c.levels
        ⟨eval w f.result.opening.target,[],[]⟩ := by
      rw [StockBoundary.opening,LeanVM.Protocol.Verifier.verifyWhir,ladder,entry.target,← logN,← headFold_eq]
      rfl
    have start : mid = stockState w f.transcript (frontBytes w (activeWords w units f.transcript.front.size cells) ++
        [] ++ serializeTokens trees.flatten) [(f.result.opening.root.map w,classHeight c 0,lanes)]
        mid.read := by
      rw [List.append_nil,← proof,← roots,stockState,← entry.sponge]
    rw [stockOpening,start]
    exact ⟨_,stock,rfl⟩

end VerifierCircuit.Proof
