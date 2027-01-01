module

public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.KeccakUFamilies
public import VerifierCircuit.Proof.WalkForwardAnnounced
public import VerifierCircuit.Proof.WhirLevelULadderOfReplay
public import VerifierCircuit.Proof.SizesUAnnouncedHonest
import VerifierCircuit.Proof.SizesUAnnouncedReplay

/-! # The honest size gadget against the stock size reads

A recording of the size gadget `Universal.readAnnounced` of a range is honest against each accepting stock run of
`readAnnouncedSizes` on a proof within the capacity. It stays synchronized with the stock state, reads the active
front words, and its one-hots, ladder and bits read as the sizes of the announced class (`readAnnouncedU_forwardOn`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables announcedLayoutAndRate)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Spec.VerifierCircuit.Universal (Range)

/-- The honest size gadget of a range, the twin of `readAnnounced_forward` over the active front words. A recording
of `Universal.readAnnounced` from a proof within the capacity replays each accepting stock run of
`readAnnouncedSizes`. The stock result is the layout and rate of an admitted class `c` of the range with the
announced row counts `ns`, and the counts, the ladder and the bits of the recording read as these sizes. The blocks of
the stacking read as those of the layout `withRows lc ns`, and the one-hots of the stack log, the rate and the lanes
have the values of the class. -/
theorem readAnnouncedU_forwardOn (p : LeanIsaProgram) {cap : Nat} {r : Range}
    (hr : Range.ofCapacity (bytecodeWords p) cap = some r) {l : Layout} (hl : r.layout (bytecodeWords p) = some l)
    {s : Builder} (t : Transcript) (fit : fitsCapacity p cap t.cursor.proof = true) :
    ForwardOnU s t (Universal.readAnnounced l r) (LeanVM.Protocol.Verifier.readAnnouncedSizes (bytecodeWords p))
      (fun x b => CountsBound x.1 b ∧ LadderOfBound x.1.ladder b ∧ ∀ row ∈ x.2, ListBound row b)
      (fun w x out => ∃ c lc ns, r.has c = true ∧ c.layout (bytecodeWords p) = some lc ∧ lc.stackLog ≤ cap ∧
        ns.length = tables.length ∧ rowHeights ns = c.tableLogHeights ∧ out = (withRows lc ns, c.logInvRate) ∧
        CountsRead w x.1 c lc ∧ LadderOfReads w x.1.stacking.stack x.1.rate x.1.stacking.lanes x.1.ladder ∧
        x.2.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) x.1.heights ns ∧
        StackingBlocks w (kappaValue c.logMemory c.tableLogHeights) x.1.stacking (withRows lc ns) ∧
        x.1.stacking.stack.value = lc.stackLog ∧ x.1.rate.value = c.logInvRate ∧
        x.1.stacking.lanes.value = lc.stackLanes) := by
  have announced : ∃ layout rate, announcedLayoutAndRate (bytecodeWords p) t.cursor.proof = some (layout, rate) ∧
      layout.stackLog ≤ cap := by
    unfold fitsCapacity at fit
    split at fit
    · next layout rate h => exact ⟨layout, rate, h, of_decide_eq_true fit⟩
    · cases fit
  obtain ⟨_, _, announced, stackFits⟩ := announced
  obtain ⟨c, lc, ns, _, has, fixed, fits, -, -, len, classes, consumed⟩ := fitsU_prefix p hr announced stackFits
  constructor
  intro x u b rec q q' y sync stock
  have parse := stock
  unfold LeanVM.Protocol.Verifier.readAnnouncedSizes at parse
  rw [stockRun_bind] at parse
  obtain ⟨⟨xs, mid⟩, read, -⟩ := Option.bind_eq_some_iff.mp parse
  obtain ⟨count, cut⟩ := stock_scalar_prefix read
  rw [sync.proof] at cut
  obtain ⟨rfl, -⟩ := consumed.unique cut (by simp [count, len]; omega)
  have check := stock_announced fixed ns len classes (by simpa only [List.cons_append] using read)
  rw [stock] at check
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj check)
  obtain ⟨vs, u₁, b₁, re, pre, atMid, bv, names⟩ :=
    ((nextScalars_forward s t (2 + tables.length)).toU (KeepsUnits.nextScalars _)).replay sync read
  have capacity := (ofCapacity_capacity hr).symm ▸ fits
  have found : (r.find vs l.bytecode).run b₁ = some (some c, b₁) := by
    rw [layout_bytecode hl]
    exact find_replay has fixed capacity len classes (names _ fun _ _ => rfl)
  obtain ⟨x', d, sized, hd, hon, bd, back, countsBound, ladderBound, rowsBound, stackValue, rateValue, lanesValue,
    reads⟩ := sizesHonest_replay ladderOf_ladderReplay hl atMid.allocated atMid.honest has fixed capacity len classes bv
    names
  have run : ((Universal.readAnnounced l r).run t).run s = some ((x', u₁), d) := by
    rw [readAnnouncedU_form, StateT.run_bind, StateT.run_bind, re]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [StateT.run_bind, StateT.run_bind, chooseClass_found found]
    simp [StateT.run_monadLift, sized]
  rw [run] at rec
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj rec)
  exact ⟨pre.trans ⟨bd, back, rfl, [], [], by simp, by simp, by simp,
      fun _ _ => by simp [activeWords_nil, frontBytes]⟩,
    ⟨hd, atMid.ready.grow bd, hon, atMid.proof, atMid.live, fun w hw => atMid.sponge w (back w hw)⟩,
    ⟨countsBound, ladderBound, rowsBound⟩, fun w hw =>
      have ⟨counted, blocks, ladderReads, bits⟩ := reads w hw
      ⟨c, lc, ns, has, fixed, fits, len, classes, rfl, counted, ladderReads, bits, blocks, stackValue, rateValue,
        lanesValue⟩⟩

end VerifierCircuit.Proof
