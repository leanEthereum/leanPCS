module

public import VerifierCircuit.Proof.ComposePinsUKeccak
public import VerifierCircuit.Proof.ComposePinsUTable
public import VerifierCircuit.Proof.ComposePinsUSizesAnnounced
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutCall
public import VerifierCircuit.Proof.ComposePinsUSizesPlace
public import VerifierCircuit.Proof.ComposePinsWhirRead
public import VerifierCircuit.Proof.FinishUBasisQuiet
public import VerifierCircuit.Proof.FinishPrefixPins
public import VerifierCircuit.Proof.SizesUClass
import VerifierCircuit.Proof.ComposePins
import Batteries.Control.Lemmas

/-! # The pins of the universal front

The walk of a range keeps the pin separation. Before the root, the sizes and the placements reach their end from the
start of the walk. After the root, the phases read the one-hots of the sizes as selectors, so they keep the reach with
the words before the root as old words. The root words stay alone, and the basis of the opening performs no join.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem exposeCalm (v : Val) : Calm (do
    let limbs ← (liftM v.limbs : Walk Ext)
    for w in limbs do (liftM (Word.expose w) : Walk Unit)
    return limbs) := by
  refine Calm.bind (Calm.lift (Val.limbs_quiet v)) fun e => ?_
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do liftM (Word.expose i); pure (.yield ())
  change Calm (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  exact Calm.bind (Calm.loop fun i _ => Calm.bind (Calm.lift (Word.expose_quiet i)) fun _ => Calm.pure _)
    fun _ => Calm.pure _

set_option warningAsError false in
/-- The walk of a range from a separate builder and a transcript without a held challenge ends with separate pins,
alone root words and a basis that performs no join. The stack log below 64 keeps the exponents of the block powers
below the order of `x` (`StackingFresh`), and the layout gives it (`range_layout_window`). -/
theorem walkU_pins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {ws : Digest} {tr tr' : Transcript} {s t : Builder}
    {res : Universal.WalkResult} {code : List K} (hr : r.layout code = some l)
    (hrdy : FinishReady s) (hsp : SpongeBound tr.sponge s) (hwin : Bounded ws s)
    (st : PinState s) (g : tr.sponge.ground = none)
    (run : ((Universal.walk l r ws).run tr).run s = some ((res,tr'),t)) :
    PinState t ∧ (∀ w ∈ res.opening.root.toList, Alone t w) ∧ ∀ x, Quietly (res.opening.basis x) := by sorry  -- STUBBED_PROOF
-- Needs the port of `walk467_pins` (TRIAL-PINS `Short.lean:1631`) onto `Universal.walk`: `input_before_root`, `placements_before_root`, `busU_steps`, `positive_of_layout`, `busTablesU_steps`.

set_option warningAsError false in
/-- The recording of the public words, the transcript seed and the walk of a range with its layout keeps the pins
separate and the root words alone, and the basis of the opening performs no join, as `recordedFront_fixed_pins` does for
the fixed front. -/
theorem recordedFrontU_pins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Vector UInt8 32} {u
                                                                                                                      :
                                                                                                                          LeanVM.Protocol.Compile.Bytes} {res : Universal.WalkResult} {tr : Transcript} {b : Builder}
    (layout : r.layout code = some l)
    (front : ((do
      let ws ← publicWords i
      let t ← Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
      (Universal.walk l r ws).run t : Build _).run {}) = some ((res,tr),b)) :
    PinState b ∧ (∀ w ∈ res.opening.root.toList, Alone b w) ∧ ∀ x, Quietly (res.opening.basis x) := by sorry  -- STUBBED_PROOF
-- Needs `FinishReady`, `SpongeBound` and `Bounded ws` after the seed (`recorded467_pins`, TRIAL-PINS `Short.lean:1779`) for the new `walkU_pins`.

end VerifierCircuit.Proof.Pins.Front
