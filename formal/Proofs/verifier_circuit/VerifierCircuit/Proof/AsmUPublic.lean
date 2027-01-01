module

public import VerifierCircuit.Proof.FinishQueue
public import VerifierCircuit.Proof.ComposePinsFrontRead
public import VerifierCircuit.Proof.SizesUAnnouncedReplay
public import VerifierCircuit.Proof.WalkStackBounds
public import VerifierCircuit.Proof.RingSwitchU
import all VerifierCircuit.Proof.RingSwitchU

/-! # Public facts of the recording for the assembly

The growth of the public words, of the exposure of a word and of the transcript seed, the pull blocks of the layout of
an admitted range, the run of the exposure of a list of words, the ring weight at a cut point, and the state of the
builder and of the transcript after the seed. -/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal (Range)

section
attribute [local instance] growthInvariant

theorem exposing_growth (i : Word) : PortsKept (Word.expose i) := growth_expose i

theorem public_growth (i : Security.Middle.Input) : PortsKept (publicWords i) := by
  unfold publicWords; repeat first | with_reducible apply exposing_growth | port_step

theorem seed_growth (u : Bytes) (iv : Digest256) (ws : Digest) : PortsKept (Transcript.new u iv ws) := by
  unfold Transcript.new Sponge.new; repeat port_step

end

/-- The ring weight reads only the first `r.length` coordinates of the point. -/
theorem ringWeight_take (r x cs : List E) :
    Spec.Verifier.ringWeight r (x.take r.length) cs = Spec.Verifier.ringWeight r x cs :=
  _root_.VerifierCircuit.Proof.ringWeight_take r x cs

/-- The transcript seed backs its empty front. -/
theorem seed_backed {u : Bytes} {iv : Digest256} {ws : Digest} {b a : Builder} {t : Transcript}
    (seed : (Transcript.new u iv ws).run b = some (t, a)) : FrontBacked a t := by
  change ((Sponge.new _ ws).run b).bind _ = _ at seed
  obtain ⟨⟨sp,c⟩,built,last⟩ := Option.bind_eq_some_iff.mp seed
  cases last
  simp only [Sponge.new,StateT.run_bind] at built
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  exact ⟨⟨Nat.zero_le _,fun _ => rfl⟩,by simp⟩

end VerifierCircuit.Proof
