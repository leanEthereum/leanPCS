module

public import VerifierCircuit.Proof.FinishUReadyStack
public import VerifierCircuit.Proof.FinishUReadyLadder
public import VerifierCircuit.Proof.SizesUAnnounced

/-! # Readiness of the announced sizes of a class of the range

The sizes of the class, the stacking and the WHIR ladder that `Counts.new` derives, and the size gadget
`Universal.readAnnounced` keep the builder ready for the finisher and bound the counts, the ladder and the bits of the
row counts, for any hints and any announced sizes.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Range)

/-- The sizes of a class from bounded one-hots of its memory log, table heights and rate are bounded, with its
ladder. -/
theorem Counts.new_ready {memory : OneHot} {heights : List OneHot} {rate : OneHot} {s : Builder}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (hr : OneHotBound rate s) (l : Layout) :
    ReadyStep s (Universal.Counts.new memory heights rate l) (fun c b => CountsBound c b ∧ LadderBound c.ladder b) := by
  unfold Universal.Counts.new
  apply (Stacking.new_ready hm hh l).bind; intro st _ _ z₁ hst
  apply (StateStep.mapList _ (P := fun (vs : List Universal.Whir.Config) (_ : Builder) => ∀ v ∈ vs, True)
    (fun h _ => h) fun _ _ b _ => StateStep.mapList _ (P := fun _ _ => True) (fun h _ => h) fun _ _ c _ =>
      (readyOption (P := fun _ _ => True) _ c fun _ _ => trivial).bind fun _ _ _ _ _ => .pure trivial).bind
  intro configs _ _ z₂ _
  apply (Ladder.new_ready (hst.1.grow z₂) (hr.grow (by omega)) (hst.2.1.grow z₂) configs).bind
  intro ladder _ _ z₃ hl
  exact .pure ⟨⟨hm.grow (by omega), fun o m => (hh o m).grow (by omega), hr.grow (by omega), hst.grow (by omega)⟩,
    hl⟩

private theorem size_ready (low high value : Nat) {a : Val} {s : Builder} (t : Transcript) (ha : ValBound a s) :
    ReadyWalk s t (do
      let oneHot ← liftM (OneHot.new low high value)
      let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
      let x ← liftM (oneHot.select words)
      liftM (a.assertEq x)
      pure oneHot : Walk OneHot) OneHotBound := by
  apply (ReadyWalk.liftBuild (OneHot.new_ready _ _ _ s)).bind; intro o _ _ z₁ ho
  apply (ReadyWalk.liftBuild (OneHot.select_ready ho fun v m => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact constant_bound _ _)).bind
  intro x _ _ z₂ hx
  apply (ReadyWalk.liftBuild (readyAssertEq _ _ (valBound_grow ha (z₁.trans z₂)) hx)).bind; intro _ _ _ z₃ _
  exact .pure (ho.grow (z₂.trans z₃))

/-- The size gadget keeps the builder ready and bounds the counts, the ladder and the bits of the row counts, for any
announced sizes. -/
theorem readAnnouncedU_ready (l : Layout) (r : Range) (s : Builder) (t : Transcript) :
    ReadyWalk s t (Universal.readAnnounced l r)
      (fun res b => CountsBound res.1 b ∧ LadderBound res.1.ladder b ∧ ∀ row ∈ res.2, ListBound row b) := by
  unfold Universal.readAnnounced
  apply (nextScalars_ready s t _).bind; intro announced _ b z₁ ha
  apply (ReadyWalk.liftBuild (Range.find_ready r announced l.bytecode b)).bind; intro found _ b₁ z₂ _
  dsimp only
  split
  all_goals
    try apply (reject_ready _ _).bind; intro _ u₀ d₀ z₀ _
    apply (ReadyWalk.pure (P := fun _ _ => True) trivial).bind; intro c u d z _
    apply (size_ready _ _ _ u (valBound_grow (ha.get _) (by omega))).bind; intro memory u₂ d₂ z₃ hmem
    apply (size_ready _ _ _ u₂ (valBound_grow (ha.get _) (by omega))).bind; intro rate u₃ d₃ z₄ hrate
    apply (ReadyWalk.mapList _ (P := OneHotBound) (fun h z => h.grow z) fun _ _ e v _ =>
      ReadyWalk.liftBuild (OneHot.new_ready _ _ _ e)).bind
    intro heights u₄ d₄ z₅ hheights
    apply (ReadyWalk.mapList _ (P := ListBound) (fun h z => listBound_grow h z) fun x m e v z' => ?_).bind
    · intro rows u₅ d₅ z₆ hrows
      apply (ReadyWalk.liftBuild (Counts.new_ready (hmem.grow (by omega)) (fun o m => (hheights o m).grow z₆)
        (hrate.grow (by omega)) l)).bind
      intro counts _ _ z₇ ⟨hc, hl⟩
      exact .pure ⟨hc, hl, fun row m => listBound_grow (hrows row m) z₇⟩
    · obtain ⟨count, height, floor⟩ := x
      have ⟨mc, mh⟩ := List.of_mem_zip m
      exact ReadyWalk.liftBuild (rowCountU_ready count height floor
        (valBound_grow (ha count (List.mem_of_mem_drop (List.mem_of_mem_take mc))) (by omega))
        ((hheights height (List.of_mem_zip mh).1).grow z'))

end VerifierCircuit.Proof
