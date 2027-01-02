module

import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishDescriptorAllocation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- A builder action extends the recording and preserves all previously held descriptor classes. -/
def ClassAction {α : Type} (f : Build α) := ∀ {s t x}, ForestReady s → f.run s = some (x,t) →
  RecordingGrowth s t ∧ ClassesKept s t

def ClassWalk {α : Type} (f : Walk α) := ∀ tr, ClassAction (f.run tr)

theorem ClassAction.quiet {α : Type} {f : Build α} (keep : KeepsPorts f) (q : Pins.Quietly f) : ClassAction f :=
  fun h run => ⟨keep.eq run,fun _ a => a.quiet h (keep.eq run) (q run h.allocated.size)⟩

theorem ClassAction.pure {α : Type} (x : α) : ClassAction (pure x) :=
  fun _ r => by cases r; exact ⟨growthInvariant.refl _,fun _ => id⟩

theorem ClassAction.bind {α β : Type} {f : Build α} {g : α → Build β} (first : ClassAction f)
    (next : ∀ x, ClassAction (g x)) : ClassAction (f >>= g) := by
  intro s t x h run
  rw [StateT.run_bind] at run
  obtain ⟨⟨a,b⟩,read,rest⟩ := Option.bind_eq_some_iff.mp run
  have head := first h read
  have tail := next a (head.1.forest h) rest
  exact ⟨growthInvariant.trans head.1 tail.1,fun j v => tail.2 j (head.2 j v)⟩

theorem ClassWalk.quiet {α : Type} {f : Walk α} (keep : PortsKept f) (q : Pins.WalkQuietly f) : ClassWalk f :=
  fun tr => ClassAction.quiet (keep tr) (q tr)

theorem constantAssertion_classes (v : Val) (k : E) : ClassAction (v.assertEq (.constant k)) :=
  fun hs run => ⟨(KeepsPorts.assertEq _ _).eq run,fun _ h => assertConstant_descriptor h hs v k run⟩

end VerifierCircuit.Proof
