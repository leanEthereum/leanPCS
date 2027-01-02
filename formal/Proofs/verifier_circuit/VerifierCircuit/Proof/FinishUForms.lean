module

public import VerifierCircuit.Proof.SwitchPorts
public import Spec.VerifierCircuit.Universal.Transcript

/-! # The forms of the finisher families over the walk of a range

`Flushes` says that a walk from a ready queue ends with no pending value in the sponge. `TranscriptRulesU` adds the
transcript steps of the walk of a range (`switched`, `nextScalarOr`, `reject`) to `TranscriptRules`. A switched step
keeps a predicate when its step keeps it and flushes the sponge. The walk instance of `FinishPortActions` meets these
rules for each builder invariant that permutations keep.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Each run of a walk from a sponge where `P` holds ends at a sponge where `Q` holds. -/
structure SpongePost (P Q : Sponge → Prop) {α : Type} (f : Walk α) : Prop where
  run {s b : Builder} {t u : Transcript} {a : α} : P t.sponge → (f.run t).run s = some ((a,u),b) → Q u.sponge

theorem SpongePost.bind {P Q R : Sponge → Prop} {α β : Type} {f : Walk α} {g : α → Walk β} (first : SpongePost P Q f)
    (next : ∀ a, SpongePost Q R (g a)) : SpongePost P R (f >>= g) := by
  constructor; intro s b t u a h run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨x,v⟩,c⟩,one,two⟩ := Option.bind_eq_some_iff.mp run
  exact (next x).run (first.run h one) two

theorem SpongePost.pure {P : Sponge → Prop} {α : Type} (a : α) : SpongePost P P (pure a : Walk α) :=
  ⟨fun h run => by cases run; exact h⟩

theorem SpongePost.lift {P : Sponge → Prop} {α : Type} (f : Build α) : SpongePost P P (liftM f : Walk α) := by
  constructor; intro s b t u a h run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp run
  cases done; exact h

/-- The sponge holds at most four pending values, and none with a retained challenge (`QueueReady`). -/
def QueueOk (p : Sponge) : Prop := p.pending.length ≤ 4 ∧ (p.ground ≠ none → p.pending = [])

/-- Each run from a ready queue ends with no pending value. -/
abbrev Flushes {α : Type} (f : Walk α) : Prop := SpongePost QueueOk (·.pending = []) f

/-- The transcript steps of the walk of a range that keep a predicate. A switched step keeps it where its step keeps it
and flushes the sponge. -/
class TranscriptRulesU (inv : BuilderInvariant) (act : PortActions Walk) : Prop extends TranscriptRules inv act where
  switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} : Flushes step →
    @PortActions.keeps Walk _ act _ step → (∀ a, @KeepsPorts inv _ (Mux.mux a sel keep)) →
    @PortActions.keeps Walk _ act _ (Transcript.switched sel keep step)
  nextScalarOr (padding : E) : @PortActions.keeps Walk _ act _ (Transcript.nextScalarOr padding)
  reject : @PortActions.keeps Walk _ act _ Transcript.reject

variable {inv : BuilderInvariant}

omit inv in
/-- `mapM` over a vector of three entries. -/
theorem mapM_vector_three {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (a b c : α) :
    #v[a, b, c].mapM f = do return #v[← f a, ← f b, ← f c] := by
  apply Vector.map_toArray_inj.mp
  simp

theorem nextScalarOr_ports [PermutationInvariant inv] (padding : E) : PortsKept (Transcript.nextScalarOr padding) := by
  unfold Transcript.nextScalarOr
  simp only [words, mapM_vector_three]
  repeat first | with_reducible exact next_ports | with_reducible apply observe_ports | split | port_step

instance [PermutationInvariant inv] : TranscriptRulesU inv (instPortActionsWalk (inv := inv)) where
  switched sel keep := fun _ h each => switched_ports sel keep h each
  nextScalarOr := nextScalarOr_ports
  reject := keepPorts_modify _

end VerifierCircuit.Proof
