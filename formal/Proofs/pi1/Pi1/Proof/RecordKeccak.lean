module

public import Pi1.Proof.RecordBus

/-!
# π1's Keccak weights simulate

On the recorder, each function of `packed_chi` that π1's verifier calls (`Spec.Pi1.Generic`) simulates the
verifier's on `E`. The weights at the row point are related field by field.
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Transcript LeanVM.Parameters Spec.Record Spec.Pi1 Spec.Pi1.Generic
open Spec.Transcript (ChannelM)
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {env : Env}

instance : Rel (Terminal Nat) (Terminal E) where
  R w t t' := Rel.R w t.linear t'.linear ∧ Rel.R w t.product t'.product
  mono := by intro _ _ h _ _ ht; exact ⟨Rel.mono h ht.1, Rel.mono h ht.2⟩

instance : Rel (Steps Nat) (Steps E) where
  R w t t' := Rel.R w t.lanes t'.lanes ∧ Rel.R w t.columnSum t'.columnSum ∧ Rel.R w t.roundPowers t'.roundPowers ∧
    Rel.R w t.groups t'.groups
  mono := by
    intro _ _ h _ _ ht; exact ⟨Rel.mono h ht.1, Rel.mono h ht.2.1, Rel.mono h ht.2.2.1, Rel.mono h ht.2.2.2⟩

theorem sim_phi {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') (n : Nat) :
    SimAt env w (phi (M := RecordM) a n) (phi (M := ChannelM Id) a' n) :=
  sim_squareN n h

theorem sim_psi {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') (n : Nat) :
    SimAt env w (psi (M := RecordM) a n) (psi (M := ChannelM Id) a' n) :=
  SimAt.ite _ (fun _ ↦ SimAt.pure h) fun _ ↦ sim_phi h _

theorem sim_roundConstants {w : Val} (packs : Keccak.Packs) {u v : Nat} {u' v' : E} (hu : Rel.R w u u')
    (hv : Rel.R w v v') :
    SimAt env w (roundConstants (M := RecordM) packs u v) (roundConstants (M := ChannelM Id) packs u' v') := by
  unfold roundConstants run
  sauto

theorem sim_factors {w : Val} {lambdas : List Nat} {lambdas' : List E} (h : Rel.R w lambdas lambdas') :
    SimAt env w (factors (M := RecordM) lambdas) (factors (M := ChannelM Id) lambdas') := by
  unfold factors
  sauto

theorem sim_moment {w : Val} {r : List Nat} {r' : List E} (hr : Rel.R w r r') {x : Nat} {x' : E}
    (hx : Rel.R w x x') : SimAt env w (moment (M := RecordM) r x) (moment (M := ChannelM Id) r' x') := by
  unfold moment
  sauto

theorem sim_rawMoments {w : Val} {t : Nat} {t' : E} (h : Rel.R w t t') :
    SimAt env w (rawMoments (M := RecordM) t) (rawMoments (M := ChannelM Id) t') := by
  unfold rawMoments
  sauto

theorem sim_cover {w : Val} {slots product even : List Nat} {slots' product' even' : List E}
    (hs : Rel.R w slots slots') (hp : Rel.R w product product') (he : Rel.R w even even') {xi : Nat} {xi' : E}
    (hxi : Rel.R w xi xi') :
    SimAt env w (cover (M := RecordM) slots product even xi) (cover (M := ChannelM Id) slots' product' even' xi') := by
  unfold cover
  sauto

theorem sim_steps {w : Val} {v : Nat} {v' : E} (hv : Rel.R w v v') :
    SimAt env w (Steps.new (M := RecordM) v) (Steps.new (M := ChannelM Id) v') := by
  unfold Steps.new
  sauto

theorem sim_column {w : Val} {s : Steps Nat} {s' : Steps E} (h : Rel.R w s s') (x : Nat) :
    SimAt env w (s.column (M := RecordM) x) (s'.column (M := ChannelM Id) x) := by
  obtain ⟨_, _, _, _⟩ := h
  unfold Steps.column
  sauto

theorem sim_ownTerminal {w : Val} (table : Keccak.Table) {u v : Nat} {u' v' : E} (hu : Rel.R w u u')
    (hv : Rel.R w v v') {fs r : List Nat} {fs' r' : List E} (hf : Rel.R w fs fs') (hr : Rel.R w r r') :
    SimAt env w (ownTerminal (M := RecordM) table u v fs r) (ownTerminal (M := ChannelM Id) table u' v' fs' r') := by
  unfold ownTerminal Steps.bit
  dsimp only
  sauto

theorem sim_terminal {w : Val} (table : Keccak.Table) {u v : Nat} {u' v' : E} (hu : Rel.R w u u')
    (hv : Rel.R w v v') {fs r : List Nat} {fs' r' : List E} (hf : Rel.R w fs fs') (hr : Rel.R w r r') :
    SimAt env w (terminal (M := RecordM) table u v fs r) (terminal (M := ChannelM Id) table u' v' fs' r') := by
  unfold terminal Keccak.Table.point
  sstep (sim_ownTerminal _ hu hv hf hr)
  refine SimAt.ite _ (fun _ ↦ ?_) (fun _ ↦ ?_)
  · sstep (sim_ownTerminal _ ?_ ?_ ?_ ?_)
    sauto
  · sdone

theorem sim_rawTerminal {w : Val} (packs : Keccak.Packs) {u v : Nat} {u' v' : E} (hu : Rel.R w u u')
    (hv : Rel.R w v v') {fs r : List Nat} {fs' r' : List E} (hf : Rel.R w fs fs') (hr : Rel.R w r r') :
    SimAt env w (rawTerminal (M := RecordM) packs u v fs r) (rawTerminal (M := ChannelM Id) packs u' v' fs' r') := by
  unfold rawTerminal runs high Steps.bit
  dsimp only
  sauto

end Pi1.Proof.Record

end
