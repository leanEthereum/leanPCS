module

public import VerifierCircuit.Proof.FinishTopology
public import Spec.VerifierCircuit.Walk

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Both successful executions have the same geometry and their results satisfy the stated relation. -/
def SameRuns {α β : Type} (f : Build α) (g : Build β) (R : α → β → Prop) : Prop :=
  ∀ {s t u v a b}, SameTopology s t → f.run s = some (a,u) → g.run t = some (b,v) → SameTopology u v ∧ R a b

theorem Mirrors.sameRuns {α β : Type} {f : Build α} {g : Build β} {R : α → β → Prop} (h : Mirrors f g R) :
    SameRuns f g R := by
  intro s t u v a b top left right
  obtain ⟨a',b',eq,hi,hv⟩ := h.run top left
  rw [right] at eq
  cases eq
  exact ⟨hi,hv⟩

private theorem split_run {α β : Type} {f : Build α} {g : α → Build β} {s t b}
    (h : (f >>= g).run s = some (b,t)) : ∃ a u, f.run s = some (a,u) ∧ (g a).run u = some (b,t) := by
  cases he : f.run s with
  | none => simp [he] at h
  | some z => obtain ⟨a,u⟩ := z; exact ⟨a,u,rfl,by simpa [he] using h⟩

theorem SameRuns.bind {α β γ δ : Type} {f : Build α} {g : Build β} {k : α → Build γ} {l : β → Build δ}
    {R : α → β → Prop} {S : γ → δ → Prop} (fg : SameRuns f g R)
    (kl : ∀ a b, R a b → SameRuns (k a) (l b) S) : SameRuns (f >>= k) (g >>= l) S := by
  intro s t u v a b top left right
  obtain ⟨x,d,hx,left⟩ := split_run left
  obtain ⟨y,e,hy,right⟩ := split_run right
  obtain ⟨de,xy⟩ := fg top hx hy
  exact kl x y xy de left right

end VerifierCircuit.Proof
