module

public import VerifierCircuit.Proof.FinishFrontCoverage
public import VerifierCircuit.Proof.SwitchPorts
public import VerifierCircuit.Proof.Switch

/-! # Front predicates over switched steps

At the invariant of the recording a switched step extends the recording (`switched_growth`). `switched` keeps a
predicate of the builder and the front words (`switched_front`, `switched_allocated`), and it keeps the front words
backed when it starts with an empty duplex queue (`switched_backed`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

-- An implicit invariant keeps each lemma for each instance without an instance assumption.
variable {inv : BuilderInvariant}

/-- `switched` keeps a predicate of the builder and the front words that its step keeps, when the predicate holds on
along the builder invariant. -/
theorem switched_front {α : Type} [Mux α] {Q : Builder → Array Word → Prop} (sel : Val) (keep : α) {step : Walk α}
    (grow : ∀ {s t f}, inv.rel s t → Q s f → Q t f)
    (h : WalkPost (fun b t => Q b t.front) (fun b t => Q b t.front) step)
    (each : ∀ a, PortsKept (Mux.mux a sel keep)) :
    WalkPost (fun b t => Q b t.front) (fun b t => Q b t.front) (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',r,-,front,-,front'⟩ := readIf_step hr
  have hc : Q c v.front := front' ▸ h.run (front ▸ hq) r
  exact grow ((each y).eq ho) (grow ((Mux.sponge_ports _ _ _).eq hs) hc)

/-- `switched` keeps the front words backed when it starts with an empty duplex queue. Then the step ends with an empty
queue, so each front word is in the circuit. From a queue that is not empty, the step can end with a pending value of
new front words, and the selection replaces that value by a gate output. -/
theorem switched_backed {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : WalkPost FrontBacked FrontBacked step) (each : ∀ a, @KeepsPorts growthInvariant _ (Mux.mux a sel keep)) :
    WalkPost (fun b t => FrontBacked b t ∧ t.sponge.pending = []) FrontBacked (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x ⟨hq,empty⟩ run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',r,sponge,front,sponge',front'⟩ := readIf_step hr
  have hc : FrontBacked c v' := h.run ⟨sponge ▸ hq.queue,fun i hi => sponge ▸ hq.words i (front ▸ hi)⟩ r
  obtain ⟨tags,pending,-⟩ := Mux.sponge_run hs
  have on : v.sponge.pending = [] := by simpa [empty] using tags
  have g : RecordingGrowth c b := growthInvariant.trans
    (KeepsPorts.eq (inv := growthInvariant) (Mux.sponge_ports _ _ _) hs)
    (KeepsPorts.eq (inv := growthInvariant) (each y) ho)
  refine ⟨⟨by simp [pending empty],fun _ => pending empty⟩,fun i hi => .inl (g.covered ?_)⟩
  rcases hc.words i (front' ▸ hi) with cover | ⟨_,_,m,-⟩
  · exact cover
  · rw [← sponge',on] at m; cases m

/-- The front words stay allocated over a switched step. -/
theorem switched_allocated {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : WalkPost (fun b t => ∀ j ∈ t.front, j < b.values.size) (fun b t => ∀ j ∈ t.front, j < b.values.size) step)
    (each : ∀ a, @KeepsPorts growthInvariant _ (Mux.mux a sel keep)) :
    WalkPost (fun b t => ∀ j ∈ t.front, j < b.values.size) (fun b t => ∀ j ∈ t.front, j < b.values.size)
      (Transcript.switched sel keep step) :=
  switched_front (inv := growthInvariant) (Q := fun b f => ∀ j ∈ f, j < b.values.size) sel keep
    (fun g hq j hj => (hq j hj).trans_le g.size) h each

end VerifierCircuit.Proof
