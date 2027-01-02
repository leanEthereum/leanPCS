module

public import Pi1.Proof.RecordKeccak

/-!
# π1's verifier simulates

On the recorder `Spec.Pi1.verify` simulates its run on `E` (`sim_verify`), and the claims' roots are what the
recorded graph reads them as (`RootRead`). A root of `C1` or `C2` is two input nodes of the stream at an offset. The
root of `F` is two nodes of the values of the halves of the layout's root, and its first node is no input node.
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Transcript LeanVM.Parameters Spec.Record Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {env : Env}

instance : Rel (Claim Nat) (Claim E) where
  R w c c' := Rel.R w c.root c'.root ∧ Rel.R w c.point c'.point ∧ Rel.R w c.value c'.value
  mono := by intro _ _ h _ _ hc; exact ⟨Rel.mono h hc.1, Rel.mono h hc.2.1, Rel.mono h hc.2.2⟩

theorem sim_round {w : Val} {target : Nat} {target' : E} (ht : Rel.R w target target') (degree : Nat)
    {point : List Nat} {point' : List E} (hp : Rel.R w point point') :
    SimAt env w (round (M := RecordM) target degree point) (round (M := ChannelM Id) target' degree point') := by
  unfold round
  sauto

/-- **A claim's root as the graph reads it**, two input nodes of the stream at an offset or two nodes of the values
of the halves of `fixed`, the first of them no input node. -/
def RootRead (fixed : Bytes) (w : Val) (c : Claim Nat) : Prop :=
  (∃ o, w.node c.root.1 = some (.input o 16) ∧ w.node c.root.2 = some (.input (o + 16) 24)) ∨
    ((∀ o, w.node c.root.1 ≠ some (.input o 16)) ∧ w.v c.root.1 = (rootHalves fixed).1 ∧
      w.v c.root.2 = (rootHalves fixed).2)

/-- **π1's verifier on the recorder simulates it on `E`**, its claims' roots as the graph reads them. -/
theorem sim_verify {w : Val} (layout : Layout) {input : List Nat} {input' : List E} (hi : Rel.R w input input') :
    SimG env w (Spec.Pi1.verify layout input) (Spec.Pi1.verify layout input')
      (fun w claims ↦ ∀ c ∈ claims, RootRead layout.fixed w c) := by
  unfold Spec.Pi1.verify
  refine SimG.bind_nextRoot fun w1 first first' o1 hw1 hfirst hf1 hf2 ↦ ?_
  rel_up hw1
  gauto
  refine SimG.bind_nextRoot fun w2 second second' o2 hw2 hsecond hs1 hs2 ↦ ?_
  rel_up hw2
  gauto
  refine SimG.bind_const _ fun w3 c1 hw3 hc1 hk1 ↦ ?_
  rel_up hw3
  refine SimG.bind_const _ fun w4 c2 hw4 hc2 hk2 ↦ ?_
  rel_up hw4
  refine SimG.pure (by srel) fun w' hw' c hc ↦ ?_
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  rcases g with _ | _ | _ | g
  · exact Or.inl ⟨o1, (Rel.mono hw' hf1).2, (Rel.mono hw' hf2).2⟩
  · exact Or.inl ⟨o2, (Rel.mono hw' hs1).2, (Rel.mono hw' hs2).2⟩
  · exact Or.inr ⟨fun o h ↦ Node.noConfusion (Option.some.inj ((Rel.mono hw' hk1).2.symm.trans h)),
      (Rel.mono hw' hc1).2, (Rel.mono hw' hc2).2⟩
  · omega

end Pi1.Proof.Record

end
