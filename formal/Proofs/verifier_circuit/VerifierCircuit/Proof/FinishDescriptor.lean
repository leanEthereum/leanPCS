module

public import VerifierCircuit.Proof.FinishPinClasses

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- Backward reachability through a gate from an external word or a pinned output. -/
inductive GateDependency (c : Circuit) (pins : Array Bool) : Word → Prop
  | external {i} (h : i ∈ externalSlots c) : GateDependency c pins i
  | pin {i} (h : pins[i]! = true) : GateDependency c pins i
  | operand {i} {g : Gate} (gate : g ∈ c.gates) (k : Fin 3) (lane : k = 0 ∨ g.d[k] ≠ 0)
      (needed : GateDependency c pins g.d[k]) (word : i ∈ gateSlots g) : GateDependency c pins i

private theorem slot_partition (c : Circuit) (gs : Array Gate) : ({c with gates := gs} : Circuit).slots =
    gs.toList.flatMap gateSlots ++ externalSlots c := by
  simp [Circuit.slots,externalSlots,List.append_assoc]
  congr 1; funext g; simp [gateSlots,List.append_assoc]

theorem GateDependency.live {c : Circuit} {p : Array Bool} (bounds : ∀ j ∈ c.slots, j < p.size)
    {i : Word} (dep : GateDependency c p i) :
    i ∈ ({c with gates := Spec.VerifierCircuit.live c p} : Circuit).slots ∨ p[i]! = true := by
  induction dep with
  | external h => exact .inl (slot_partition _ _ ▸ List.mem_append_right _ h)
  | pin h => exact .inr h
  | operand hg k use _ word ih =>
    have gate := live_gate_of_needed c p bounds hg k use ih
    rw [slot_partition]
    exact .inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr gate,word⟩))

end VerifierCircuit.Proof
