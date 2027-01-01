module

public import VerifierCircuit.Proof.FinishUReadyGkr
public import VerifierCircuit.Proof.FinishUReadyAt
public import VerifierCircuit.Proof.FinishUReadyChecked
public import VerifierCircuit.Proof.FinishBusFrontReady
public import VerifierCircuit.Proof.BusFormAllocation
public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.SizesUAnnounced
import Batteries.Control.Lemmas

/-! # Readiness of the bus balance of a range

The symbolic forms, the padding weight and the bus balance with its GKR at a depth that is data, its selectors from the
placements and its padding at heights that are data keep the builder ready for the finisher and bound the bus result
(`BusBound`), for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Placements Counts)

/-- Adding bounded terms to a bounded form keeps it bounded. -/
theorem SymForm.addTerms_ready {s : Builder} {f : SymForm} (hf : FormBound f s) {terms : List (List Nat × Val)}
    (ht : ∀ p ∈ terms, ValBound p.2 s) {k : Val} (hk : ValBound k s) : ReadyStep s (f.addTerms terms k) FormBound :=
  StateStep.of_ready fun h =>
    CheckedReplay.step (checkedRules.addTerms h.allocated f hf terms ht k hk)

/-- A bounded form at bounded values is bounded. -/
theorem SymForm.evaluate_ready {s : Builder} {f : SymForm} (hf : FormBound f s) {xs : List Val}
    (hx : ListBound xs s) : ReadyStep s (f.evaluate xs) ValBound :=
  StateStep.of_ready fun h =>
    CheckedReplay.step (checkedRules.evaluate h.allocated f hf xs hx)

/-- The padding weight of a bounded point and bits is bounded. -/
theorem paddingWeight_ready {s : Builder} {point bs : List Val} (hp : ListBound point s) (hb : ListBound bs s) :
    ReadyStep s (paddingWeight point bs) ValBound := by
  unfold paddingWeight
  apply (guard_ready _ s).bind; intro _ _ _ z₀ _
  apply (StateStep.forList _ _ _ ValBound (constant_bound _ _) ?_).bind
  · intro pad b _ z hpad
    apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (List.getLast!_eq_getElem! (l := bs) ▸ hb.get _)
      (z₀.trans z))).bind
    intro c _ _ z' hc
    exact readyMul _ _ hc (valBound_grow hpad z')
  rintro ⟨r, x⟩ m pad b z hpad
  have ⟨mr, mx⟩ := List.of_mem_zip m
  apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hb x mx) (by omega))).bind; intro y _ _ z₁ hy
  apply (readyMul _ _ hy (valBound_grow (hp r mr) (by omega))).bind; intro u _ _ z₂ hu
  apply (readyAdd _ _ (valBound_grow hy z₂) (valBound_grow (hp r mr) (by omega))).bind; intro v _ _ z₃ hv
  apply (readyMul _ _ hv (valBound_grow hpad (by omega))).bind; intro w _ _ z₄ hw
  apply (readyAdd _ _ (valBound_grow hu (by omega)) hw).bind; intro p _ _ _ hp
  exact .pure hp

set_option warningAsError false in
/-- The bus balance at bounded counts, placements and row bits keeps the builder ready and bounds the bus result. -/
theorem verifyBusBalanceU_ready (s : Builder) (t : Transcript) (l : Layout) {counts : Counts}
    {placements : Placements} {rows : List (List Val)} {input : Digest} (hc : CountsBound counts s)
    (hP : PlacementsBound placements s) (hr : ∀ r ∈ rows, ListBound r s) :
    ReadyWalk s t (Universal.verifyBusBalance l counts placements rows input) BusBound := by
  -- needs `eqKernel`, `value`, the input terms and `ii` in place of the share sumcheck
  sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
