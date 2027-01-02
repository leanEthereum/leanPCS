module

public import VerifierCircuit.Proof.SwitchReady
public import VerifierCircuit.Proof.WalkSwitchSumcheck

/-! # Readiness of the switched sumcheck

A round of the sumcheck keeps the builder ready from each transcript. The switched sumcheck then keeps it ready and
bounds its point and its claim, at any selectors.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A round of the sumcheck keeps the builder ready and bounds its challenge and its next claim. -/
theorem sumcheckRound_ready {s : Builder} (t : Transcript) (count : Nat) (claim : Val) (eq : Option Val)
    (hc : ValBound claim s) (he : ∀ y ∈ eq, ValBound y s) :
    ReadyWalk s t (sumcheckRound count claim eq) (fun p b => ValBound p.1 b ∧ ValBound p.2 b) := by
  apply (roundPoly_ready t claim count eq hc fun y e => he y e).bind; intro cs _ _ _ hcs
  apply (sample_ready _ _).bind; intro r _ _ z hr
  apply (ReadyWalk.liftBuild (polyEval_ready cs r (listBound_grow hcs z) hr)).bind; intro y _ _ z' hy
  exact .pure ⟨valBound_grow hr z', hy⟩

/-- The switched sumcheck keeps the builder ready and bounds its point and its claim, at any selectors. -/
theorem switchedSumcheck_ready {s : Builder} (t : Transcript) (claim : Val) (count : Nat)
    (rounds : List (Val × Option Val)) (hc : ValBound claim s)
    (hr : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) :
    ReadyWalk s t (Universal.switchedSumcheck claim count rounds) (fun r b => ListBound r.1 b ∧ ValBound r.2 b) := by
  induction rounds generalizing s t claim with
  | nil => exact .pure ⟨fun _ h => by simp at h, hc⟩
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    obtain ⟨hsel, he⟩ := hr (sel, eq) (by simp)
    rw [switchedSumcheck_cons]
    let B := fun (p : Val × Val) (b : Builder) => ValBound p.1 b ∧ ValBound p.2 b
    have grow {x : Val × Val} {b c : Builder} (h : B x b) (z : b.values.size ≤ c.values.size) : B x c :=
      ⟨valBound_grow h.1 z, valBound_grow h.2 z⟩
    apply (switched_ready (B := B) sel (Val.constant 0, claim) hsel ⟨constant_bound _ _, hc⟩ grow
      (sumcheckRound_ready _ count claim eq hc he) (sumcheckRound_ready _ count claim eq hc he)
      fun a b z ha => Mux.prod_ready (fun h z => valBound_grow h z)
        (Mux.val_ready _ _ _ (valBound_grow hsel z) ha.1 (constant_bound _ _))
        fun c z' => Mux.val_ready _ _ _ (valBound_grow hsel (z.trans z')) (valBound_grow ha.2 z')
          (valBound_grow hc (z.trans z'))).bind
    rintro ⟨r, c⟩ u b z ⟨hr', hc'⟩
    apply (ih u c hc' fun x m => ⟨valBound_grow (hr x (.tail _ m)).1 z,
      fun y e => valBound_grow ((hr x (.tail _ m)).2 y e) z⟩).bind
    rintro ⟨pt, y⟩ _ _ z' ⟨hp, hy⟩
    exact .pure ⟨fun v m => (List.mem_cons.mp m).elim (· ▸ valBound_grow hr' z') (hp v), hy⟩

end VerifierCircuit.Proof
