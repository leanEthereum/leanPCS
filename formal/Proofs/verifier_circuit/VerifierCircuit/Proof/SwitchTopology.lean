module

public import VerifierCircuit.Proof.Switch
public import VerifierCircuit.Proof.FinishHintWalk
public import VerifierCircuit.Proof.FinishWhirAlgebra
public import VerifierCircuit.Proof.FinishBus
import Batteries.Control.Lemmas

/-! # Topology of switched steps

The mux, the guarded assertion and each selection `Mux.mux` record a topology that the hints do not change. A guarded
read takes its step once from the proof and once from the empty proof, by the hint of its selector. The topology of a
step that holds from any two transcripts with the same sponge and front then holds for the guarded read, for the
switched step and for the guarded grind, in each walk form (`FixedWalk`, `WalkPair`, `WalkRuns`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The mux records a topology that the hints do not change. -/
theorem mux_topology (sel on off : Val) : Mirrors (mux sel on off) (mux sel on off) Eq := by
  unfold mux
  split
  · exact .pure rfl
  split
  · exact .pure rfl
  exact (add_topology on off).bindEq fun x => (mul_topology sel x).bindEq fun y => add_topology y off

private theorem value_topology (a : Val) : Mirrors a.value a.value (fun x y => a.cells = none → x = y) :=
  ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, fun e => by simp [Val.assigned, e]⟩⟩

/-- The guarded assertion records a topology that the hints do not change. Its guard reads the hint of a sum only
where the sum is a constant, which has the same value in each run. -/
theorem assertEqIf_topology (sel a b : Val) : Mirrors (assertEqIf sel a b) (assertEqIf sel a b) Eq := by
  unfold assertEqIf
  split
  · exact assertEq_topology a b
  split
  · exact .pure rfl
  apply (add_topology a b).bindEq; intro d
  split
  · apply (value_topology d).bind; intro x y same
    cases cells : d.cells with
    | none => rw [same cells]; exact (Mirrors.guard _).bindEq fun _ => Mirrors.bindEq (mul_topology _ _) fun _ =>
        assertEq_topology _ _
    | some _ =>
      have other (z : E) : d ≠ .constant z := fun e => by simp [e, Val.constant] at cells
      simp only [ne_eq, other, not_false_eq_true, guard_true, pure_bind]
      exact (mul_topology _ _).bindEq fun _ => assertEq_topology _ _
  · exact .pure rfl

/-- The selection of `Val` is `mux`. -/
theorem Mux.val_topology (on sel keep : Val) : Mirrors (Mux.mux on sel keep) (Mux.mux on sel keep) Eq :=
  mux_topology sel on keep

/-- The selection of a list records the selections of its elements. -/
theorem Mux.list_topology {α : Type} [Mux α] {sel : Val}
    (each : ∀ a b : α, Mirrors (Mux.mux a sel b) (Mux.mux a sel b) Eq) (on keep : List α) :
    Mirrors (Mux.mux on sel keep) (Mux.mux on sel keep) Eq :=
  (Mirrors.guard _).bindEq fun _ => Mirrors.mapListEq _ fun (a, b) => each a b

/-- The selection of words records a mux for each three words. -/
theorem Mux.vector_topology {n : Nat} (on : Vector Word n) (sel : Val) (keep : Vector Word n) :
    Mirrors (Mux.mux on sel keep) (Mux.mux on sel keep) Eq := by
  apply (constant_topology 0).bindEq; intro pad
  apply (Mirrors.mapListEq _ fun _ => (mux_topology ..).bindEq fun v => (limbs_topology v).bindEq fun _ =>
    .pure rfl).bindEq
  intro groups
  dsimp only
  split
  · exact .pure rfl
  · constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run

/-- The selection of a pair records the selections of its two sides. -/
theorem Mux.prod_topology {α β : Type} [Mux α] [Mux β] {sel : Val}
    (first : ∀ a b : α, Mirrors (Mux.mux a sel b) (Mux.mux a sel b) Eq)
    (second : ∀ a b : β, Mirrors (Mux.mux a sel b) (Mux.mux a sel b) Eq) (on keep : α × β) :
    Mirrors (Mux.mux on sel keep) (Mux.mux on sel keep) Eq :=
  (first _ _).bindEq fun _ => (second _ _).bindEq fun _ => .pure rfl

/-- The selection of a sponge records a mux for its lanes, its pending values and its retained challenge. -/
theorem Mux.sponge_topology (on : Sponge) (sel : Val) (keep : Sponge) :
    Mirrors (Mux.mux on sel keep) (Mux.mux on sel keep) Eq := by
  apply (Mirrors.guard _).bindEq; intro _
  apply (Mirrors.guard _).bindEq; intro _
  apply (Mirrors.mapListEq _ fun _ => (mux_topology ..).bindEq fun _ => .pure rfl).bindEq; intro _
  apply (Mux.vector_topology ..).bindEq; intro _
  dsimp only
  split
  · exact (Mirrors.mapEq _ (mux_topology ..)).bindEq fun _ => .pure rfl
  · exact .pure rfl

private theorem nonce_topology {α : Type} (nonce : Val) {k : Word × Sponge → Walk α} (h : ∀ r, FixedWalk (k r)) :
    FixedWalk (do
      let s ← get
      let r ← liftM (s.sponge.absorbNonce nonce)
      set { s with sponge := r.2 }
      k r) := by
  constructor; intro x y st
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, monadLift_self,
    bind_assoc, st.1]
  apply (nonce_geometry _ _).bind; rintro ⟨w, p⟩ _ rfl
  exact (h (w, p)).run (x := { x with sponge := p }) (y := { y with sponge := p }) ⟨rfl, st.2⟩

/-- A guarded grind keeps the topology at any selector. -/
theorem grindCheckIf_topology (sel : Val) (n : Nat) : FixedWalk (Transcript.grindCheckIf sel n) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]; exact grind_topology n
  unfold Transcript.grindCheckIf
  simp only [whole, ↓reduceIte]
  by_cases ok : n ≤ 64
  · simp only [ok, guard_true, pure_bind]
    apply next_topology.bind; intro nonce
    apply nonce_topology; intro r
    apply (FixedWalk.lift (bits_topology r.1 0)).bind; intro bs
    apply (FixedWalk.forIn _ _ fun bit _ => (FixedWalk.lift (assertEqIf_topology ..)).bind fun _ => .pure _).bind
    exact fun _ => .pure _
  · constructor; intro x y _; constructor; intro s t a u _ run
    simp [ok, Option.failure_eq_none] at run

end VerifierCircuit.Proof
