module

public import VerifierCircuit.Proof.FinishUPortsWalk
public import VerifierCircuit.Proof.ComposePublic
import Batteries.Control.Lemmas

/-! # The order of the ports of the walk of a range

A run of the walk of a range appends the limbs of the bytecode point and value to the ports, in their order
(`walkU_port_order`). `Ordered` and its lemmas are private copies of those of `FinishPortOrder`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private structure Ordered {α : Type} (ps : List Word) (f : Walk α) (out : α → List Word) : Prop where
  run {s b : Builder} {t u : Transcript} {v} : s.circuit.ports.toList = ps →
    (f.run t).run s = some ((v,u),b) → b.circuit.ports.toList = out v

private theorem Ordered.pure {α : Type} (a : α) (ps : List Word) {out : α → List Word} (h : ps = out a) :
    Ordered ps (pure a) out := by constructor; intro _ _ _ _ _ eq seq; cases seq; exact eq.trans h

private theorem Ordered.failure {α : Type} (ps : List Word) {out : α → List Word} : Ordered ps failure out :=
  ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

private theorem Ordered.bind {α β : Type} {f : Walk α} {g : α → Walk β} {ps : List Word}
    {front : α → List Word} {out : β → List Word}
    (a : Ordered ps f front) (b : ∀ v, Ordered (front v) (g v) out) : Ordered ps (f >>= g) out := by
  constructor; intro s u t y v eq run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a',tx⟩,b'⟩,h,next⟩ := Option.bind_eq_some_iff.mp run
  exact (b a').run (a.run eq h) next

private theorem Ordered.skip {α β : Type} {f : Walk α} {g : α → Walk β} {ps : List Word}
    {out : β → List Word} (a : PortsKept f) (b : ∀ v, Ordered ps (g v) out) : Ordered ps (f >>= g) out := by
  refine Ordered.bind (front := fun _ => ps) ?_ b
  constructor; intro s u t tx v h run; rwa [(a t).eq run]

private def exposeWalkWords (e : Ext) : Walk Ext := do
  for w in e do Word.expose w
  return e

private theorem ordered_words (ps : List Word) (e : Ext) : Ordered ps (exposeWalkWords e)
    (fun _ => ps ++ e.toList) := by
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do Word.expose i; return .yield ()
  change Ordered ps (do let _ ← forIn e.toArray PUnit.unit step; pure e) _
  rw [← Array.forIn_toList]
  have all (ws prior : List Word) : Ordered prior (do let _ ← forIn ws PUnit.unit step; pure e) (fun _ =>
      prior ++ ws) := by
    induction ws generalizing prior with
    | nil => exact Ordered.pure _ _ (by simp)
    | cons x xs ih =>
      rw [List.forIn_cons]
      simp only [step,bind_assoc,pure_bind]
      apply Ordered.bind (front := fun _ => prior ++ [x])
      · constructor; intro s t u v _ eq run; cases run; simpa using congrArg (· ++ [x]) eq
      · intro _
        simpa only [List.append_assoc,List.singleton_append] using ih (prior ++ [x])
  exact all e.toList ps

private def exposing (v : Val) : Walk Ext := do exposeWalkWords (← v.limbs)

private theorem ordered_expose (ps : List Word) (v : Val) : Ordered ps (exposing v) (fun e => ps ++ e.toList) := by
  unfold exposing
  apply Ordered.skip (keepPorts_lift (keepPorts_limbs _)); intro e
  constructor; intro s b t u x before run
  have value : x = e := by
    unfold exposeWalkWords at run
    change (_ : Option _).bind _ = _ at run
    obtain ⟨⟨⟨_,_⟩,_⟩,_,r⟩ := Option.bind_eq_some_iff.mp run
    cases r; rfl
  exact value ▸ (ordered_words ps e).run before run

private theorem ordered_list (ps : List Word) (xs : List Val) :
    Ordered ps (xs.mapM exposing) (fun es => ps ++ es.flatMap Vector.toList) := by
  induction xs generalizing ps with
  | nil => exact Ordered.pure _ _ (by simp)
  | cons v xs ih =>
    rw [List.mapM_cons]
    apply (ordered_expose ps v).bind; intro e
    apply (ih _).bind; intro tail
    exact Ordered.pure _ _ (by simp [List.append_assoc])

/-- A run of the walk of a range appends the limbs of the bytecode point and value to the ports, in their order. -/
theorem walkU_port_order {l r ws s b t u} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run t).run s = some ((res,u),b)) :
    b.circuit.ports.toList = publicPortList s.circuit.ports.toList res.bytecodePoint res.bytecodeValue := by
  have start (ps : List Word) : Ordered ps (Universal.walk l r ws) (fun res =>
      publicPortList ps res.bytecodePoint res.bytecodeValue) := by
    unfold Universal.walk
    apply Ordered.skip (readAnnouncedU_ports l r); intro announced
    apply Ordered.skip (keepPorts_lift (Placements.new_ports _ _)); intro _
    apply Ordered.skip digest_ports; intro _
    apply Ordered.skip (readOodU_ports _); intro _
    apply Ordered.skip (busBalanceU_ports _ _ _ _ _); intro _
    apply Ordered.skip sample_ports; intro _
    apply Ordered.skip (keepPorts_lift (powers_ports _ _)); intro _
    apply Ordered.skip (keepPorts_lift (dot_ports _ _)); intro _
    apply Ordered.skip (tableSumcheckU_ports _ _ _ _ _ _); intro _
    apply Ordered.skip sample_ports; intro _
    apply Ordered.skip
    · apply keepPorts_for; rintro ⟨⟨a,b⟩,n⟩ acc
      exact PortActions.bind (keepPorts_lift (mle_ports _ _)) fun _ => PortActions.pure _
    intro _
    apply Ordered.skip (keccakClaims_ports _ _); rintro ⟨⟨out,ov⟩,ins,iv⟩
    cases announced.1.heights[LeanVM.Protocol.Verifier.opKeccak]? with
    | none => exact Ordered.failure _
    | some height =>
      apply Ordered.skip (keccakReductionU_ports _ _ _ _ _ _ _); rintro ⟨kpt,slices⟩
      apply Ordered.skip (ringSwitchU_ports _ _ _); rintro ⟨tgt,weight⟩
      apply (ordered_list ps _).bind; intro pt
      apply (ordered_expose _ _).bind; intro v
      apply Ordered.skip (keepPorts_walkGuard _); intro _
      apply Ordered.skip sample_ports; intro _
      apply Ordered.skip (keepPorts_lift (powers_ports _ _)); intro _
      apply Ordered.skip (keepPorts_lift (dot_ports _ _)); intro _
      exact Ordered.pure _ _ (by simp [publicPortList,List.append_assoc])
  exact (start _).run rfl run

end VerifierCircuit.Proof
