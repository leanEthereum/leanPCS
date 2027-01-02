module

public import VerifierCircuit.Proof.FinishArithmeticReady
public import VerifierCircuit.Proof.MerkleSteps
import Batteries.Control.Lemmas
import VerifierCircuit.Proof.FinishGadgets

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A loop body can either terminate or continue with the maintained bound. -/
theorem StateStep.forList {I : Builder → Prop} {α β : Type} (items : List α) (v : β) {s : Builder}
    (f : α → β → Build (ForInStep β)) (P : β → Builder → Prop) (start : P v s)
    (body : ∀ x ∈ items, ∀ a b, s.values.size ≤ b.values.size → P a b →
      StateStep I b (f x a) (fun next q => match next with | .yield y | .done y => P y q)) :
    StateStep I s (forIn items v f) P := by
  induction items generalizing v s with
  | nil => exact .pure start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (body x (by simp) v s le_rfl start).bind
    intro step t h sz post
    cases step with
    | done => exact .pure post
    | yield a => exact ih a post (fun y hy b z tz => body y (.tail _ hy) b z (sz.trans tz))

theorem readyFree (v : UInt64) (s : Builder) : ReadyStep s (Word.free v) (fun i t => i < t.values.size) := by
  constructor; intro x t hs run
  obtain ⟨ready,h⟩ := free_ready hs run
  exact ⟨ready,by cases run; simp,h⟩

theorem readyAdd {s : Builder} (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReadyStep s (a.add b) ValBound := by
  obtain ⟨a,k⟩ := a; obtain ⟨b,l⟩ := b
  cases a <;> cases b
  · exact .pure (fixed_bound _ _)
  · exact .pure (cells_bound (hb _ rfl) _)
  · exact .pure (cells_bound (ha _ rfl) _)
  · rename_i a b
    by_cases eq : a = b
    · subst b; simp [Val.add]; exact .pure (fixed_bound _ _)
    · simp only [Val.add,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false]
      rw [← bind_pure_comp,bind_assoc]
      apply StateStep.of_ready; intro hs
      apply (readyGate (ha _ rfl) (base_bounds hs.allocated).1 (hb _ rfl)).bind
      intro d _ _ _ hd; exact .pure (cells_bound hd _)

private theorem scaleStep {s : Builder} {d : Ext} (hd : Bounded d s) (k l : E) :
    ReadyStep s (Val.scale d k l) ValBound := by
  unfold Val.scale
  split
  · exact .pure (fixed_bound _ _)
  split
  · exact .pure (cells_bound hd _)
  apply (readyLimbs _ (fixed_bound l _)).bind; intro a t ht sz ha
  apply (readyGate (hd.grow sz) ha (base_bounds ht.allocated).2).bind
  intro b _ _ _ hb; exact .pure (cells_bound hb _)

private theorem gateValue {s : Builder} {a b c : Ext} (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    ReadyStep s (do return Val.fromLimbs (← gate a b c)) ValBound := by
  apply (readyGate ha hb hc).bind; intro d _ _ _ hd; exact .pure (cells_bound hd _)

theorem readyMul {s : Builder} (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReadyStep s (a.mul b) ValBound := by
  obtain ⟨a,k⟩ := a; obtain ⟨b,l⟩ := b
  cases a <;> cases b
  · exact .pure (fixed_bound _ _)
  · exact scaleStep (hb _ rfl) _ _
  · exact scaleStep (ha _ rfl) _ _
  · rename_i a b
    have ax := ha a rfl; have bx := hb b rfl
    simp only [Val.mul]
    split
    · exact gateValue ax bx ax
    split
    · exact gateValue ax bx bx
    apply (readyLimbs _ ha).bind; intro x _ _ sz hx
    split
    · exact gateValue hx (bx.grow sz) hx
    apply (readyLimbs _ (valBound_grow hb sz)).bind; intro y u hu more hy
    exact gateValue (hx.grow more) hy (base_bounds hu.allocated).2

private def joinPairs (ps : List (Word × Word)) : Build Unit := do
  for (x,y) in ps do join x y

private theorem joinsStep (ps : List (Word × Word)) (s : Builder) : ReadyStep s (joinPairs ps) (fun _ _ => True) := by
  unfold joinPairs
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial ?_).bind
  · intro _ _ _ _ _; exact .pure trivial
  rintro ⟨x,y⟩ _ _ b _ _
  have joinStep : ReadyStep b (join x y) (fun _ _ => True) := by
    constructor; rintro ⟨⟩ t hb run
    exact ⟨join_ready hb run,by cases run; rfl,trivial⟩
  apply joinStep.bind; intro _ _ _ _ _; exact .pure trivial

/-- The full equality gadget, including its three limb joins. -/
theorem readyAssertEq {s : Builder} (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReadyStep s (a.assertEq b) (fun _ _ => True) := by
  rcases a with ⟨ac,k⟩; rcases b with ⟨bc,l⟩
  cases ac <;> cases bc
  · by_cases cancel : k+l=0
    · simpa [Val.assertEq,cancel] using (StateStep.pure (I := FinishReady) (s := s) (x := ()) (P := fun _ _ => True)
        trivial)
    · constructor; intro _ _ _ r; simp [Val.assertEq,cancel,StateT.run_failure,Option.failure_eq_none] at r
  all_goals
    simp only [Val.assertEq,pure_bind]
    apply (readyLimbs _ ?_).bind
    · intro _ t _ _ _; exact joinsStep _ t
    · first | exact fixed_bound _ _ | exact cells_bound (hb _ rfl) _

end VerifierCircuit.Proof
