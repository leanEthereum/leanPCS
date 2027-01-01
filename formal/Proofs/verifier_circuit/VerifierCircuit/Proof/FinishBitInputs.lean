module

public import VerifierCircuit.Proof.FinishValueInputs
import VerifierCircuit.Proof.FinishPack
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem boundedTriple {s : Builder} {a b c : Word} (ha : a < s.values.size) (hb : b < s.values.size)
    (hc : c < s.values.size) : ValBound (.fromLimbs #v[a,b,c]) s := by
  rintro _ ⟨⟩ j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> assumption

private theorem wordAt {s : Builder} (hs : Allocated s) {xs : List Word} (h : ∀ j ∈ xs, j < s.values.size)
    (i : Nat) : xs.getD i 0 < s.values.size := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => exact Nat.zero_lt_of_lt hs.base
  | some x => exact h x (List.mem_of_getElem? e)

theorem readyBooleans (values : List Bool) (s : Builder) : ReadyStep s (booleans values) ListBound := by
  unfold booleans
  apply (StateStep.mapList values (P := fun j b => j < b.values.size) (fun h z => h.trans_le z)
    (fun v _ t _ => readyFree (if v then 1 else 0) t)).bind
  intro bits b _ _ hb
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial ?_).bind
  · intro _ t ht sz _
    apply StateStep.pure; intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact wbound ht.allocated j ((hb j hj).trans_le sz)
  intro group hg _ t bt _
  apply StateStep.of_ready; intro ht
  have bound : ∀ j ∈ group, j < t.values.size :=
    fun j hj => (hb j ((groupsOfThree_spec bits).1 ▸ List.mem_flatten.mpr ⟨group,hg,hj⟩)).trans_le bt
  have w := wordAt ht.allocated bound
  let v := Val.fromLimbs #v[group.getD 0 0,group.getD 1 0,group.getD 2 0]
  have hv : ValBound v t := boundedTriple (w 0) (w 1) (w 2)
  apply (readyMul v v hv hv).bind; intro sq t₁ _ sz hsq
  apply (readyAdd _ _ hsq (valBound_grow (boundedTriple (w 0) (w 2) (w 1)) sz)).bind
  intro sum t₂ h₂ sz₂ hsum
  have zero : 0 < t₂.values.size := Nat.zero_lt_of_lt h₂.allocated.base
  apply (readyAssertEq _ _ hsum (boundedTriple zero zero ((w 2).trans_le (sz.trans sz₂)))).bind
  intro _ _ _ _ _; exact .pure trivial

private theorem accStep {s : Builder} (acc : Val) (ha : ValBound acc s) (vs : List Val) (hv : ListBound vs s)
    (n i : Nat) : ReadyStep s (accumulate n acc (vs,i)) ValBound := by
  have lows : ReadyStep s (vs.mapM low) (fun ws b => ∀ j ∈ ws, j < b.values.size) := by
    apply StateStep.mapList vs (P := fun j b => j < b.values.size) (fun h sz => h.trans_le sz)
    intro v h t sz
    apply (readyLimbs _ (valBound_grow (hv _ h) sz)).bind
    intro d _ _ _ hd; exact .pure (hd d[0] (by simp))
  apply lows.bind; intro ws t ht sz hw
  have w := wordAt ht.allocated hw
  apply (readyMul _ _ (boundedTriple (w 0) (w 1) (w 2)) (constant_bound _ _)).bind
  intro value _ _ more h
  exact readyAdd _ _ (valBound_grow ha (sz.trans more)) h

private theorem unpackStep {s : Builder} (v : Val) (hv : ValBound v s) : ReadyStep s (unpack v) ValBound := by
  apply (readyLimbs v hv).bind; intro ws t ht _ hw
  have w (j : Fin 3) := wbound ht.allocated ws[j] (hw _ (by simp))
  apply (readyMul _ _ (w 1) (constant_bound _ _)).bind; intro a _ _ s₁ ha
  apply (readyAdd _ _ (valBound_grow (w 0) s₁) ha).bind; intro lo _ _ s₂ hlo
  apply (readyMul _ _ (valBound_grow (w 2) (s₁.trans s₂)) (constant_bound _ _)).bind
  intro hi _ _ s₃ hhi; exact readyAdd _ _ (valBound_grow hlo s₃) hhi

/-- Bit packing checks its guard and emits gates with allocated operands. -/
theorem readyPack {s : Builder} (vs : List Val) (n : Nat) (hb : ListBound vs s) : ReadyStep s (pack vs n) ValBound := by
  by_cases ok : n + vs.length ≤ 64
  · rw [pack_form _ _ ok]
    have fold (xs : List (List Val × Nat)) (acc : Val) (t : Builder) (ha : ValBound acc t)
        (hv : ∀ x ∈ xs, ListBound x.1 t) : ReadyStep t (xs.foldlM (accumulate n) acc) ValBound := by
      induction xs generalizing t acc with
      | nil => exact .pure ha
      | cons x xs ih =>
        apply (accStep acc ha x.1 (hv x (by simp)) n x.2).bind
        intro a q _ sz h; exact ih a q h (fun p mem => listBound_grow (hv _ (.tail _ mem)) sz)
    apply (fold _ _ s (constant_bound _ _) ?_).bind
    · intro a _ _ _ h; exact unpackStep a h
    · intro p hp v hv
      exact hb v ((groupsOfThree_spec vs).1 ▸ List.mem_flatten.mpr ⟨_,List.fst_mem_of_mem_zipIdx hp,hv⟩)
  · constructor; intro _ _ _ run
    simp [pack,ok,StateT.run_failure,Option.failure_eq_none] at run

theorem readyBits {s : Builder} (word : Word) (n : Nat) (bound : word < s.values.size) :
    ReadyStep s (bits word n) ListBound := by
  have read : ReadyStep s (Word.value word) (fun _ _ => True) := by
    constructor; intro _ t hs re
    simp [Word.value,StateT.run_bind,StateT.run_get,StateT.run_monadLift,Array.getElem?_eq_getElem bound] at re
    obtain ⟨rfl,rfl⟩ := re; exact ⟨hs,le_rfl,trivial⟩
  apply read.bind; intro v t _ sz _
  apply (readyBooleans _ t).bind; intro bs b _ more hb
  apply (readyPack bs n hb).bind; intro val c hc bc h
  apply (readyAssertEq _ _ h (wbound hc.allocated _ (bound.trans_le (sz.trans (more.trans bc))))).bind
  intro _ _ _ last _; exact .pure (listBound_grow hb (bc.trans last))

end VerifierCircuit.Proof
