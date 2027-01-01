module

public import VerifierCircuit.Proof.FinishSumcheckReady
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private theorem badGuard {α : Type} {s : Builder} {p : Prop} [Decidable p] (no : ¬ p)
    (f : Unit → Build α) (P : α → Builder → Prop) : ReadyStep s ((guard p : Build Unit) >>= f) P := by
  constructor; intro x t _ r; simp [no,StateT.run_failure,Option.failure_eq_none] at r

private theorem zipBound {s : Builder} {a b : List Val} (ha : ListBound a s) (hb : ListBound b s)
    {x y : Val} (h : (x,y) ∈ a.zip b) : ValBound x s ∧ ValBound y s :=
  ⟨ha x (List.of_mem_zip h).1,hb y (List.of_mem_zip h).2⟩

theorem dot_ready {s : Builder} {a b : List Val} (ha : ListBound a s) (hb : ListBound b s) :
    ReadyStep s (dot a b) ValBound := by
  unfold dot
  by_cases eq : a.length = b.length
  · simp only [eq,guard_true,pure_bind]
    apply StateStep.foldList _ _ _ ValBound (constant_bound _ _)
    rintro ⟨x,y⟩ member acc _ sz hacc
    obtain ⟨hx,hy⟩ := zipBound ha hb member
    apply (readyMul _ _ (valBound_grow hx sz) (valBound_grow hy sz)).bind
    intro xy _ _ more prod
    exact readyAdd _ _ (valBound_grow hacc more) prod
  · exact badGuard eq _ _

theorem eqEval_ready {s : Builder} {a b : List Val} (ha : ListBound a s) (hb : ListBound b s) :
    ReadyStep s (eqEval a b) ValBound := by
  unfold eqEval
  by_cases eq : a.length = b.length
  · simp only [eq,guard_true,pure_bind]
    apply StateStep.foldList _ _ _ ValBound (constant_bound _ _)
    rintro ⟨x,y⟩ member acc _ sz hacc
    obtain ⟨hx,hy⟩ := zipBound ha hb member
    apply (readyAdd _ _ (constant_bound _ _) (valBound_grow hx sz)).bind; intro term _ _ z₁ h
    apply (readyAdd _ _ h (valBound_grow hy (sz.trans z₁))).bind; intro term _ _ z₂ h
    exact readyMul _ _ (valBound_grow hacc (z₁.trans z₂)) h
  · exact badGuard eq _ _

theorem eqKernel_ready {s : Builder} {pt : List Val} (bounds : ListBound pt s) :
    ReadyStep s (eqKernel pt) ListBound := by
  unfold eqKernel
  apply StateStep.foldList _ _ _ ListBound (fun v h => List.mem_singleton.mp h ▸ constant_bound _ _)
  intro r hit low t sz hl
  have hr := valBound_grow (bounds r hit) sz
  apply (StateStep.mapList low (P := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b)
    (fun h z => ⟨valBound_grow h.1 z,valBound_grow h.2 z⟩) ?_).bind
  · intro ps _ _ _ pairs
    apply StateStep.pure; intro v hv
    rcases List.mem_append.mp hv with fst | snd <;>
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp (by assumption) <;> first | exact (pairs p hm).1 | exact (pairs p hm).2
  · intro v hm b tb
    apply (readyMul _ _ (valBound_grow (hl v hm) tb) (valBound_grow hr tb)).bind
    intro hi _ _ z₁ hhi
    apply (readyAdd _ _ (valBound_grow (hl v hm) (tb.trans z₁)) hhi).bind; intro lo _ _ z₂ hlo
    exact .pure ⟨hlo,valBound_grow hhi z₂⟩

theorem foldPairs_ready {s : Builder} (xs : List Val) (f : Val → Val → Build Val) (hx : ListBound xs s)
    (op : ∀ a b t, s.values.size ≤ t.values.size → ValBound a t → ValBound b t → ReadyStep t (f a b) ValBound) :
    ReadyStep s (foldPairs f xs) ListBound := by
  match xs with
  | [] => exact .pure (by simp [ListBound])
  | [_] => constructor; intro _ _ _ r; simp [foldPairs,StateT.run_failure,Option.failure_eq_none] at r
  | x::y::xs =>
    apply (op x y s le_rfl (hx x (by simp)) (hx y (by simp))).bind
    intro v t _ z hv
    apply (foldPairs_ready xs f (fun w h => valBound_grow (hx w (.tail _ (.tail _ h))) z)
      (fun a b u tu => op a b u (z.trans tu))).bind
    intro out _ _ more h
    exact .pure (fun w hw => (List.mem_cons.mp hw).elim (fun eq => eq ▸ valBound_grow hv more) (h w))

theorem multilinearEval_ready {s : Builder} {xs pt : List Val} (hx : ListBound xs s) (hp : ListBound pt s) :
    ReadyStep s (multilinearEval xs pt) ValBound := by
  unfold multilinearEval
  by_cases eq : xs.length = 2 ^ pt.length
  · simp only [eq,guard_true,pure_bind]
    apply (StateStep.foldList pt xs _ ListBound hx ?_).bind
    · intro ys t _ _ h
      constructor; intro v b ht run
      cases ys with
      | nil => cases run
      | cons a as => cases run; exact ⟨ht,le_rfl,h _ (by simp)⟩
    · intro r hr ys t st hy
      apply foldPairs_ready _ _ hy
      intro a b u tu ha hb
      apply (readyAdd a b ha hb).bind; intro ab _ _ z₁ hab
      apply (readyMul _ _ (valBound_grow (hp _ hr) (st.trans (tu.trans z₁))) hab).bind
      intro term _ _ z₂ h; exact readyAdd _ _ (valBound_grow ha (z₁.trans z₂)) h
  · exact badGuard eq _ _

theorem powers_ready {s : Builder} {v : Val} (n : Nat) (hv : ValBound v s) :
    ReadyStep s (powers v n) ListBound := by
  simp only [powers,Std.Legacy.Range.forIn_eq_forIn_range']
  let inv := fun (p : Val × Array Val) (b : Builder) => ValBound p.1 b ∧ ListBound p.2.toList b
  apply (StateStep.forList _ _ _ inv ⟨constant_bound _ _,by simp [ListBound]⟩ ?_).bind
  · rintro ⟨_,_⟩ _ _ _ ⟨_,xs⟩; exact .pure xs
  rintro _ _ ⟨a,xs⟩ t sz ⟨ha,hx⟩
  apply (readyMul _ _ ha (valBound_grow hv sz)).bind; intro b _ _ more hb
  apply StateStep.pure
  refine ⟨hb,?_⟩; intro x mem
  rw [Array.toList_push,List.mem_append,List.mem_singleton] at mem
  exact valBound_grow (mem.elim (hx x) (fun eq => eq ▸ ha)) more

end VerifierCircuit.Proof
