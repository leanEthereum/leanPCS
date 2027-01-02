module

public import VerifierCircuit.Proof.FinishTranscriptReady
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem StateStep.foldList {I : Builder → Prop} {α β : Type} {s : Builder} (items : List α) (init : β)
    (f : β → α → Build β) (P : β → Builder → Prop) (start : P init s)
    (next : ∀ x ∈ items, ∀ a b, s.values.size ≤ b.values.size → P a b → StateStep I b (f a x) P) :
    StateStep I s (items.foldlM f init) P := by
  induction items generalizing s init with
  | nil => exact .pure start
  | cons x xs ih =>
    apply (next x (by simp) init s le_rfl start).bind
    intro y t _ sz hy; exact ih y hy (fun v hv a b tb => next v (.tail _ hv) a b (sz.trans tb))

theorem sum_ready {s : Builder} (xs : List Val) (hx : ListBound xs s) : ReadyStep s (sum xs) ValBound :=
  StateStep.foldList xs _ _ ValBound (constant_bound _
      _) fun v m a _ sz ha => readyAdd a v ha (valBound_grow (hx v m) sz)

theorem product_ready {s : Builder} (xs : List Val) (hx : ListBound xs s) : ReadyStep s (product xs) ValBound :=
  StateStep.foldList xs _ _ ValBound (constant_bound _
      _) fun v m a _ sz ha => readyMul a v ha (valBound_grow (hx v m) sz)

theorem polyEval_ready {s : Builder} (xs : List Val) (r : Val) (hx : ListBound xs s) (hr : ValBound r s) :
    ReadyStep s (polyEval xs r) ValBound := by
  apply StateStep.foldList xs.reverse _ _ ValBound (constant_bound _ _)
  intro v hm a b sz ha
  apply (readyMul a r ha (valBound_grow hr sz)).bind
  intro y _ _ more hy; exact readyAdd y v hy (valBound_grow (hx _ (List.mem_reverse.mp hm)) (sz.trans more))

theorem nextScalars_ready (s t n) : ReadyWalk s t (Transcript.nextScalars n) ListBound :=
  ReadyWalk.mapList _ (P := ValBound) (fun h sz => valBound_grow h sz) (fun _ _ b u _ => nextScalar_ready b u)

theorem samples_ready (s t n) : ReadyWalk s t (Transcript.samples n) ListBound :=
  ReadyWalk.mapList _ (P := ValBound) (fun h sz => valBound_grow h sz) (fun _ _ b u _ => sample_ready b u)

theorem roundPoly_ready {s : Builder} (t : Transcript) (claim : Val) (n : Nat) (eq : Option Val)
    (hc : ValBound claim s) (he : ∀ v, eq = some v → ValBound v s) :
    ReadyWalk s t (Transcript.sumcheckRoundPoly n claim eq) ListBound := by
  cases eq with
  | none =>
    apply (nextScalar_ready s t).bind; intro c _ _ z₁ hc'
    apply (nextScalars_ready _ _ (n-2)).bind; intro tail _ _ z₂ ht
    apply (ReadyWalk.liftBuild (sum_ready tail ht)).bind; intro sum _ _ z₃ hy
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hc (z₁.trans (z₂.trans z₃))) hy)).bind
    intro word _ _ z₄ hw
    apply ReadyWalk.pure
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact valBound_grow hc' (z₂.trans (z₃.trans z₄))
    rcases List.mem_cons.mp m with rfl|m
    · exact hw
    · exact valBound_grow (ht _ m) (z₃.trans z₄)
  | some r =>
    apply (nextScalars_ready s t (n-1)).bind; intro tail _ _ z₁ ht
    apply (ReadyWalk.liftBuild (sum_ready tail ht)).bind; intro sum _ _ z₂ hy
    apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow (he r rfl) (z₁.trans z₂)) hy)).bind
    intro p _ _ z₃ hp
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hc (z₁.trans (z₂.trans z₃))) hp)).bind
    intro word _ _ z₄ hw
    exact .pure (fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ hw)
      (fun m => valBound_grow (ht v m) (z₂.trans (z₃.trans z₄))))

theorem ReadyWalk.forList {α β : Type} (items : List α) (v : β) {s t}
    (f : α → β → Walk (ForInStep β)) (P : β → Builder → Prop) (start : P v s)
    (body : ∀ x ∈ items, ∀ a b u, s.values.size ≤ b.values.size → P a b →
      ReadyWalk b u (f x a) (fun y q => match y with | .yield x | .done x => P x q)) :
    ReadyWalk s t (forIn items v f) P := by
  induction items generalizing v s t with
  | nil => exact .pure start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (body x (by simp) v s t le_rfl start).bind; intro st u b sz post
    cases st with
    | done => exact .pure post
    | yield a => exact ih a post (fun j hj a c v bc => body j (.tail _ hj) a c v (sz.trans bc))

/-- Finisher readiness through every sumcheck round, including either equality-factor encoding. -/
theorem sumcheck_ready {s : Builder} (t : Transcript) (claim : Val) (n : Nat) (es : List (Option Val))
    (hc : ValBound claim s) (he : ∀ e ∈ es, ∀ x, e = some x → ValBound x s) :
    ReadyWalk s t (sumcheck claim n es) (fun result b => ListBound result.1 b ∧ ValBound result.2 b) := by
  unfold sumcheck
  let P := fun (p : Val × Array Val) (b : Builder) => ValBound p.1 b ∧ ListBound p.2.toList b
  apply (ReadyWalk.forList es _ _ P ⟨hc,by simp [ListBound]⟩ ?_).bind
  · rintro ⟨val,pt⟩ _ _ _ ⟨hv,hp⟩; exact .pure ⟨hp,hv⟩
  rintro e mem ⟨val,pt⟩ b u sz ⟨hv,hp⟩
  apply (roundPoly_ready u val n e hv (fun v eq => valBound_grow (he e mem v eq) sz)).bind
  intro cs _ _ z₁ hcs
  apply (sample_ready _ _).bind; intro r _ _ z₂ hr
  apply (ReadyWalk.liftBuild (polyEval_ready cs r (listBound_grow hcs z₂) hr)).bind
  intro y _ _ z₃ hy
  apply ReadyWalk.pure
  refine ⟨hy,?_⟩
  intro v m
  rw [Array.toList_push,List.mem_append,List.mem_singleton] at m
  exact m.elim (fun h => valBound_grow (hp v h) (z₁.trans (z₂.trans z₃))) (fun e => e ▸ valBound_grow hr z₃)

end VerifierCircuit.Proof
