module

public import VerifierCircuit.Proof.Switch
public import VerifierCircuit.Proof.FinishSumcheckReady
import Batteries.Control.Lemmas

/-! # Readiness of switched steps

The mux, the guarded assertion and each selection `Mux.mux` keep the builder ready and bound their outputs. A guarded
read keeps a step ready that is ready from the transcript and from the transcript with the empty proof. A switched step
then is ready with its output bound, given that the selection of the output is ready, and a guarded grind is ready at
any selector.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem constantBound (v : E) (s : Builder) : ValBound (.constant v) s := fun _ h => nomatch h

private theorem readyGuard (p : Prop) [Decidable p] (s : Builder) : ReadyStep s (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using StateStep.pure (I := FinishReady) (s := s) (x := ()) (P := fun _ _ => True) trivial
  · constructor; intro _ _ _ run; simp [h, Option.failure_eq_none] at run

/-- The mux keeps the builder ready and bounds its output. -/
theorem readyMux {s : Builder} (sel on off : Val) (hs : ValBound sel s) (ho : ValBound on s) (hf : ValBound off s) :
    ReadyStep s (mux sel on off) ValBound := by
  unfold mux
  split
  · exact .pure ho
  split
  · exact .pure hf
  apply (readyAdd _ _ ho hf).bind; intro x _ _ z₁ hx
  apply (readyMul _ _ (valBound_grow hs z₁) hx).bind; intro y _ _ z₂ hy
  exact readyAdd _ _ hy (valBound_grow hf (z₁.trans z₂))

/-- The guarded assertion keeps the builder ready. -/
theorem readyAssertEqIf {s : Builder} (sel a b : Val) (hs : ValBound sel s) (ha : ValBound a s)
    (hb : ValBound b s) : ReadyStep s (assertEqIf sel a b) (fun _ _ => True) := by
  unfold assertEqIf
  split
  · exact readyAssertEq _ _ ha hb
  split
  · exact .pure trivial
  apply (readyAdd _ _ ha hb).bind; intro d _ _ z₁ hd
  split
  · apply (show ReadyStep _ d.value (fun _ _ => True) from ⟨fun h r => by cases r; exact ⟨h, le_rfl, trivial⟩⟩).bind
    intro v _ _ z₂ _
    apply (readyGuard _ _).bind; intro _ _ _ z₃ _
    apply (readyMul _ _ (valBound_grow hs (z₁.trans (z₂.trans z₃))) (valBound_grow hd (z₂.trans z₃))).bind
    intro p _ _ _ hp
    exact readyAssertEq _ _ hp (constantBound 0 _)
  · exact .pure trivial

/-- The selection of `Val` is `mux`. -/
theorem Mux.val_ready {s : Builder} (on sel keep : Val) (hs : ValBound sel s) (ho : ValBound on s)
    (hk : ValBound keep s) : ReadyStep s (Mux.mux on sel keep) ValBound := readyMux sel on keep hs ho hk

/-- The selection of a list is ready where the selection of each pair of its elements is ready. -/
theorem Mux.list_ready {α : Type} [Mux α] {B : α → Builder → Prop} {s : Builder} {sel : Val} {on keep : List α}
    (grow : ∀ {x b c}, B x b → b.values.size ≤ c.values.size → B x c)
    (each : ∀ a ∈ on, ∀ b ∈ keep, ∀ t : Builder, s.values.size ≤ t.values.size → ReadyStep t (Mux.mux a sel b) B) :
    ReadyStep s (Mux.mux on sel keep) (fun vs t => ∀ v ∈ vs, B v t) :=
  (readyGuard _ s).bind fun _ _ _ z _ => StateStep.mapList _ grow fun p m u z' =>
    each p.1 (List.of_mem_zip m).1 p.2 (List.of_mem_zip m).2 u (z.trans z')

private theorem getD_bound {ws : List Word} {pad : Word} {c : Builder} (hw : ∀ w ∈ ws, w < c.values.size)
    (hp : pad < c.values.size) (i : Nat) : ws.getD i pad < c.values.size := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => exact hp
  | some w => exact hw w (List.mem_of_getElem? h)

/-- The value of a group of three words of `xs`, padded by `pad`, is bounded where `xs` and `pad` are. -/
theorem group_bound {xs g : List Word} {pad : Word} {c : Builder} (hx : ∀ w ∈ xs, w < c.values.size)
    (hg : g ∈ groupsOfThree xs) (hp : pad < c.values.size) :
    ValBound (Val.fromLimbs #v[g.getD 0 pad, g.getD 1 pad, g.getD 2 pad]) c := by
  have hw (w : Word) (hw : w ∈ g) : w < c.values.size := by
    rw [← (groupsOfThree_spec xs).1] at hx; exact hx w (List.mem_flatten.mpr ⟨g, hg, hw⟩)
  rintro _ ⟨⟩ j hj
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact getD_bound hw hp _

/-- The selection of words keeps the builder ready and bounds its words. -/
theorem Mux.vector_ready {n : Nat} {s : Builder} {sel : Val} {on keep : Vector Word n} (hs : ValBound sel s)
    (ho : Bounded on s) (hk : Bounded keep s) : ReadyStep s (Mux.mux on sel keep) Bounded := by
  apply (readyConstant 0 s).bind; intro pad b _ z₁ hp
  apply (StateStep.mapList _ (P := fun ws c => ∀ w ∈ ws, w < c.values.size) (fun h z w hw => (h w hw).trans_le z)
    ?_).bind
  · intro groups c _ _ hg
    dsimp only
    split
    · refine .pure fun w hw => ?_
      obtain ⟨g, hg', hw'⟩ := List.mem_flatten.mp (by simpa using hw)
      exact hg g hg' w hw'
    · constructor; intro _ _ _ run; simp [Option.failure_eq_none] at run
  · rintro ⟨a, k⟩ m c z
    have z' := z₁.trans z
    apply (readyMux _ _ _ (valBound_grow hs z') (group_bound (fun w hw => (ho w hw).trans_le z')
      (List.of_mem_zip m).1 (hp.trans_le z)) (group_bound (fun w hw => (hk w hw).trans_le z')
      (List.of_mem_zip m).2 (hp.trans_le z))).bind
    intro v d _ _ hv
    apply (readyLimbs _ hv).bind; intro x e _ _ hx
    exact .pure fun w hw => hx w (List.mem_of_mem_take hw)

/-- The selection of a pair is ready where the selections of its two sides are ready. -/
theorem Mux.prod_ready {α β : Type} [Mux α] [Mux β] {A : α → Builder → Prop} {B : β → Builder → Prop}
    {s : Builder} {sel : Val} {on keep : α × β} (grow : ∀ {x b c}, A x b → b.values.size ≤ c.values.size → A x c)
    (first : ReadyStep s (Mux.mux on.1 sel keep.1) A)
    (second : ∀ t : Builder, s.values.size ≤ t.values.size → ReadyStep t (Mux.mux on.2 sel keep.2) B) :
    ReadyStep s (Mux.mux on sel keep) (fun p t => A p.1 t ∧ B p.2 t) :=
  first.bind fun _ t _ z hx => (second t z).bind fun _ _ _ z' hy => .pure ⟨grow hx z', hy⟩

/-- The selection of a sponge keeps the builder ready and bounds the sponge. -/
theorem Mux.sponge_ready {s : Builder} {sel : Val} {on keep : Sponge} (hs : ValBound sel s) (ho : SpongeBound on s)
    (hk : SpongeBound keep s) : ReadyStep s (Mux.mux on sel keep) SpongeBound := by
  apply (readyGuard _ _).bind; intro _ _ _ z₁ _
  apply (readyGuard _ _).bind; intro _ _ _ z₂ _
  apply (StateStep.mapList _ (P := fun p c => ValBound p.1 c) (fun {_ _ p} h z => valBound_grow (v := p.1) h z) ?_).bind
  · intro pending c _ z₃ hp
    have z := z₁.trans (z₂.trans z₃)
    apply (Mux.vector_ready (valBound_grow hs z) (ho.state.grow z) (hk.state.grow z)).bind
    intro state d _ z₄ hst
    dsimp only
    split
    · rename_i a b ha hb
      rw [bind_map_left]
      apply (readyMux _ _ _ (valBound_grow hs (z.trans z₄)) (valBound_grow (ho.ground a ha) (z.trans z₄))
        (valBound_grow (hk.ground b hb) (z.trans z₄))).bind
      intro v e _ z₅ hv
      exact .pure ⟨hst.grow z₅, fun q hq => valBound_grow (hp q hq) (z₄.trans z₅), fun _ e => by cases e; exact hv⟩
    · exact .pure ⟨hst, fun q hq => valBound_grow (hp q hq) z₄, fun _ e => nomatch e⟩
  · rintro ⟨⟨a, tag⟩, ⟨b, _⟩⟩ m c z
    have z' := z₁.trans (z₂.trans z)
    apply (readyMux _ _ _ (valBound_grow hs z') (valBound_grow (ho.pending _ (List.of_mem_zip m).1) z')
      (valBound_grow (hk.pending _ (List.of_mem_zip m).2) z')).bind
    intro v _ _ _ hv; exact .pure hv

/-- A guarded read is ready where its step is ready from the transcript and from the transcript with the empty
proof. -/
theorem readIf_ready {α : Type} {P : α → Builder → Prop} (sel : Val) {step : Walk α} {s : Builder} {t : Transcript}
    (real : ReadyWalk s t step P) (empty : ReadyWalk s { t with cursor := { proof := [] }, reads := false } step P) :
    ReadyWalk s t (Transcript.readIf sel step) P := by
  constructor; intro x u b hs ht run
  rw [readIf_run] at run
  obtain ⟨⟨⟨y, v⟩, c⟩, branch, e⟩ := Option.map_eq_some_iff.mp run
  cases e
  split at branch
  · obtain ⟨hc, sc, hv, hy⟩ := real.run hs ht branch
    exact ⟨hc, sc, hv, hy⟩
  · obtain ⟨⟨⟨z, w⟩, d⟩, stepRun, e⟩ := Option.map_eq_some_iff.mp branch
    cases e
    obtain ⟨hc, sc, hw, hz⟩ := empty.run hs ht stepRun
    exact ⟨hc, sc, hw, hz⟩

/-- A switched step is ready and bounds its output by `B`, where its step is ready from both cursors and the selection
of its output is ready. -/
theorem switched_ready {α : Type} [Mux α] {B : α → Builder → Prop} (sel : Val) (keep : α) {step : Walk α}
    {s : Builder} {t : Transcript} (hs : ValBound sel s) (hk : B keep s)
    (grow : ∀ {x b c}, B x b → b.values.size ≤ c.values.size → B x c) (real : ReadyWalk s t step B)
    (empty : ReadyWalk s { t with cursor := { proof := [] }, reads := false } step B)
    (out : ∀ a b, s.values.size ≤ b.values.size → B a b → ReadyStep b (Mux.mux a sel keep) B) :
    ReadyWalk s t (Transcript.switched sel keep step) B := by
  by_cases one : sel = .constant 1
  · subst one; simpa using real
  by_cases zero : sel = .constant 0
  · subst zero; simpa using ReadyWalk.pure (t := t) (P := B) hk
  constructor; intro x u b h0 ht run
  have walk : StateStep FinishReady s ((Transcript.switched sel keep step).run t)
      (fun r b => SpongeBound r.2.sponge b ∧ B r.1 b) := by
    rw [switched_of_ne one zero]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, bind_assoc,
      monadLift_self]
    apply (show StateStep FinishReady s ((Transcript.readIf sel step).run t)
      (fun r b => SpongeBound r.2.sponge b ∧ B r.1 b) from
      ⟨fun h r => let ⟨a, z, c, d⟩ := (readIf_ready sel real empty).run h ht r; ⟨a, z, c, d⟩⟩).bind
    rintro ⟨o, v⟩ c _ z₁ ⟨hv, ho⟩
    apply (Mux.sponge_ready (valBound_grow hs z₁) hv (spongeBound_grow ht z₁)).bind; intro p d _ z₂ hp
    apply (out o d (z₁.trans z₂) (grow ho z₂)).bind; intro a e _ z₃ ha
    exact .pure ⟨spongeBound_grow hp z₃, ha⟩
  exact walk.run h0 run

private theorem nonce_ready {α : Type} {P : α → Builder → Prop} {s : Builder} {t : Transcript} {nonce : Val}
    (hv : ValBound nonce s) {k : Word × Sponge → Walk α}
    (h : ∀ r b u, s.values.size ≤ b.values.size → r.1 < b.values.size → ReadyWalk b u (k r) P) :
    ReadyWalk s t (do
      let s ← get
      let r ← liftM (s.sponge.absorbNonce nonce)
      set { s with sponge := r.2 }
      k r) P := by
  constructor; intro x u b hs ht run
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, monadLift_self,
    bind_assoc] at run
  obtain ⟨⟨r, c⟩, nonceRun, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc, z₁, hw, hq⟩ := (grindNonce ht hv).run hs nonceRun
  obtain ⟨hb, z₂, hu, hx⟩ := (h r c { t with sponge := r.2 } z₁ hw).run hc hq rest
  exact ⟨hb, z₁.trans z₂, hu, hx⟩

/-- A guarded grind is ready at any selector. -/
theorem grindCheckIf_ready (sel : Val) (n : Nat) {s : Builder} {t : Transcript} (hs : ValBound sel s) :
    ReadyWalk s t (Transcript.grindCheckIf sel n) (fun _ _ => True) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]; exact grind_ready s t n
  unfold Transcript.grindCheckIf
  simp only [whole, ↓reduceIte]
  by_cases ok : n ≤ 64
  · simp only [ok, guard_true, pure_bind]
    apply (nextRaw s t).bind; intro nonce _ b z₁ hv
    apply nonce_ready hv; intro r c u z₂ hw
    apply (ReadyWalk.liftBuild (readyBits r.1 0 hw)).bind; intro bs _ d z₃ hb
    apply (ReadyWalk.forList _ _ _ (fun _ _ => True) trivial fun bit m _ e _ z₄ _ =>
      (ReadyWalk.liftBuild (readyAssertEqIf sel bit _ (valBound_grow hs (z₁.trans (z₂.trans (z₃.trans z₄))))
        (valBound_grow (hb bit (List.mem_of_mem_take m)) z₄) (constantBound 0 _))).bind
      fun _ _ _ _ _ => .pure trivial).bind
    exact fun _ _ _ _ _ => .pure trivial
  · constructor; intro _ _ _ _ _ run; simp [ok, Option.failure_eq_none] at run

end VerifierCircuit.Proof
