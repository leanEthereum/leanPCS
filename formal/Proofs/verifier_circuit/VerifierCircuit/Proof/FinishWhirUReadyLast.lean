module

public import VerifierCircuit.Proof.FinishWhirUReadyLevel
import Batteries.Control.Lemmas

/-! # Readiness of the checks after the WHIR levels and of WHIR of a range

The residual evaluation, a glued claim, the selection of a vector of the class, the checks after the levels and the
whole of WHIR keep the builder ready for the finisher, for any hints. The Merkle openings enter as `OpeningsReady`, the
basis of the opening as the readiness at each bounded point.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings Ladder Config)

/-- The evaluation of bounded residual coefficients at bounded coordinates is bounded. -/
theorem novelEval_ready {s : Builder} {cs what : List Val} (hc : ListBound cs s) (hw : ListBound what s) :
    ReadyStep s (Spec.VerifierCircuit.Whir.novelEval cs what) ValBound := by
  unfold Spec.VerifierCircuit.Whir.novelEval
  apply (StateStep.foldList what cs _ ListBound hc fun w mw xs b zb hx => foldPairs_ready xs _ hx
    fun a c t zt ha hc' => (readyMul _ _ (valBound_grow (hw w mw) (zb.trans zt)) hc').bind
      fun y _ _ zy hy => readyAdd _ _ (valBound_grow ha zy) hy).bind
  intro terms b _ _ ht
  exact readyOption _ _ fun x e => ht x (List.mem_of_mem_head? e)

/-- A glued claim of bounded values at a bounded point is bounded. -/
theorem Whir.Glued.atPoint_ready {s : Builder} (g : Spec.VerifierCircuit.Whir.Glued) {point : List Val}
    (hg : ValBound g.lam s ∧ ListBound g.ood s ∧ (∀ c ∈ g.what, ListBound c s) ∧ ListBound g.weights s)
    (hp : ListBound point s) : ReadyStep s (g.atPoint point) ValBound := by
  obtain ⟨hl, ho, hw, hx⟩ := hg
  unfold Spec.VerifierCircuit.Whir.Glued.atPoint
  have hd : ListBound (point.drop g.start) s := fun v m => hp v (List.mem_of_mem_drop m)
  dsimp only
  apply (StateStep.forList _ _ _ ValBound (constant_bound _ _) ?_).bind
  · intro induced b _ z hi
    apply (eqEval_ready (listBound_grow ho z) (listBound_grow hd z)).bind; intro e _ _ z₁ he
    apply (readyMul _ _ (valBound_grow hl (z.trans z₁)) (valBound_grow hi z₁)).bind; intro m _ _ z₂ hm
    apply (readyAdd _ _ (valBound_grow he z₂) hm).bind; intro a _ _ z₃ ha
    exact readyMul _ _ (valBound_grow hl (z.trans (z₁.trans (z₂.trans z₃)))) ha
  rintro ⟨coords, weight⟩ m induced b z hi
  apply (StateStep.forList _ _ _ ValBound (valBound_grow (hx weight (List.of_mem_zip m).2) z) ?_).bind
  · intro w c _ zc hw'
    exact (readyAdd _ _ (valBound_grow hi zc) hw').bind fun y _ _ _ hy => .pure hy
  rintro ⟨r, x⟩ mr w c zc hw'
  have z' := z.trans zc
  apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hw coords (List.of_mem_zip m).1 x (List.of_mem_zip mr).2)
    z')).bind
  intro a _ _ z₁ ha
  apply (readyMul _ _ (valBound_grow (hd r (List.of_mem_zip mr).1) (z'.trans z₁)) ha).bind; intro p _ _ z₂ hp'
  apply (readyAdd _ _ (constant_bound _ _) hp').bind; intro q _ _ z₃ hq
  exact (readyMul _ _ (valBound_grow hw' (z₁.trans (z₂.trans z₃))) hq).bind fun y _ _ _ hy => .pure hy


/-- The vector of the class among bounded vectors of the ladders is bounded. -/
theorem Ladder.select_ready {ladder : Ladder} {s : Builder} (hs : OneHotBound ladder.stack s)
    (hr : OneHotBound ladder.rate s) (candidate : Config → List Val) (hc : ∀ c, ListBound (candidate c) s) :
    ReadyStep s (ladder.select candidate) ListBound := by
  unfold Ladder.select
  exact StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun i _ b z =>
    Ladder.pick_ready (hs.grow z) (hr.grow z) _ fun c => by
      rw [List.getD_eq_getElem?_getD]
      cases e : (candidate c)[i]? with
      | none => exact constant_bound _ _
      | some v => exact valBound_grow (hc c v (List.mem_of_getElem? e)) z

theorem mem_of_mem_rotateLeft {l : List Val} {n : Nat} {v : Val} (m : v ∈ l.rotateLeft n) : v ∈ l := by
  unfold List.rotateLeft at m
  dsimp only at m
  split at m
  · exact m
  · exact (List.mem_append.mp m).elim List.mem_of_mem_drop List.mem_of_mem_take

/-- A left fold of a walk is ready where each step is ready from each bounded state. -/
theorem ReadyWalk.foldList {α β : Type} {s : Builder} {t : Transcript} (items : List α) (init : β)
    (f : β → α → Walk β) (P : β → Builder → Prop) (start : P init s)
    (next : ∀ x ∈ items, ∀ a u b, s.values.size ≤ b.values.size → P a b → ReadyWalk b u (f a x) P) :
    ReadyWalk s t (items.foldlM f init) P := by
  induction items generalizing s t init with
  | nil => exact .pure start
  | cons x xs ih =>
    rw [List.foldlM_cons]
    apply (next x (by simp) init t s le_rfl start).bind
    intro y u b z hy; exact ih y hy (fun v hv a w c bc => next v (.tail _ hv) a w c (z.trans bc))

/-- The checks after the levels keep the builder ready, for any hints: the residual checks of the queries of the last
level, the switched final sumcheck, the class point, the basis, the glued claims and the terminal check. -/
theorem lastU_ready {s : Builder} (t : Transcript) (state : FoldState) (opening : Universal.Opening)
    (hs : FoldBoundU state s) (hl : LadderBound opening.ladder s)
    (basis : ∀ (pt : List Val) (b : Builder), s.values.size ≤ b.values.size → ListBound pt b →
      ReadyStep b (opening.basis pt) ValBound) :
    ReadyWalk s t (state.last opening) (fun _ _ => True) := by
  unfold FoldState.last
  obtain ⟨hst, hra, _, _, hro⟩ := hl
  apply (ReadyWalk.forList _ _ _ (fun _ _ => True) trivial ?_).bind
  · intro _ u b z _
    apply (switchedSumcheck_ready _ state.claim 3 _ (valBound_grow hs.claim z) fun r m => ?_).bind
    · rintro ⟨tail, claim⟩ u c z₁ ⟨htail, hclaim⟩
      have zc := z.trans z₁
      have hpoint (c' : Config) : ListBound (state.folds.take c'.folds.sum ++ tail.take (c'.logN - c'.folds.sum)) c :=
        fun v m => (List.mem_append.mp m).elim (fun m => valBound_grow (hs.folds v (List.mem_of_mem_take m)) zc)
          (fun m => htail v (List.mem_of_mem_take m))
      apply (ReadyWalk.liftBuild (Ladder.select_ready (hst.grow zc) (hra.grow zc) _ hpoint)).bind
      intro point u d z₂ hpt
      apply (ReadyWalk.liftBuild (Ladder.select_ready (hst.grow (zc.trans z₂)) (hra.grow (zc.trans z₂)) _
        fun c' v m => valBound_grow (hpoint c' v (mem_of_mem_rotateLeft m)) z₂)).bind
      intro rotated u e z₃ hrot
      apply (ReadyWalk.liftBuild (basis rotated e (zc.trans (z₂.trans z₃)) hrot)).bind
      intro bv u f z₄ hb
      have zf := zc.trans (z₂.trans (z₃.trans z₄))
      apply (ReadyWalk.liftBuild (StateStep.foldList _ _ _ ValBound (constant_bound _ _) fun g mg acc b zb hacc =>
        (Whir.Glued.atPoint_ready g (let ⟨l, o, w, x⟩ := hs.glued g mg
          ⟨valBound_grow l (zf.trans zb), listBound_grow o (zf.trans zb),
            fun c m => listBound_grow (w c m) (zf.trans zb), listBound_grow x (zf.trans zb)⟩)
          (listBound_grow hpt (z₃.trans (z₄.trans zb)))).bind
          fun y _ _ zy hy => readyAdd _ _ (valBound_grow hacc zy) hy)).bind
      intro gl u g z₅ hgl
      apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hb z₅) hgl)).bind
      intro w u k z₆ hw
      apply (ReadyWalk.liftBuild (multilinearEval_ready (listBound_grow hs.residual (zf.trans (z₅.trans z₆)))
        (listBound_grow htail (z₂.trans (z₃.trans (z₄.trans (z₅.trans z₆))))))).bind
      intro me u l z₇ hme
      apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hw z₇) hme)).bind
      intro p u m z₈ hp
      exact ReadyWalk.liftBuild (readyAssertEq _ _ hp (valBound_grow hclaim (z₂.trans (z₃.trans (z₄.trans
        (z₅.trans (z₆.trans (z₇.trans z₈))))))))
    · obtain ⟨sel, ms, rfl⟩ := List.mem_map.mp m
      exact ⟨valBound_grow (hro sel ms) z, fun _ e => nomatch e⟩
  rintro ⟨value, coords⟩ m _ b u z _
  apply (ReadyWalk.liftBuild (novelEval_ready (listBound_grow hs.residual z)
    (listBound_grow (hs.normalized coords (List.of_mem_zip m).2) z))).bind
  intro e _ c z₁ he
  exact (ReadyWalk.liftBuild (readyAssertEq _ _ he (valBound_grow (hs.values value (List.of_mem_zip m).1)
    (z.trans z₁)))).bind fun _ _ _ _ _ => .pure trivial


/-- The bounds of a ladder grow with the builder. -/
theorem LadderBound.grow {ladder : Ladder} {b c : Builder} (h : LadderBound ladder b)
    (z : b.values.size ≤ c.values.size) : LadderBound ladder c := by
  obtain ⟨hs, hr, hl, hv, ho⟩ := h
  refine ⟨hs.grow z, hr.grow z, hl.grow z, fun l m => ?_, listBound_grow ho z⟩
  obtain ⟨a, x, n, t, sm, q, o, bl⟩ := hv l m
  exact ⟨valBound_grow a z, valBound_grow x z, valBound_grow n z, t.grow z, listBound_grow sm z, listBound_grow q z,
    listBound_grow o z, listBound_grow bl z⟩

/-- A guard of the walk keeps the builder. -/
theorem ReadyWalk.guard (p : Prop) [Decidable p] (s : Builder) (t : Transcript) :
    ReadyWalk s t (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using ReadyWalk.pure (s := s) (t := t) (a := ()) (P := fun _ _ => True) trivial
  · constructor; intro _ _ _ _ _ run; simp [h, StateT.run_failure, Option.failure_eq_none] at run

/-- The fold state at the start of WHIR is bounded where its target and its root are. -/
theorem FoldBoundU.new {s : Builder} (opening : Universal.Opening) (ht : ValBound opening.target s)
    (hr : Bounded opening.root s) : FoldBoundU (FoldState.new opening) s := by
  have zero (n : Nat) : ListBound (List.replicate n (Val.constant 0)) s :=
    fun v m => List.eq_of_mem_replicate m ▸ constant_bound _ _
  exact ⟨ht, hr, (fun _ m => nomatch m), (fun _ m => nomatch m), zero _, zero _,
    fun x m => List.eq_of_mem_replicate m ▸ zero _⟩

/-- WHIR keeps the builder ready and bounds its fold challenges and the closed pool, for any hints. -/
theorem verifyWhirU_ready {merkle : Openings} {bound : merkle.Pool → Builder → Prop} (h : OpeningsReady merkle bound)
    {s : Builder} (t : Transcript) (opening : Universal.Opening) (htarget : ValBound opening.target s)
    (hroot : Bounded opening.root s) (hl : LadderBound opening.ladder s)
    (basis : ∀ (pt : List Val) (b : Builder), s.values.size ≤ b.values.size → ListBound pt b →
      ReadyStep b (opening.basis pt) ValBound) :
    ReadyWalk s t (Universal.Whir.verifyWhir merkle opening) (fun r b => ListBound r.1 b ∧ bound r.2 b) := by
  unfold Universal.Whir.verifyWhir
  apply (ReadyWalk.guard _ s t).bind; intro _ u b z _
  apply (ReadyWalk.foldList _ _ _ (fun (p : FoldState × merkle.Pool) c => FoldBoundU p.1 c ∧ bound p.2 c)
    ⟨FoldBoundU.new opening (valBound_grow htarget z) (hroot.grow z), h.default _⟩
    fun level _ p v c zc hp => levelU_ready h v p.1 p.2 opening.ladder level hp.1 hp.2
      (hl.grow (z.trans zc))).bind
  rintro ⟨state, pool⟩ u c zc ⟨hs, hp⟩
  apply (lastU_ready _ state opening hs (hl.grow (z.trans zc)) fun pt d zd hpt =>
    basis pt d (z.trans (zc.trans zd)) hpt).bind
  intro _ u d zd _
  apply (ReadyWalk.liftBuild (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro sizes u e ze _
  apply (ReadyWalk.liftBuild (h.close pool sizes (h.grow hp (zd.trans ze)))).bind
  intro pool' u f zf hp'
  exact .pure ⟨listBound_grow hs.folds (zd.trans (ze.trans zf)), hp'⟩

end VerifierCircuit.Proof
