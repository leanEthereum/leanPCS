module

public import VerifierCircuit.Proof.FinishWhirUReadyRows
public import VerifierCircuit.Proof.FinishUReadyLadder
public import VerifierCircuit.Proof.FinishUReadySumcheck
import Batteries.Control.Lemmas

/-! # Readiness of a WHIR level of a range

A level of the ladder of the largest stack log keeps the builder ready for the finisher and bounds the next fold state
and the pool, for any hints: the switched fold rounds, the switched branch of the last level with its residual blocks,
the switched branch of another level, the query slots, the rows and the claim update.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings)

/-- Masking the equality table preserves readiness and bounds each coefficient. -/
theorem levelWeights_ready {s : Builder} (k : Nat) {o : OneHot} (ho : OneHotBound o s)
    {eq : List Val} (he : ListBound eq s) : ReadyStep s (levelWeights k o eq) ListBound := by
  unfold levelWeights
  split
  · apply (OneHot.mask_ready ho).bind
    intro m b _ sb hm
    refine StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun p hp d bd => ?_
    obtain ⟨hx, hy⟩ := List.of_mem_zip hp
    exact readyMul _ _ (valBound_grow (he _ hx) (sb.trans bd)) (valBound_grow (hm _ hy) bd)
  · exact .pure he

theorem levelU_ready {merkle : Openings} {bound : merkle.Pool → Builder → Prop} (h : OpeningsReady merkle bound)
    {s : Builder} (t : Transcript) (state : FoldState) (pool : merkle.Pool) (ladder : Universal.Whir.Ladder)
    (level : Nat) (hs : FoldBoundU state s) (hp : bound pool s) (hl : LadderBound ladder s) :
    ReadyWalk s t (FoldState.level state merkle pool ladder level) (fun r b => FoldBoundU r.1 b ∧ bound r.2 b) := by
  unfold FoldState.level
  apply (ReadyWalk.liftBuild (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro top _ _ z₁ _
  apply (ReadyWalk.liftBuild (readyOption (P := fun l _ => ladder.levels[level]? = some l) _ _ fun _ e => e)).bind
  intro slot _ _ z₂ hslot
  obtain ⟨ha, hlast, hn, hh, hsm, hq, ho, hb⟩ := hl.2.2.2.1 slot (List.mem_of_getElem? hslot)
  apply (ReadyWalk.liftBuild (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro count _ b₃ z₃ _
  have z := z₁.trans (z₂.trans z₃)
  refine ReadyWalk.bind (P := fun (p : Val × List Val) b => ValBound p.1 b ∧ ListBound p.2 b) ?rounds ?rest
  case rounds =>
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine ReadyWalk.forList _ _ _ _ ⟨valBound_grow hs.claim z, listBound_grow hs.folds z⟩ ?_
    rintro _ _ ⟨claim, folds⟩ b u zb ⟨hc, hf⟩
    have hsel := valBound_grow ha (z.trans zb)
    apply (switched_ready (B := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b) slot.active
      (Val.constant 0, claim) hsel ⟨constant_bound _ _, hc⟩ (fun h z => ⟨valBound_grow h.1 z, valBound_grow h.2 z⟩)
      (sumcheckRound_ready _ 3 claim none hc (by simp)) (sumcheckRound_ready _ 3 claim none hc (by simp))
      fun a c zc ha' => Mux.prod_ready (fun h z => valBound_grow h z)
        (Mux.val_ready _ _ _ (valBound_grow hsel zc) ha'.1 (constant_bound _ _))
        fun d zd => Mux.val_ready _ _ _ (valBound_grow hsel (zc.trans zd)) (valBound_grow ha'.2 zd)
          (valBound_grow hc (zc.trans zd))).bind
    rintro ⟨alpha, next⟩ _ _ z' ⟨hα, hnext⟩
    exact .pure ⟨hnext, fun v m => (List.mem_append.mp m).elim (fun m => valBound_grow (hf v m) z')
      (fun e => List.mem_singleton.mp e ▸ hα)⟩
  rintro ⟨claim, folds⟩ u b₄ z₄ ⟨hc, hf⟩
  have zs := z.trans z₄
  have hlast' := valBound_grow hlast zs
  have lastStep (v : Transcript) : ReadyWalk b₄ v (do
      let residual ← slot.blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf slot.last LeanVM.Parameters.Whir.queryGrindingBits
      return (residual.flatten, ← Transcript.sample)) (fun p b => ListBound p.1 b ∧ ValBound p.2 b) := by
    apply (ReadyWalk.mapList _ (P := ListBound) (fun h z => listBound_grow h z) fun block mb c w zc => ?_).bind
    · intro residual w c zc hr
      apply (grindCheckIf_ready _ _ (valBound_grow hlast' zc)).bind; intro _ w' d zd _
      apply (sample_ready _ _).bind; intro x _ _ ze hx
      exact .pure ⟨fun v m => by
        obtain ⟨l, ml, hl⟩ := List.mem_flatten.mp m; exact listBound_grow (hr l ml) (zd.trans ze) v hl, hx⟩
    · have hblock := valBound_grow (hb block mb) (zs.trans zc)
      exact switched_ready block _ hblock (fun v m => List.eq_of_mem_replicate m ▸ constant_bound _ _)
        (fun h z => listBound_grow h z) (nextScalars_ready _ _ 4) (nextScalars_ready _ _ 4) fun a d zd ha' =>
          Mux.list_ready (fun h z => valBound_grow h z) fun x mx y my e ze =>
            Mux.val_ready _ _ _ (valBound_grow hblock (zd.trans ze)) (valBound_grow (ha' x mx) ze)
              (List.eq_of_mem_replicate my ▸ constant_bound _ _)
  apply (switched_ready slot.last (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0) hlast'
      ⟨fun v m => List.eq_of_mem_replicate m ▸ constant_bound _ _, constant_bound _ _⟩
      (fun h z => ⟨listBound_grow h.1 z, valBound_grow h.2 z⟩) (lastStep _) (lastStep _)
    fun a d zd ha' => Mux.prod_ready (A := ListBound) (fun h z => listBound_grow h z)
      (Mux.list_ready (fun h z => valBound_grow h z) fun x mx y my e ze =>
        Mux.val_ready _ _ _ (valBound_grow hlast' (zd.trans ze)) (valBound_grow (ha'.1 x mx) ze)
          (List.eq_of_mem_replicate my ▸ constant_bound _ _))
      fun e ze => Mux.val_ready _ _ _ (valBound_grow hlast' (zd.trans ze)) (valBound_grow ha'.2 ze)
        (constant_bound _ _)).bind
  rintro ⟨residual, first⟩ u b₅ z₅ ⟨hres, hfirst⟩
  have zs := zs.trans z₅
  have hn' := valBound_grow hn zs
  have nextStep (v : Transcript) : ReadyWalk b₅ v (do
      let root ← Transcript.nextDigest
      let ood ← slot.ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
      let value ← Transcript.nextScalar
      Transcript.grindCheckIf slot.next LeanVM.Parameters.Whir.queryGrindingBits
      return ((root, ood), (value, ← Transcript.sample)))
      (fun p b => (Bounded p.1.1 b ∧ ListBound p.1.2 b) ∧ ValBound p.2.1 b ∧ ValBound p.2.2 b) := by
    apply (nextDigest_ready _ _).bind; intro root w c zc hroot
    apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun sel m d w zd => ?_).bind
    · intro ood w d zd hood
      apply (nextScalar_ready _ _).bind; intro value w e ze hvalue
      apply (grindCheckIf_ready _ _ (valBound_grow hn' (zc.trans (zd.trans ze)))).bind; intro _ w f zf _
      apply (sample_ready _ _).bind; intro x _ _ zg hx
      exact .pure ⟨⟨hroot.grow (zd.trans (ze.trans (zf.trans zg))), listBound_grow hood (ze.trans (zf.trans zg))⟩,
        valBound_grow hvalue (zf.trans zg), hx⟩
    · have hsel := valBound_grow (ho sel m) (zs.trans (zc.trans zd))
      exact switched_ready sel _ hsel (constant_bound _ _) (fun h z => valBound_grow h z) (sample_ready _ _)
        (sample_ready _ _) fun a e ze ha' => Mux.val_ready _ _ _ (valBound_grow hsel ze) ha' (constant_bound _ _)
  apply (switched_ready slot.next
      ((state.root, List.replicate slot.ood.length (Val.constant 0)), (Val.constant 0, first)) hn'
      ⟨⟨hs.root.grow zs, fun v m => List.eq_of_mem_replicate m ▸ constant_bound _ _⟩, constant_bound _ _, hfirst⟩
      (fun h z => ⟨⟨h.1.1.grow z, listBound_grow h.1.2 z⟩, valBound_grow h.2.1 z, valBound_grow h.2.2 z⟩)
      (nextStep _) (nextStep _) fun a d zd ha' => ?_).bind
  · rintro ⟨⟨root, ood⟩, value, first⟩ u b₆ z₆ ⟨⟨hroot, hood⟩, hvalue, hfirst⟩
    have zs := zs.trans z₆
    apply (queriesU_ready _ first slot hfirst (hh.grow zs) (listBound_grow hsm zs) (listBound_grow hq zs)).bind
    intro positions u b₇ z₇ hpos
    have zs := zs.trans z₇
    refine ReadyWalk.ite_bind (P := OneHotBound) (fun _ => .pure (hl.2.2.1.grow zs))
      (fun _ => ReadyWalk.liftBuild (OneHot.new_ready _ _ _ _)) ?_
    intro rowWords u b₈ z₈ hrw
    have zs := zs.trans z₈
    apply (ReadyWalk.liftBuild (eqKernel_ready (fun v m => valBound_grow (hf v (List.mem_of_mem_drop m))
      (z₅.trans (z₆.trans (z₇.trans z₈)))))).bind
    intro eq u b₉ z₉ heq
    have zs := zs.trans z₉
    have hn' := valBound_grow hn zs
    apply (switched_ready slot.next (Val.constant 0) hn' (constant_bound _ _) (fun h z => valBound_grow h z)
      (sample_ready _ _) (sample_ready _ _) fun a c zc ha' =>
        Mux.val_ready _ _ _ (valBound_grow hn' zc) ha' (constant_bound _ _)).bind
    intro lambda u b₁₀ z₁₀ hlam
    apply (ReadyWalk.liftBuild (levelWeights_ready level (hrw.grow (z₉.trans z₁₀))
      (listBound_grow heq z₁₀))).bind
    intro factors u bw zw hw
    have hlam := valBound_grow hlam zw
    have z₁₀ := z₁₀.trans zw
    have zs := zs.trans z₁₀
    extract_lets combine fold tree
    refine ReadyWalk.bind (rowsU_ready h _ pool tree positions rowWords fold (h.grow hp zs) (hs.root.grow zs)
      (hh.grow zs) (valBound_grow ha zs) (listBound_grow hpos (z₈.trans (z₉.trans z₁₀))) (hrw.grow (z₉.trans z₁₀))
      ?fold) ?opened
    case fold =>
      intro ws c zc hws
      unfold fold combine
      have heq := listBound_grow hw zc
      split
      · exact (StateStep.pure (P := ListBound) fun v m => by
          obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
          rintro _ ⟨⟩ i mi
          simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mi
          rcases mi with rfl | rfl | rfl
          · exact hws i mw
          all_goals exact Nat.zero_lt_of_lt (hws w mw)).bind
            fun lanes d _ zd hl => dot_ready (listBound_grow heq zd) hl
      · refine (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun g mg d zd => ?_).bind
          fun lanes d _ zd hl => dot_ready (listBound_grow heq zd) hl
        split
        · rename_i a b c
          refine .pure fun _ e i mi => ?_
          cases e
          have hg (w : Word) (mw : w ∈ [a, b, c]) : w < d.values.size := (hws w (by
            rw [← (groupsOfThree_spec ws).1]; exact List.mem_flatten.mpr ⟨_, mg, mw⟩)).trans_le zd
          simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mi
          rcases mi with rfl | rfl | rfl <;> exact hg _ (by simp)
        · constructor; intro _ _ _ run; simp [StateT.run_failure, Option.failure_eq_none] at run
    case opened =>
    rintro ⟨values, pool'⟩ u b₁₁ z₁₁ ⟨hvals, hpool⟩
    dsimp -zeta only
    apply (ReadyWalk.liftBuild (coordinates_ready _ (listBound_grow hpos (z₈.trans (z₉.trans (z₁₀.trans z₁₁)))))).bind
    intro normalized u b₁₂ z₁₂ hnorm
    extract_lets jp
    have hjp (c : Val) (gs : List Spec.VerifierCircuit.Whir.Glued) (v : Transcript) (d : Builder)
        (zd : b₁₂.values.size ≤ d.values.size)
        (hc' : ValBound c d) (hg' : ∀ g ∈ gs, ValBound g.lam d ∧ ListBound g.ood d ∧ (∀ x ∈ g.what, ListBound x d) ∧
          ListBound g.weights d) :
        ReadyWalk d v (jp () c gs) (fun r b => FoldBoundU r.1 b ∧ bound r.2 b) := by
      have zall := zs.trans (z₁₁.trans (z₁₂.trans zd))
      apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun p mp e w ze => ?_).bind
      · intro sums w e ze hsums
        let P := fun (a : Array (Val × List Val)) b => ∀ p ∈ a.toList, ValBound p.1 b ∧ ListBound p.2 b
        apply (ReadyWalk.forList _ _ _ P (fun p m => by simp +zetaDelta at m) ?_).bind
        · intro arr w f zf harr
          have zf' := ze.trans zf
          have zg := z₁₂.trans (zd.trans zf')
          refine .pure ⟨⟨valBound_grow hc' zf', hroot.grow (z₇.trans (z₈.trans (z₉.trans (z₁₀.trans (z₁₁.trans zg))))),
            listBound_grow hf (z₅.trans (z₆.trans (z₇.trans (z₈.trans (z₉.trans (z₁₀.trans (z₁₁.trans zg))))))),
            fun g m => ?_, fun x m => ?_, fun x m => ?_, fun x m => ?_⟩, h.grow hpool zg⟩
          · obtain ⟨l, o, wh, x⟩ := hg' g m
            exact ⟨valBound_grow l zf', listBound_grow o zf', fun c mc => listBound_grow (wh c mc) zf',
              listBound_grow x zf'⟩
          · exact (List.mem_append.mp m).elim (fun m => valBound_grow (hsums x m) zf)
              (fun m => valBound_grow (hs.residual x (List.mem_of_mem_drop m)) (zall.trans zf'))
          · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m; exact (harr p mp).1
          · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m; exact (harr p mp).2
        rintro ⟨⟨sum, coords⟩, j⟩ mj arr w f zf harr
        have zf' := ze.trans zf
        have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mj)
        have hsum := valBound_grow (hs.values sum (List.of_mem_zip mem).1) (zall.trans zf')
        have hcoords := listBound_grow (hs.normalized coords (List.of_mem_zip mem).2) (zall.trans zf')
        have hl := valBound_grow hlast (zall.trans zf')
        dsimp only
        apply (ReadyWalk.liftBuild (readyOption (P := ValBound) _ _ fun x e =>
          valBound_grow (hvals x (List.mem_of_getElem? e)) (z₁₂.trans (zd.trans zf')))).bind
        intro v w₁ f₁ z₁' hv
        apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hl z₁') hv)).bind; intro m₁ w₂ f₂ z₂' hm
        apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hsum (z₁'.trans z₂')) hm)).bind
        intro sum' w₃ f₃ z₃' hsum'
        have zh := z₁'.trans (z₂'.trans z₃')
        apply (ReadyWalk.liftBuild (readyOption (P := ListBound) _ _ fun x e =>
          listBound_grow (hnorm x (List.mem_of_getElem? e)) (zd.trans (zf'.trans zh)))).bind
        intro xs w₄ f₄ z₄' hxs
        apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun p mp g w zg => ?_).bind
        · intro cs w₅ f₅ z₅' hcs
          refine .pure fun p m => ?_
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
          rcases m with m | rfl
          · exact ⟨valBound_grow (harr p m).1 (zh.trans (z₄'.trans z₅')),
              listBound_grow (harr p m).2 (zh.trans (z₄'.trans z₅'))⟩
          · exact ⟨valBound_grow hsum' (z₄'.trans z₅'), fun x m => (List.mem_append.mp m).elim (hcs x)
              (fun m => valBound_grow (hcoords x (List.mem_of_mem_drop m)) (zh.trans (z₄'.trans z₅')))⟩
        obtain ⟨c, x⟩ := p
        apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hl (zh.trans (z₄'.trans zg)))
          (valBound_grow (hxs x (List.of_mem_zip mp).2) zg))).bind
        intro y _ _ zy hy
        exact ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow (hcoords c (List.of_mem_zip mp).1)
          (zh.trans (z₄'.trans (zg.trans zy)))) hy)
      · obtain ⟨sum, r⟩ := p
        exact ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow (hs.residual sum (List.of_mem_zip mp).1)
          (zall.trans ze)) (valBound_grow (hres r (List.of_mem_zip mp).2) (z₆.trans (z₇.trans (z₈.trans (z₉.trans
            (z₁₀.trans (z₁₁.trans (z₁₂.trans (zd.trans ze))))))))))
    have zt := z₅.trans (z₆.trans (z₇.trans (z₈.trans (z₉.trans (z₁₀.trans (z₁₁.trans z₁₂))))))
    have hglued := (hs.grow (zs.trans (z₁₁.trans z₁₂))).glued
    split
    · have hlam := valBound_grow hlam (z₁₁.trans z₁₂)
      apply (ReadyWalk.liftBuild (powers_ready _ hlam)).bind; intro pw v d₁ zd₁ hpw
      apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun p mp e w ze => ?_).bind
      · intro weights v d₂ zd₂ hw
        have zw := zd₁.trans zd₂
        apply (ReadyWalk.liftBuild (dot_ready hw (listBound_grow hvals (z₁₂.trans zw)))).bind
        intro x₁ v d₃ zd₃ h₁
        apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hlam (zw.trans zd₃)) h₁)).bind
        intro x₂ v d₄ zd₄ h₂
        have zv := zw.trans (zd₃.trans zd₄)
        apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hvalue (z₇.trans (z₈.trans (z₉.trans (z₁₀.trans
          (z₁₁.trans (z₁₂.trans zv))))))) h₂)).bind
        intro x₃ v d₅ zd₅ h₃
        apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hlam (zv.trans zd₅)) h₃)).bind
        intro x₄ v d₆ zd₆ h₄
        have zu := zv.trans (zd₅.trans zd₆)
        apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hc (zt.trans zu)) h₄)).bind
        intro claim' v d₇ zd₇ hclaim
        have zz := zu.trans zd₇
        refine hjp claim' _ v d₇ zz hclaim fun g m => ?_
        rcases List.mem_append.mp m with m | m
        · obtain ⟨l, o, wh, x⟩ := hglued g m
          exact ⟨valBound_grow l zz, listBound_grow o zz, fun c mc => listBound_grow (wh c mc) zz,
            listBound_grow x zz⟩
        · cases List.mem_singleton.mp m
          exact ⟨valBound_grow hlam zz, listBound_grow hood (z₇.trans (z₈.trans (z₉.trans (z₁₀.trans (z₁₁.trans
            (z₁₂.trans zz)))))), fun c mc => listBound_grow (hnorm c mc) zz,
            listBound_grow hw (zd₃.trans (zd₄.trans (zd₅.trans (zd₆.trans zd₇))))⟩
      · obtain ⟨weight, mask⟩ := p
        exact ReadyWalk.liftBuild (readyMul _ _ (valBound_grow (hpw weight (List.of_mem_zip mp).1) ze)
          (valBound_grow (hq mask (List.of_mem_zip mp).2) (zs.trans (z₁₁.trans (z₁₂.trans (zd₁.trans ze))))))
    · exact hjp _ _ u b₁₂ le_rfl (valBound_grow hc zt) hglued
  have hsel := valBound_grow hn' zd
  have hroot := (hs.root.grow zs).grow zd
  have left : ReadyStep d (Mux.mux a.1 slot.next (state.root, List.replicate slot.ood.length (Val.constant 0)))
      (fun r b => Bounded r.1 b ∧ ListBound r.2 b) :=
    Mux.prod_ready (A := fun r b => Bounded r b) (B := ListBound) (fun h z => h.grow z)
      (Mux.vector_ready hsel ha'.1.1 hroot) fun e ze =>
        Mux.list_ready (B := ValBound) (fun h z => valBound_grow h z) fun x mx y my f zf =>
          Mux.val_ready x _ y (valBound_grow hsel (ze.trans zf)) (valBound_grow (ha'.1.2 x mx) (ze.trans zf))
            (List.eq_of_mem_replicate my ▸ constant_bound _ _)
  have right (e : Builder) (ze : d.values.size ≤ e.values.size) :
      ReadyStep e (Mux.mux a.2 slot.next (Val.constant 0, first)) (fun q b => ValBound q.1 b ∧ ValBound q.2 b) :=
    Mux.prod_ready (A := ValBound) (B := ValBound) (fun h z => valBound_grow h z)
      (Mux.val_ready _ _ _ (valBound_grow hsel ze) (valBound_grow ha'.2.1 ze) (constant_bound _ _)) fun f zf =>
        Mux.val_ready _ _ _ (valBound_grow hsel (ze.trans zf)) (valBound_grow ha'.2.2 (ze.trans zf))
          (valBound_grow hfirst (zd.trans (ze.trans zf)))
  have grow : ∀ {r : Digest × List Val} {b c : Builder}, Bounded r.1 b ∧ ListBound r.2 b →
      b.values.size ≤ c.values.size → Bounded r.1 c ∧ ListBound r.2 c := fun h z => ⟨h.1.grow z, listBound_grow h.2 z⟩
  exact Mux.prod_ready (A := fun r b => Bounded r.1 b ∧ ListBound r.2 b)
    (B := fun q b => ValBound q.1 b ∧ ValBound q.2 b) (on := a)
    (keep := ((state.root, List.replicate slot.ood.length (Val.constant 0)), (Val.constant 0, first))) grow left right

end VerifierCircuit.Proof
