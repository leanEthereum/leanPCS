module

public import VerifierCircuit.Proof.KeccakLayerHead
public import VerifierCircuit.Proof.BusTablePhase

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr

private theorem selected_bound {s : Builder} (items : List (Val × Nat)) (test : Nat → Bool)
    (h : ∀ p ∈ items, ValBound p.1 s) : ListBound (items.filterMap fun (v,i) => if test i then some v else none) s := by
  intro v hv
  obtain ⟨⟨x,i⟩,hit,hx⟩ := List.mem_filterMap.mp hv
  change (if test i then some x else none) = some v at hx
  split at hx <;> cases hx
  exact h (v,i) hit

private theorem sumTerms_replay {s : Builder} (hs : Allocated s) (items : List (Val × Nat))
    (terms : Nat → List Val) (rev : Bool) (ht : ∀ i, ListBound (terms i) s) (hw : ∀ p ∈ items, ValBound p.1 s) :
    Replay s (items.foldlM (fun a (v,k) => do let f ← sum (terms k)
                                              let prod ← if rev then v.mul f else f.mul v
                                              a.add prod) (.constant 0)) ValBound := by
  apply Replay.listFold _ _ hs (fun _ e => by cases e)
  rintro ⟨v,k⟩ hit b hb sb acc ha
  apply (sum_replay hb (terms k) (listBound_grow (ht k) sb)).bind
  intro f c hc bc hf
  have hv := valBound_grow (hw (v,k) hit) (sb.trans bc.size)
  cases rev
  · apply (mul_replay hc f v hf hv).bind
    intro z d hd cd hz; exact add_replay hd acc z ((ha.lift bc).lift cd) hz
  · apply (mul_replay hc v f hv hf).bind
    intro z d hd cd hz; exact add_replay hd acc z ((ha.lift bc).lift cd) hz

theorem layerHead_replay {s : Builder} (hs : Allocated s) (n step : Nat) (c : Claim) (prod : List Val)
    (hc : ClaimBound c s) (hp : ListBound prod s) : Replay s (layerHead n step c prod) ValBound := by
  have project : Replay s (projectionCells c.mu prod) ValBound := sumTerms_replay hs _ _ false
    (fun i => selected_bound (c.mu.zip Spec.Verifier.rmfeProject) (fun mask => mask.testBit i)
        (fun p hit => hc.2.1 _ (List.of_mem_zip hit).1))
    (fun p hit => hp p.1 (List.fst_mem_of_mem_zipIdx hit))
  apply project.bind
  intro p b hb sb hv
  have point : ListBound (c.point.drop (n-4)) b := fun x hit => (hc.2.2.1 x (List.mem_of_mem_drop hit)).lift sb
  apply (eqKernel_replay hb _ point).bind
  intro seg d hd bd hseg
  let sd := sb.size.trans bd.size
  have lz : ListBound laneZero d := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hit
    · exact fun _ e => by cases e
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hit; exact fun _ e => by cases e
  apply (weightsRow_replay hd c.weights laneZero (hc.2.2.2.grow sd) lz).bind
  intro lane e he de hl
  have iota : Replay e (iotaCells step seg lane) ValBound := sumTerms_replay he _ _ true
    (fun j => selected_bound lane.zipIdx (fun k => (iotaMask step j).testBit k)
        (fun p hit => hl _ (List.fst_mem_of_mem_zipIdx hit)))
    (fun p hit => (hseg p.1 (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hit))).lift de)
  apply iota.bind
  intro i f hf ef hi
  apply (sum_replay hf c.mu (listBound_grow hc.2.1 ((sd.trans de.size).trans ef.size))).bind
  intro m g hg fg hm
  apply (mul_replay hg i m (hi.lift fg) hm).bind
  intro a t ht gt ha
  exact add_replay ht p a (valBound_grow hv ((((bd.size.trans de.size).trans ef.size).trans fg.size).trans gt.size)) ha

theorem layerPoint_replay {s : Builder} (hs : Allocated s) (t : Val) (ht : ValBound t s) : Replay s
    (layerPoint t) ValBound := by
  apply (mul_replay hs t t ht ht).bind
  intro a b hb sb ha
  apply (add_replay hb a t ha (ht.lift sb)).bind
  intro c d hd _ hc
  apply (add_replay hd c (.constant Spec.Verifier.keccakPointOffset) hc (fun _ e => by cases e)).bind
  intro f g hg _ hf
  exact mul_replay hg f (.constant Spec.Verifier.yInv) hf (fun _ e => by cases e)

theorem instanceWeights_replay {s : Builder} (hs : Allocated s) (x : Val) (hx : ValBound x s) :
    Replay s (instanceWeights x) ListBound := by
  apply (powers_replay hs x hx Spec.Verifier.embedBits).bind
  intro ps b hb _ hp
  apply Replay.listMap _ hb (fun h e => h.lift e)
  intro mask _ d hd bd
  exact sum_replay hd _ (selected_bound _ _ (fun p hit => valBound_grow (hp p.1 (List.fst_mem_of_mem_zipIdx hit)) bd))

theorem chiCells_replay {s : Builder} (hs : Allocated s) (weight k : Val) (xs : List Val)
    (hw : ValBound weight s) (hk : ValBound k s) (hxs : ListBound xs s) : Replay s (chiCells weight k xs) ValBound := by
  apply (mul_replay hs k xs[0]! hk (listBound_index hxs _)).bind
  intro a b hb sb ha
  apply (add_replay hb k xs[1]! (hk.lift sb) ((listBound_index hxs _).lift sb)).bind
  intro u c hc bc hu
  apply (mul_replay hc u xs[2]! hu (valBound_grow (listBound_index hxs _) (sb.size.trans bc.size))).bind
  intro v d hd cd hv
  apply (add_replay hd a v (valBound_grow ha (bc.size.trans cd.size)) hv).bind
  intro z e he de hz
  exact mul_replay he weight z (valBound_grow hw (((sb.size.trans bc.size).trans cd.size).trans de.size)) hz

theorem layerCombine_replay {s : Builder} (hs : Allocated s) (r a b c : Val) (hr : ValBound r s) (ha : ValBound a s)
    (hb : ValBound b s) (hc : ValBound c s) : Replay s (layerCombine r a b c) ValBound := by
  apply (mul_replay hs r c hr hc).bind
  intro x d hd sd hx
  apply (add_replay hd b x (hb.lift sd) hx).bind
  intro y e he de hy
  apply (mul_replay he r y (valBound_grow hr (sd.size.trans de.size)) hy).bind
  intro z f hf ef hz
  exact add_replay hf a z (valBound_grow ha ((sd.size.trans de.size).trans ef.size)) hz

theorem layerOutput_point_replay {s : Builder} (hs : Allocated s) (mu pt t localPt laneEq zEq : List Val) (beta : Val)
    (hm : ListBound mu s) (hp : ListBound pt s) (ht : ListBound t s) (hl : ListBound localPt s)
    (he : ListBound laneEq s) (hz : ListBound zEq s) (hb : ValBound beta s) :
    Replay s (layerOutput mu pt t localPt laneEq zEq beta) (fun q b => ClaimBound q b ∧ q.point = pt) := by
  have lanes : Replay s (nextLanes laneEq beta) ListBound := Replay.listMap _ hs (fun h e => h.lift e)
    (fun l _ b hB sb => layerCombine_replay hB _ _ _ _ (valBound_grow hb sb) (valBound_grow (listBound_index he _) sb)
      (valBound_grow (listBound_index he _) sb) (valBound_grow (listBound_index he _) sb))
  apply lanes.bind
  intro ls b hB sb hls
  apply (layerCombine_replay hB beta t[0]! t[1]! t[2]! (hb.lift sb) ((listBound_index ht _).lift sb)
    ((listBound_index ht _).lift sb) ((listBound_index ht _).lift sb)).bind
  intro v d hd bd hv
  let sd := sb.size.trans bd.size
  exact Replay.pure hd ⟨⟨hv,listBound_grow hm sd,listBound_grow hp sd,hls.lift bd,
    fun x hx => valBound_grow (hl x (List.mem_of_mem_take hx)) sd,listBound_grow hz sd⟩,rfl⟩

end VerifierCircuit.Proof
