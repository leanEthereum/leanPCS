module

public import VerifierCircuit.Proof.KeccakLayerWalk

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (productBits keccakLocalBits)

theorem scalars_sized {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (n : Nat) :
    CheckedWalk s t (Transcript.nextScalars n) (fun _ => VerifierProgram.readScalars n)
      (fun w => List.map (eval w)) (fun xs b => ListBound xs b ∧ xs.length=n) := by
  apply CheckedWalk.ofStage _ (fun w h => nextScalars_stock w h n)
  exact (Stage.mapList_length (List.range n) hs ht (fun _ _ _ _ hb _ hu => nextScalar_stage hb hu)).imp
    (fun _ _ _ _ h => ⟨h.1,h.2.1,by simpa using h.2.2⟩)

theorem sumcheck_sized {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (c : Val) (n : Nat) (eqs : List (Option Val)) (hc : ValBound c s) (he : ∀ o ∈ eqs, ∀ x ∈ o, ValBound x s) :
    CheckedWalk s t (sumcheck c n eqs) (fun w => LeanVM.Protocol.Verifier.sumcheck (eval w c) n (eqs.map (Option.map
                                                                                                           (eval w))))
      (fun w xy => (xy.1.map (eval w),eval w xy.2))
      (fun xy b => ListBound xy.1 b ∧ ValBound xy.2 b ∧ xy.1.length=eqs.length) := by
  have walk := CheckedWalk.ofStage (sumcheck_stage hs ht n c hc eqs he) (fun w h => sumcheck_stock w h c n eqs)
  constructor
  rintro ⟨pt,y⟩ u b run
  obtain ⟨hb,sb,hu,⟨hp,hy⟩,law⟩ := walk.check run
  exact ⟨hb,sb,hu,⟨hp,hy,sumcheck_length c n eqs run⟩,law⟩

theorem challenge_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (pre : Prop) :
    CheckedAt w s t Transcript.sample VerifierProgram.sampleChallenge (eval w) ValBound pre (fun _ => True) :=
  (CheckedWalk.ofStage (sample_stage hs ht.1) (fun w h => sample_stock w h.zero h.one)).atAssignment w base pre

def localLayerWalk (ws : Weights) (mu pt lp : List Val) (k target : Val) : Walk Claim := do
  let ts ← Transcript.nextScalars 3
  let a ← localCells ws lp ts k
  a.value.assertEq target
  let beta ← Transcript.sample
  liftM (layerOutput mu pt ts lp a.lanes a.slices beta)

theorem localLayer_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (ws : Weights) (mu pt lp : List Val) (k target : Val)
    (hw : WeightBound ws s) (hm : ListBound mu s) (hp : ListBound pt s) (hl : ListBound lp s)
    (hk : ValBound k s) (hy : ValBound target s) (len : lp.length=11) (n : Nat) (pn : pt.length=n) :
    CheckedAt w s t (localLayerWalk ws mu pt lp k target)
      (stockLocal (weightExpansion w ws) (mu.map (eval w)) (pt.map (eval w)) (eval w k) (lp.map (eval w),eval w target))
      (claimValue w) (fun q b => ClaimBound q b ∧ q.point.length=n) (weightShape w ws)
      (fun q => weightShape w q.weights) := by
  unfold localLayerWalk stockLocal
  apply ((scalars_sized hs ht 3).atAssignment w base _).plainBind
  intro ts u b hb sb hu hts
  let tail := fun v => do
    VerifierProgram.require (v=eval w target)
    let beta ← VerifierProgram.sampleChallenge
    pure (stockLayerEnd (mu.map (eval w)) (pt.map (eval w)) (ts.map (eval w)) (lp.map (eval w)) beta)
  apply (layerLocal_checked hb hu w base ws lp ts k (hw.grow sb) (listBound_grow hl sb) hts.1 (valBound_grow hk sb)
      len).bind (k := tail)
  intro a v d hd bd hv ha
  unfold tail
  apply ((assertEq_stock hd hv a.value target ha.2.2 (valBound_grow hy (sb.trans bd))).atAssignment w base _).plainBind
  intro _ x e he de hx _
  apply (challenge_at he hx w base _).plainBind
  intro beta z f hf ef hz hbeta
  let df := de.trans ef
  let bf := bd.trans df
  let sf := sb.trans bf
  have recd := layerOutput_point_replay hf mu pt ts lp a.lanes a.slices beta (listBound_grow hm sf)
    (listBound_grow hp sf) (listBound_grow hts.1 bf) (listBound_grow hl sf) (listBound_grow ha.2.1 df)
    (listBound_grow ha.1 df) hbeta
  apply CheckedAt.lift hz (recd.imp (fun q _ _ _ h => ⟨h.1,by rw [h.2,pn]⟩)).partial
  · apply (nextLanes_reads w base a.lanes beta).raw.bind
    intro ls
    apply (layerCombine_reads w base beta ts[0]! ts[1]! ts[2]!).raw.bind
    exact fun _ => Reads.pure w _ trivial
  · rintro ⟨_,hz',hl'⟩
    exact layerOutput_stock w base mu pt ts lp a.lanes a.slices beta len hl' hz'

end VerifierCircuit.Proof
