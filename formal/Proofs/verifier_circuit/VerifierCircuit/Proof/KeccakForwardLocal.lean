module

public import VerifierCircuit.Proof.WalkForwardRounds
public import VerifierCircuit.Proof.BusForwardGkrStep

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def NamedClaim (w : Word → UInt64) (c : Claim) (q : LeanVM.Protocol.Verifier.KeccakClaim) :=
  weightShape w c.weights ∧ claimValue w c=q

abbrev NamedList (s : Builder) (xs : List Val) (ys : List E) := NamedValue s (fun w => List.map (eval w)) xs ys

theorem localLayer_forward {s : Builder} (t : Transcript) (ws : Weights) (mu pt lp : List Val) (k target : Val)
    (ws' mu' pt' lp' : List E) (k' target' : E) (hw : WeightBound ws s) (hm : ListBound mu s) (hp : ListBound pt s)
    (hl : ListBound lp s) (hk : ValBound k s) (hy : ValBound target s) (len : lp.length=11)
    (shape : ∀ w, Agrees w s → weightShape w ws ∧ weightExpansion w ws=ws')
    (vm : NamedList s mu mu') (vp : NamedList s pt pt') (vl : NamedList s lp lp')
    (vk : NamedValue s eval k k') (vy : NamedValue s eval target target') :
    Forward s t (localLayerWalk ws mu pt lp k target) (stockLocal ws' mu' pt' k' (lp',target'))
      (fun c b => ClaimBound c b ∧ c.point.length=pt.length) NamedClaim := by
  apply (scalarList_forward s t 3).bind
  intro ts u b ts' sb ⟨hts,_⟩ vts
  have localF : Forward b u (liftM (localCells ws lp ts k)) (pure (chiValue ws' lp' ts' k'))
      LocalBound (fun w a y => LocalValues w lp a ∧ eval w a.value=y) := by
    apply Forward.lift _ _ (fun hb => localCells_replay hb _ _ _ _ (hw.grow sb.size) (listBound_grow hl sb.size)
      hts (valBound_grow hk sb.size) (by omega))
    intro w base agree
    have prev := sb.agrees w agree
    simpa only [(shape w prev).2,vl w prev,vts w agree,vk w prev] using localCells_stock w base ws lp ts k (shape w
        prev).1 len
  apply localF.recordRel
  intro a v d bd ha na
  let sd := sb.trans bd
  apply (assertEq_forward v ha.2.2 (valBound_grow hy sd.size) (fun w h => (na w h).2)
      (fun w h => vy w (sd.agrees w h))).bind
  intro _ x e _ de _ _
  apply (sample_forward e x).bind
  intro beta z f beta' ef hbeta vbeta
  let df := de.trans ef
  let bf := bd.trans df
  let sf := sb.trans bf
  apply Forward.lift _ _ (fun hf => ((layerOutput_point_replay hf mu pt ts lp a.lanes a.slices beta
    (listBound_grow hm sf.size) (listBound_grow hp sf.size) (listBound_grow hts bf.size) (listBound_grow hl sf.size)
    (listBound_grow ha.2.1 df.size) (listBound_grow ha.1 df.size) hbeta).imp
        (fun _ _ _ _ bound => ⟨bound.1,congrArg List.length bound.2⟩)))
  intro w base agree
  have prev := sf.agrees w agree
  obtain ⟨zEq,lEq⟩ := (na w (df.agrees w agree)).1
  simpa only [NamedClaim,stockLayerEnd,vm w prev,vp w prev,vts w (bf.agrees w agree),vl w prev,vbeta w agree] using
    layerOutput_stock w base mu pt ts lp a.lanes a.slices beta len lEq zEq

end VerifierCircuit.Proof
