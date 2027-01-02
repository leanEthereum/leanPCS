module

public import VerifierCircuit.Proof.KeccakLayerBounds
public import VerifierCircuit.Proof.WalkAt

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem layerHead_raw (w : Word → UInt64) (h : BaseWords w) (n step : Nat) (c : Claim) (prod : List Val)
    (len : prod.length = LeanVM.Protocol.Verifier.productBits) : RawAction w (layerHead n step c prod) := by
  apply (projection_stock w h c.mu prod len).raw.bind
  intro p
  apply (eqKernel_reads w h (c.point.drop (n-4))).raw.bind
  intro seg
  have raw : RawAction w (c.weights.row laneZero) := by
    cases c.weights with
    | dense xs => exact (denseRow_stock w h xs _).raw
    | transposed ls pt zs => exact (transposedRow_reads w h ls pt zs _).raw
  apply raw.bind
  intro lane
  have it : RawAction w (iotaCells step seg lane) := by
    apply RawAction.fold
    rintro a ⟨v,j⟩
    apply (sum_reads w h (laneBits lane step j)).raw.bind
    intro f; exact (mul_reads w h.oneExt h.zeroExt v f).raw.bind (fun x => (Emits.reads (add_emits w h.oneExt a x)).raw)
  apply it.bind
  intro i
  apply (sum_reads w h c.mu).raw.bind
  intro m
  exact (mul_reads w h.oneExt h.zeroExt i m).raw.bind (fun x => (Emits.reads (add_emits w h.oneExt p x)).raw)

structure LayerLocal where
  slices : List Val
  lanes : List Val
  value : Val

def localCells (ws : Weights) (p ts : List Val) (k : Val) : Build LayerLocal := do
  let z ← eqKernel (p.take 6)
  let l ← eqKernel (p.drop 6)
  let v ← ws.atPoint p l z
  return ⟨z,l,← chiCells v k ts⟩

def LocalBound (a : LayerLocal) (s : Builder) := ListBound a.slices s ∧ ListBound a.lanes s ∧ ValBound a.value s
def LocalValues (w : Word → UInt64) (p : List Val) (a : LayerLocal) :=
  a.slices.map (eval w) = LeanVM.Protocol.Verifier.eqKernel ((p.take 6).map (eval w)) ∧
  a.lanes.map (eval w) = LeanVM.Protocol.Verifier.eqKernel ((p.drop 6).map (eval w))

def chiValue (ws : List E) (p ts : List E) (k : E) := LeanVM.Protocol.Verifier.dot ((LeanVM.Protocol.Verifier.eqKernel
                                                                                      p).take 1600) ws *
  (k*ts.getD 0 0 + (k+ts.getD 1 0)*ts.getD 2 0)

private theorem point_raw (w : Word → UInt64) (h : BaseWords w) (ws : Weights) (p l z : List Val) : RawAction w
    (ws.atPoint p l z) := by
  cases ws with
  | dense xs => exact (densePoint_dot w h xs p l z).raw
  | transposed a b c => exact (transposedPoint_reads w h a b c p l z).raw

private theorem local_raw (w : Word → UInt64) (h : BaseWords w) (ws : Weights) (p ts : List Val) (k : Val) :
    RawAction w (localCells ws p ts k) := by
  apply (eqKernel_reads w h (p.take 6)).raw.bind
  intro z
  apply (eqKernel_reads w h (p.drop 6)).raw.bind
  intro l
  apply (point_raw w h ws p l z).bind
  intro v
  exact (chiCells_stock w h v k ts).raw.bind (fun _ => Reads.pure w _ trivial)

theorem localCells_stock (w : Word → UInt64) (h : BaseWords w) (ws : Weights) (p ts : List Val) (k : Val)
    (ok : weightShape w ws) (n : p.length = 11) :
    Reads w (localCells ws p ts k) (fun a => LocalValues w p a ∧ eval w a.value =
      chiValue (weightExpansion w ws) (p.map (eval w)) (ts.map (eval w)) (eval w k)) := by
  have tail (z l : List
      Val) : RawAction w (do let v ← ws.atPoint p l z; return (⟨z,l,← chiCells v k ts⟩ : LayerLocal)) := by
    apply (point_raw w h ws p l z).bind
    intro v; exact (chiCells_stock w h v k ts).raw.bind (fun _ => Reads.pure w _ trivial)
  apply (eqKernel_reads w h (p.take 6)).follow
  · intro z; exact (eqKernel_reads w h (p.drop 6)).raw.bind (tail z)
  intro z hz
  apply (eqKernel_reads w h (p.drop 6)).follow (tail z)
  intro l hl
  apply (weights_atPoint w h ws p l z ok n hl hz).bind (Q := fun v out =>
    LocalValues w p out ∧ eval w out.value = eval w v * (eval w k * (ts.map (eval w)).getD 0 0 +
      (eval w k + (ts.map (eval w)).getD 1 0) * (ts.map (eval w)).getD 2 0))
  · intro v
    apply (chiCells_stock w h v k ts).bind (fun y => Reads.pure w _ (P := (· = (⟨z,l,y⟩ : LayerLocal))) rfl)
    rintro y _ hy rfl; exact ⟨⟨hz,hl⟩,hy⟩
  · rintro _ _ eq ⟨v,hv⟩; exact ⟨v,by rw [hv,eq]; rfl⟩

theorem localCells_partial {s : Builder} (hs : Allocated s) (ws : Weights) (p ts : List Val) (k : Val)
    (hw : WeightBound ws s) (hp : ListBound p s) (ht : ListBound ts s) (hk : ValBound k s) :
    PartialReplay s (localCells ws p ts k) LocalBound := by
  apply (eqKernel_replay hs (p.take 6) (fun a h => hp a (List.mem_of_mem_take h))).partial.bind
  intro z b hb sb hz
  apply (eqKernel_replay hb (p.drop 6) (fun a h => (hp a (List.mem_of_mem_drop h)).lift sb)).partial.bind
  intro l d hd bd hl
  let sd := sb.size.trans bd.size
  apply (weightsPoint_partial hd ws p l z (hw.grow sd) (listBound_grow hp sd) hl (hz.lift bd)).bind
  intro v e he de hv
  let se := sd.trans de.size
  apply (chiCells_replay he v k ts hv (valBound_grow hk se) (listBound_grow ht se)).partial.bind
  intro y f hf ef hy
  exact (Replay.pure hf (show LocalBound ⟨z,l,y⟩ f from
    ⟨listBound_grow hz ((bd.size.trans de.size).trans ef.size),listBound_grow hl (de.size.trans ef.size),hy⟩)).partial

/-- Local layer cells preserve the invariant and their bounds. -/
theorem ReplayFor.localCellsBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (ws : Weights) (p ts : List Val) (k : Val)
    (hw : WeightBound ws s) (hp : ListBound p s) (ht : ListBound ts s) (hk : ValBound k s) (len : 6≤p.length) :
    ReplayFor I s (localCells ws p ts k) LocalBound := by
  have kernel : ReplayFor I s (eqKernel (p.take 6)) (fun xs b => ListBound xs b ∧ xs.length=64) := by
    obtain ⟨xs,b,re,hb,sb,hxs⟩ := KeccakSteps.kernel hs (p.take 6) (fun a h => hp a (List.mem_of_mem_take h))
    exact ⟨xs,b,re,hb,sb,hxs,by simpa [Nat.min_eq_left len] using eqKernel_size _ re⟩
  apply kernel.bind
  intro z b hb sb ⟨hz,ns⟩
  apply (KeccakSteps.kernel hb (p.drop 6) (fun a h => (hp a (List.mem_of_mem_drop h)).lift sb)).bind
  intro l d hd bd hl
  let sd := sb.size.trans bd.size
  apply (ReplayFor.weightsPoint hd ws p l z (hw.grow sd) (listBound_grow hp sd) hl (hz.lift bd) ns).bind
  intro v e he de hv
  let se := sd.trans de.size
  apply (ReplayFor.chiCellsBound he v k ts hv (valBound_grow hk se) (listBound_grow ht se)).bind
  intro y f hf ef hy
  exact (ReplayFor.pure hf (show LocalBound ⟨z,l,y⟩ f from
    ⟨listBound_grow hz ((bd.size.trans de.size).trans ef.size),listBound_grow hl (de.size.trans ef.size),hy⟩))

theorem localCells_replay {s : Builder} (hs : Allocated s) (ws : Weights) (p ts : List Val) (k : Val)
    (hw : WeightBound ws s) (hp : ListBound p s) (ht : ListBound ts s) (hk : ValBound k s) (len : 6≤p.length) :
    Replay s (localCells ws p ts k) LocalBound :=
  ReplayFor.localCellsBound (I := Allocated) hs ws p ts k hw hp ht hk len

theorem layerLocal_checked {s : Builder} {tr : Transcript} (hs : Allocated s) (ht : Ready tr s) (w : Word → UInt64)
    (h : BaseWords w) (ws : Weights) (p ts : List Val) (k : Val) (hw : WeightBound ws s)
    (hp : ListBound p s) (hxs : ListBound ts s) (hk : ValBound k s) (n : p.length = 11) :
    CheckedAt w s tr (liftM (localCells ws p ts k))
      (pure (chiValue (weightExpansion w ws) (p.map (eval w)) (ts.map (eval w)) (eval w k)))
      (fun a => eval w a.value) LocalBound (weightShape w ws) (LocalValues w p) :=
  CheckedAt.lift ht (localCells_partial hs ws p ts k hw hp hxs hk) (local_raw w h ws p ts k)
    (fun ok => localCells_stock w h ws p ts k ok n)

end VerifierCircuit.Proof
