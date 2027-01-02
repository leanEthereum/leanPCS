module

public import VerifierCircuit.Proof.KeccakWindowBounds
public import VerifierCircuit.Proof.KeccakSliceTerminal
public import VerifierCircuit.Proof.BusSideAllocation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem multilinear_partial {s : Builder} (hs : Allocated s) (xs pt : List Val) (hx : ListBound xs s)
    (hp : ListBound pt s) : PartialReplay s (multilinearEval xs pt) ValBound := by
  apply PartialReplay.guard
  intro len
  simpa only [multilinearEval,len,guard_true,pure_bind] using (multilinearEval_replay hs xs pt hx hp len).partial

private theorem eq_partial {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) : PartialReplay s (eqEval xs ys) ValBound := by
  apply PartialReplay.guard
  intro len
  simpa only [eqEval,len,guard_true,pure_bind] using (eqEval_replay hs xs ys hx hy len).partial

private theorem ReplayFor.termBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (u v g : Val) (a b words : List Val) (z : Nat)
    (hu : ValBound u s) (hv : ValBound v s) (hg : ValBound g s) (ha : ListBound a s) (hb : ListBound b s)
    (hw : ListBound words s) : ReplayFor I s (sliceTerm u v g a b words z) ValBound := by
  apply (KeccakSteps.mul hs u a[z]! hu (listBound_index ha z)).bind
  intro left d hd sd hl
  apply (KeccakSteps.mul hd v g (hv.lift sd) (hg.lift sd)).bind
  intro scale e he de hsc
  let se := sd.trans de
  apply (KeccakSteps.mul he g words[z]! (hg.lift se) ((listBound_index hw z).lift se)).bind
  intro word f hf ef hword
  apply (KeccakSteps.add hf b[z]! word ((listBound_index hb z).lift (se.trans ef)) hword).bind
  intro cell q hq fq hcell
  apply (KeccakSteps.mul hq scale cell (hsc.lift (ef.trans fq)) hcell).bind
  intro rhs r hr qr hright
  exact KeccakSteps.add hr left rhs (hl.lift (((de.trans ef).trans fq).trans qr)) hright

private theorem products_partial {s : Builder} (hs : Allocated s) (u v g : Val) (a b words slices : List Val)
    (hu : ValBound u s) (hv : ValBound v s) (hg : ValBound g s) (ha : ListBound a s) (hb : ListBound b s)
    (hw : ListBound words s) (hxs : ListBound slices s) : PartialReplay s
    (sliceProducts u v g a b words slices) ValBound := by
  apply (Replay.listMap (List.range 64) hs (fun h e => h.lift e) (fun z _ d hd sd =>
    ReplayFor.termBound hd u v g a b words z (valBound_grow hu sd) (valBound_grow hv sd) (valBound_grow hg sd)
      (listBound_grow ha sd) (listBound_grow hb sd) (listBound_grow hw sd))).partial.bind
  intro vs d hd sd hvs
  exact dot_partial hd vs slices hvs (hxs.lift sd)

theorem sliceTerminal_partial {s : Builder} (hs : Allocated s) (n : Nat) (c first : Claim) (inst ins : List Val)
    (g : Val) (pt slices : List Val) (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s)
    (hw : ListBound ins s) (hg : ValBound g s) (hp : ListBound pt s) (hz : ListBound slices s) :
    PartialReplay s (sliceTerminal n c first inst ins g pt slices) ValBound := by
  simp only [sliceTerminal,List.splitAt_eq]
  have st : ListBound (pt.take n) s := fun x hx => hp x (List.mem_of_mem_take hx)
  apply (eqKernel_replay hs _ (fun x hx => hp x (List.mem_of_mem_drop hx))).partial.bind
  intro slots b hb sb hslots
  apply (multilinear_partial hb c.mu _ (hc.2.1.lift sb) (fun x hx => (st x (List.mem_of_mem_take hx)).lift sb)).bind
  intro x d hd bd hx
  let sd := sb.trans bd
  apply (eq_partial hd _ _ (fun x hx => (hc.2.2.1 x (List.mem_of_mem_take hx)).lift sd)
    (fun x hx => (st x (List.mem_of_mem_drop hx)).lift sd)).bind
  intro y e he de hy
  apply (mul_replay he x y (hx.lift de) hy).partial.bind
  intro u f hf' ef hu
  let sf := (sd.trans de).trans ef
  apply (eq_partial hf' _ _ (hi.lift sf) (st.lift sf)).bind
  intro v q hq fq hv
  let sq := sf.trans fq
  let bq := ((bd.trans de).trans ef).trans fq
  apply (slotRow_replay hq n c 0 _ slots (hc.grow sq.size) (hslots.lift bq)).partial.bind
  intro a r hr qr ha
  apply (slotRow_replay hr n first 1 _ slots (hf.grow (sq.trans qr).size) (hslots.lift (bq.trans qr))).partial.bind
  intro b' j hj rj hb'
  let sj := (sq.trans qr).trans rj
  apply (weightsOf_replay hj _ ins (hw.lift sj) _).partial.bind
  intro words k hk jk hwords
  apply (weightsRow_replay hk (.dense words) slots hwords.1 (hslots.lift
      (((bq.trans qr).trans rj).trans jk))).partial.bind
  intro ws m hm km hws
  let jm := jk.trans km
  let rm := rj.trans jm
  let qm := qr.trans rm
  let sm := sq.trans qm
  exact products_partial hm u v g a b' ws slices (hu.lift (fq.trans qm)) (hv.lift qm) (hg.lift sm)
    (ha.lift rm) (hb'.lift jm) hws (hz.lift sm)

private theorem ReplayFor.products {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (u v g : Val) (a b words slices : List Val)
    (hu : ValBound u s) (hv : ValBound v s) (hg : ValBound g s) (ha : ListBound a s) (hb : ListBound b s)
    (hw : ListBound words s) (hxs : ListBound slices s) (size : slices.length=64) : ReplayFor I s
    (sliceProducts u v g a b words slices) ValBound := by
  have action := (ReplayFor.listMap (List.range 64) hs (fun h e => h.lift e) (fun z _ d hd sd =>
    ReplayFor.termBound hd u v g a b words z (valBound_grow hu sd) (valBound_grow hv sd) (valBound_grow hg sd)
      (listBound_grow ha sd) (listBound_grow hb sd) (listBound_grow hw sd)))
  obtain ⟨vals,endState,raw,hb,sb,hval⟩ := action
  have len : vals.length=64 := by simpa using buildMapM_length _ _ raw
  have cells : ReplayFor I s ((List.range 64).mapM (sliceTerm u v g a b words)) (fun xs t => ListBound xs t ∧
      xs.length=64) :=
    ⟨vals,endState,raw,hb,sb,hval,len⟩
  exact cells.bind (fun xs d hd sd hx => KeccakSteps.dot hd _ _ hx.1 (hxs.lift sd) (hx.2.trans size.symm))

/-- The terminal slice evaluation preserves the invariant. -/
theorem ReplayFor.sliceTerminalBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (n : Nat) (c first : Claim) (inst ins : List Val)
    (g : Val) (pt slices : List Val) (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s)
    (hw : ListBound ins s) (hg : ValBound g s) (hp : ListBound pt s) (hz : ListBound slices s)
    (ptSize : pt.length=n+LeanVM.Protocol.Verifier.qkeccakSlotBits) (slicesSize : slices.length=64)
    (instSize : inst.length=n) (muSize : c.mu.length=2^(min 4 n)) (pointSize : n-4≤c.point.length) :
    ReplayFor I s (sliceTerminal n c first inst ins g pt slices) ValBound := by
  simp only [sliceTerminal,List.splitAt_eq]
  have st : ListBound (pt.take n) s := fun x hx => hp x (List.mem_of_mem_take hx)
  apply (KeccakSteps.kernel hs _ (fun x hx => hp x (List.mem_of_mem_drop hx))).bind
  intro slots b hb sb hslots
  apply (KeccakSteps.multilinear hb c.mu _ (hc.2.1.lift sb) (fun x hx => (st x (List.mem_of_mem_take hx)).lift sb)
      (by simp [ptSize,muSize])).bind
  intro x d hd bd hx
  let sd := sb.trans bd
  apply (KeccakSteps.eqEval hd _ _ (fun x hx => (hc.2.2.1 x (List.mem_of_mem_take hx)).lift sd)
    (fun x hx => (st x (List.mem_of_mem_drop hx)).lift sd) (by simp [ptSize,Nat.min_eq_left pointSize])).bind
  intro y e he de hy
  apply (KeccakSteps.mul he x y (hx.lift de) hy).bind
  intro u f hf' ef hu
  let sf := (sd.trans de).trans ef
  apply (KeccakSteps.eqEval hf' _ _ (hi.lift sf) (st.lift sf) (by simp [ptSize,instSize])).bind
  intro v q hq fq hv
  let sq := sf.trans fq
  let bq := ((bd.trans de).trans ef).trans fq
  apply (ReplayFor.slotRowBound hq n c 0 _ slots (hc.grow sq.size) (hslots.lift bq)).bind
  intro a r hr qr ha
  apply (ReplayFor.slotRowBound hr n first 1 _ slots (hf.grow (sq.trans qr).size) (hslots.lift (bq.trans qr))).bind
  intro b' j hj rj hb'
  let sj := (sq.trans qr).trans rj
  apply (ReplayFor.weightsOf hj _ ins (hw.lift sj) _).bind
  intro words k hk jk hwords
  apply (ReplayFor.weightsRow hk (.dense words) slots hwords.1 (hslots.lift (((bq.trans qr).trans rj).trans jk))).bind
  intro ws m hm km hws
  let jm := jk.trans km
  let rm := rj.trans jm
  let qm := qr.trans rm
  let sm := sq.trans qm
  exact ReplayFor.products hm u v g a b' ws slices (hu.lift (fq.trans qm)) (hv.lift qm) (hg.lift sm)
    (ha.lift rm) (hb'.lift jm) hws (hz.lift sm) slicesSize

theorem sliceTerminal_replay {s : Builder} (hs : Allocated s) (n : Nat) (c first : Claim) (inst ins : List Val)
    (g : Val) (pt slices : List Val) (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s)
    (hw : ListBound ins s) (hg : ValBound g s) (hp : ListBound pt s) (hz : ListBound slices s)
    (ptSize : pt.length=n+LeanVM.Protocol.Verifier.qkeccakSlotBits) (slicesSize : slices.length=64)
    (instSize : inst.length=n) (muSize : c.mu.length=2^(min 4 n)) (pointSize : n-4≤c.point.length) :
    Replay s (sliceTerminal n c first inst ins g pt slices) ValBound :=
  ReplayFor.sliceTerminalBound (I := Allocated) hs n c first inst ins g pt slices hc hf hi hw hg hp hz ptSize
      slicesSize instSize muSize pointSize

private theorem slot_raw (w : Word → UInt64) (h : BaseWords w) (n : Nat) (c : Claim) (first count : Nat)
    (slots : List Val) : RawAction w (slotRow n c first count slots) := by
  apply (eqKernel_reads w h _).raw.bind
  intro seg
  apply (slotScale_reads w h first count seg slots).raw.bind
  intro ls
  cases c.weights with
  | dense xs => exact (denseRow_stock w h xs ls).raw
  | transposed a b z => exact (transposedRow_reads w h a b z ls).raw

theorem sliceTerminal_raw (w : Word → UInt64) (h : BaseWords w) (n : Nat) (c first : Claim) (inst ins : List Val)
    (g : Val) (pt slices : List Val) : RawAction w (sliceTerminal n c first inst ins g pt slices) := by
  simp only [sliceTerminal,List.splitAt_eq]
  apply (eqKernel_reads w h _).raw.bind
  intro slots
  apply (multilinearEval_reads w h.oneExt h.zeroExt _ _).raw.bind
  intro x
  apply (eqEval_reads w h _ _).raw.bind
  intro y
  apply (mul_reads w h.oneExt h.zeroExt x y).raw.bind
  intro u
  apply (eqEval_reads w h _ _).raw.bind
  intro v
  apply (slot_raw w h n c 0 _ slots).bind
  intro a
  apply (slot_raw w h n first 1 _ slots).bind
  intro b
  apply (weightsOf_stock w h _ ins _).raw.bind
  intro ws
  apply (denseRow_stock w h ws slots).raw.bind
  intro row
  exact (sliceProducts_stock w h u v g a b row slices).raw

end VerifierCircuit.Proof
