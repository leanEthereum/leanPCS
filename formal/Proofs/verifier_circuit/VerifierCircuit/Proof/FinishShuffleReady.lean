module

public import VerifierCircuit.Proof.FinishValueInputs

@[expose] public section
namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem valFreeReady (s : Builder) (v : E) : ReadyStep s (Val.free v) ValBound := by
  unfold Val.free
  rw [← bind_pure_comp]
  apply (StateStep.mapVector _ (P := fun i q => i < q.values.size) (fun h sz => h.trans_le sz)
    (fun w _ b _ => readyFree w b)).bind
  intro e _ _ _ bound
  exact .pure (fun x h => Option.some.inj h ▸ bound)

private def RecordBound (r : Record) (s : Builder) := Bounded r.1 s ∧ Bounded r.2 s

private theorem recordListReady {s : Builder} (xs : List (Val × Val)) (hx : ∀ x ∈ xs, PackedBound x s) :
    ReadyStep s (xs.mapM (fun x => do pure (← x.1.limbs, ← x.2.limbs))) (fun rs b => ∀ r ∈ rs, RecordBound r b) := by
  apply StateStep.mapList xs (P := RecordBound)
  · intro a b c h sz
    exact ⟨fun i m => (h.1 i m).trans_le sz,fun i m => (h.2 i m).trans_le sz⟩
  intro x hit b sz
  have bounds := (hx x hit).grow sz
  apply (readyLimbs _ bounds.1).bind
  intro a _ _ z ha
  apply (readyLimbs _ (valBound_grow bounds.2 z)).bind
  intro d _ _ z' hd
  exact .pure ⟨fun i m => (ha i m).trans_le z',hd⟩

private theorem pushReady {s : Builder} (src dst : List Record)
    (hs : ∀ r ∈ src, RecordBound r s) (hd : ∀ r ∈ dst, RecordBound r s) :
    ReadyStep s (modify (m := Build) (fun b => {b with circuit.shuffles := b.circuit.shuffles.push ⟨src,dst⟩}))
      (fun _ _ => True) := by
  constructor; rintro ⟨⟩ t good run
  cases run
  exact ⟨push_shuffle_ready good src dst (fun r m => (List.mem_append.mp m).elim (hs r) (hd r)),le_rfl,trivial⟩

private theorem recordReady {s : Builder} (xs ys : List (Val × Val))
    (hx : ∀ x ∈ xs, PackedBound x s) (hy : ∀ y ∈ ys, PackedBound y s) :
    ReadyStep s (recordShuffle xs ys) (fun _ _ => True) := by
  apply (recordListReady xs hx).bind
  intro src b _ sb hc
  apply (recordListReady ys (fun y m => (hy y m).grow sb)).bind
  intro dst c _ bc hd
  exact pushReady src dst (fun x m => ⟨fun i n => ((hc x m).1 i n).trans_le bc,
    fun i n => ((hc x m).2 i n).trans_le bc⟩) hd

private theorem freeRowsReady (s : Builder) (vs : List (E × E)) :
    ReadyStep s (vs.mapM freeRecord) (fun ys b => ∀ y ∈ ys, PackedBound y b) := by
  apply StateStep.mapList vs (P := PackedBound) (fun h sz => h.grow sz)
  intro p _ b _
  apply (valFreeReady b p.1).bind; intro x c _ _ hx
  apply (valFreeReady c p.2).bind; intro y _ _ sz hy
  exact .pure ⟨valBound_grow hx sz,hy⟩

private theorem assignReady {s : Builder} (xs : List (Val × Val)) (vs : List (E × E))
    (hx : ∀ x ∈ xs, PackedBound x s) :
    ReadyStep s (assignShuffle xs vs) (fun ys b => ∀ y ∈ ys, PackedBound y b) := by
  apply (freeRowsReady s vs).bind
  intro ys b _ sb hy
  apply (recordReady xs ys (fun x m => (hx x m).grow sb) hy).bind
  intro _ _ _ bc _
  exact .pure (fun y m => (hy y m).grow bc)

/-- A recorded shuffle preserves finisher readiness for bounded input rows and every destination list. -/
theorem shuffle_ready {s : Builder} (rows : List (Val × Val)) (dest : List Nat) (hr : ∀ x ∈ rows, PackedBound x s) :
    ReadyStep s (shuffle rows dest) (fun ys b => ∀ y ∈ ys, PackedBound y b) := by
  unfold shuffle
  have read : ReadyStep s (get : Build Builder) (fun _ _ => True) := by
    constructor; intro _ _ hs run; cases run; exact ⟨hs,le_rfl,trivial⟩
  apply read.bind
  intro snapshot b _ sb _
  exact assignReady rows _ (fun x m => (hr x m).grow sb)

end VerifierCircuit.Proof
