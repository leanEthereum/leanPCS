module

public import VerifierCircuit.Proof.BusSidesUWalk
import VerifierCircuit.Proof.BusSide
import VerifierCircuit.Proof.BusRaw

/-! # A side of the bus balance with its selectors given

`accumulateWith` is the present `accumulateCells` after its selectors. With selectors that read as those of a stock side
layout at a point, it reads as the stock `accumulateSide` (`accumulateWith_stock`), and its recording keeps its outputs
bounded (`accumulateWith_partial`). The table terms of a side use only the coordinates and the owner of each block, so
the blocks of the largest class of a range give the terms of each class (`sideTerms_shape`, `busBlocks_shape`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (BusBlock busBlocks tables)

/-- The part of a block that the table terms of a side use. -/
def blockShape (b : BusBlock) : List LeanVM.Protocol.Verifier.Form × Nat := (b.coordinates, b.owner)

/-- Blocks with the same coordinates and owners give the same table terms. -/
theorem sideTerms_shape {blocks blocks' : List BusBlock} (same : blocks.map blockShape = blocks'.map blockShape)
    (ts ws pads : List Val) (shift : Val) (side : Nat) (fs : FormGrid) :
    sideTerms blocks ts ws pads shift side fs = sideTerms blocks' ts ws pads shift side fs := by
  let plain := fun (b : List LeanVM.Protocol.Verifier.Form × Nat) =>
    ({ logRows := 0, rows := 0, coordinates := b.1, owner := b.2 } :
    BusBlock)
  have forget (bs : List BusBlock) : sideTerms bs ts ws pads shift side fs =
      (ts.zip ((bs.map blockShape).map plain)).foldlM (sideBlock ws pads shift side) (fs, .constant 0) := by
    rw [sideTerms, List.map_map, List.zip_map_right, List.foldlM_map]
    rfl
  rw [forget, forget, same]

/-- The blocks of `busBlocks` at any heights and row counts of the tables have the same coordinates and owners. -/
theorem busBlocks_shape (hs ns hs' ns' : List Nat) (h₁ : hs.length = tables.length) (n₁ : ns.length = tables.length)
    (h₂ : hs'.length = tables.length) (n₂ : ns'.length = tables.length) :
    (busBlocks hs ns).1.map blockShape = (busBlocks hs' ns').1.map blockShape ∧
      (busBlocks hs ns).2.1.map blockShape = (busBlocks hs' ns').2.1.map blockShape ∧
      (busBlocks hs ns).2.2.map blockShape = (busBlocks hs' ns').2.2.map blockShape := by
  have rows (hs ns : List Nat) (h : hs.length = tables.length) (n : ns.length = tables.length) :
      (List.zip tables (List.zip hs ns)).map (·.1) = tables := by
    rw [← List.unzip_fst, List.unzip_zip (by simp [h, n])]
  have forget {α : Type} (hs ns : List Nat) (h : hs.length = tables.length) (n : ns.length = tables.length)
      (f : LeanVM.Protocol.Verifier.Table → List α) (coord : α → List LeanVM.Protocol.Verifier.Form) :
      ((List.zip tables (List.zip hs ns)).flatMap fun p => (f p.1).map fun c =>
          (⟨p.2.1, p.2.2, coord c, p.1.opcode⟩ : BusBlock)).map blockShape =
        tables.flatMap fun t => (f t).map fun c => (coord c, t.opcode) := by
    conv => rhs; rw [← rows hs ns h n]
    simp [List.map_flatMap, List.flatMap_map, blockShape, Function.comp_def]
  simp only [busBlocks]
  exact ⟨(forget hs ns h₁ n₁ (·.flushes.push) id).trans (forget hs' ns' h₂ n₂ (·.flushes.push) id).symm,
    (forget hs ns h₁ n₁ (·.flushes.pull) id).trans (forget hs' ns' h₂ n₂ (·.flushes.pull) id).symm,
    (forget hs ns h₁ n₁ (·.countColumns) fun c => [.col c]).trans
      (forget hs' ns' h₂ n₂ (·.countColumns) fun c => [.col c]).symm⟩

/-- A side with blocks of the same coordinates and owners is the same side. -/
theorem accumulateWith_shape {blocks blocks' : List BusBlock} (same : blocks.map blockShape = blocks'.map blockShape)
    (fs : FormGrid) (side : Nat) (sels ts knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) :
    accumulateWith fs side blocks sels ts knownForms ws shift pads tree =
      accumulateWith fs side blocks' sels ts knownForms ws shift pads tree := by
  unfold accumulateWith
  rw [sideTerms_shape same]

/-- A side keeps the raw constraints. -/
theorem accumulateWith_raw (w : Word → UInt64) (h : BaseWords w) (fs : FormGrid) (side : Nat) (blocks : List BusBlock)
    (sels ts knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) :
    RawAction w (accumulateWith fs side blocks sels ts knownForms ws shift pads tree) := by
  unfold accumulateWith sideTerms
  apply (RawAction.mapList _ (fun p => (Emits.reads (add_emits w h.oneExt shift p)).raw) _).bind; intro ks
  apply (dot_reads w h sels ks).raw.bind; intro k
  apply (RawAction.fold _ (sideBlock_raw w h ws pads shift side) _ _).bind
  rintro ⟨grid, pad⟩
  repeat with_reducible first
    | exact Reads.pure w _ trivial
    | apply (sum_reads w h _).raw.bind
    | apply (Emits.reads (add_emits w h.oneExt _ _)).raw.bind
    | intro x

/-- With selectors that read as those of a stock side layout at `pt`, a side reads as the stock side. -/
theorem accumulateWith_stock (w : Word → UInt64) (h : BaseWords w) (fs : FormGrid) (gs : StockGrid) (side : Nat)
    (blocks : List BusBlock) (layout : LeanVM.Protocol.Verifier.BusLayout) (sels ts knownForms ws : List Val) (shift :
                                                                                                                Val)
    (pads : List Val) (tree : Val) (pt : List E) (rel : GridMatches w fs gs)
    (hsel : sels.map (eval w) = layout.framework.map (·.eqAbove pt))
    (hts : ts.map (eval w) = layout.tables.map (·.eqAbove pt))
    (pad : ∀ b ∈ blocks, eval w pads[b.owner]! = LeanVM.Protocol.Verifier.paddingWeight (pt.take b.logRows) b.rows) :
    Reads w (accumulateWith fs side blocks sels ts knownForms ws shift pads tree) (fun p => SideMatches w p
      (LeanVM.Protocol.Verifier.accumulateSide gs side blocks layout (knownForms.map (eval w)) (ws.map (eval w)) (eval
                                                                                                                   w
                                                                                                                       shift) pt
        (eval w tree))) := by
  let vals := List.map (eval w)
  let fp := (vals knownForms).map (eval w shift + ·)
  have shifted : Reads w (knownForms.mapM shift.add) (fun vs => vals vs = fp) := by
    simpa only [vals, fp, List.map_map, Function.comp_def] using Reads.mapList _ _ (fun v =>
      Emits.reads (add_emits w h.oneExt shift v)) knownForms
  have terms := sideTerms_stock w h blocks ts ws pads shift side pt fs gs rel pad
  let sums := fun (a b : List E) k =>
    let t := sideTableValues blocks b (vals ws) (eval w shift) side pt gs
    (t.1, eval w tree + k + (LeanVM.Protocol.Verifier.sumE (a ++ b) + 1) + t.2)
  have stock : LeanVM.Protocol.Verifier.accumulateSide gs side blocks layout (knownForms.map (eval w)) (ws.map (eval w))
      (eval w shift) pt (eval w tree) = sums (layout.framework.map (·.eqAbove pt)) (layout.tables.map (·.eqAbove pt))
        (LeanVM.Protocol.Verifier.dot (layout.framework.map (·.eqAbove pt)) fp) := rfl
  rw [stock, ← hsel, ← hts]
  unfold accumulateWith
  apply shifted.bind (Q := fun vs p => SideMatches w p
    (sums (vals sels) (vals ts) (LeanVM.Protocol.Verifier.dot (vals sels) (vals vs))))
  · intro vs
    apply (dot_reads w h sels vs).bind (Q := fun known p => SideMatches w p (sums (vals sels) (vals ts) (eval w known)))
    · intro known
      apply terms.bind (Q := fun t p => p.1 = t.1 ∧ eval w p.2 = eval w tree + eval w known +
        (LeanVM.Protocol.Verifier.sumE ((sels ++ ts).map (eval w)) + 1) + eval w t.2)
        (fun (grid, pad) => total_reads w h sels ts tree known pad grid)
      rintro ⟨grid, pad⟩ out ⟨hg, hv⟩ ⟨eq, he⟩
      exact ⟨eq ▸ hg, by simpa [sums, vals, hv] using he⟩
    · exact fun _ _ hv ho => hv ▸ ho
  · exact fun _ _ hv ho => hv ▸ ho

/-- The recording of a side with bounded inputs keeps its outputs bounded. -/
theorem accumulateWith_partial {s : Builder} (hs : Allocated s) (fs : FormGrid) (side : Nat) (blocks : List BusBlock)
    (sels ts knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) (hg : GridBound fs s)
    (hsel : ListBound sels s) (hts : ListBound ts s) (hk : ListBound knownForms s) (hw : ListBound ws s)
    (hb : ValBound shift s) (ha : ListBound pads s) (hv : ValBound tree s) :
    PartialReplay s (accumulateWith fs side blocks sels ts knownForms ws shift pads tree) SideBound := by
  apply (Replay.listMap knownForms hs (P := ValBound) (fun hz e => hz.lift e)
    (fun v h _ he de => add_replay he shift v (valBound_grow hb de) (valBound_grow (hk v h) de))).partial.bind
  intro shifted e he de hf
  apply (dot_partial he sels shifted (hsel.lift de) hf).bind
  intro known q hq eq hknown
  let sq := de.size.trans eq.size
  apply (sideTerms_replay hq blocks ts ws pads shift side fs (hg.grow sq) ((hts.lift de).lift eq)
      (listBound_grow hw sq) (listBound_grow ha sq) (valBound_grow hb sq)).partial.bind
  rintro ⟨grid, pad⟩ j hJ qj ⟨hg', hpad⟩
  let sj := sq.trans qj.size
  have both : ListBound (sels ++ ts) j := fun x hx => (List.mem_append.mp hx).elim
    (fun h => valBound_grow (hsel _ h) sj) (fun h => valBound_grow (hts _ h) sj)
  apply (sum_replay hJ _ both).partial.bind
  intro sum k hK jk hsum
  apply (add_replay hK sum (.constant 1) hsum (fun _ e => by cases e)).partial.bind
  intro ones u hu ku ho
  let ju := jk.size.trans ku.size
  apply (add_replay hu tree known (valBound_grow hv (sj.trans ju))
      (valBound_grow hknown (qj.size.trans ju))).partial.bind
  intro a v hV uv h₁
  apply (add_replay hV a ones h₁ (ho.lift uv)).partial.bind
  intro b z hz vz h₂
  apply (add_replay hz b pad h₂ (valBound_grow hpad ((ju.trans uv.size).trans vz.size))).partial.bind
  intro total c hc zc htt
  exact (Replay.pure (P := SideBound) (x := (grid, total)) hc
      ⟨hg'.grow (((ju.trans uv.size).trans vz.size).trans zc.size), htt⟩).partial

end VerifierCircuit.Proof
