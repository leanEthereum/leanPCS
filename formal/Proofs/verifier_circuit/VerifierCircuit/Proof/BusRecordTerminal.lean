module

public import VerifierCircuit.Proof.BusRecordBody

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Table tables)

theorem tableTerm_replay {s : Builder} (hs : Allocated s) (fp : List Val)
    (fs : Array SymForm) (wt : Val) (vs : List Val) (p : Val) (hf : ListBound fp s)
    (hg : FormRowBound fs s) (hw : ValBound wt s) (hv : ListBound vs s) (hp : ValBound p s)
    (width : fs.size=fp.length) :
    Replay s (tableTermCells fp fs wt vs p) ValBound := by
  apply (Replay.sizedMap (Replay.listMap fs.toList hs (P := ValBound) (fun ha e => ha.lift e) ?_)).bind
  · intro ys b hb sb ⟨hy,ny⟩
    apply (dot_replay hb fp ys (listBound_grow hf sb.size) hy (by simpa [ny] using width.symm)).bind
    intro d c hc bc hd
    apply (mul_replay hc wt d (valBound_grow hw (sb.size.trans bc.size)) hd).bind
    intro m e he ce hm
    exact add_replay he p m (valBound_grow hp ((sb.size.trans bc.size).trans ce.size)) hm
  · intro f hit b hb sb
    exact form_evaluate_replay hb f (fun q hq => valBound_grow (hg f hit q hq) sb) vs (listBound_grow hv sb)

theorem tableTerminal_replay {s : Builder} (hs : Allocated s) (fs : FormGrid) (weights : Array Val)
    (fp : List Val) (rs : List TableEvaluations) (hg : GridBound fs s) (hw : ListBound weights.toList s)
    (hf : ListBound fp s) (hr : ∀ r ∈ rs, ListBound r.2 s)
    (nrows : rs.length=tables.length) (grid : fs.toList.map Array.size=List.replicate tables.length fp.length) :
    Replay s (tableTerminalCells fs weights fp rs) ValBound := by
  have nfs : fs.size = tables.length := by simpa using congrArg List.length grid
  apply Replay.listFold _ _ hs (fun _ e => by cases e)
  rintro ⟨⟨t,pt,vs⟩,i⟩ hit b hb sb p hp
  have it : i < tables.length := by simpa [nrows] using List.snd_lt_of_mem_zipIdx hit
  have width : fs[i]!.size = fp.length := by
    have eq := congrArg (fun zs : List Nat => zs[i]!) grid
    simpa [getElem!_pos, it, show i < fs.size by omega] using eq
  exact tableTerm_replay hb fp fs[i]! weights[i]! vs p (listBound_grow hf sb)
    (fun f h q hq => valBound_grow (gridBound_row hg i f h q hq) sb)
    (by simpa only [Array.getElem!_toList] using valBound_grow (listBound_index hw i) sb)
    (listBound_grow (hr _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hit)).2) sb) hp width

end VerifierCircuit.Proof
