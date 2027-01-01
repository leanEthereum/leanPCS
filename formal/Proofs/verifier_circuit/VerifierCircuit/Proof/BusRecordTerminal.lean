module

public import VerifierCircuit.Proof.BusRecordBody

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Table tables)

private theorem constraintsSized {s : Builder} (hs : Allocated s) (t : Table) (vs : List Val) (hv : ListBound vs s)
    (table : t∈tables) : Replay s (constraints t vs) (fun xs b => ListBound xs b ∧ xs.length=t.nConstraints) := by
  obtain ⟨xs,b,rec,hb,e,bounds⟩ := constraints_replay hs t vs hv
  refine ⟨xs,b,rec,hb,e,bounds,?_⟩
  have count : ∀ t ∈ tables, t.nConstraints= if t.opcode=Spec.Verifier.opJump then 2 else 0 := by decide
  rw [count t table]
  unfold constraints at rec
  split at rec
  · rename_i off
    cases rec
    simpa using off
  · rename_i on'
    have on : t.opcode=Spec.Verifier.opJump := by simpa using on'
    iterate 4 (obtain ⟨⟨_,_⟩,_,rec⟩ := Option.bind_eq_some_iff.mp rec)
    cases rec
    simp [on]

theorem tableTerm_replay {s : Builder} (hs : Allocated s) (cp fp : List Val) (t : Spec.Verifier.Table)
    (fs : Array SymForm) (wt : Val) (vs : List Val) (p : Nat × Val) (hc : ListBound cp s) (hf : ListBound fp s)
    (hg : FormRowBound fs s) (hw : ValBound wt s) (hv : ListBound vs s) (hp : ValBound p.2 s)
    (table : t∈tables) (coeff : p.1+t.nConstraints≤cp.length) (width : fs.size=fp.length) :
    Replay s (tableTermCells cp fp t fs wt vs p) (fun a b => ValBound a.2 b ∧ a.1=p.1+t.nConstraints) := by
  apply (constraintsSized hs t vs hv table).bind
  intro cs b hb sb ⟨hcs,len⟩
  have slice : ListBound ((cp.drop p.1).take cs.length) b := fun a ha =>
    valBound_grow (hc a (List.mem_of_mem_drop (List.mem_of_mem_take ha))) sb.size
  apply (dot_replay hb _ cs slice hcs (by simp [len]; omega)).bind
  intro v d hd bd hv'
  let sd := sb.size.trans bd.size
  apply (Replay.sizedMap (Replay.listMap fs.toList hd (P := ValBound) (fun ha e => ha.lift e) ?_)).bind
  · intro ys e he de ⟨hy,ny⟩
    apply (dot_replay he fp ys (listBound_grow hf (sd.trans de.size)) hy (by simpa [ny] using width.symm)).bind
    intro z g hG eg hz
    apply (add_replay hG v z ((hv'.lift de).lift eg) hz).bind
    intro ab k hk gk hab
    let sk := ((sd.trans de.size).trans eg.size).trans gk.size
    apply (mul_replay hk wt ab (valBound_grow hw sk) hab).bind
    intro prod l hl kl hprod
    apply (add_replay hl p.2 prod (valBound_grow hp (sk.trans kl.size)) hprod).bind
    intro out m hm _ hout
    exact Replay.pure (P := fun (a : Nat × Val) b => ValBound a.2 b ∧ a.1=p.1+t.nConstraints) (x :=
        (p.1+cs.length,out)) hm ⟨hout,congrArg (p.1+·) len⟩
  · intro f hit b' hb' db
    have sz := sd.trans db
    exact form_evaluate_replay hb' f (fun q hq => valBound_grow (hg f hit q hq) sz) vs (listBound_grow hv sz)

private abbrev Entry := (Table × TableEvaluations) × Nat

theorem tableTerminal_replay {s : Builder} (hs : Allocated s) (fs : FormGrid) (weights : Array Val)
    (cp fp : List Val) (rs : List TableEvaluations) (hg : GridBound fs s) (hw : ListBound weights.toList s)
    (hc : ListBound cp s) (hf : ListBound fp s) (hr : ∀ r ∈ rs, ListBound r.2 s)
    (nrows : rs.length=tables.length) (grid : fs.toList.map Array.size=List.replicate tables.length fp.length)
    (nc : (tables.map Table.nConstraints).sum≤cp.length) :
    Replay s (tableTerminalCells fs weights cp fp rs) (fun a b => ValBound a.2 b) := by
  let entries := (tables.zip rs).zipIdx
  let arity (z : Entry) := z.1.1.nConstraints
  let step := fun (p : Nat × Val) (z : Entry) => tableTermCells cp fp z.1.1 fs[z.2]! weights[z.2]! z.1.2.2 p
  have go (xs : List Entry) (subset : ∀ x ∈ xs, x∈entries) (p : Nat × Val) {b : Builder} (hb : Allocated b)
      (sb : s.values.size≤b.values.size) (hp : ValBound p.2 b) (room : p.1+(xs.map arity).sum≤cp.length) :
      Replay b (xs.foldlM step p) (fun a d => ValBound a.2 d) := by
    induction xs generalizing b p with
    | nil => exact Replay.pure hb hp
    | cons x xs ih =>
      obtain ⟨⟨t,pt,vs⟩,i⟩ := x
      have hit := subset _ (.head _)
      have row := List.fst_mem_of_mem_zipIdx hit
      have it : i<tables.length := by simpa [nrows] using List.snd_lt_of_mem_zipIdx hit
      have nfs : fs.size=tables.length := by simpa using congrArg List.length grid
      have width : fs[i]!.size=fp.length := by
        have eq := congrArg (fun zs : List Nat => zs[i]!) grid
        simpa [getElem!_pos, it,show i<fs.size by omega] using eq
      simp only [List.map_cons,List.sum_cons,arity] at room
      apply (tableTerm_replay hb cp fp t fs[i]! weights[i]! vs p (listBound_grow hc sb) (listBound_grow hf sb)
        (fun f h q hq => valBound_grow (gridBound_row hg i f h q hq) sb)
        (by simpa only [Array.getElem!_toList] using valBound_grow (listBound_index hw i) sb)
        (listBound_grow (hr _ (List.of_mem_zip row).2) sb) hp (List.of_mem_zip row).1 (by omega) width).bind
      intro a d hd bd ha
      exact ih (fun z h => subset z (.tail _ h)) a hd (sb.trans bd.size) ha.1 (by dsimp only [arity]; omega)
  have ids : (entries.map (fun z => z.1.1))=tables := by
    change (tables.zip rs).zipIdx.map (Prod.fst ∘ Prod.fst)=_
    rw [← List.map_map,List.zipIdx_map_fst,List.map_fst_zip nrows.ge]
  have counts : entries.map arity=tables.map Table.nConstraints := by
    simpa only [List.map_map,Function.comp_def,arity] using congrArg (List.map Table.nConstraints) ids
  exact go entries (fun _ h => h) (0,.constant 0) hs (by rfl) (fun _ e => by cases e) (by simpa [counts] using nc)

end VerifierCircuit.Proof
