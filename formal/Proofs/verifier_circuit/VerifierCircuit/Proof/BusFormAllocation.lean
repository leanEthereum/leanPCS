module

public import VerifierCircuit.Proof.BusTableAllocation
import Std.Data.TreeMap.Lemmas
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem FormBound.grow {s b : Builder} {f : SymForm} (h : FormBound f s) (le : s.values.size ≤ b.values.size) :
    FormBound f b := fun p hm => valBound_grow (h p hm) le

theorem GridBound.grow {s b : Builder} {fs : FormGrid} (h : GridBound fs s) (le : s.values.size ≤ b.values.size) :
    GridBound fs b := fun row hr f hf => (h row hr f hf).grow le

/-- Inserting a bounded coefficient preserves the form bound. -/
theorem insert_bound {s : Builder} {f : SymForm} (hf : FormBound f s) (m : List Nat) (v : Val)
    (hv : ValBound v s) : FormBound (f.insert m v) s := by
  intro p hp
  have perm := Std.TreeMap.toList_insert_perm (t := f) (k := m) (v := v)
  have hm := perm.mem_iff.mp hp
  rcases List.mem_cons.mp hm with rfl | rest
  · exact hv
  · exact hf _ (List.mem_of_mem_filter rest)

private theorem coeff_bound {s : Builder} {f : SymForm} (hf : FormBound f s) (m : List Nat) :
    ValBound (f.getD m (.constant 0)) s := by
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases eq : f[m]? with
  | none => intro _ e; cases e
  | some v => exact hf (m,v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq)

/-- Adding bounded terms preserves the form bound. -/
theorem ReplayRules.addTerms {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (f : SymForm) (hf : FormBound f s)
    (terms : List (List Nat × Val)) (ht : ∀ p ∈ terms, ValBound p.2 s) (k : Val) (hk : ValBound k s) :
    r.run s (f.addTerms terms k) FormBound := by
  unfold SymForm.addTerms
  apply r.listFold terms f hs hf
  rintro ⟨m,c⟩ hm b hb sb g hg
  apply r.bind (r.mul hb k c (valBound_grow hk sb) (valBound_grow (ht _ hm) sb))
  intro d u hu bu hd
  apply r.bind (r.add hu (g.getD m (.constant 0)) d ((coeff_bound hg m).lift bu) hd)
  intro v q hq uq hv
  exact r.pure hq (insert_bound (hg.grow (bu.size.trans uq.size)) m v hv)

theorem addTerms_replay {s : Builder} (hs : Allocated s) (f : SymForm) (hf : FormBound f s)
    (terms : List (List Nat × Val)) (ht : ∀ p ∈ terms, ValBound p.2 s) (k : Val) (hk : ValBound k s) :
    Replay s (f.addTerms terms k) FormBound :=
  allocationRules.addTerms hs f hf terms ht k hk

theorem blockForm_replay {s : Builder} (hs : Allocated s) (block : LeanVM.Protocol.Verifier.BusBlock) (ws : List Val)
    (shift : Val) (hw : ListBound ws s) (hb : ValBound shift s) : Replay s
    (blockFormCells block ws shift) FormBound := by
  let step := fun (f : SymForm) (p : LeanVM.Protocol.Verifier.Form × Nat) =>
    f.addTerms ((p.1.terms.mergeSort (fun a b => compare a.1 b.1 != .gt)).map fun (m,c) => (m,Val.constant c)) ws[p.2]!
  let init : SymForm := ({} : SymForm).insert [] shift
  have loop := forIn_fold (m := Build) step block.coordinates.zipIdx init
  simp only [step,init] at loop
  simp only [blockFormCells,loop,bind_pure]
  apply Replay.listFold _ init hs (insert_bound (by intro p hp; contradiction) [] shift hb)
  intro p _ b hb sb f hf
  apply addTerms_replay hb f hf _ _ _ (valBound_grow (listBound_index hw p.2) sb)
  intro q hq
  obtain ⟨⟨m,c⟩,_,rfl⟩ := List.mem_map.mp hq
  intro _ e; cases e

/-- Updating one grid entry with a bounded form preserves the grid bound. -/
theorem update_grid_bound {s : Builder} {fs : FormGrid} (hf : GridBound fs s) (i j : Nat)
    (f : SymForm) (val : FormBound f s) : GridBound (fs.modify i (·.set! j f)) s := by
  intro row hm
  simp only [Array.toList_modify,List.modify_eq_set] at hm
  rcases List.mem_or_eq_of_mem_set hm with old | rfl
  · exact hf row old
  · intro g h
    rw [Array.toList_set!] at h
    rcases List.mem_or_eq_of_mem_set h with hg | rfl
    · cases he : fs.toList[i]? with
      | none =>
        rw [he] at hg
        change g ∈ ([] : List SymForm) at hg
        cases hg
      | some r => exact hf r (List.mem_of_getElem? he) g (by simpa only [he,Option.getD_some] using hg)
    · exact val

/-- A row of bounded forms also bounds its entries read with the default. -/
theorem defaultFormBound {s : Builder} {row : Array SymForm} (hf : FormRowBound row s) (i : Nat) :
    FormBound row[i]! s := by
  by_cases hi : i < row.size
  · rw [getElem!_pos row i hi]; exact hf _ (by simp)
  · rw [getElem!_neg row i hi]; intro p hp; contradiction

def SideBound (p : FormGrid × Val) (s : Builder) := GridBound p.1 s ∧ ValBound p.2 s

theorem sideBlock_replay {s : Builder} (hs : Allocated s) (ws pads : List Val) (shift : Val) (side : Nat)
    (p : FormGrid × Val) (selector : Val) (block : LeanVM.Protocol.Verifier.BusBlock) (hw : ListBound ws s)
    (hpad : ListBound pads s) (hb : ValBound shift s) (hsel : ValBound selector s) (hp : SideBound p s) :
    Replay s (sideBlock ws pads shift side p (selector,block)) SideBound := by
  let i := block.owner
  apply (blockForm_replay hs block ws shift hw hb).bind
  intro f b hB sb hf
  let g := p.1[i]![side]!
  have hg := (defaultFormBound (gridBound_row hp.1 i) side).grow sb.size
  apply (addTerms_replay hB g hg f.toList hf selector (hsel.lift sb)).bind
  intro v d hd bd hv
  let fs := p.1.modify i (·.set! side v)
  have grid : GridBound fs d := update_grid_bound (hp.1.grow (sb.size.trans bd.size)) i side v hv
  apply (mul_replay hd selector pads[i]! ((hsel.lift sb).lift bd) (((listBound_index hpad i).lift sb).lift bd)).bind
  intro sel e he de hse
  let row := LeanVM.Protocol.Verifier.tables[i]!.padding.map Val.constant
  apply (form_evaluate_replay he f (hf.grow (bd.size.trans de.size)) row (by
    intro x hm; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm; intro _ h; cases h)).bind
  intro value q hq eq hval
  apply (add_replay hq value (.constant 1) hval (fun _ e => by cases e)).bind
  intro inc z hz qz hi
  apply (mul_replay hz sel inc ((hse.lift eq).lift qz) hi).bind
  intro term j hj zj hterm
  let dj := ((de.size.trans eq.size).trans qz.size).trans zj.size
  apply (add_replay hj p.2 term (valBound_grow hp.2 ((sb.size.trans bd.size).trans dj)) hterm).bind
  intro pad k hk jk hpa
  exact Replay.pure (P := SideBound) (x := (fs,pad)) hk ⟨grid.grow (dj.trans jk.size),hpa⟩

theorem sideTerms_replay {s : Builder} (hs : Allocated s) (blocks : List LeanVM.Protocol.Verifier.BusBlock)
    (ts ws pads : List Val) (shift : Val) (side : Nat) (fs : FormGrid) (hg : GridBound fs s)
    (ht : ListBound ts s) (hw : ListBound ws s) (hp : ListBound pads s) (hb : ValBound shift s) :
    Replay s (sideTerms blocks ts ws pads shift side fs) SideBound := by
  unfold sideTerms
  apply Replay.listFold _ (fs,.constant 0) (P := SideBound) hs ⟨hg,fun _ e => by cases e⟩
  rintro ⟨v,block⟩ hm b hB sb p hk
  exact sideBlock_replay hB ws pads shift side p v block (listBound_grow hw sb) (listBound_grow hp sb)
    (valBound_grow hb sb) (valBound_grow (ht v (List.of_mem_zip hm).1) sb) hk

end VerifierCircuit.Proof
