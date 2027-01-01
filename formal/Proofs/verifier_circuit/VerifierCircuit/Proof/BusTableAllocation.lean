module

public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.BusTableTerminal

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Table tables)

def SizedWeights (n : Nat) (a : Array Val) (b : Builder) := ListBound a.toList b ∧ a.size = n

def GridBound (fs : FormGrid) (s : Builder) := ∀ row ∈ fs.toList, FormRowBound row s

theorem gridBound_row {s : Builder} {fs : FormGrid} (hf : GridBound fs s) (i : Nat) : FormRowBound fs[i]! s := by
  by_cases hi : i < fs.size
  · rw [getElem!_pos fs i hi]
    exact hf _ (by simp)
  · rw [getElem!_neg fs i hi]
    intro f hm; contradiction

theorem PartialReplay.listFold {α β : Type} (xs : List α) (a : β) {f : β → α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (ha : P a s)
    (step : ∀ x ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → ∀ y, P y b → PartialReplay b (f y x) P) :
    PartialReplay s (xs.foldlM f a) P := by
  induction xs generalizing s a with
  | nil => exact (Replay.pure hs ha).partial
  | cons x xs ih =>
    apply (step x (by simp) s hs (by rfl) a ha).bind
    intro y b hb sb hy
    exact ih y hb hy (fun z hz c hc bc => step z (by simp [hz]) c hc (sb.size.trans bc))

theorem tableTerminal_partial {s : Builder} (hs : Allocated s) (fs : FormGrid) (weights : Array Val)
    (cp fp : List Val) (rs : List TableEvaluations) (hg : GridBound fs s) (hw : ListBound weights.toList s)
    (hc : ListBound cp s) (hf : ListBound fp s) (hr : ∀ r ∈ rs, ListBound r.2 s) :
    PartialReplay s (tableTerminalCells fs weights cp fp rs) (fun a b => ValBound a.2 b) := by
  unfold tableTerminalCells
  apply PartialReplay.listFold _ (0,Val.constant 0) (P := fun (p : Nat × Val) b => ValBound p.2 b) hs (fun _ e =>
      by cases e)
  rintro ⟨⟨t,pt,vs⟩,i⟩ hit b hb sb p hp
  have row := List.fst_mem_of_mem_zipIdx hit
  have bounded : ListBound vs b := listBound_grow (hr (pt,vs) (List.of_mem_zip row).2) sb
  apply tableTerm_partial hb cp fp t fs[i]! weights[i]! vs p (listBound_grow hc sb) (listBound_grow hf
      sb) _ _ bounded hp
  · exact fun f h p hp => valBound_grow (gridBound_row hg i f h p hp) sb
  · simpa only [Array.getElem!_toList] using valBound_grow (listBound_index hw i) sb

end VerifierCircuit.Proof
