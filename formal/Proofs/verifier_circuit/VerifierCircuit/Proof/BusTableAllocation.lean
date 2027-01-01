module

public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.BusTableTerminal

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Table tables)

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

set_option warningAsError false in
theorem tableTerminal_partial {s : Builder} (hs : Allocated s) (fs : FormGrid) (weights : Array Val)
    (fp : List Val) (rs : List TableEvaluations) (hg : GridBound fs s) (hw : ListBound weights.toList s)
    (hf : ListBound fp s) (hr : ∀ r ∈ rs, ListBound r.2 s) :
    PartialReplay s (tableTerminalCells fs weights fp rs) ValBound := by sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
