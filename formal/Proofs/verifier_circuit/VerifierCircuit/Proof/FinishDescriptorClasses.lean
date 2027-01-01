module

public import VerifierCircuit.Proof.ComposePinsQuiet
import VerifierCircuit.Proof.FinishPermutation
import VerifierCircuit.Proof.FinishBooleanWires
public import VerifierCircuit.Proof.FinishTraceChecks

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A pin, public port, permutation or shuffle references an allocated member of this copy class. -/
def CoveredClass (b : Builder) (j : Word) : Prop :=
  j < b.parent.size ∧ ∃ k, k < b.parent.size ∧ CoveredWord b k ∧ root b.parent k = root b.parent j

/-- A fresh serializer input can be kept isolated or joined into a class with a permanent address. -/
def DescriptorClass (b : Builder) (j : Word) : Prop := Pins.Alone b j ∨ CoveredClass b j

theorem CoveredClass.address {b : Builder} (forest : ForestReady b) {j : Word} (h : CoveredClass b j) :
    Addressable b j := by
  obtain ⟨_,k,hk,cover,eq⟩ := h
  have addr := address_of_covered_bound forest (forest.allocated.size ▸ hk) cover
  simpa only [Addressable,eq] using addr.2

theorem RecordingGrowth.sameRoot {s t : Builder} (g : RecordingGrowth s t) {x y : Word}
    (hx : x < s.parent.size) (hy : y < s.parent.size) (same : root s.parent x = root s.parent y) :
    root t.parent x = root t.parent y := by
  apply copies_eq_root
  intro w copies
  have old := g.copies w copies
  exact (copies_root old x hx).symm.trans ((congrArg w same).trans (copies_root old y hy))

theorem CoveredClass.grow {s t : Builder} {j : Word} (a : CoveredClass s j) (hs : ForestReady s)
    (g : RecordingGrowth s t) : CoveredClass t j := by
  obtain ⟨hj,k,hk,source,eq⟩ := a
  have size : s.parent.size ≤ t.parent.size := hs.allocated.size ▸ (g.forest hs).allocated.size ▸ g.size
  exact ⟨hj.trans_le size,k,hk.trans_le size,g.covered source,g.sameRoot hk hj eq⟩

theorem DescriptorClass.quiet {s t : Builder} {j : Word} (a : DescriptorClass s j) (hs : ForestReady s)
    (g : RecordingGrowth s t) (q : Pins.Quiet s t) : DescriptorClass t j :=
  a.elim (fun alone => .inl (alone.quiet q)) (fun covered => .inr (covered.grow hs g))

/-- An equality whose right side is in a covered class preserves every descriptor, including one that it joins. -/
theorem DescriptorClass.joinCovered {s t : Builder} {j x y : Word} (a : DescriptorClass s j) (hs : ForestReady s)
    (cover : CoveredClass s y) (run : (join x y).run s = some ((),t)) : DescriptorClass t j := by
  have g : RecordingGrowth s t := growthInvariant.join run
  have after := cover.grow hs g
  rcases a with alone | grounded
  · by_cases ex : x = j
    · right
      have xy : root t.parent x = root t.parent y := by
        apply copies_eq_root; intro w cp; exact ((join_iff w (ex ▸ alone.bound) cover.1 run).mp cp).2
      obtain ⟨_,k,hk,hit,eq⟩ := after
      have size := join_size run
      exact ⟨size ▸ alone.bound,k,hk,hit,eq.trans (ex ▸ xy.symm)⟩
    · by_cases ey : y = j
      · exact .inr (ey ▸ after)
      · exact .inl (alone.join ex ey run)
  · exact .inr (grounded.grow hs g)

def joins (ps : List (Word × Word)) : Build Unit := do
  for (x,y) in ps do join x y

private theorem joinedList (ps : List (Word × Word)) {s t : Builder} {j : Word} (a : DescriptorClass s j)
    (hs : ForestReady s) (data : ∀ p ∈ ps, CoveredClass s p.2)
    (run : (joins ps).run s = some ((),t)) : DescriptorClass t j := by
  induction ps generalizing s with
  | nil => cases run; exact a
  | cons p ps ih =>
    have step : joins (p::ps) = (join p.1 p.2 >>= fun _ => joins ps) := by
      cases p; simp [joins]
    rw [step] at run
    rw [StateT.run_bind] at run
    obtain ⟨⟨⟨⟩,b⟩,one,tail⟩ := Option.bind_eq_some_iff.mp run
    have cover := data p (by simp)
    have g : RecordingGrowth s b := growthInvariant.join one
    exact ih (a.joinCovered hs cover one) (g.forest hs)
      (fun x h => (data x (.tail _ h)).grow hs g) tail

/-- Assertions against a field constant can merge a data input only into a class with an address. -/
theorem assertConstant_descriptor {s t : Builder} {j : Word} (a : DescriptorClass s j) (hs : ForestReady s)
    (v : Val) (k : E) (run : (v.assertEq (.constant k)).run s = some ((),t)) : DescriptorClass t j := by
  rcases v with ⟨cells,off⟩
  cases cells with
  | none =>
    by_cases h : off+k=0
    · simp [Val.assertEq,Val.constant,h] at run; subst t; exact a
    · simp [Val.assertEq,Val.constant,h,StateT.run_failure,Option.failure_eq_none] at run
  | some x =>
    change (((words (off+k)).mapM Word.constant).run s).bind _ = _ at run
    obtain ⟨⟨rhs,b⟩,constants,tail⟩ := Option.bind_eq_some_iff.mp run
    have g : RecordingGrowth s b := (KeepsPorts.eq (inv := growthInvariant)
      (show @KeepsPorts growthInvariant _ _ from keepPorts_vec (inv := growthInvariant) _
          (KeepsPorts.constant (inv := growthInvariant))) constants)
    have q := (Pins.Quietly.vector _ (fun v => Pins.Word.constant_quiet v)) constants hs.allocated.size
    have h := a.quiet hs g q
    apply joinedList (x.toList.zip rhs.toList) h (g.forest hs) ?_ tail
    intro p mem
    have right := (List.of_mem_zip mem).2
    obtain ⟨k,cache⟩ := (cache_vector _ constants).2 _ right
    have hb := (g.forest hs).allocated
    have hr : p.2 < b.parent.size := hb.size ▸ (hb.pin _ _ cache).1
    exact ⟨hr,p.2,hr,.inr ⟨_,cache⟩,rfl⟩

end VerifierCircuit.Proof
