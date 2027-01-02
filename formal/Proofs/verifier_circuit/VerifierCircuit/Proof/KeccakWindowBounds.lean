module

public import VerifierCircuit.Proof.KeccakRowBounds
public import VerifierCircuit.Proof.BusTableAllocation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The window weights of bounded words are bounded and have the requested length. -/
theorem ReplayRules.weightsOf {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (windows : Nat → List LeanVM.Protocol.Verifier.Window)
    (ws : List Val) (hw : ListBound ws s) (n : Nat) :
    r.run s (weightsOf windows ws n) (fun ys b => ListBound ys b ∧ ys.length=n) := by
  let step := fun (v : Val) (win : LeanVM.Protocol.Verifier.Window) (a : Array Val) (z : Nat) => do
    let i := 64*win.slot+win.fromBit+z
    return a.set! i (← a[i]!.add (← v.mul (.constant (eOfNat (2^(win.toBit+z))))))
  let onWin := fun v (a : Array Val) (win : LeanVM.Protocol.Verifier.Window) => (List.range win.len).foldlM (step v
                                                                                                              win) a
  let onWord := fun (a : Array Val) (p : Val × Nat) => (windows p.2).foldlM (onWin p.1) a
  let init := Array.replicate n (Val.constant 0)
  have inner (v : Val) (win : LeanVM.Protocol.Verifier.Window) (a : Array Val) := forIn_fold (m :=
      Build) (step v win) (List.range win.len) a
  have middle (v : Val) (i : Nat) (a : Array Val) := forIn_fold (m := Build) (onWin v) (windows i) a
  have outer := forIn_fold (m := Build) onWord ws.zipIdx init
  simp only [step,bind_assoc,pure_bind] at inner
  simp only [onWin,step] at middle
  simp only [onWord,onWin,init,step] at outer
  simp only
      [KeccakGkr.weightsOf,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,← List.range_eq_range',inner,middle,outer]
  have hi : SizedWeights n init s := by
    refine ⟨?_,by simp [init]⟩
    intro v hv
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp (by simpa only [init,Array.toList_replicate] using hv)
    intro _ e; cases e
  apply r.bind (r.listFold (f := onWord) _ _ hs hi ?_)
  · intro a b hb _ ha
    exact r.pure hb ⟨ha.1,by simpa using ha.2⟩
  intro p hit b hb sb a ha
  have hp := hw p.1 (List.fst_mem_of_mem_zipIdx hit)
  apply r.listFold _ _ hb ha
  intro win _ d hd bd ys hy
  apply r.listFold _ _ hd hy
  intro z _ e he de arr hArr
  let i := 64*win.slot+win.fromBit+z
  have prev := listBound_index hArr.1 i
  rw [Array.getElem!_toList] at prev
  apply r.bind (r.mul he p.1 (.constant (eOfNat (2^(win.toBit+z)))) (valBound_grow hp ((sb.trans bd).trans de))
      (fun _ e => by cases e))
  intro v f hf ef hv
  apply r.bind (r.add hf arr[i]! v (prev.lift ef) hv)
  intro u g hg fg hu
  apply r.pure hg
  refine ⟨?_,by simpa using hArr.2⟩
  intro x hx
  rw [Array.toList_set!] at hx
  exact (List.mem_or_eq_of_mem_set hx).elim (fun h => ((hArr.1 x h).lift ef).lift fg) (fun e => e ▸ hu)

theorem weightsOf_replay {s : Builder} (hs : Allocated s) (windows : Nat → List LeanVM.Protocol.Verifier.Window)
    (ws : List Val) (hw : ListBound ws s) (n : Nat) :
    Replay s (weightsOf windows ws n) (fun ys b => ListBound ys b ∧ ys.length=n) :=
  allocationRules.weightsOf hs windows ws hw n

/-- A bounded vector of weights of the requested length, preserving the builder invariant. -/
theorem ReplayFor.weightsOf {I : Builder → Prop} [KeccakSteps I] {s : Builder} (hs : I s)
    (windows : Nat → List LeanVM.Protocol.Verifier.Window) (ws : List Val) (hw : ListBound ws s) (n : Nat) :
    ReplayFor I s (weightsOf windows ws n) (fun ys b => ListBound ys b ∧ ys.length=n) :=
  (KeccakSteps.rules (I := I)).weightsOf hs windows ws hw n

/-- The slot row is bounded when the claim and slots are bounded. -/
theorem ReplayFor.slotRowBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (n : Nat) (c : Claim) (first count : Nat) (slots : List Val)
    (hc : ClaimBound c s) (ht : ListBound slots s) : ReplayFor I s (slotRow n c first count slots) ListBound := by
  apply (KeccakSteps.kernel hs _ (fun x hx => hc.2.2.1 x (List.mem_of_mem_drop hx))).bind
  intro seg b hb sb hg
  apply (ReplayFor.listMap (List.range 25) hb (fun h e => h.lift e) (P := ValBound) ?_).bind
  · intro sc d hd bd hsc
    exact ReplayFor.weightsRow hd c.weights sc (hc.2.2.2.grow (sb.size.trans bd.size)) hsc
  intro l _ d hd bd
  exact ReplayFor.sumProducts hd _ (fun j => seg[j]!) (fun j => slots[25*(first+j)+l]!)
    (fun _ _ => valBound_grow (listBound_index hg _) bd)
    (fun _ _ => valBound_grow (listBound_index ht _) (sb.size.trans bd))

theorem slotRow_replay {s : Builder} (hs : Allocated s) (n : Nat) (c : Claim) (first count : Nat) (slots : List Val)
    (hc : ClaimBound c s) (ht : ListBound slots s) : Replay s (slotRow n c first count slots) ListBound :=
  ReplayFor.slotRowBound (I := Allocated) hs n c first count slots hc ht

end VerifierCircuit.Proof
