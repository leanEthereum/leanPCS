module

public import VerifierCircuit.Proof.KeccakRows
public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.WalkRoundAllocation

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr

def WeightBound (qs : Weights) (s : Builder) : Prop := match qs with
  | .dense ws => ListBound ws s
  | .transposed ls p zs => ListBound ls s ∧ ListBound p s ∧ ListBound zs s

def ClaimBound (c : Claim) (s : Builder) : Prop :=
  ValBound c.value s ∧ ListBound c.mu s ∧ ListBound c.point s ∧ WeightBound c.weights s

theorem WeightBound.grow {ws : Weights} {s b : Builder} (h : WeightBound ws s)
    (e : s.values.size ≤ b.values.size) : WeightBound ws b := by
  cases ws with
  | dense => exact listBound_grow h e
  | transposed => exact ⟨listBound_grow h.1 e,listBound_grow h.2.1 e,listBound_grow h.2.2 e⟩

theorem ClaimBound.grow {c : Claim} {s b : Builder} (h : ClaimBound c s)
    (e : s.values.size ≤ b.values.size) : ClaimBound c b :=
  ⟨valBound_grow h.1 e,listBound_grow h.2.1 e,listBound_grow h.2.2.1 e,h.2.2.2.grow e⟩

def ShiftBound (ts : List (Val × Nat)) (s : Builder) := ∀ p ∈ ts, ValBound p.1 s

private theorem shiftStep_replay {s : Builder} (hs : Allocated s) (ls sc cols : List Val)
    (a : Array (Val × Nat)) (l : Nat) (hl : ListBound ls s) (hc : ListBound sc s) (hcol : ListBound cols s)
    (ha : ShiftBound a.toList s) : Replay s (shiftStep ls sc cols a l) (fun b t => ShiftBound b.toList t) := by
  let lane := ls[Spec.Keccak.keccakPi l]!
  have hLane := listBound_index hl (Spec.Keccak.keccakPi l)
  apply (add_replay hs sc[l]! cols[(l+4)%5]! (listBound_index hc _) (listBound_index hcol _)).bind
  intro x b hb sb hx
  apply (mul_replay hb lane x (hLane.lift sb) hx).bind
  intro y c hC bc hy
  let size := sb.size.trans bc.size
  apply (mul_replay hC lane cols[(l+1)%5]! (valBound_grow hLane size)
      (valBound_grow (listBound_index hcol _) size)).bind
  intro z d hd cd hz
  apply Replay.pure hd
  intro p hp
  simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hp
  rcases hp with (hp | rfl) | rfl
  · exact valBound_grow (ha p hp) (size.trans cd.size)
  · exact hy.lift cd
  · exact hz

theorem shifts_replay {s : Builder} (hs : Allocated s) (ls sc : List Val) (hl : ListBound ls s) (hc : ListBound sc s) :
    Replay s (shifts ls sc) ShiftBound := by
  rw [shifts_grouped]
  have col (x : Nat) (b : Builder) (hb : Allocated b) (sz : s.values.size ≤ b.values.size) :
      Replay b (sum ((List.range 5).map fun y => sc[x+5*y]!)) ValBound := by
    apply sum_replay hb
    intro v hv
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    exact valBound_grow (listBound_index hc _) sz
  apply (Replay.listMap (List.range 5) hs (fun h e => h.lift e) (fun x _ => col x)).bind
  intro cs b hb sb hcs
  apply (Replay.listFold _ #[] (P := fun a t => ShiftBound a.toList t) hb (by intro x h; contradiction) ?_).bind
  · intro a d hd _ ha; exact Replay.pure hd ha
  · intro l _ d hd bd a ha
    exact shiftStep_replay hd ls sc cs a l (listBound_grow hl (sb.size.trans bd))
      (listBound_grow hc (sb.size.trans bd)) (listBound_grow hcs bd) ha

theorem sumProducts_replay {α : Type} {s : Builder} (hs : Allocated s) (xs : List α) (f g : α → Val)
    (hf : ∀ x ∈ xs, ValBound (f x) s) (hg : ∀ x ∈ xs, ValBound (g x) s) :
    Replay s (xs.foldlM (fun a x => do a.add (← (f x).mul (g x))) (.constant 0)) ValBound := by
  apply Replay.listFold _ _ hs (fun _ e => by cases e)
  intro x hx b hb sb a ha
  apply (mul_replay hb (f x) (g x) (valBound_grow (hf x hx) sb) (valBound_grow (hg x hx) sb)).bind
  intro y d hd bd hy
  exact add_replay hd a y (ha.lift bd) hy

theorem weightsRow_replay {s : Builder} (hs : Allocated s) (ws : Weights) (scale : List Val)
    (hw : WeightBound ws s) (hc : ListBound scale s) : Replay s (ws.row scale) ListBound := by
  cases ws with
  | dense xs =>
    apply Replay.listMap (List.range 64) hs (fun h e => h.lift e)
    intro k _ b hb sb
    apply sumProducts_replay hb _ Prod.fst (fun p => xs.toArray[64*p.2+k]!)
    · intro p hp; exact valBound_grow (hc _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hp))) sb
    · intro p _; simpa only [List.getElem!_toArray] using valBound_grow (listBound_index hw (64*p.2+k)) sb
  | transposed ls p zs =>
    apply (shifts_replay hs ls scale hw.1 hc).bind
    intro ts b hb sb ht
    apply Replay.listMap (List.range 64) hb (fun h e => h.lift e)
    intro k _ d hd bd
    exact sumProducts_replay hd ts Prod.fst (fun q => zs[(k+q.2)%64]!)
      (fun q hq => valBound_grow (ht q hq) bd)
      (fun q _ => valBound_grow (listBound_index hw.2.2 _) (sb.size.trans bd))

end VerifierCircuit.Proof
