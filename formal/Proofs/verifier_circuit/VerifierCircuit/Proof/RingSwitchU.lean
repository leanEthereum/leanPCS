module

public import VerifierCircuit.Proof.RingSwitchUWindow
public import VerifierCircuit.Proof.KeccakUPad
public import VerifierCircuit.Proof.WalkMaskBus

/-! # The ring switch at a height that is data

`Universal.ringSwitch` is the present walk whose weight reads the stack point through the q_keccak window
(`ringSwitchU_eq`). At a Keccak point with zeros from the height `k` of the class, the weight at each stack point of at
least as many coordinates is the stock weight at the stock point (`ringSwitchU_stock`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

/-- The present walk, with the weight read through the window. -/
theorem ringSwitchU_eq (pt s : List Val) (height : OneHot) :
    Universal.ringSwitch pt s height = (do
      let q ← ringSwitch pt s
      return (q.1, fun x => do q.2 (← window x height (pt.length - height.high)))) := by
  simp [Universal.ringSwitch, ringSwitch]

/-- The target reads as the stock target, and the weight at each point of at least `length` coordinates reads as the
stock weight. -/
def RingReadsFrom (w : Word → UInt64) (length : Nat) (v : Val × Weight) (b : E × (List E → E)) :=
  eval w v.1 = b.1 ∧ ∀ xs, length ≤ xs.length → Reads w (v.2 xs) (fun a => eval w a = b.2 (xs.map (eval w)))

private theorem zip_take {α β : Type} (r : List α) (xs : List β) : r.zip (xs.take r.length) = r.zip xs := by
  induction r generalizing xs with
  | nil => rfl
  | cons a r ih => cases xs <;> simp [ih]

/-- The ring weight reads only the first `r.length` coordinates of the point. -/
theorem ringWeight_take (r x cs : List E) :
    LeanVM.Protocol.Verifier.ringWeight r (x.take r.length) cs = LeanVM.Protocol.Verifier.ringWeight r x cs := by
  unfold LeanVM.Protocol.Verifier.ringWeight
  suffices ∀ (acc : E × List E), acc.2.length = r.length → (cs.foldl (fun (acc : E × List E) c ↦
      (acc.1 + ((acc.2.zip (x.take r.length)).foldl (fun product (value, challenge) ↦ product * (1 + value + challenge))
        c), acc.2.map fun value ↦ value * value)) acc) = (cs.foldl (fun (acc : E × List E) c ↦
      (acc.1 + ((acc.2.zip x).foldl (fun product (value, challenge) ↦ product * (1 + value + challenge)) c),
        acc.2.map fun value ↦ value * value)) acc) from congrArg Prod.fst (this (0, r) rfl)
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro acc len
    have head : acc.2.zip (x.take r.length) = acc.2.zip x := by rw [← len]; exact zip_take _ _
    simp only [List.foldl_cons, head]
    exact ih _ (by simp [len])

/-- The stock weight at the stock point `p` is the weight at `p` with zeros from `k`, read through the window. -/
theorem ringWeight_window (p x cs : List E) (k d : Nat) (fit : k ≤ p.length) (fits : k ≤ x.length) :
    LeanVM.Protocol.Verifier.ringWeight (insertZeros k d p) (x.take k ++ List.replicate d 0 ++ (x.drop k).take
                                                              (p.length - k))
      cs = LeanVM.Protocol.Verifier.ringWeight p x cs := by
  have len : (p.take k).length = k := by simp [fit]
  have rearranged := ringWeight_rearranged (p.take k) (p.drop k) x cs d (p.length - k) (by rw [len]; exact fits)
  rw [len, List.take_append_drop, Nat.add_sub_cancel' fit] at rearranged
  rw [insertZeros, rearranged, ringWeight_take]

/-- At a Keccak point that reads as the stock point `p` with zeros from the height `k` of the class, the target
reads as the stock target and the weight at each stack point of at least as many coordinates reads as the stock
weight. -/
theorem ringSwitchU_stock (w : Word → UInt64) (h : BaseWords w) (pt s : List Val) (height : OneHot) (p : List E)
    (k : Nat) (onehot : OneHotAt w height k) (point : pt.map (eval w) = insertZeros k (height.high - k) p)
    (fit : k ≤ p.length) :
    WalkRel w (Universal.ringSwitch pt s height) (LeanVM.Protocol.Verifier.ringSwitch p (s.map (eval w)))
      (RingReadsFrom w pt.length) := by
  have len : pt.length = p.length + (height.high - k) := by
    rw [← List.length_map (f := eval w), point, insertZeros_length _ _ _ fit]
  have le := onehot.high
  apply (samples_stock w h 16).bindRel_of_run (P := fun xs => xs.length = 16)
  · intro t b xs u c run
    simpa using walkMapM_length (fun _ => Transcript.sample) (List.range 16) b t run
  intro xs xlen
  let f := xs.take 8
  let g := xs.drop 8
  have hf : f.length = LeanVM.Protocol.Verifier.ringMapWidth := by simp [f, xlen, LeanVM.Protocol.Verifier.ringMapWidth]
  let target := LeanVM.Protocol.Verifier.ringTarget (s.map (eval w)) (f.map (eval w)) (g.map (eval w))
  let weight := LeanVM.Protocol.Verifier.ringWeight p
  simp only [List.splitAt_eq, ← List.map_take, ← List.map_drop, LeanVM.Protocol.Verifier.ringMapWidth]
  change WalkRel w (do let cs ← liftM (ringCoefficients f g); let v ← liftM (ringTarget s f g)
                       pure (v, fun x => do ringWeight pt (← window x height (pt.length - height.high)) cs))
    (Pure.pure (target, fun x => weight x (LeanVM.Protocol.Verifier.ringCoefficients (f.map (eval w)) (g.map (eval
                                                                                                               w))))) _
  apply (WalkReads.lift (ringCoefficients_reads w h f g)).bindRel (k := fun cs => pure (target, fun x => weight x cs))
  intro cs
  apply (WalkReads.lift (ringTarget_reads w h s f g hf)).bindRel
    (k := fun v => pure (v, fun x => weight x (cs.map (eval w))))
  intro v
  refine WalkRel.ret ⟨rfl, fun x fits => (window_reads w h x height k _ onehot (by omega)).bind
    (fun y => ringWeight_reads w h pt y cs) fun y a hy ha => ?_⟩
  rw [ha, point, hy, show pt.length - height.high = p.length - k by omega]
  exact ringWeight_window p (x.map (eval w)) (cs.map (eval w)) k _ fit (by simp; omega)

/-- Each run returns the weight of the present walk at some coefficients, read through the window. -/
theorem ringSwitchU_weight (pt s : List Val) (height : OneHot) :
    WalkReturns (Universal.ringSwitch pt s height)
      (fun q => ∃ cs, q.2 = (fun x => do ringWeight pt (← window x height (pt.length - height.high)) cs)) := by
  unfold Universal.ringSwitch
  exact WalkReturns.skip _ fun _ => WalkReturns.skip _ fun cs => WalkReturns.skip _ fun _ => WalkReturns.pure ⟨cs, rfl⟩

end VerifierCircuit.Proof
