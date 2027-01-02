module

public import VerifierCircuit.Proof.BusBalanceStock

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private theorem rowWidths_update (a : FormGrid) (i j : Nat) (f : SymForm) :
    (a.modify i (·.set! j f)).toList.map Array.size=a.toList.map Array.size := by
  simp only [Array.toList_modify]
  induction a.toList generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => simp
    | succ i => simp only [List.modify_succ_cons,List.map_cons,ih]

private theorem block_size (ws pads : List Val) (shift : Val) (i : Nat) (p : FormGrid × Val)
    (q : Val × LeanVM.Protocol.Verifier.BusBlock) : BuildReturns (sideBlock ws pads shift i p q)
    (fun a => a.1.toList.map Array.size = p.1.toList.map Array.size) := by
  rcases q with ⟨v,b⟩
  unfold sideBlock
  iterate 7 (apply BuildReturns.skip; intro y)
  apply BuildReturns.pure
  exact rowWidths_update ..

theorem terms_size (blocks : List LeanVM.Protocol.Verifier.BusBlock) (ts ws pads : List Val) (shift : Val) (i : Nat)
    (g : FormGrid) : BuildReturns (sideTerms blocks ts ws pads shift i g)
    (fun a => a.1.toList.map Array.size = g.toList.map Array.size) := by
  suffices ∀ (xs : List (Val × LeanVM.Protocol.Verifier.BusBlock)) (q : FormGrid × Val),
    BuildReturns (xs.foldlM (sideBlock ws pads shift i) q) (fun a =>
        a.1.toList.map Array.size = q.1.toList.map Array.size) from this (ts.zip blocks) (g,.constant 0)
  intro xs
  induction xs with
  | nil => intro q; exact BuildReturns.pure rfl
  | cons x xs ih =>
    intro q
    apply (block_size ws pads shift i q x).bind
    intro p hp
    constructor
    intro s y b he
    exact ((ih p).run he).trans hp

end VerifierCircuit.Proof
