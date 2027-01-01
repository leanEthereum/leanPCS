module

public import VerifierCircuit.Proof.BusBalanceStock

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private structure Post {α : Type} (f : Build α) (p : α → Prop) : Prop where
  holds : ∀ {s a b}, f.run s = some (a,b) → p a

private theorem Post.bind {α β : Type} {f : Build α} {g : α → Build β} {P : α → Prop} {Q : β → Prop}
    (h : Post f P) (tail : ∀ a, P a → Post (g a) Q) : Post (f >>= g) Q := by
  constructor
  intro s out b run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨v,d⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  exact (tail v (h.holds left)).holds right

private theorem skipBuild {α β : Type} {f : Build α} {g : α → Build β} {Q : β → Prop}
    (tail : ∀ a, Post (g a) Q) : Post (f >>= g) Q :=
  Post.bind (P := fun _ => True) ⟨fun _ => trivial⟩ (fun a _ => tail a)

private theorem ret {α : Type} {x : α} {P : α → Prop} (h : P x) : Post (pure x) P := by
  constructor
  intro s a b he
  change some (x,s) = some (a,b) at he
  cases he; exact h

private theorem rowWidths_update (a : FormGrid) (i j : Nat) (f : SymForm) :
    (a.modify i (·.set! j f)).toList.map Array.size=a.toList.map Array.size := by
  simp only [Array.toList_modify]
  induction a.toList generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => simp
    | succ i => simp only [List.modify_succ_cons,List.map_cons,ih]

private theorem block_size (ws pads : List Val) (shift : Val) (i : Nat) (p : FormGrid × Val)
    (q : Val × Spec.Verifier.BusBlock) : Post (sideBlock ws pads shift i p q)
    (fun a => a.1.toList.map Array.size = p.1.toList.map Array.size) := by
  rcases q with ⟨v,b⟩
  unfold sideBlock
  iterate 7 (apply skipBuild; intro y)
  apply ret
  exact rowWidths_update ..

private theorem terms_size (blocks : List Spec.Verifier.BusBlock) (ts ws pads : List Val) (shift : Val) (i : Nat)
    (g : FormGrid) : Post (sideTerms blocks ts ws pads shift i g)
    (fun a => a.1.toList.map Array.size = g.toList.map Array.size) := by
  suffices ∀ (xs : List (Val × Spec.Verifier.BusBlock)) (q : FormGrid × Val),
    Post (xs.foldlM (sideBlock ws pads shift i) q) (fun a =>
        a.1.toList.map Array.size = q.1.toList.map Array.size) from this (ts.zip blocks) (g,.constant 0)
  intro xs
  induction xs with
  | nil => intro q; exact ret rfl
  | cons x xs ih =>
    intro q
    apply (block_size ws pads shift i q x).bind
    intro p hp
    constructor
    intro s y b he
    exact ((ih p).holds he).trans hp

end VerifierCircuit.Proof
