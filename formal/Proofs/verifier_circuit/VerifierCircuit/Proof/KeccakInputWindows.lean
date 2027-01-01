module

public import VerifierCircuit.Proof.KeccakWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def collapsed (n : Nat) (slots : List E) (a : Array E) (z : Nat) :=
  ∑ l ∈ range n, slots.getD l 0 * a.getD (64*l+z) 0

private theorem modified (a : Array E) (i p : Nat) (h : i < a.size) (d : E) :
    (a.modify i (· + d)).getD p 0 = a.getD p 0 + if p=i then d else 0 := by
  by_cases e : p=i
  · subst p
    simp [Array.modify,Array.modifyM,h,Array.getD_eq_getD_getElem?]
  · simp [Array.modify,Array.modifyM,h,Array.getD_eq_getD_getElem?,Ne.symm e,e]

private theorem modified_slice (n : Nat) (slots : List E) (a : Array E) (l z k : Nat) (d : E)
    (ha : a.size=64*n) (hl : l<n) (hz : z<64) (hk : k<64) :
    collapsed n slots (a.modify (64*l+z) (· + d)) k =
      collapsed n slots a k + if k=z then slots.getD l 0 * d else 0 := by
  have hi : 64*l+z < a.size := by omega
  simp only [collapsed,modified _ _ _ hi,mul_add,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  by_cases eq : k=z
  · subst k
    rw [ite_eq_left rfl,Finset.sum_eq_single l]
    · simp
    · intro j _ ne
      simp [ne]
    · simp [hl]
  · have all (j : Nat) : 64*j+k ≠ 64*l+z := by omega
    simp [all,eq]

private structure SliceRel (n : Nat) (slots : List E) (a b : Array E) : Prop where
  big : a.size=64*n
  small : b.size=64
  value : ∀ z<64, collapsed n slots a z = b.getD z 0

private theorem slice_zero (n : Nat) (slots : List E) : SliceRel n slots (Array.replicate (64*n) 0)
    (Array.replicate 64 0) := by
  refine ⟨by simp,by simp,?_⟩
  intro z hz
  have zero (k i : Nat) : (Array.replicate k (0 : E)).getD i 0 = 0 := by
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
    split <;> rfl
  simp only [collapsed,zero,mul_zero,Finset.sum_const_zero]

private theorem slice_add {n : Nat} {slots : List E} {a b : Array E} (h : SliceRel n slots a b)
    (x : E) (win : LeanVM.Protocol.Verifier.Window) (p : Nat) (hp : p<win.len) (fit : win.fromBit+win.len ≤ 64 ∧
                                                                                 win.slot<n) :
    SliceRel n slots (a.modify (64*win.slot+win.fromBit+p) (· + x * eOfNat (2^(win.toBit+p))))
      (b.modify (win.fromBit+p) (· + (x*slots.getD win.slot 0) * eOfNat (2^(win.toBit+p)))) := by
  refine ⟨by simpa using h.big,by simpa using h.small,?_⟩
  intro z hz
  have ix : win.fromBit+p<64 := by omega
  rw [Nat.add_assoc,modified_slice _ _ _ _ _ _ _ h.big fit.2 ix hz,modified _ _ _ (by rw [h.small]; exact ix),
      h.value z hz]
  split <;> ring

private theorem fold_rel {α β γ : Type} (xs : List α) (f : β → α → β) (g : γ → α → γ) (R : β → γ → Prop)
    (step : ∀ a b x, x ∈ xs → R a b → R (f a x) (g b x)) (a : β) (b : γ) (h : R a b) :
    R (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (fun a b y hy => step a b y (.tail _ hy)) _ _ (step a b x (.head _) h)

def sliceWindows (windows : Nat → List LeanVM.Protocol.Verifier.Window) (rho slots : List E) (count : Nat) :=
  ((List.range count).foldl (fun (acc : Array E) i => (windows i).foldl (fun a win =>
    let scale := rho.getD i 0 * slots.getD win.slot 0
    (List.range win.len).foldl (fun b z => b.modify (win.fromBit+z) (· + scale*eOfNat (2^(win.toBit+z)))) a) acc)
    (Array.replicate 64 0)).toList

theorem denseWindows_contract (windows : Nat → List LeanVM.Protocol.Verifier.Window) (rho slots : List E) (count n :
                                                                                                            Nat)
    (fits : ∀ i<count, ∀ win ∈ windows i, win.fromBit+win.len ≤ 64 ∧ win.slot<n) (sl : n ≤ slots.length) :
    rowValuesDense (denseWindows windows rho count (64*n)) slots = sliceWindows windows rho slots count := by
  let big := fun (a : Array E) i => (windows i).foldl (fun d win => (List.range win.len).foldl
    (fun d p => d.modify (64*win.slot+win.fromBit+p) (· + rho.getD i 0 * eOfNat (2^(win.toBit+p)))) d) a
  let small := fun (a : Array E) i => (windows i).foldl (fun (d : Array E) win => (List.range win.len).foldl
    (fun d p => d.modify (win.fromBit+p) (· + (rho.getD i 0 * slots.getD win.slot 0) * eOfNat (2^(win.toBit+p)))) d) a
  have step (a b : Array E) (i : Nat) (hi : i ∈ List.range count) (h : SliceRel n slots a b) :
      SliceRel n slots (big a i) (small b i) := by
    apply fold_rel (windows i) _ _ _ ?_ _ _ h
    intro d e win hit hde
    apply fold_rel (List.range win.len) _ _ _ ?_ _ _ hde
    intro f g p hp hfg
    exact slice_add hfg (rho.getD i 0) win p (List.mem_range.mp hp) (fits i (List.mem_range.mp hi) win hit)
  let a := (List.range count).foldl big (Array.replicate (64*n) 0)
  let b := (List.range count).foldl small (Array.replicate 64 0)
  have rel : SliceRel n slots a b := fold_rel _ big small _ step _ _ (slice_zero n slots)
  change rowValuesDense a.toList slots = b.toList
  apply List.ext_getElem (by simp [rowValuesDense,rel.small])
  intro z hz _
  have bound : z<64 := by simpa only [rowValuesDense,List.length_map,List.length_range] using hz
  have e := denseRow_getD a.toList slots n z (by simpa using rel.big) sl bound
  have atA (i : Nat) : a.toList.getD i 0 = a.getD i 0 := by
    simp [List.getD,Array.getD_eq_getD_getElem?]
  rw [List.getD_eq_getElem _ _ hz] at e
  simp only [atA] at e
  have bz : z < b.size := by rw [rel.small]; exact bound
  simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem bz,Option.getD_some,
      Array.getElem_toList] using e.trans (rel.value z bound)

theorem inputWindows_in_bounds : ∀ i < LeanVM.Protocol.Verifier.keccakInputWords, ∀ win ∈
    LeanVM.Protocol.Verifier.inputWordWindows i, win.fromBit + win.len ≤ 64 ∧ win.slot <
        2^LeanVM.Protocol.Verifier.qkeccakSlotBits := by decide +kernel

theorem inputSlices_stock (w : Word → UInt64) (h : BaseWords w) (words slots : List Val)
    (nw : words.length = LeanVM.Protocol.Verifier.keccakInputWords) (ns : 2^LeanVM.Protocol.Verifier.qkeccakSlotBits ≤
                                                                      slots.length) :
    Reads w (do let ws ← weightsOf LeanVM.Protocol.Verifier.inputWordWindows words
                 (64*2^LeanVM.Protocol.Verifier.qkeccakSlotBits)
                (Weights.dense ws).row slots) (fun ys => ys.map (eval w) =
      LeanVM.Protocol.Verifier.keccakInputSliceWeights (words.map (eval w)) (slots.map (eval w))) := by
  apply (weightsOf_stock w h _ _ _).bind (fun ws => denseRow_stock w h ws slots)
  intro ws ys hw hy
  rw [hy,hw]
  simp only [stockWindows,List.length_map,nw]
  exact denseWindows_contract _ _ _ _ _ inputWindows_in_bounds (by simpa using ns)

end VerifierCircuit.Proof
