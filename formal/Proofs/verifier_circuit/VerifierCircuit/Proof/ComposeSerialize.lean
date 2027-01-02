module

public import VerifierCircuit.Proof.ComposePublic
public import VerifierCircuit.Proof.ComposeTopology
public import VerifierCircuit.Proof.FinishCorrect

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The raw words the opening serializer may read, including siblings selected in the cap. -/
def OpeningWords (o : Merkle.OpeningCells) (P : Word → Prop) : Prop :=
  (∀ p ∈ o.paths, (∀ i ∈ p.indexBits, P i) ∧ (∀ i ∈ p.row, P i) ∧
    ∀ d ∈ p.siblings, ∀ i ∈ d.toList, P i) ∧
  (∀ level ∈ o.cap.toList.dropLast, ∀ d ∈ level, ∀ i ∈ d.toList, P i)

def EncodingWords (e : Encoding) (P : Word → Prop) : Prop :=
  (∀ i ∈ e.front, P i) ∧ (∀ o ∈ e.openings, OpeningWords o P) ∧
    ∀ x ∈ e.bytecodePoint ++ [e.bytecodeValue], ∀ i ∈ x.toList, P i

private theorem list_reads {α β : Type} {f g : α → Option β} (xs : List α) (eq : ∀ a ∈ xs, f a = g a) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun b h => eq b (.tail _ h))]

private theorem vec_reads {n : Nat} (x : Vector Word n) {f g : Word → Option UInt64}
    (eq : ∀ i ∈ x.toList, f i = g i) : x.mapM f = x.mapM g := by
  have lift (k : Word → Option UInt64) : Array.toList <$> (Vector.toArray <$> x.mapM k) = x.toList.mapM k := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have both := list_reads _ eq
  rw [← lift,← lift] at both
  cases he : x.mapM f <;> cases hg : x.mapM g <;> simp [he,hg] at both ⊢
  exact both

private theorem for_reads {α β : Type} {f g : α → β → Option (ForInStep β)} (xs : List α)
    (eq : ∀ a ∈ xs, ∀ b, f a b = g a b) (b : β) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,List.forIn_cons,eq a (by simp)]
    apply Option.bind_congr
    intro step _
    cases step <;> first | rfl | exact ih (fun x hx => eq _ (.tail _ hx)) _

theorem pathsAt_congr (o : Merkle.OpeningCells) {f g : Word → Option UInt64}
    (eq : OpeningWords o (fun i => f i = g i)) : o.pathsAt f = o.pathsAt g := by
  unfold Merkle.OpeningCells.pathsAt
  apply list_reads
  intro p hp
  obtain ⟨bits,row,sibs⟩ := eq.1 p hp
  rw [list_reads p.indexBits bits,list_reads p.row row,list_reads p.siblings (fun d h => vec_reads d (sibs d h))]
  apply Option.bind_congr
  intro xs _
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  intro ws _
  apply Option.bind_congr
  intro ss _
  apply Option.bind_congr'
  · apply for_reads
    intro l hl acc
    apply Option.bind_congr
    intro d hd
    rw [vec_reads d (eq.2 l hl d (Array.mem_of_getElem? hd))]
  · intros; rfl

def rawClaim (e : Encoding) (w : Word → UInt64) : LeanVM.Protocol.Verifier.BytecodeClaim :=
  ⟨e.bytecodePoint.map (readExt w),readExt w e.bytecodeValue⟩


theorem finish_descriptor {b : Builder} (r : FinishReady b) (honest : Holds (hints b) b)
    (e : Encoding) (wires : e.wires = b.finishWithWires.wires) (i : Word) (bound : i < b.parent.size)
    (address : Addressable b i) : e.read b.finishWithWires.witness i = some (hints b i) := by
  let j := root b.parent i
  let u := uses (prepare b).body b.values.size
  have jb : j < u.size := by rw [uses_size,← r.allocated.size]; exact Nat.lt_of_le_of_lt (root_le _ _) bound
  have rootEq := copies_root honest.2 i bound
  by_cases hu : 0 < u[j]!
  · obtain ⟨wire,val⟩ := finish_cell r.downward bound jb hu
    simp only [Encoding.read,wires,wire,Option.join_some]
    exact val.trans (congrArg some rootEq)
  · obtain ⟨k,pin⟩ := address.resolve_left hu
    have agree := class_pins_consistent r.downward
      (fun k c p => r.allocated.size ▸ (r.allocated.pin k c p).1) honest.1 honest.2
    have wire := finish_pin r.downward bound (Nat.eq_zero_of_not_pos hu) k pin (fun kv h eq =>
      (agree kv h).symm.trans ((congrArg (hints b) eq).trans (agree _ pin)))
    simp only [Encoding.read,wires,wire,Option.join_some]
    exact congrArg some ((agree _ pin).symm.trans rootEq)

theorem EncodingWords.imp {e : Encoding} {P Q : Word → Prop} (h : EncodingWords e P) (f : ∀ i, P i → Q i) :
    EncodingWords e Q := by
  refine ⟨fun i hi => f _ (h.1 _ hi),?_,fun x hx i hi => f _ (h.2.2 x hx i hi)⟩
  intro o ho
  obtain ⟨paths,cap⟩ := h.2.1 _ ho
  exact ⟨fun p hp => ⟨fun i hi => f _ ((paths p hp).1 i hi),fun i hi => f _ ((paths p hp).2.1 i hi),
    fun d hd i hi => f _ ((paths p hp).2.2 d hd i hi)⟩,fun l hl d hd i hi => f _ (cap l hl d hd i hi)⟩

end VerifierCircuit.Proof
