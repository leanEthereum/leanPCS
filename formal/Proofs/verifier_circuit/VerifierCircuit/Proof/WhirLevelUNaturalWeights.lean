module

public import VerifierCircuit.Proof.WhirLevel
public import VerifierCircuit.Proof.WhirForward
public import VerifierCircuit.Proof.LeafSelectedReplay
public import VerifierCircuit.Proof.KeccakUMask
public import VerifierCircuit.Proof.MerkleHonestSteps
import Batteries.Control.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (levelWeights)
open LeafSelected (bit mask_hints)

theorem mask_shape (n h : Nat) (fits : n ≤ h) :
    ((List.range h).map fun j => bit (j < n)) = List.replicate n 1 ++ List.replicate (h-n) 0 := by
  rw [← Nat.add_sub_of_le fits, List.range_add, List.map_append, Nat.add_sub_cancel_left]
  congr 1
  · exact List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      simp [bit,List.mem_range.mp hj]⟩
  · exact List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
      obtain ⟨_,hmem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hmem
      simp [bit]⟩

private theorem mask_products (eq row : List E) (n : Nat) (fits : n ≤ row.length) :
    List.zipWith (· * ·) (List.zipWith (· * ·) eq
      (List.replicate n 1 ++ List.replicate (row.length-n) 0)) row =
    List.zipWith (· * ·) eq (row.take n ++ List.replicate (row.length-n) 0) := by
  induction row generalizing eq n with
  | nil => simp [show n = 0 by simpa using fits]
  | cons x xs ih =>
    cases eq with
    | nil => simp
    | cons e es =>
      cases n with
      | zero =>
        simpa [List.replicate_succ] using congrArg (List.cons (0:E)) (ih es 0 (Nat.zero_le _))
      | succ n =>
        simpa [List.replicate_succ] using congrArg (List.cons (e*x)) (ih es n (by simpa using fits))

theorem mask_fold (eq row : List E) {n : Nat} (fits : n ≤ row.length) :
    LeanVM.Protocol.Verifier.dot (List.zipWith (· * ·) eq ((List.range row.length).map fun j => bit (j < n))) row =
    LeanVM.Protocol.Verifier.dot eq (row.take n ++ List.replicate (row.length-n) 0) := by
  unfold LeanVM.Protocol.Verifier.dot
  rw [mask_shape _ _ fits, mask_products _ _ _ fits]

def weights (o : OneHot) (eq : List Val) : Build (List Val) := do
  let m ← o.mask
  (eq.zip m).mapM fun x => x.1.mul x.2

private theorem map_mul (w : Word → UInt64) (xs ys : List Val) {zs : List Val}
    (h : List.Forall₂ (fun p z => eval w z = eval w p.1 * eval w p.2) (xs.zip ys) zs) :
    zs.map (eval w) = List.zipWith (· * ·) (xs.map (eval w)) (ys.map (eval w)) := by
  induction xs generalizing ys zs with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h; simp [h]
    | cons y ys =>
      rw [List.zip_cons_cons] at h
      cases h with
      | cons a b => simp [a, ih ys b]

theorem weights_checked {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s)
    {eq : List Val} (he : ListBound eq s) :
    Checked s (weights o eq) ListBound
      (fun w ys => ∀ n, OneHotReads w o n →
        ys.map (eval w) = List.zipWith (· * ·) (eq.map (eval w))
          ((List.range o.high).map fun j => bit (j<n))) := by
  unfold weights
  refine Checked.seq (oneHot_mask_reads hs ho) fun m t ht st hm => ?_
  refine (Checked.mapM (fun x : Val × Val => x.1.mul x.2) ValBound
    (fun w x v => eval w v = eval w x.1 * eval w x.2)
    (fun _ _ _ h g => valBound_grow h g) (eq.zip m) ht ?_).imp
      (fun _ _ _ _ h => h.2) ?_
  · intro x hx u hu tu
    have h := List.of_mem_zip hx
    exact mul_checked hu (valBound_grow (he _ h.1) (st.trans tu)) (valBound_grow (hm _ h.2) tu)
  · intro w ys base h mask n reads
    rw [map_mul w eq m h,mask n reads]
    rfl

theorem folded (eq ws : List E) {n : Nat} {row : List E}
    (h : ws = List.zipWith (· * ·) (eq)
      ((List.range row.length).map fun j => bit (j<n))) (fits : n ≤ row.length)
    (long : row.length ≤ eq.length) :
    LeanVM.Protocol.Verifier.dot (ws) row =
      LeanVM.Protocol.Verifier.dot (eq) (row.take n ++ List.replicate (eq.length-n) 0) := by
  rw [h, mask_fold _ _ fits]
  have z : eq.length-n = row.length-n + (eq.length-row.length) := by omega
  rw [z, List.replicate_add, ← List.append_assoc]
  generalize row.take n ++ List.replicate (row.length - n) 0 = vs
  generalize eq.length - row.length = k
  unfold LeanVM.Protocol.Verifier.dot
  suffices ∀ init : E,
      (List.zipWith (· * ·) eq vs).foldl (· + ·) init =
      (List.zipWith (· * ·) eq (vs ++ List.replicate k 0)).foldl (· + ·) init from this 0
  clear h fits long z
  induction eq generalizing vs k with
  | nil => simp
  | cons a xs ih =>
    intro init
    cases vs with
    | nil =>
      cases k with
      | zero => simp
      | succ k => simpa [List.replicate_succ] using ih [] k init
    | cons b vs => simpa using ih vs k (init + a*b)

def coeffs (k H n : Nat) (eq : List E) : List E :=
  if k = 0 then List.zipWith (· * ·) eq ((List.range H).map fun j => bit (j < n)) else eq

theorem levelWeights_checked {s : Builder} (hs : Allocated s) (k : Nat) {o : OneHot} (ho : OneHotBound o s)
    {eq : List Val} (he : ListBound eq s) :
    Checked s (levelWeights k o eq) ListBound
      (fun w ys => ∀ n, OneHotReads w o n → ys.map (eval w) = coeffs k o.high n (eq.map (eval w))) := by
  by_cases h : k = 0
  · simpa only [levelWeights, coeffs, h, ↓reduceIte] using weights_checked hs ho he
  · simp only [levelWeights, coeffs, h, ↓reduceIte]
    exact Checked.pure hs he fun _ _ _ _ => rfl

/-- The guard of a circuit dot product requires equal lengths, even before
there is a satisfying assignment. The mask has length H on a nonempty interval. -/
theorem weights_replay {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s)
    (ne : o.entries ≠ []) {eq : List Val} (he : ListBound eq s) (long : o.high ≤ eq.length) :
    Replay s (weights o eq) (fun ys t => ListBound ys t ∧ ys.length = o.high ∧
      ∀ w, Agrees w t → ∀ n, OneHotReads w o n → ys.map (eval w) = coeffs 0 o.high n (eq.map (eval w))) := by
  unfold weights
  have hm := mask_hints hs ho
  obtain ⟨m, b, run, hb, sb, hm, hv⟩ := hm
  have len : m.length = o.high := by
    rw [(mask_length o).run run, OneHot.high]
    have := List.length_pos_of_ne_nil ne
    omega
  let R := fun (p : Val × Val) (v : Val) (t : Builder) =>
    ValBound v t ∧ ∀ w, Agrees w t → eval w v = eval w p.1 * eval w p.2
  have products : Replay b ((eq.zip m).mapM fun p => p.1.mul p.2)
      (fun ys t => List.Forall₂ (fun p v => R p v t) (eq.zip m) ys) := by
    refine Replay.mapM₂ _ hb (fun h e => ⟨h.1.lift e, fun w hw => h.2 w (e.agrees hw)⟩) ?_
    intro p hp t ht bt
    obtain ⟨hx, hy⟩ := List.of_mem_zip hp
    exact mul_value ht _ _ (valBound_grow (he _ hx) (sb.size.trans bt)) (valBound_grow (hm _ hy) bt)
  obtain ⟨ys, t, act, ht, bt, hys⟩ := products
  refine ⟨ys, t, by simp only [StateT.run_bind, run, Option.bind_eq_bind, Option.bind_some]; exact act,
    ht, sb.trans bt, fun y hy => ?_, ?_, fun w hw n hn => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    exact (hys.get (by rwa [hys.length_eq]) hi).1
  · rw [← hys.length_eq, List.length_zip, len, Nat.min_eq_right long]
  · rw [map_mul w eq m (hys.imp fun _ _ h => h.2 w hw), hv w (bt.agrees hw) n hn]
    rfl

theorem levelWeights_replay {s : Builder} (hs : Allocated s) (k : Nat) {o : OneHot} (ho : OneHotBound o s)
    {eq : List Val} (he : ListBound eq s)
    (first : k = 0 → o.entries ≠ [] ∧ o.high ≤ eq.length)
    (later : k ≠ 0 → o.high = 3 * eq.length) :
    Replay s (levelWeights k o eq) (fun ys t => ListBound ys t ∧
      (if k = 0 then ys.length = o.high else 3 * ys.length = o.high) ∧
      ∀ w, Agrees w t → ∀ n, OneHotReads w o n → ys.map (eval w) = coeffs k o.high n (eq.map (eval w))) := by
  by_cases h : k = 0
  · subst k
    simp only [levelWeights, ↓reduceIte]
    exact weights_replay hs ho (first rfl).1 he (first rfl).2
  · simp only [levelWeights, coeffs, h, ↓reduceIte]
    exact Replay.pure hs ⟨he, (later h).symm, fun _ _ _ _ => rfl⟩

theorem sliced_dot (eq xs : List E) {n : Nat}
    (fits : n ≤ xs.length) (zeros : xs.drop n = List.replicate (xs.length - n) 0) :
    LeanVM.Protocol.Verifier.dot (coeffs 0 xs.length n eq) xs = LeanVM.Protocol.Verifier.dot (eq.take xs.length) xs := by
  simp only [coeffs, ↓reduceIte]
  rw [mask_fold _ _ fits, ← zeros, List.take_append_drop]
  unfold LeanVM.Protocol.Verifier.dot
  suffices h : List.zipWith (· * ·) eq xs = List.zipWith (· * ·) (eq.take xs.length) xs by rw [h]
  clear zeros fits
  induction xs generalizing eq with
  | nil => simp
  | cons x xs ih =>
    cases eq with
    | nil => simp
    | cons y ys => simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons]; rw [ih ys]

end VerifierCircuit.Proof
