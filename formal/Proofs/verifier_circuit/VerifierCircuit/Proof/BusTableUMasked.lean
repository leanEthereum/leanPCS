module

public import VerifierCircuit.Proof.KeccakUMask
public import VerifierCircuit.Proof.WalkMask
public import Spec.VerifierCircuit.Universal.Bus
import Batteries.Control.Lemmas

/-! # Masked points and padding weights at heights that are data

`Bus.masked` multiplies each coordinate of a point by its mask (`masked_reads`). At the mask of a one-hot that reads
as the height `k`, a point keeps its first `k` coordinates and reads as zero past them up to the top height
(`masked_values`). The padding weight at that point and the bits of a row count up to the top height is the stock
padding weight at the first `k` coordinates (`maskedPadding_reads`), since zeros past a point leave it unchanged.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Bus.masked)

/-- A `mapM` whose step succeeds for any hints and bounds its output. -/
theorem Replay.mapM {α β : Type} (f : α → Build β) (B : β → Builder → Prop)
    (grow : ∀ {y : β} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t) :
    ∀ (xs : List α) {s : Builder}, Allocated s →
      (∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f x) B) →
      Replay s (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, B y t)
  | [], _, hs, _ => Replay.pure hs ⟨rfl, by simp⟩
  | x :: xs, s, hs, step => by
    rw [List.mapM_cons]
    refine (step x (by simp) s hs le_rfl).bind fun y t ht st hy => ?_
    refine (Replay.mapM f B grow xs ht fun x' hx' u hu tu =>
      step x' (by simp [hx']) u hu (st.size.trans tu)).bind fun ys u hu tu ⟨len, hys⟩ => ?_
    refine Replay.pure hu ⟨by simp [len], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy tu.size
    · exact hys z hz

/-- `Bus.masked` reads as the products of the coordinates and the mask. -/
theorem masked_reads (w : Word → UInt64) (base : BaseWords w) (point mask : List Val) :
    Reads w (Bus.masked point mask) (fun ys =>
      ys.map (eval w) = List.zipWith (· * ·) (point.map (eval w)) (mask.map (eval w))) := by
  unfold Bus.masked
  refine (Reads.mapList (fun pm : Val × Val => eval w pm.1 * eval w pm.2) (eval w)
    (fun pm => mul_reads w base.oneExt base.zeroExt pm.1 pm.2) (point.zip mask)).imp fun ys h => ?_
  rw [h, List.zipWith_map, List.map_zip_eq_zipWith]
  rfl

theorem masked_replay {s : Builder} (hs : Allocated s) (point mask : List Val) (hp : ListBound point s)
    (hm : ListBound mask s) :
    Replay s (Bus.masked point mask) (fun ys t => ys.length = min point.length mask.length ∧ ListBound ys t) := by
  unfold Bus.masked
  refine (Replay.mapM _ ValBound valBound_grow (point.zip mask) hs fun pm hit t ht st =>
    mul_replay ht pm.1 pm.2 (valBound_grow (hp _ (List.of_mem_zip hit).1) st)
      (valBound_grow (hm _ (List.of_mem_zip hit).2) st)).imp fun ys _ _ _ ⟨len, hys⟩ => ⟨by simp [len], hys⟩

/-- At the mask of the height `k` up to `top`, a point of at least `top` coordinates keeps its first `k` coordinates
and reads as zero from `k` up to `top`. -/
theorem masked_values (p : List E) (top k : Nat) (le : k ≤ top) (long : top ≤ p.length) :
    List.zipWith (· * ·) p (maskValues top k) = p.take k ++ List.replicate (top - k) 0 := by
  apply List.ext_getElem (by simp [maskValues]; omega)
  intro j hj _
  have cut : min k p.length = k := Nat.min_eq_left (le.trans long)
  simp only [List.length_zipWith, maskValues, List.length_map, List.length_range] at hj
  simp only [List.getElem_zipWith, maskValues, List.getElem_map, List.getElem_range, List.getElem_append,
    List.length_take, cut, List.getElem_take, List.getElem_replicate]
  split_ifs <;> simp

/-- The masks of one-hots that read as the heights `hs`. -/
theorem masks_reads (w : Word → UInt64) (base : BaseWords w) {os : List OneHot} {hs : List Nat}
    (heights : List.Forall₂ (OneHotAt w) os hs) :
    Reads w (os.mapM OneHot.mask) (fun ms =>
      ms.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs) := by
  induction heights with
  | nil => exact Reads.pure w [] rfl
  | @cons o k os hs height _ ih =>
    rw [List.mapM_cons]
    refine (mask_reads w base o).bind (fun m => ih.bind (fun ms => Reads.pure w (m :: ms) (P := (· = m :: ms)) rfl)
      (R := fun y => ∃ ms, ms.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs ∧
        y = m :: ms) fun ms y hms hy => ⟨ms, hms, hy⟩) fun m y hm ⟨ms, hms, hy⟩ => ?_
    rw [hy, List.map_cons, List.zipWith_cons_cons, hm, height.mask, hms]

theorem masks_replay {s : Builder} (hs : Allocated s) (os : List OneHot)
    (bound : ∀ o ∈ os, ∀ x ∈ o.entries, ValBound x s) :
    Replay s (os.mapM OneHot.mask) (fun ms t => ms.length = os.length ∧ ∀ m ∈ ms, ListBound m t) :=
  Replay.mapM _ ListBound (fun h size => listBound_grow h size) os hs fun o ho _ ht st =>
    mask_replay ht o fun x hx => valBound_grow (bound o ho x hx) st

private theorem padding_at (w : Word → UInt64) (base : BaseWords w) (point pm m bs : List Val) (top k n : Nat)
    (le : k ≤ top) (bits : bs.map (eval w) = (List.range (top + 1)).map (rowBit n)) (fits : n ≤ 2 ^ k) :
    Reads w (paddingWeight pm bs) (fun p =>
      pm.map (eval w) = List.zipWith (· * ·) (point.map (eval w)) (m.map (eval w)) →
      m.map (eval w) = maskValues top k → eval w p = LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take
                                                                                              k) n) := by
  have size : bs.length = top + 1 := by simpa using congrArg List.length bits
  by_cases len : pm.length = top
  · refine (paddingWeight_stock w base pm bs n (by rw [len]; exact bits)).imp fun p hp hpm hm => ?_
    have long : top ≤ point.length := by
      have := congrArg List.length hpm
      simp only [List.length_map, List.length_zipWith, hm, maskValues, List.length_range, len] at this
      omega
    rw [hp, hpm, hm, masked_values _ top k le (by simpa using long), paddingWeight_zeros _ _ _ (by
      simp only [List.length_take, List.length_map]; rwa [Nat.min_eq_left (le.trans long)])]
  · constructor
    intro s x b run
    have ne : bs.length ≠ pm.length + 1 := by omega
    simp only [paddingWeight, guard, ne, ite_false, failure_bind] at run
    simp [StateT.run_failure, Option.failure_eq_none] at run

/-- The padding weight at the masked point of a one-hot that reads as the height `k`, with the bits of a row count `n`
up to the top height, is the stock padding weight at the first `k` coordinates. -/
theorem maskedPadding_reads (w : Word → UInt64) (base : BaseWords w) (point bs : List Val) (o : OneHot) (k n : Nat)
    (height : OneHotAt w o k) (bits : bs.map (eval w) = (List.range (o.high + 1)).map (rowBit n)) (fits : n ≤ 2 ^ k) :
    Reads w (do paddingWeight (← Bus.masked point (← o.mask)) bs) (fun p =>
      eval w p = LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take k) n) :=
  (mask_reads w base o).bind (fun m => (masked_reads w base point m).bind
      (fun pm => padding_at w base point pm m bs o.high k n height.high bits fits) (fun _ _ hpm h => h hpm))
    (fun _ _ hm h => h (by rw [hm, height.mask]))

end VerifierCircuit.Proof
