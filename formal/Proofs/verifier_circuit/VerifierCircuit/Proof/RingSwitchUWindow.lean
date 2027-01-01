module

public import VerifierCircuit.Proof.KeccakUMask
public import Spec.VerifierCircuit.Universal.RingSwitch
import VerifierCircuit.Proof.SwitchOneHot
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas

/-! # The q_keccak window of a height that is data

At the indicator of the height `k` of the class, the window of a stack point `x` reads as the first `k` coordinates of
`x`, zeros up to the largest height, then the `slots` coordinates of `x` from `k` (`window_reads`). The selection of a
one-hot reads as its weighted sum (`select_reads`), since its sums and products emit no copy. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

private theorem addTo_reads (w : Word → UInt64) (base : BaseWords w) (d : List (Val × Val)) (entry value : Val) :
    Reads w (OneHot.addTo d entry value) (fun d' => pairSum w d' = pairSum w d + eval w entry * eval w value) := by
  induction d with
  | nil => exact Reads.pure w _ (by simp [pairSum])
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    rw [OneHot.addTo]
    split
    · rename_i same
      subst same
      refine (Emits.reads (add_emits w base.oneExt sum entry)).bind
        (fun x => Reads.pure w _ (P := (· = (v, x) :: rest)) rfl) ?_
      rintro x _ hx rfl
      simp only [pairSum, List.map_cons, List.sum_cons, hx]
      ring
    · refine ih.bind (fun r => Reads.pure w _ (P := (· = (v, sum) :: r)) rfl) ?_
      rintro r _ hr rfl
      simp only [pairSum, List.map_cons, List.sum_cons] at hr ⊢
      rw [hr]
      ring

/-- Values that are all `first` have the weighted sum `first` where the entries sum to one. -/
theorem weighted_same (w : Word → UInt64) (entries rest : List Val) (first : Val)
    (len : (first :: rest).length = entries.length) (same : (first :: rest).all (· = first))
    (one : (entries.map (eval w)).sum = 1) : weighted w entries (first :: rest) = eval w first := by
  have each : ∀ p ∈ entries.zip (first :: rest), eval w p.1 * eval w p.2 = eval w p.1 * eval w first := by
    intro p hp
    rw [of_decide_eq_true (List.all_eq_true.mp same p.2 (List.of_mem_zip hp).2)]
  have fst : (entries.zip (first :: rest)).map (fun p => eval w p.1) = entries.map (eval w) := by
    rw [show (fun p : Val × Val => eval w p.1) = eval w ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp [len])]
  rw [weighted, List.map_congr_left each, sum_mul_right, fst, one, one_mul]

/-- `select` reads as the sum of each entry times its value, where the entries sum to one. -/
theorem select_reads (w : Word → UInt64) (base : BaseWords w) (o : OneHot) (values : List Val) :
    Reads w (o.select values)
      (fun v => (o.entries.map (eval w)).sum = 1 → eval w v = weighted w o.entries values) := by
  unfold OneHot.select
  refine Reads.guarded _ fun len => ?_
  cases values with
  | nil => exact ⟨fun run => by simp [Option.failure_eq_none] at run⟩
  | cons first rest =>
    simp only
    split
    · rename_i same
      exact Reads.pure w _ fun one => (weighted_same w o.entries rest first len same one).symm
    · refine (Reads.fold w _ (pairSum w) (fun c (p : Val × Val) => c + eval w p.1 * eval w p.2)
        (fun d p => addTo_reads w base d p.1 p.2) _ []).bind (fun d => Reads.fold w _ (eval w)
          (fun c (p : Val × Val) => c + eval w p.2 * eval w p.1) (fun a p => ?_) _ (Val.constant 0)) ?_
      · exact (mul_reads w base.oneExt base.zeroExt p.2 p.1).bind (fun m => Emits.reads (add_emits w base.oneExt a m))
          fun m v hm hv => by rw [hv, hm]
      · intro d v sums fold _
        rw [fold, foldl_add, eval_constant, zero_add]
        change pairSum w (d.filter _) = _
        rw [pairSum_filter, sums, foldl_add]
        simp [pairSum, weighted]

/-- The indicator of a position below its length sums to one. -/
theorem indicator_sum_of_lt (n k : Nat) (hk : k < n) : (indicator n k).sum = 1 := by
  rw [indicator, List.sum_map_ite_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hk)]
  simp

private theorem window_step (x : List E) (high k : Nat) (le : k ≤ high) (fits : high ≤ x.length) :
    ((maskValues high k).zip x).map (fun p => p.1 * p.2) = x.take k ++ List.replicate (high - k) 0 := by
  apply List.ext_getElem (by simp [maskValues]; omega)
  intro j hj _
  simp only [List.length_map, List.length_zip, maskValues, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_zip, maskValues, List.getElem_range, List.getElem_append,
    List.length_take, List.getElem_take, List.getElem_replicate]
  split_ifs <;> first | omega | simp

private theorem window_slot (x : List Val) (w : Word → UInt64) (k slots : Nat) (fits : k + slots ≤ x.length) :
    (List.range slots).map (fun i => eval w x[k + i]!) = ((x.map (eval w)).drop k).take slots := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp [List.getElem?_eq_getElem (show k + i < x.length by omega)]

/-- At the indicator of `k`, the window reads as the first `k` coordinates of `x`, zeros up to the largest height,
then `slots` coordinates of `x` from `k`. -/
theorem window_reads (w : Word → UInt64) (base : BaseWords w) (x : List Val) (height : OneHot) (k slots : Nat)
    (onehot : OneHotAt w height k) (fits : height.high + slots ≤ x.length) :
    Reads w (window x height slots) (fun y => y.map (eval w) =
      (x.map (eval w)).take k ++ List.replicate (height.high - k) 0 ++ ((x.map (eval w)).drop k).take slots) := by
  have le := onehot.high
  have entries : height.entries.length = height.high + 1 - height.low := by
    have := onehot.2.1; unfold OneHot.high; omega
  have slot (i : Nat) : Reads w (height.select ((List.range' height.low (height.high + 1 - height.low)).map
      fun h => x[h + i]!)) (fun v => eval w v = eval w x[k + i]!) := by
    refine (select_reads w base height _).imp fun v hv => ?_
    have values := onehot.2.2
    rw [hv (by rw [values]; exact indicator_sum_of_lt _ _ onehot.2.1),
      weighted_indicator w _ _ (k - height.low) (by simpa [entries] using values) (by simpa [← entries] using
        onehot.2.1)]
    simp only [List.getElem_map, List.getElem_range']
    have := onehot.1
    congr 2
    omega
  let S := (List.range slots).map fun i => eval w x[k + i]!
  unfold window
  refine (Reads.calc (v := List.map (eval w)) (out := List.map (eval w))
    (fun M => (M.zip (x.map (eval w))).map (fun p => p.1 * p.2) ++ S) (mask_reads w base height) fun m => ?_).imp
    fun y hy => ?_
  · refine Reads.calc (v := List.map (eval w)) (fun T => T ++ S) ((Reads.mapList _ (eval w)
      (fun p : Val × Val => mul_reads w base.oneExt base.zeroExt p.1 p.2) (m.zip x)).imp fun step h => h.trans ?_)
      fun step => ?_
    · simp [List.zip_map, Function.comp_def]
    refine (Reads.mapList (fun i => eval w x[k + i]!) (eval w) slot (List.range slots)).bind
      (fun slot => Reads.pure w _ (P := (· = step ++ slot)) rfl) ?_
    rintro slot _ hslot rfl
    rw [List.map_append, hslot]
  · rw [hy, onehot.mask, window_step _ _ _ le (by simp; omega)]
    exact congrArg _ (window_slot x w k slots (by omega))

private theorem addTo_replay {s : Builder} (hs : Allocated s) (d : List (Val × Val)) (entry value : Val)
    (hd : PairsBound d s) (he : ValBound entry s) (hv : ValBound value s) :
    Replay s (OneHot.addTo d entry value) PairsBound := by
  induction d with
  | nil =>
    refine Replay.pure hs fun p hp => ?_
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hv, he⟩
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    have head := hd _ List.mem_cons_self
    rw [OneHot.addTo]
    split
    · refine (add_replay hs sum entry head.2 he).bind fun x t ht st hx => Replay.pure ht fun q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨head.1.lift st, hx⟩
      · exact ⟨(hd q (.tail _ hq)).1.lift st, (hd q (.tail _ hq)).2.lift st⟩
    · refine (ih fun q hq => hd q (.tail _ hq)).bind fun r t ht st hr => Replay.pure ht fun q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨head.1.lift st, head.2.lift st⟩
      · exact hr q hq

/-- `select` replays when it has one value for each entry. -/
theorem select_replay {s : Builder} (hs : Allocated s) (o : OneHot) (values : List Val)
    (ho : ∀ x ∈ o.entries, ValBound x s) (hv : ListBound values s) (len : values.length = o.entries.length)
    (nonempty : values ≠ []) : Replay s (o.select values) ValBound := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  unfold OneHot.select
  simp only [len, guard_true, pure_bind]
  split
  · exact Replay.pure hs (hv first List.mem_cons_self)
  · refine (Replay.listFold _ [] (P := PairsBound) hs (fun _ h => nomatch h) fun p hp b hb sb d hd => ?_).bind
      fun d t ht st hd => ?_
    · obtain ⟨he, hx⟩ := List.of_mem_zip hp
      exact addTo_replay hb d p.1 p.2 hd (valBound_grow (ho _ he) sb) (valBound_grow (hv _ hx) sb)
    · refine Replay.listFold _ _ (P := ValBound) ht (constant_bound 0 t) fun p hp b hb tb a ha => ?_
      have bound := hd p (List.mem_of_mem_filter hp)
      refine (mul_replay hb p.2 p.1 (valBound_grow bound.2 tb) (valBound_grow bound.1 tb)).bind fun m c hc bc hm => ?_
      exact add_replay hc a m (ha.lift bc) hm

/-- The window replays when it has no slot or the one-hot has an entry. -/
theorem window_replay {s : Builder} (hs : Allocated s) (x : List Val) (height : OneHot) (slots : Nat)
    (hx : ListBound x s) (ho : ∀ e ∈ height.entries, ValBound e s) (selects : slots = 0 ∨ height.entries ≠ []) :
    Replay s (window x height slots) ListBound := by
  unfold window
  refine (mask_replay hs height ho).bind fun m b hb sb hm => ?_
  refine (Replay.listMap (m.zip x) hb (fun h e => h.lift e) fun p hp c hc bc =>
    mul_replay hc p.1 p.2 (valBound_grow (hm _ (List.of_mem_zip hp).1) bc)
      (valBound_grow (hx _ (List.of_mem_zip hp).2) (sb.size.trans bc))).bind fun step c hc bc hstep => ?_
  refine (Replay.listMap _ hc (fun h e => h.lift e) fun i hi d hd cd => ?_).bind
    fun slot d hd cd hslot => Replay.pure hd fun v hv => (List.mem_append.mp hv).elim (fun z => (hstep v z).lift cd)
      (hslot v)
  have nonempty := List.length_pos_iff.mpr (selects.resolve_left (by simp at hi; omega))
  have len : height.high + 1 - height.low = height.entries.length := by unfold OneHot.high; omega
  refine select_replay hd height _ (fun e he => valBound_grow (ho e he) (sb.size.trans (bc.size.trans cd)))
    (fun v hv => ?_) (by simp [len]) (by simp [← List.length_pos_iff, len, nonempty])
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hv
  exact listBound_index (listBound_grow hx (sb.size.trans (bc.size.trans cd))) (h + i)

end VerifierCircuit.Proof
