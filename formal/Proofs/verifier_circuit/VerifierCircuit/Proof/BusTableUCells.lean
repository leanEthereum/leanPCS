module

public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.WalkMaskBus
public import VerifierCircuit.Proof.SwitchChecked
import Batteries.Control.Lemmas
import Mathlib.Algebra.CharP.Two

/-! # The selectors and the weights of the table sumcheck at heights that are data

The table sumcheck of a range runs a round for each coordinate `k` below the largest height of the range. At the
heights `hs` of the class the selector of round `k` reads as `[k < H]` for the largest height `H` of the class
(`tableSelectors_reads`). A table's weight takes at `k` the equality factor where `k` is below the table's height, and
the challenge plus one plus the selector elsewhere. At the point of the class continued by zeros this is the challenge
below `H` and one above it, so the weights are the stock weights of the class (`tableWeightCellsU_stock`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (tableWeights prodE)

/-- The selector of round `k`, which is `[k < H]` for the largest height `H` of the class, from the masks of the
heights. -/
def activeCell (below : List (List Val)) (count k : Nat) : Build Val := do
  let each := (List.range count).map fun t => below[t]!.getD k (.constant 0)
  if each.contains (.constant 1) then return Val.constant 1
  (Val.constant 1).add (← product (← each.mapM (Val.constant 1).add))

/-- The masks of the table heights and the selector of each round `k < n`. -/
def tableSelectors (heights : List OneHot) (count n : Nat) : Build (List (List Val) × List Val) := do
  let below ← heights.mapM OneHot.mask
  let active ← (List.range n).mapM (activeCell below count)
  return (below, active)

/-- A mask of a positive low height starts with the constant one. -/
theorem mask_first (o : OneHot) :
    BuildReturns o.mask (fun m => 0 < o.low → m.getD 0 (.constant 0) = .constant 1) := by
  unfold OneHot.mask
  refine BuildReturns.skip _ fun ⟨above, _⟩ => BuildReturns.pure fun pos => ?_
  obtain ⟨k, hk⟩ : ∃ k, o.low = k + 1 := ⟨o.low - 1, by omega⟩
  simp [hk, List.replicate_succ]

/-- Each mask of a positive low height starts with the constant one. -/
theorem masks_first (os : List OneHot) : BuildReturns (os.mapM OneHot.mask)
    (List.Forall₂ (fun o m => 0 < o.low → m.getD 0 (.constant 0) = .constant 1) os) := by
  induction os with
  | nil => exact BuildReturns.pure .nil
  | cons o os ih =>
    rw [List.mapM_cons]
    exact (mask_first o).bind fun m hm => ih.bind fun ms hms => BuildReturns.pure (.cons hm hms)

/-- With a positive low height the selector of the first round is the constant one. -/
theorem selectors_first (os : List OneHot) (count n : Nat) (hn : 0 < n) (fits : os.length = count)
    (positive : ∃ o ∈ os, 0 < o.low) :
    BuildReturns (tableSelectors os count n) (fun r => ∃ rest, r.2 = .constant 1 :: rest) := by
  obtain ⟨o, ho, pos⟩ := positive
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold tableSelectors
  refine (masks_first os).bind fun below hb => ?_
  have lt : i < below.length := hb.length_eq ▸ hi
  have one : below[i]!.getD 0 (.constant 0) = .constant 1 := by
    rw [getElem!_pos below i lt]
    exact (List.forall₂_iff_get.mp hb).2 i hi lt pos
  have yes : ((List.range count).map fun t => below[t]!.getD 0 (.constant 0)).contains (.constant 1) :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr (fits ▸ hi), one⟩)
  rw [List.range_succ_eq_map, List.mapM_cons]
  simp only [activeCell, yes, ↓reduceIte, bind_assoc, pure_bind]
  exact BuildReturns.skip _ fun rest => BuildReturns.pure ⟨rest, rfl⟩

/-- Multiplies the entries of a table's weights at round `k` by the selection of the equality factor and the outside
factor. -/
def weightRowU (below : List (List Val)) (count k : Nat) (equality outside : Val) (weights : Array Val) :
    Build (Array Val) := do
  let mut weights := weights
  for table in List.range count do
    weights := weights.set! table (← weights[table]!.mul (← mux (below[table]!.getD k (.constant 0)) equality outside))
  return weights

/-- The weights of the tables at the point of the table sumcheck of a range. -/
def tableWeightCellsU (below : List (List Val)) (count : Nat) (equalityPoint point active : List Val) :
    Build (Array Val) := do
  let mut weights := Array.replicate count (Val.constant 1)
  for ((challenge, active), k) in (point.zip active).zipIdx do
    let equality ← (← (Val.constant 1).add equalityPoint[k]!).add challenge
    let outside ← (← challenge.add (.constant 1)).add active
    weights ← weightRowU below count k equality outside weights
  return weights

theorem eval_getD (w : Word → UInt64) (xs : List Val) (k : Nat) :
    eval w (xs.getD k (.constant 0)) = (xs.map (eval w)).getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[k]? <;> simp

theorem maskValues_getD (top h k : Nat) (le : h ≤ top) :
    (maskValues top h).getD k 0 = if k < h then 1 else 0 := by
  by_cases hk : k < top
  · simp [maskValues, List.getD_eq_getElem?_getD, hk]
  · have : ¬k < h := by omega
    simp [maskValues, List.getD_eq_getElem?_getD, hk, this]

theorem lt_foldl_max (hs : List Nat) (k i : Nat) : k < hs.foldl max i ↔ k < i ∨ ∃ h ∈ hs, k < h := by
  induction hs generalizing i with
  | nil => simp
  | cons h hs ih =>
    simp only [List.foldl_cons, ih, lt_max_iff, List.mem_cons, exists_eq_or_imp]
    tauto

/-- At the masks of one-hots that read as the heights `hs`, the mask entry of table `t` at `k` reads as
`[k < hs[t]]`. -/
theorem inside_values (w : Word → UInt64) {os : List OneHot} {hs : List Nat}
    (heights : List.Forall₂ (OneHotAt w) os hs)
    {below : List (List Val)}
    (masks : below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs) (k t : Nat)
    (ht : t < hs.length) : eval w (below[t]!.getD k (.constant 0)) = if k < hs[t] then 1 else 0 := by
  have lo : os.length = hs.length := heights.length_eq
  have lb : below.length = hs.length := by simpa [lo] using congrArg List.length masks
  have row := congrArg (·[t]?) masks
  simp only [List.getElem?_map, List.getElem?_zipWith, List.getElem?_eq_getElem (lb ▸ ht),
    List.getElem?_eq_getElem (lo ▸ ht), List.getElem?_eq_getElem ht, Option.map_some, Option.some.injEq] at row
  have le : OneHotAt w os[t] hs[t] := by simpa using (List.forall₂_iff_get.mp heights).2 t (lo ▸ ht) ht
  rw [eval_getD, getElem!_pos below t (lb ▸ ht), row, maskValues_getD _ _ _ le.high]

private def activeValue (w : Word → UInt64) (below : List (List Val)) (count k : Nat) : E :=
  if ((List.range count).map fun t => below[t]!.getD k (.constant 0)).contains (.constant 1) then 1
  else 1 + prodE (((List.range count).map fun t => below[t]!.getD k (.constant 0)).map fun x => 1 + eval w x)

private theorem activeCell_reads (w : Word → UInt64) (base : BaseWords w) (below : List (List Val)) (count k : Nat) :
    Reads w (activeCell below count k) (fun v => eval w v = activeValue w below count k) := by
  unfold activeCell activeValue
  split
  · rename_i yes
    simp only [yes, ↓reduceIte]
    exact Reads.pure w _ (eval_constant w 1)
  · rename_i no
    simp only [no, Bool.false_eq_true, ↓reduceIte]
    refine Reads.calc (v := List.map (eval w)) (fun vs => 1 + prodE vs) (Reads.mapList (fun x => 1 + eval w x) (eval w)
      (fun x => by simpa using Emits.reads (add_emits w base.oneExt (.constant 1) x)) _) fun ys => ?_
    refine Reads.calc (v := eval w) (fun p => 1 + p) (product_reads w base ys) fun p => ?_
    simpa using Emits.reads (add_emits w base.oneExt (.constant 1) p)

private theorem foldl_mul_zero (xs : List E) : xs.foldl (· * ·) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using ih

private theorem prodE_zero {xs : List E} (zero : (0 : E) ∈ xs) : prodE xs = 0 := by
  unfold prodE
  suffices ∀ a : E, (0 : E) ∈ xs → xs.foldl (· * ·) a = 0 from this 1 zero
  clear zero
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · simpa using foldl_mul_zero xs
    · exact ih _ h

private theorem prodE_ones {xs : List E} (ones : ∀ x ∈ xs, x = 1) : prodE xs = 1 := by
  unfold prodE
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ones x List.mem_cons_self, mul_one]
    exact ih fun y hy => ones y (List.mem_cons_of_mem _ hy)

private theorem activeValue_eq (w : Word → UInt64) {os : List OneHot} {hs : List Nat}
    (heights : List.Forall₂ (OneHotAt w) os hs) {below : List (List Val)}
    (masks : below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs) (k : Nat) :
    activeValue w below os.length k = if k < hs.foldl max 0 then 1 else 0 := by
  rw [heights.length_eq]
  have inside (t : Nat) (ht : t < hs.length) := inside_values w heights masks k t ht
  unfold activeValue
  by_cases top : k < hs.foldl max 0
  · obtain ⟨h, hh, lt⟩ := ((lt_foldl_max hs k 0).mp top).resolve_left (Nat.not_lt_zero k)
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hh
    simp only [top, ↓reduceIte]
    split
    · rfl
    · rw [prodE_zero, add_zero]
      refine List.mem_map.mpr ⟨below[t]!.getD k (.constant 0), List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, ?_⟩
      rw [inside t ht]
      simp only [lt, ↓reduceIte, CharTwo.add_self_eq_zero]
  · simp only [top, ↓reduceIte]
    have below_t (t : Nat) (ht : t < hs.length) : eval w (below[t]!.getD k (.constant 0)) = 0 := by
      have low : ¬k < hs[t] := fun lt => top ((lt_foldl_max hs k 0).mpr (.inr ⟨hs[t], List.getElem_mem ht, lt⟩))
      rw [inside t ht]
      simp only [low, ↓reduceIte]
    split
    · rename_i yes
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      have zero := below_t x (List.mem_range.mp hx)
      rwa [e, eval_constant] at zero
    · rw [prodE_ones, CharTwo.add_self_eq_zero]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      rw [below_t t (List.mem_range.mp ht), add_zero]

/-- At one-hots that read as the heights `hs`, the masks read as `[j < hs[t]]` and the selector of round `k` as
`[k < H]` for the largest height `H` of `hs`. -/
theorem tableSelectors_reads (w : Word → UInt64) (base : BaseWords w) {os : List OneHot} {hs : List Nat}
    (heights : List.Forall₂ (OneHotAt w) os hs) (n : Nat) :
    Reads w (tableSelectors os os.length n) (fun r =>
      r.1.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs ∧
      r.2.map (eval w) = maskValues n (hs.foldl max 0)) := by
  unfold tableSelectors
  refine (masks_reads w base heights).bind (fun below => (Reads.mapList (activeValue w below os.length) (eval w)
    (activeCell_reads w base below os.length) (List.range n)).bind
      (fun active => Reads.pure w (below, active) (P := (· = (below, active))) rfl)
      (R := fun r => r.1 = below ∧ r.2.map (eval w) = (List.range n).map (activeValue w below os.length))
      fun active r ha hr => by subst hr; exact ⟨rfl, ha⟩) fun below r hb ⟨e, ha⟩ => ⟨e ▸ hb, ?_⟩
  rw [ha, maskValues]
  exact List.map_congr_left fun k _ => activeValue_eq w heights hb k

private theorem getD_bound {s : Builder} {xs : List Val} (h : ListBound xs s) (k : Nat) :
    ValBound (xs.getD k (.constant 0)) s := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[k]? with
  | none => exact constant_bound 0 s
  | some v => exact h v (List.mem_of_getElem? e)

private theorem row_bound {s : Builder} {below : List (List Val)} (h : ∀ m ∈ below, ListBound m s) (t : Nat) :
    ListBound below[t]! s := by
  by_cases ht : t < below.length
  · rw [getElem!_pos below t ht]
    exact h _ (List.getElem_mem ht)
  · rw [getElem!_neg below t ht]
    intro _ hv
    cases hv

private theorem activeCell_replay {s : Builder} (hs : Allocated s) (below : List (List Val)) (count k : Nat)
    (hb : ∀ m ∈ below, ListBound m s) : Replay s (activeCell below count k) ValBound := by
  unfold activeCell
  dsimp only
  split
  · exact Replay.pure hs (constant_bound 1 s)
  · refine (Replay.mapM _ ValBound valBound_grow _ hs fun x hx t ht st =>
      add_replay ht _ x (constant_bound 1 t) ?_).bind
      fun ys t ht _ ⟨_, hys⟩ => (product_replay ht ys hys).bind fun p u hu _ hp =>
        add_replay hu _ p (constant_bound 1 u) hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact valBound_grow (getD_bound (row_bound hb j) k) st

theorem tableSelectors_replay {s : Builder} (hs : Allocated s) (os : List OneHot)
    (bound : ∀ o ∈ os, ∀ x ∈ o.entries, ValBound x s) (count n : Nat) :
    Replay s (tableSelectors os count n) (fun r t => r.1.length = os.length ∧ (∀ m ∈ r.1, ListBound m t) ∧
      r.2.length = n ∧ ListBound r.2 t) := by
  unfold tableSelectors
  refine (masks_replay hs os bound).bind fun below t ht _ ⟨lb, hb⟩ => ?_
  refine (Replay.mapM (activeCell below count) ValBound valBound_grow (List.range n) ht fun k _ u hu tu =>
    activeCell_replay hu below count k fun m hm => listBound_grow (hb m hm) tu).bind fun active u hu tu ⟨la, ha⟩ =>
      Replay.pure hu ⟨lb, fun m hm => listBound_grow (hb m hm) tu.size, by simpa using la, ha⟩

/-- `mux sel on off` reads as `sel (on + off) + off`. -/
theorem mux_reads (w : Word → UInt64) (base : BaseWords w) (sel on off : Val) :
    Reads w (mux sel on off) (fun v => eval w v = eval w sel * (eval w on + eval w off) + eval w off) := by
  unfold mux
  split
  · rename_i h
    subst h
    exact Reads.pure w on (by rw [eval_constant, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  split
  · rename_i h
    subst h
    exact Reads.pure w off (by rw [eval_constant, zero_mul, zero_add])
  refine Reads.calc (v := eval w) (fun d => eval w sel * d + eval w off) (Emits.reads (add_emits w base.oneExt on off))
    fun d => ?_
  refine Reads.calc (v := eval w) (fun m => m + eval w off) (mul_reads w base.oneExt base.zeroExt sel d) fun m => ?_
  exact Emits.reads (add_emits w base.oneExt m off)

/-- Multiplies entry `t` by `g t` for each `t < count`. -/
def scaleRow (g : Nat → E) (count : Nat) (vs : List E) : List E :=
  (List.range count).foldl (fun vs t => vs.set t (vs.getD t 0 * g t)) vs

private theorem weightRowU_reads (w : Word → UInt64) (base : BaseWords w) (below : List (List Val)) (count k : Nat)
    (equality outside : Val) (ws : Array Val) :
    Reads w (weightRowU below count k equality outside ws) (fun out => arrayValues w out =
      scaleRow (fun t => eval w (below[t]!.getD k (.constant 0)) * (eval w equality + eval w outside) +
        eval w outside) count (arrayValues w ws)) := by
  let step := fun (a : Array Val) (t : Nat) => do
    return a.set! t (← a[t]!.mul (← mux (below[t]!.getD k (.constant 0)) equality outside))
  have loop := forIn_fold (m := Build) step (List.range count) ws
  simp only [step, bind_assoc, pure_bind] at loop
  simp only [weightRowU, loop, bind_pure]
  apply Reads.fold
  intro a t
  refine Reads.calc (v := eval w) (out := arrayValues w)
    (fun e => (arrayValues w a).set t ((arrayValues w a).getD t 0 * e)) (mux_reads w base _ equality outside)
    fun m => (mul_reads w base.oneExt base.zeroExt a[t]! m).bind
      (fun p => Reads.pure w (a.set! t p) (P := (· = a.set! t p)) rfl) fun p y hp hy => ?_
  rw [hy, arrayValues, Array.toList_set!, List.map_set, hp, eval_array_get]
  rfl

/-- The factor of table `t` at the round `((challenge, selector), k)`. -/
private def roundFactor (w : Word → UInt64) (below : List (List Val)) (bp : List E) (p : (Val × Val) × Nat)
    (t : Nat) : E :=
  eval w (below[t]!.getD p.2 (.constant 0)) * ((1 + bp.getD p.2 0 + eval w p.1.1) + (eval w p.1.1 + 1 + eval w p.1.2)) +
    (eval w p.1.1 + 1 + eval w p.1.2)

private theorem tableWeightCellsU_reads (w : Word → UInt64) (base : BaseWords w) (below : List (List Val))
    (count : Nat) (equalityPoint point active : List Val) :
    Reads w (tableWeightCellsU below count equalityPoint point active) (fun out => arrayValues w out =
      ((point.zip active).zipIdx).foldl (fun vs p => scaleRow (roundFactor w below (equalityPoint.map (eval w)) p)
        count vs) (List.replicate count 1)) := by
  let step := fun (ws : Array Val) (p : (Val × Val) × Nat) => do
    let equality ← (← (Val.constant 1).add equalityPoint[p.2]!).add p.1.1
    let outside ← (← p.1.1.add (.constant 1)).add p.1.2
    weightRowU below count p.2 equality outside ws
  have loop := forIn_fold (m := Build) step ((point.zip active).zipIdx) (Array.replicate count (.constant 1))
  simp only [step, bind_assoc] at loop
  simp only [tableWeightCellsU, loop, bind_pure]
  have init : arrayValues w (Array.replicate count (.constant 1)) = List.replicate count 1 := by
    simp [arrayValues, List.map_replicate]
  rw [← init]
  apply Reads.fold
  intro ws p
  let final := fun (equality outside : E) => scaleRow (fun t => eval w (below[t]!.getD p.2 (.constant 0)) *
    (equality + outside) + outside) count (arrayValues w ws)
  refine Reads.calc (v := eval w) (out := arrayValues w)
    (fun e => final (e + eval w p.1.1) (eval w p.1.1 + 1 + eval w p.1.2)) ?_ fun d => ?_
  · simpa only [eval_constant, eval_getElem!] using
      Emits.reads (add_emits w base.oneExt (.constant 1) equalityPoint[p.2]!)
  refine Reads.calc (v := eval w) (fun e => final e (eval w p.1.1 + 1 + eval w p.1.2))
    (Emits.reads (add_emits w base.oneExt d p.1.1)) fun equality => ?_
  refine Reads.calc (v := eval w) (fun e => final (eval w equality) (e + eval w p.1.2)) ?_ fun o => ?_
  · simpa only [eval_constant] using Emits.reads (add_emits w base.oneExt p.1.1 (.constant 1))
  exact Reads.calc (v := eval w) (fun e => final (eval w equality) e) (Emits.reads (add_emits w base.oneExt o p.1.2))
    fun outside => weightRowU_reads w base below count p.2 equality outside ws

private theorem scaleRow_from (g : Nat → E) (done left : List E) :
    (List.range' done.length left.length).foldl (fun vs t => vs.set t (vs.getD t 0 * g t)) (done ++ left) =
      done ++ left.mapIdx (fun i v => v * g (done.length + i)) := by
  induction left generalizing done with
  | nil => simp
  | cons v vs ih =>
    have get : (done ++ v :: vs).getD done.length 0 = v := by simp [List.getD]
    rw [List.length_cons, List.range'_succ, List.foldl_cons, get, List.set_append_right _ _ (Nat.le_refl _),
      Nat.sub_self, List.set_cons_zero]
    have rest := ih (done ++ [v * g done.length])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at rest
    rw [rest, List.mapIdx_cons]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem scaleRow_eq (g : Nat → E) (vs : List E) : scaleRow g vs.length vs = vs.mapIdx (fun t v => v * g t) := by
  simpa [scaleRow, List.range_eq_range'] using scaleRow_from g [] vs

private theorem scaleRow_length (g : Nat → E) (count : Nat) (vs : List E) :
    (scaleRow g count vs).length = vs.length := by
  unfold scaleRow
  generalize List.range count = ts
  induction ts generalizing vs with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih, List.length_set]

private theorem foldl_map_congr {α β γ : Type} (f : γ → α → γ) (g : γ → β → γ) (proj : α → β) (P : γ → Prop)
    (xs : List α) (init : γ) (hp : P init) (keep : ∀ x ∈ xs, ∀ v, P v → P (f v x))
    (same : ∀ x ∈ xs, ∀ v, P v → f v x = g v (proj x)) : xs.foldl f init = (xs.map proj).foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ← same x List.mem_cons_self init hp]
    exact ih _ (keep x List.mem_cons_self init hp) (fun y hy => keep y (List.mem_cons_of_mem _ hy))
      (fun y hy => same y (List.mem_cons_of_mem _ hy))

private theorem twice (x y : E) : x + y + y = x := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem outside_values (point active : List Val) (w : Word → UInt64) (pt : List E) (n : Nat)
    (hp : point.map (eval w) = pt ++ List.replicate n 0)
    (ha : active.map (eval w) = List.replicate pt.length 1 ++ List.replicate n 0) :
    (point.zip active).map (fun p => eval w p.1 + 1 + eval w p.2) = pt ++ List.replicate n 1 := by
  have lp : point.length = pt.length + n := by simpa using congrArg List.length hp
  have la : active.length = pt.length + n := by simpa using congrArg List.length ha
  apply List.ext_getElem (by simp [lp, la])
  intro j hj _
  have hj' : j < pt.length + n := by simpa [lp, la] using hj
  have xp := List.getElem_of_eq hp (by simpa [lp] using hj')
  have xa := List.getElem_of_eq ha (by simpa [la] using hj')
  simp only [List.getElem_map] at xp xa
  simp only [List.getElem_map, List.getElem_zip, xp, xa]
  by_cases lt : j < pt.length
  · simp only [List.getElem_append, List.length_replicate, lt, ↓reduceDIte, List.getElem_replicate, twice]
  · simp only [List.getElem_append, List.length_replicate, lt, ↓reduceDIte, List.getElem_replicate, zero_add, add_zero]

/-- The weights of a range at the point of the class continued by zeros, with the selectors `[k < H]`, are the stock
weights of the class. -/
private theorem weights_fold (w : Word → UInt64) {hs : List Nat} {below : List (List Val)}
    (inside : ∀ k t (ht : t < hs.length), eval w (below[t]!.getD k (.constant 0)) = if k < hs[t] then 1 else 0)
    (bp : List E) (point active : List Val) (pt : List E) (n : Nat) (tall : ∀ h ∈ hs, h ≤ pt.length)
    (hp : point.map (eval w) = pt ++ List.replicate n 0)
    (ha : active.map (eval w) = List.replicate pt.length 1 ++ List.replicate n 0) :
    ((point.zip active).zipIdx).foldl (fun vs p => scaleRow (roundFactor w below bp p) hs.length vs)
      (List.replicate hs.length 1) = tableWeights hs bp pt := by
  have extended := tableWeights_extended hs bp pt 0 n tall
  simp only [List.replicate_zero, List.append_nil] at extended
  rw [← extended]
  have ones : List.replicate hs.length (1 : E) = hs.map fun _ => 1 := by simp [List.map_const']
  rw [ones, tableWeights]
  have proj : ((point.zip active).zipIdx).map (fun p => (eval w p.1.1 + 1 + eval w p.1.2, p.2)) =
      (pt ++ List.replicate n 1).zipIdx := by
    rw [← outside_values point active w pt n hp ha, List.zipIdx_map]
    rfl
  rw [← proj]
  refine foldl_map_congr _ _ _ (fun vs => vs.length = hs.length) _ _ (by simp) (fun _ _ vs h => by
    rw [scaleRow_length, h]) fun p hit vs len => ?_
  obtain ⟨⟨c, a⟩, k⟩ := p
  obtain ⟨-, lt, e⟩ := List.mem_zipIdx hit
  simp only [Nat.zero_add, Nat.sub_zero] at lt e
  rw [← len, scaleRow_eq]
  apply List.ext_getElem (by simp [len])
  intro t h₁ h₂
  have ht : t < hs.length := by simpa [len] using h₂
  simp only [List.getElem_mapIdx, List.getElem_zipWith, roundFactor, inside k t ht]
  congr 1
  split_ifs with below
  · have la : k < active.length := by simpa using (List.length_zip ▸ lt).trans_le (Nat.min_le_right _ _)
    have klt : k < pt.length := below.trans_le (tall _ (List.getElem_mem ht))
    have one : eval w a = 1 := by
      have xa := List.getElem_of_eq ha (by simpa using la)
      simp only [List.getElem_map] at xa
      rw [show a = active[k] by simpa using congrArg Prod.snd e, xa]
      simp only [List.getElem_append, List.length_replicate, klt, ↓reduceDIte, List.getElem_replicate]
    rw [one, one_mul, twice, twice]
  · rw [zero_mul, zero_add]

/-- At one-hots that read as the heights `hs`, at the point `pt` of the class continued by `n` zeros, and at the
selectors `[k < |pt|]`, the weights of the tables read as the stock weights of the class. -/
theorem tableWeightCellsU_stock (w : Word → UInt64) (base : BaseWords w) {os : List OneHot} {hs : List Nat}
    (heights : List.Forall₂ (OneHotAt w) os hs) {below : List (List Val)}
    (masks : below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os hs)
    (equalityPoint point active : List Val) (pt : List E) (n : Nat) (tall : ∀ h ∈ hs, h ≤ pt.length)
    (hp : point.map (eval w) = pt ++ List.replicate n 0)
    (ha : active.map (eval w) = List.replicate pt.length 1 ++ List.replicate n 0) :
    Reads w (tableWeightCellsU below os.length equalityPoint point active) (fun out =>
      arrayValues w out = tableWeights hs (equalityPoint.map (eval w)) pt) := by
  rw [heights.length_eq]
  exact (tableWeightCellsU_reads w base below hs.length equalityPoint point active).imp fun out h => by
    rw [h, weights_fold w (inside_values w heights masks) _ point active pt n tall hp ha]

private theorem weightRowU_replay {s : Builder} (hs : Allocated s) (below : List (List Val)) (count k : Nat)
    (equality outside : Val) (ws : Array Val) (hb : ∀ m ∈ below, ListBound m s) (he : ValBound equality s)
    (ho : ValBound outside s) (hw : SizedWeights count ws s) :
    Replay s (weightRowU below count k equality outside ws) (SizedWeights count) := by
  let step := fun (a : Array Val) (t : Nat) => do
    return a.set! t (← a[t]!.mul (← mux (below[t]!.getD k (.constant 0)) equality outside))
  have loop := forIn_fold (m := Build) step (List.range count) ws
  simp only [step, bind_assoc, pure_bind] at loop
  simp only [weightRowU, loop, bind_pure]
  refine Replay.listFold _ ws hs hw fun t _ b hb' sb a ha => ?_
  refine (mux_replay hb' (valBound_grow (getD_bound (row_bound hb t) k) sb) (valBound_grow he sb)
    (valBound_grow ho sb)).bind fun m c hc bc hm => ?_
  have prev := listBound_index (ha.1.lift bc) t
  rw [Array.getElem!_toList] at prev
  refine (mul_replay hc a[t]! m prev hm).bind fun v d hd cd hv => Replay.pure hd ⟨fun z hz => ?_, by simpa using ha.2⟩
  rw [Array.toList_set!] at hz
  exact (List.mem_or_eq_of_mem_set hz).elim (fun hm' => ((ha.1 z hm').lift bc).lift cd) (fun e => e ▸ hv)

theorem tableWeightCellsU_replay {s : Builder} (hs : Allocated s) (below : List (List Val)) (count : Nat)
    (equalityPoint point active : List Val) (hb : ∀ m ∈ below, ListBound m s) (he : ListBound equalityPoint s)
    (hp : ListBound point s) (ha : ListBound active s) :
    Replay s (tableWeightCellsU below count equalityPoint point active) (SizedWeights count) := by
  let step := fun (ws : Array Val) (p : (Val × Val) × Nat) => do
    let equality ← (← (Val.constant 1).add equalityPoint[p.2]!).add p.1.1
    let outside ← (← p.1.1.add (.constant 1)).add p.1.2
    weightRowU below count p.2 equality outside ws
  have loop := forIn_fold (m := Build) step ((point.zip active).zipIdx) (Array.replicate count (.constant 1))
  simp only [step, bind_assoc] at loop
  simp only [tableWeightCellsU, loop, bind_pure]
  have init : SizedWeights count (Array.replicate count (.constant 1)) s := by
    refine ⟨fun v hv => ?_, by simp⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa only [Array.toList_replicate] using hv)
    exact constant_bound 1 s
  refine Replay.listFold _ _ hs init fun p hit b hb' sb ws hw => ?_
  have pair := List.of_mem_zip (List.fst_mem_of_mem_zipIdx hit)
  have hc := valBound_grow (hp _ pair.1) sb
  have ha' := valBound_grow (ha _ pair.2) sb
  refine (add_replay hb' _ _ (constant_bound 1 b) (valBound_grow (listBound_index he p.2) sb)).bind
    fun d c hc' bc hd => (add_replay hc' d p.1.1 hd (hc.lift bc)).bind fun e q hq cq heq => ?_
  refine (add_replay hq p.1.1 _ ((hc.lift bc).lift cq) (constant_bound 1 q)).bind
    fun f r hr qr hf => (add_replay hr f p.1.2 hf (((ha'.lift bc).lift cq).lift qr)).bind fun o u hu ru ho => ?_
  exact weightRowU_replay hu below count p.2 e o ws
    (fun m hm => listBound_grow (hb m hm) (sb.trans (bc.size.trans (cq.size.trans (qr.size.trans ru.size)))))
    ((heq.lift qr).lift ru) ho ⟨(((hw.1.lift bc).lift cq).lift qr).lift ru, hw.2⟩

theorem tableSelectors_raw (w : Word → UInt64) (base : BaseWords w) (os : List OneHot) (count n : Nat) :
    RawAction w (tableSelectors os count n) := by
  unfold tableSelectors
  exact (RawAction.mapList _ (fun o => (mask_reads w base o).raw) os).bind fun below =>
    (RawAction.mapList _ (fun k => (activeCell_reads w base below count k).raw) _).bind fun _ => Reads.pure w _ trivial

theorem tableWeightCellsU_raw (w : Word → UInt64) (base : BaseWords w) (below : List (List Val)) (count : Nat)
    (equalityPoint point active : List Val) :
    RawAction w (tableWeightCellsU below count equalityPoint point active) :=
  (tableWeightCellsU_reads w base below count equalityPoint point active).raw

end VerifierCircuit.Proof
