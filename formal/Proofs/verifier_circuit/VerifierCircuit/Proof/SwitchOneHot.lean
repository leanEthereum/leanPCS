module

public import VerifierCircuit.Proof.MerkleIndex
public import VerifierCircuit.Proof.WalkFolds
public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.FinishHeight
public import LeanPCS.Spec.VerifierCircuit.Class
import LeanPcs.Field
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas

/-! # The one-hot of a size

Each assignment that satisfies the recording of `OneHot.new low high value` reads its entries as the indicator of
one index `k ≤ high - low` (`oneHot_checked`). The equality table of the index bits is the indicator of their number
(`eqKernel_bits`), and the entries past `high - low` are zero, so the number is at most `high - low`. A successful
run has its hint in `low..=high` and the largest value `high` (`OneHot.new_bounds`, `OneHot.new_high`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit

/-- The indicator of `k` among the first `n` indices. -/
def indicator (n k : Nat) : List E := (List.range n).map fun j => if j = k then 1 else 0

theorem bitsNat_append (xs : List Bool) (b : Bool) :
    bitsNat (xs ++ [b]) = bitsNat xs + b.toNat * 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsNat]
  | cons x xs ih =>
    simp only [List.cons_append, bitsNat_cons, ih, List.length_cons, pow_succ]
    ring

/-- The equality table of bits is the indicator of their number, the first bit the lowest. -/
theorem eqKernel_bits (bs : List Bool) :
    Spec.Verifier.eqKernel (bs.map fun b => if b then 1 else 0) = indicator (2 ^ bs.length) (bitsNat bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [Spec.Verifier.eqKernel, indicator, bitsNat]
  | append_singleton xs b ih =>
    have lt := bitsNat_lt xs
    rw [List.map_append, Spec.Verifier.eqKernel, List.foldl_append, ← Spec.Verifier.eqKernel, ih,
      bitsNat_append, List.length_append, List.length_singleton, pow_succ, Nat.mul_two]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, indicator, List.range_add,
      List.map_append, List.map_map]
    cases b
    · congr 1
      · apply List.map_congr_left; intro j _; simp
      · apply List.map_congr_left; intro j _; simp; omega
    · congr 1
      · apply List.map_congr_left; intro j hj
        simp only [List.mem_range] at hj
        have : j ≠ bitsNat xs + 2 ^ xs.length := by omega
        simp [this, CharTwo.add_self_eq_zero]
      · apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, Bool.toNat_true, Nat.one_mul, ite_true, mul_one]
        congr 1
        exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- Each assignment that satisfies the recording of the one-hot of `value` in `low..=high` reads its entries as the
indicator of one index `k ≤ high - low`. -/
theorem oneHot_checked {s : Builder} (hs : Allocated s) (low high value : Nat) :
    Checked s (OneHot.new low high value)
      (fun o t => o.low = low ∧ ∀ x ∈ o.entries, ValBound x t)
      (fun w o => ∃ k ≤ high - low, o.entries.map (eval w) = indicator (high - low + 1) k) := by
  unfold OneHot.new
  refine Checked.guard fun order => ?_
  refine Checked.guard fun fits => ?_
  refine Checked.seq (booleans_checked hs _) fun bits t ht st ⟨ids, hids, hlen, hb⟩ => ?_
  have hbits : ListBound bits t := by
    subst hids
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact ofWord_bound ht (hb i hi)
  refine Checked.seq (Checked.ofReplay (eqKernel_replay ht bits hbits) (fun w base => eqKernel_reads w base bits))
    fun entries u hu su hent => ?_
  refine Checked.seq (Checked.loop (entries.drop (high - low + 1)) PUnit.unit _
    (fun _ _ q => u.values.size ≤ q.values.size) (fun w pre _ => ∀ x ∈ pre, eval w x = 0) hu (Nat.le_refl _)
    (fun _ _ => by simp) fun pre x rest _ q hxs hq uq => ?_) fun _ v hv _ uv => ?_
  · have hx : x ∈ entries := List.mem_of_mem_drop (hxs ▸ List.mem_append_right pre List.mem_cons_self)
    refine Checked.seq (Checked.assertEq hq (valBound_grow (hent x hx) uq) (constant_bound 0 q))
      fun _ q' hq' qq' _ => Checked.pure hq' ⟨PUnit.unit, rfl, uq.trans qq'⟩ fun w _ e h => ⟨PUnit.unit, rfl, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h y hy
    · obtain rfl := List.mem_singleton.mp hy
      simpa using e
  refine Checked.pure hv ⟨rfl, fun x hx => valBound_grow (hent x (List.mem_of_mem_take hx)) uv⟩ ?_
  intro w base zeros values ⟨ids', hbits', bit⟩
  let bs := ids'.map fun i => decide ((⟨w i⟩ : K) = 1)
  have hpoint : bits.map (eval w) = bs.map fun b => if b then 1 else 0 := by
    rw [hbits', List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, ofWord_eval w base.zero]
    rcases bit i hi with h | h <;> rw [h] <;> simp [LeanPcs.Field.ofK_zero, LeanPcs.Field.ofK_one]
  have hwidth : bs.length = log2Ceil (high - low + 1) := by
    have := congrArg List.length (hids.symm.trans hbits')
    simp only [List.length_map] at this hlen
    simp only [bs, List.length_map, ← this, hlen, List.length_range]
  rw [hpoint, eqKernel_bits, hwidth] at values
  have fill : high - low + 1 ≤ 2 ^ log2Ceil (high - low + 1) := (log2Ceil_le _ _).mp (Nat.le_refl _)
  have size : entries.length = 2 ^ log2Ceil (high - low + 1) := by
    simpa [indicator] using congrArg List.length values
  have below : bitsNat bs < high - low + 1 := by
    refine Nat.lt_of_not_le fun above => ?_
    have inside : bitsNat bs < entries.length := size ▸ hwidth ▸ bitsNat_lt bs
    have one : eval w entries[bitsNat bs] = 1 := by
      have := congrArg (·[bitsNat bs]?) values
      simp only [List.getElem?_map, List.getElem?_eq_getElem inside, indicator] at this
      simpa [List.getElem?_range (hwidth ▸ bitsNat_lt bs)] using this
    have mem : entries[bitsNat bs] ∈ entries.drop (high - low + 1) := by
      rw [List.mem_iff_getElem]
      refine ⟨bitsNat bs - (high - low + 1), by simp only [List.length_drop]; omega, ?_⟩
      simp only [List.getElem_drop, Nat.add_sub_cancel' above]
    exact one_ne_zero (one.symm.trans (zeros _ mem))
  refine ⟨bitsNat bs, Nat.le_of_lt_succ below, ?_⟩
  rw [List.map_take, values, indicator, ← List.map_take, List.take_range, Nat.min_eq_left fill, indicator]

/-- A run of `mapM` gives one output for each input. -/
theorem mapM_run_length {α β : Type} (f : α → Build β) (xs : List α) {s t : Builder} {ys : List β}
    (run : (xs.mapM f).run s = some (ys, t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => simp only [List.mapM_nil] at run; cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨y, u⟩, _, rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at rest
    obtain ⟨⟨zs, v⟩, rz, last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    simp [ih rz]

/-- The equality table of `n` points has `2^n` entries. -/
theorem eqKernel_length (pt : List Val) {s t : Builder} {out : List Val}
    (run : (eqKernel pt).run s = some (out, t)) : out.length = 2 ^ pt.length := by
  unfold eqKernel at run
  generalize hlow : [Val.constant 1] = low at run
  have len : low.length = 1 := by rw [← hlow]; rfl
  rw [← Nat.mul_one (2 ^ pt.length), ← len]
  clear hlow len
  induction pt generalizing low s with
  | nil => cases run; simp
  | cons r pt ih =>
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨mid, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at first
    obtain ⟨⟨pairs, v⟩, rp, last⟩ := Option.bind_eq_some_iff.mp first
    cases last
    rw [ih _ rest]
    simp only [List.length_append, List.length_map, mapM_run_length _ _ rp, List.length_cons, pow_succ]
    ring

private theorem booleans_length {bs : List Bool} {s t : Builder} {l : List Val}
    (run : (booleans bs).run s = some (l, t)) : l.length = bs.length := by
  unfold booleans at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨ids, u⟩, ri, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, v⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  simp [mapM_run_length _ _ ri]

/-- A successful run of `OneHot.new low high value` has its hint in `low..=high`. The one-hot holds `low`, `value`
and `high - low + 1` entries. -/
theorem OneHot.new_bounds {low high value : Nat} {s t : Builder} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) :
    low ≤ value ∧ value ≤ high ∧ o.low = low ∧ o.value = value ∧ o.entries.length = high - low + 1 := by
  have fill : high - low + 1 ≤ 2 ^ log2Ceil (high - low + 1) := (log2Ceil_le _ _).mp (Nat.le_refl _)
  unfold OneHot.new at run
  by_cases order : low ≤ high ∧ low ≤ value ∧ value ≤ high
  · have fits : value - low < 2 ^ log2Ceil (high - low + 1) := by omega
    simp only [guard, order, fits, and_self, ite_true, pure_bind, StateT.run_bind] at run
    obtain ⟨⟨bits, u⟩, rb, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨entries, v⟩, re, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_, x⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    refine ⟨order.2.1, order.2.2, rfl, rfl, ?_⟩
    rw [List.length_take, eqKernel_length _ re, booleans_length rb, List.length_map, List.length_range]
    exact Nat.min_eq_left fill
  · simp [guard, order, StateT.run_failure] at run

/-- The one-hot of a successful run of `OneHot.new low high value` has the largest value `high`. -/
theorem OneHot.new_high {low high value : Nat} {s t : Builder} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) : o.high = high := by
  obtain ⟨_, _, hl, _, hn⟩ := OneHot.new_bounds run
  unfold OneHot.high
  omega

/-- The sums of each suffix of `es`, the longest first. -/
def suffixSums : List E → List E
  | [] => []
  | x :: xs => (x + xs.sum) :: suffixSums xs

theorem foldl_sums (es : List E) :
    es.reverse.foldl (fun (p : List E × E) x => ((p.2 + x) :: p.1, p.2 + x)) ([], 0) = (suffixSums es, es.sum) := by
  rw [List.foldl_reverse]
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    simp only [suffixSums, List.sum_cons, add_comm]

private theorem sum_indicator (a m k : Nat) :
    ((List.range' a m).map fun j => if j = k then (1 : E) else 0).sum = if a ≤ k ∧ k < a + m then 1 else 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih]
    split_ifs <;> first | omega | simp

private theorem suffixSums_range (a m k : Nat) (hk : k < a + m) :
    suffixSums ((List.range' a m).map fun j => if j = k then (1 : E) else 0) =
      (List.range' a m).map fun j => if j ≤ k then 1 else 0 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, suffixSums, sum_indicator, ih (a + 1) (by omega)]
    congr 1
    split_ifs <;> first | omega | simp

/-- The suffix sums of the indicator of `k`, past its first entry: `1` at each place below `k`. -/
theorem suffixSums_indicator (n k : Nat) (hk : k < n) :
    suffixSums ((indicator n k).drop 1) = (List.range (n - 1)).map fun t => if t < k then 1 else 0 := by
  rw [indicator, ← List.map_drop, List.range_eq_range', List.drop_range', suffixSums_range _ _ _ (by omega),
    List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Nat.zero_add]
  split_ifs <;> first | omega | rfl

/-- The mask of a one-hot reads as the constant one below `low` and, above it, as the sums of the entries above each
place. At the indicator of `k` it is `[j < low + k]`. -/
theorem mask_checked {s : Builder} (hs : Allocated s) (o : OneHot) (ho : ∀ x ∈ o.entries, ValBound x s) :
    Checked s o.mask (fun m t => ∀ x ∈ m, ValBound x t)
      (fun w m => m.map (eval w) = List.replicate o.low 1 ++ suffixSums ((o.entries.map (eval w)).drop 1)) := by
  unfold OneHot.mask
  let value (w : Word → UInt64) (p : List Val × Val) : List E × E := (p.1.map (eval w), eval w p.2)
  let step (w : Word → UInt64) (p : List E × E) (x : Val) : List E × E := ((p.2 + eval w x) :: p.1, p.2 + eval w x)
  refine Checked.seq (Checked.ofReplay (Replay.listFold _ _ hs
    (P := fun (p : List Val × Val) t => (∀ x ∈ p.1, ValBound x t) ∧ ValBound p.2 t)
    ⟨by simp, constant_bound 0 s⟩ ?_) (fun w base => Reads.fold w _ (value w) (step w) ?_ _ _))
    fun p t ht st hp => ?_
  · rintro x hx b hb sb ⟨m, a⟩ ⟨hm, ha⟩
    have hxb : ValBound x b := valBound_grow (ho x (List.mem_of_mem_drop (List.mem_reverse.mp hx))) sb
    refine (add_replay hb a x ha hxb).bind fun v c hc bc hv => Replay.pure hc ⟨fun y hy => ?_, hv⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact (hm y hy).lift bc
  · rintro ⟨m, a⟩ x
    exact (Emits.reads (add_emits w base.oneExt a x)).bind (Q := fun v y => y = (v :: m, v))
      (fun v => Reads.pure w _ rfl) (fun v y hv hy => by subst hy; simp [value, step, hv])
  · obtain ⟨above, rest⟩ := p
    refine Checked.pure ht (fun x hx => ?_) (fun w _ fold => ?_)
    · rcases List.mem_append.mp hx with h | h
      · obtain rfl := List.eq_of_mem_replicate h
        exact constant_bound 1 t
      · exact hp.1 x h
    · have key : List.foldl (step w) (value w ([], Val.constant 0)) (List.drop 1 o.entries).reverse =
          (suffixSums ((o.entries.map (eval w)).drop 1), ((o.entries.map (eval w)).drop 1).sum) := by
        rw [← foldl_sums, ← List.map_drop, ← List.map_reverse, List.foldl_map]
        simp only [value, List.map_nil, eval_constant]
        rfl
      rw [key] at fold
      simp only [value, Prod.mk.injEq] at fold
      simp [fold.1]

/-- At the indicator of `k`, the mask is `[j < low + k]` for each `j` below `low + n - 1`. -/
theorem mask_of_indicator (low n k : Nat) (hk : k < n) :
    List.replicate low (1 : E) ++ suffixSums ((indicator n k).drop 1) =
      (List.range (low + (n - 1))).map fun j => if j < low + k then 1 else 0 := by
  rw [suffixSums_indicator n k hk, List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.ext_getElem (by simp) fun j _ hj => by simp at hj; simp; omega
  · apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Nat.add_lt_add_iff_left]

/-- A fold whose step keeps a bound and moves a value by `step`. -/
private theorem foldlM_checked {α β : Type} (f : β → α → Build β) (B : β → Builder → Prop)
    (value : (Word → UInt64) → β → E) (step : (Word → UInt64) → E → α → E) (xs : List α) {s : Builder} (b₀ : β)
    (hs : Allocated s) (h₀ : B b₀ s)
    (each : ∀ x ∈ xs, ∀ b t, Allocated t → s.values.size ≤ t.values.size → B b t →
      Checked t (f b x) B (fun w b' => value w b' = step w (value w b) x)) :
    Checked s (xs.foldlM f b₀) B (fun w b => value w b = xs.foldl (step w) (value w b₀)) := by
  induction xs generalizing s b₀ with
  | nil => exact Checked.pure hs h₀ fun _ _ => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine (each x (by simp) b₀ s hs (Nat.le_refl _) h₀).bind (fun b t ht st hb => ?_)
      (Q := fun b w c => value w c = xs.foldl (step w) (value w b)) fun w b c _ p q => by rw [q, p, List.foldl_cons]
    exact ih b ht hb fun y hy b' u hu tu hb' => each y (by simp [hy]) b' u hu (st.trans tu) hb'

/-- The sum of the products `weight * value` of a list of pairs `(value, weight)`. -/
def pairSum (w : Word → UInt64) (d : List (Val × Val)) : E := (d.map fun p => eval w p.2 * eval w p.1).sum

private def PairBound (d : List (Val × Val)) (t : Builder) : Prop := ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t

private theorem addTo_checked {s : Builder} (hs : Allocated s) (d : List (Val × Val)) (entry value : Val)
    (hd : PairBound d s) (he : ValBound entry s) (hv : ValBound value s) :
    Checked s (OneHot.addTo d entry value) PairBound
      (fun w d' => pairSum w d' = pairSum w d + eval w entry * eval w value) := by
  induction d generalizing s with
  | nil =>
    refine Checked.pure hs (fun p hp => ?_) fun w _ => by simp [pairSum]
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hv, he⟩
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    rw [OneHot.addTo]
    split
    · rename_i same
      subst same
      refine Checked.seq (add_checked hs (hd _ List.mem_cons_self).2 he) fun x t ht st hx => ?_
      refine Checked.pure ht (fun q hq => ?_) fun w _ e => ?_
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨valBound_grow (hd _ List.mem_cons_self).1 st, hx⟩
        · exact ⟨valBound_grow (hd q (List.mem_cons_of_mem _ hq)).1 st,
            valBound_grow (hd q (List.mem_cons_of_mem _ hq)).2 st⟩
      · simp only [pairSum, List.map_cons, List.sum_cons, e]
        ring
    · refine Checked.seq (ih hs (fun q hq => hd q (List.mem_cons_of_mem _ hq)) he hv) fun r t ht st hr => ?_
      refine Checked.pure ht (fun q hq => ?_) fun w _ e => ?_
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨valBound_grow (hd _ List.mem_cons_self).1 st, valBound_grow (hd _ List.mem_cons_self).2 st⟩
        · exact hr q hq
      · simp only [pairSum, List.map_cons, List.sum_cons] at e ⊢
        rw [e]
        ring

theorem foldl_add {α : Type} (f : α → E) (c : E) (xs : List α) :
    xs.foldl (fun c p => c + f p) c = c + (xs.map f).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem pairSum_filter (w : Word → UInt64) (d : List (Val × Val)) :
    pairSum w (d.filter (·.1 ≠ .constant 0)) = pairSum w d := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    unfold pairSum at ih ⊢
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    · rename_i h
      have zero : p.1 = .constant 0 := by simpa using h
      rw [ih, List.map_cons, List.sum_cons, zero, eval_constant, mul_zero, zero_add]

private theorem sum_mul_right {α : Type} (f : α → E) (c : E) (xs : List α) :
    (xs.map fun p => f p * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

/-- The sum of each entry times its value. -/
def weighted (w : Word → UInt64) (entries values : List Val) : E :=
  ((entries.zip values).map fun p => eval w p.1 * eval w p.2).sum

/-- `select` reads as the sum of each entry times its value, where the entries sum to one. -/
theorem select_checked {s : Builder} (hs : Allocated s) (o : OneHot) (values : List Val)
    (ho : ∀ x ∈ o.entries, ValBound x s) (hv : ∀ x ∈ values, ValBound x s) :
    Checked s (o.select values) ValBound
      (fun w v => (o.entries.map (eval w)).sum = 1 → eval w v = weighted w o.entries values) := by
  unfold OneHot.select
  refine Checked.guard fun hlen => ?_
  cases values with
  | nil => exact ⟨fun he => by simp at he⟩
  | cons first rest =>
    simp only
    split
    · rename_i same
      refine Checked.pure hs (hv first List.mem_cons_self) fun w _ one => ?_
      have each : ∀ p ∈ o.entries.zip (first :: rest), eval w p.1 * eval w p.2 = eval w p.1 * eval w first := by
        intro p hp
        rw [of_decide_eq_true (List.all_eq_true.mp same p.2 (List.of_mem_zip hp).2)]
      have fst : (o.entries.zip (first :: rest)).map (fun p => eval w p.1) = o.entries.map (eval w) := by
        rw [show (fun p : Val × Val => eval w p.1) = eval w ∘ Prod.fst from rfl, ← List.map_map,
          List.map_fst_zip (by simp [hlen])]
      rw [weighted, List.map_congr_left each, sum_mul_right, fst, one, one_mul]
    · refine Checked.seq (foldlM_checked _ PairBound pairSum
        (fun w c (p : Val × Val) => c + eval w p.1 * eval w p.2) _ [] hs (fun _ h => nomatch h)
        fun p hp d t ht st hd => ?_)
        fun d t ht st hd => ?_
      · obtain ⟨he, hx⟩ := List.of_mem_zip hp
        exact addTo_checked ht d p.1 p.2 hd (valBound_grow (ho _ he) st) (valBound_grow (hv _ hx) st)
      · refine (foldlM_checked _ ValBound (fun w a => eval w a) (fun w c (p : Val × Val) => c + eval w p.2 * eval w p.1)
          _ (Val.constant 0) ht (constant_bound 0 t)
          fun p hp a u hu tu ha => ?_).imp (fun _ _ _ _ h => h) fun w a _ fold sums _ => ?_
        · have hp' := hd p (List.mem_of_mem_filter hp)
          refine Checked.seq (mul_checked hu (valBound_grow hp'.2 tu) (valBound_grow hp'.1 tu))
            fun m v hv' uv hm => ?_
          exact (add_checked hv' (valBound_grow ha uv) hm).imp (fun _ _ _ _ h => h) fun w x _ e e' => by rw [e, e']
        · rw [fold, foldl_add, eval_constant, zero_add]
          change pairSum w (d.filter _) = _
          rw [pairSum_filter, sums, foldl_add]
          simp [pairSum, weighted]

private theorem indicator_succ_zero (n : Nat) : indicator (n + 1) 0 = 1 :: List.replicate n 0 := by
  rw [indicator, List.range_succ_eq_map, List.map_cons, List.map_map, ite_eq_left_of_eq_true _ _ (eq_self 0)]
  congr 1
  exact List.ext_getElem (by simp) fun j _ _ => by simp

private theorem indicator_succ_succ (n k : Nat) : indicator (n + 1) (k + 1) = 0 :: indicator n k := by
  rw [indicator, indicator, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def]

private theorem weighted_cons (w : Word → UInt64) (e v : Val) (es vs : List Val) :
    weighted w (e :: es) (v :: vs) = eval w e * eval w v + weighted w es vs := by
  simp [weighted]

private theorem weighted_zero (w : Word → UInt64) :
    ∀ (es vs : List Val), es.map (eval w) = List.replicate vs.length 0 → weighted w es vs = 0
  | [], _, _ | _ :: _, [], _ => by simp [weighted]
  | e :: es, v :: vs, h => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at h
    rw [weighted_cons, h.1, zero_mul, zero_add, weighted_zero w es vs h.2]

/-- At the indicator of `k`, the sum of each entry times its value is the value at `k`. -/
theorem weighted_indicator (w : Word → UInt64) :
    ∀ (entries values : List Val) (k : Nat), entries.map (eval w) = indicator values.length k →
      (hk : k < values.length) → weighted w entries values = eval w values[k]
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _ :: _, _, he, _ => by simp [indicator] at he
  | e :: es, v :: vs, 0, he, _ => by
    rw [List.length_cons, indicator_succ_zero, List.map_cons, List.cons.injEq] at he
    rw [weighted_cons, he.1, one_mul, weighted_zero w es vs he.2, add_zero, List.getElem_cons_zero]
  | e :: es, v :: vs, k + 1, he, hk => by
    rw [List.length_cons, indicator_succ_succ, List.map_cons, List.cons.injEq] at he
    rw [weighted_cons, he.1, zero_mul, zero_add, weighted_indicator w es vs k he.2 (by simpa using hk),
      List.getElem_cons_succ]

end VerifierCircuit.Proof
