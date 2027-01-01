module

public import VerifierCircuit.Proof.WhirQueriesU
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas

/-! # The windows of one query sample

`addWindows` splits the three limbs of a sample into 192 bits. With several tree heights it packs the prefixes
`P_t = Σ_(j < t) b_j x^j` and reads the window of `d` bits at `a` as `(P_(a + d) + P_a) x^(-a)` (`prefixPack_window`),
across the limbs, since each power of `x` is a word of `K`. With one tree height it packs the window. Each window of
`d ≤ 64` bits reads as the integer of these bits (`addWindows_reads`), and the windows of each height extend the stock
indices of the samples by one sample (`stockIndices_snoc`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open Spec.Verifier (eToNat)

/-- The prefix pack `P_t` of the bits of `N`: `Σ_(j < t) b_j x^j`. -/
def prefixPack (N : Nat) : Nat → E
  | 0 => 0
  | t + 1 => prefixPack N t + (if N.testBit t then 1 else 0) * gen ^ t

private theorem ofBits_two_pow : ∀ i < 64, K.ofBits 2 ^ i = K.ofBits (2 ^ i)
  | 0, _ => rfl
  | i + 1, h => by
    rw [pow_succ, ofBits_two_pow i (by omega), show K.ofBits 2 = K.ofBits (2 ^ 1) from rfl,
      ofBits_two_pow_mul (by omega)]

theorem gen_pow {i : Nat} (hi : i < 64) : gen ^ i = eOfNat (2 ^ i) := by
  rw [gen, eOfNat, eOfNat, ← LeanPcs.Field.ofK_pow, ofBits_two_pow i hi]

private theorem mod_two_pow_succ (x d : Nat) :
    x % 2 ^ (d + 1) = x % 2 ^ d + if x.testBit d then 2 ^ d else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ d) with h | h <;> simp [h]

/-- The window identity: `(P_(a + d) + P_a) x^(-a)` is the integer of the `d` bits of `N` from `a`. -/
theorem prefixPack_window (N a : Nat) {d : Nat} (hd : d ≤ 64) :
    (prefixPack N (a + d) + prefixPack N a) * (gen ^ a)⁻¹ = eOfNat ((N >>> a) % 2 ^ d) := by
  induction d with
  | zero => simp only [LeanPcs.Field.add_self_E, zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mod_one]; rfl
  | succ d ih =>
    have ne : gen ^ a ≠ 0 := pow_ne_zero _ (by decide)
    rw [← Nat.add_assoc, prefixPack, add_right_comm, add_mul, ih (by omega), mod_two_pow_succ,
      Nat.testBit_shiftRight, pow_add, mul_comm (gen ^ a), ← mul_assoc, mul_assoc _ (gen ^ a),
      mul_inv_cancel₀ ne, mul_one]
    have lt : (N >>> a) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    cases N.testBit (a + d)
    · simp
    · simp only [↓reduceIte, one_mul]
      rw [gen_pow (by omega), Nat.add_comm, eOfNat, eOfNat, eOfNat, K.ofBits_two_pow_add lt, LeanPcs.Field.ofK_add,
        add_comm]

private theorem bits_checked {s : Builder} (hs : Allocated s) {i : Word} (hi : i < s.values.size) :
    Checked s (bits i 0)
      (fun l b => ∃ ids : List Word, l = ids.map Val.ofWord ∧ ids.length = 64 ∧ ∀ j ∈ ids, j < b.values.size)
      (fun w l => ∃ ids : List Word, l = ids.map Val.ofWord ∧ ids.map w = bitValues (w i) 0 64) := by
  obtain ⟨ids, t, run, len, bounds, _, checks⟩ := bits_replay hs i hi 0 (by decide)
  constructor
  intro l b he
  rw [run] at he
  cases he
  refine ⟨checks.allocated, checks.size, ⟨ids, rfl, len, bounds⟩, fun w base hw => ?_⟩
  obtain ⟨cp, _, window⟩ := (checks.copies w ⟨base.zero, base.one⟩ hw.1).mp hw.2
  exact ⟨⟨checks.back w ⟨base.zero, base.one⟩ hw.1, cp⟩, ids, rfl, by rw [window, len]⟩

private theorem testBit_words (w : Word → UInt64) (ws : Ext) {m j : Nat} (hm : m < 3)
    (hj : j < 64) : (eToNat (readExt w ws)).testBit (64 * m + j) = (w ws[m]).toNat.testBit j := by
  have e : eToNat (readExt w ws) =
      2 ^ 64 * (2 ^ 64 * (w ws[2]).toNat + (w ws[1]).toNat) + (w ws[0]).toNat := by
    simp [eToNat, Spec.Verifier.kToNat, readExt, E.limb]
    omega
  rw [e, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt _),
    Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt _)]
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show 64 * 2 + j - 64 - 64 = j by omega]

private theorem limb_bits (w : Word → UInt64) (ws : Ext) {k : Nat} (hk : k ≤ 3) :
    (ws.toList.take k).flatMap (fun l => bitValues (w l) 0 64) =
      (List.range (64 * k)).map fun p => bitWord ((eToNat (readExt w ws)).testBit p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.take_add_one, List.flatMap_append, ih (by omega), Nat.mul_succ, List.range_add,
      List.map_append, List.map_map]
    congr 1
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, bitValues,
      Nat.zero_add, Function.comp_def]
    refine List.map_congr_left fun j hj => ?_
    rw [testBit_words w ws (by omega) (List.mem_range.mp hj)]
    simp

private theorem bitsMap_checked {s : Builder} (hs : Allocated s) (xs : List Word)
    (hxs : ∀ l ∈ xs, l < s.values.size) :
    Checked s (xs.mapM (bits · 0))
      (fun ys b => ∃ ids : List Word, ys.flatten = ids.map Val.ofWord ∧ ids.length = 64 * xs.length ∧
        ∀ j ∈ ids, j < b.values.size)
      (fun w ys => ∃ ids : List Word, ys.flatten = ids.map Val.ofWord ∧
        ids.map w = xs.flatMap fun l => bitValues (w l) 0 64) := by
  induction xs generalizing s with
  | nil => exact Checked.pure hs ⟨[], rfl, rfl, by simp⟩ fun _ _ => ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine Checked.seq (bits_checked hs (hxs x (by simp))) fun l t ht st ⟨ids, hl, len, hb⟩ => ?_
    refine Checked.seq (ih ht fun y hy => Nat.lt_of_lt_of_le (hxs y (by simp [hy])) st)
      fun ys u hu tu ⟨ids', hys, len', hb'⟩ => ?_
    refine Checked.pure hu ⟨ids ++ ids', by simp [hl, hys],
      by simp only [List.length_append, len, len', List.length_cons]; omega,
      fun j hj => ?_⟩
      fun w _ ⟨jds', hy', hw'⟩ ⟨jds, hl', hw⟩ => ⟨jds ++ jds', by simp [hl', hy'], by simp [hw, hw']⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact Nat.lt_of_lt_of_le (hb j hj) tu
    · exact hb' j hj

/-- The bits of the first `k` limbs of a sample are words whose values are the bits of the sample's integer. -/
theorem limbBits_checked {s : Builder} (hs : Allocated s) {ws : Ext} (hws : Bounded ws s) (k : Nat) :
    Checked s ((ws.toList.take k).mapM (bits · 0))
      (fun ys b => ∃ ids : List Word, ys.flatten = ids.map Val.ofWord ∧ ids.length = 64 * min k 3 ∧
        ∀ j ∈ ids, j < b.values.size)
      (fun w ys => ∃ ids : List Word, ys.flatten = ids.map Val.ofWord ∧
        ids.map w = (List.range (64 * min k 3)).map fun p => bitWord ((eToNat (readExt w ws)).testBit p)) := by
  have len : (ws.toList.take k).length = min k 3 := by simp
  refine (bitsMap_checked hs _ fun l hl => hws l (List.mem_of_mem_take hl)).imp
    (fun _ _ _ _ ⟨ids, e, l, h⟩ => ⟨ids, e, l.trans (by rw [len]), h⟩) fun w _ _ ⟨ids, e, h⟩ => ⟨ids, e, ?_⟩
  rw [h, show ws.toList.take k = ws.toList.take (min k 3) by simp, limb_bits w ws (Nat.min_le_right _ _)]

private theorem bitsNat_testBit (N a n : Nat) :
    bitsNat ((List.range n).map fun j => N.testBit (a + j)) = (N >>> a) % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, bitsNat_bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < n <;> simp [h, List.getD_eq_getElem?_getD]

/-- A window packed from words that hold the bits of `N` is the integer of these bits. -/
private theorem packed_window (w : Word → UInt64) (base : Base w) {N L a d : Nat} {ids : List Word}
    (hids : ids.map w = (List.range L).map fun p => bitWord (N.testBit p)) (hd : d ≤ 64) (fits : a + d ≤ L) :
    ofK (packedLimbs w (((ids.drop a).take d).map Val.ofWord) 0) = eOfNat ((N >>> a) % 2 ^ d) := by
  have hlen : ids.length = L := by simpa using congrArg List.length hids
  have get (p : Nat) (hp : p < ids.length) : w ids[p] = bitWord (N.testBit p) := by
    have e := List.getElem_of_eq hids (i := p) (by simpa using hp)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at e
  have ok (i : Word) (hi : i ∈ (ids.drop a).take d) : IsBit ⟨w i⟩ := by
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    rw [get p hp]
    cases N.testBit p <;> first | exact Or.inl rfl | exact Or.inr rfl
  have bitsOf : ((ids.drop a).take d).map (w · == 1) = (List.range d).map fun j => N.testBit (a + j) := by
    apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp only [List.length_map, List.length_take, List.length_drop] at hj
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [get _ (by omega)]
    cases N.testBit (a + j) <;> rfl
  rw [packed_bits w base _ 0 (by simp; omega) ok, bitsOf, bitsNat_testBit, Nat.pow_zero, Nat.mul_one]
  rfl

/-- A window of the prefix packs. An index past the packs gives the default value, which is bounded. -/
theorem getElem!_bound {p : Array Val} {s : Builder} (h : ListBound p.toList s) (a : Nat) :
    ValBound p[a]! s := by
  by_cases ha : a < p.size
  · rw [getElem!_pos p a ha]
    exact h _ (Array.getElem_mem_toList ha)
  · rw [getElem!_neg p a ha]
    exact fun _ h => nomatch h

theorem getElem!_eval {p : Array Val} {w : Word → UInt64} {f : Nat → E} {m : Nat}
    (h : p.toList.map (eval w) = (List.range m).map f) {a : Nat} (ha : a < m) : eval w p[a]! = f a := by
  have size : p.size = m := by simpa using congrArg List.length h
  rw [getElem!_pos p a (by omega)]
  have e := List.getElem_of_eq h (i := a) (by simp; omega)
  simpa using e

/-- The loop of the prefix packs: pack `t` reads as `P_t` of the integer whose bits the inputs read. -/
private theorem prefixPacks_checked {s : Builder} (hs : Allocated s) (bs : List Val) (hb : ListBound bs s) :
    Checked s (prefixPacks bs) (fun p b => ListBound p.toList b ∧ p.size = bs.length + 1)
      (fun w p => ∀ N, bs.map (eval w) = (List.range bs.length).map (fun j => if N.testBit j then 1 else 0) →
        p.toList.map (eval w) = (List.range (bs.length + 1)).map (prefixPack N)) := by
  unfold prefixPacks
  refine (Checked.loop bs.zipIdx #[Val.constant 0] _
    (fun pre p b => ListBound p.toList b ∧ p.size = pre.length + 1 ∧ ListBound bs b)
    (fun w pre p => ∀ N, bs.map (eval w) = (List.range bs.length).map (fun j => if N.testBit j then 1 else 0) →
      p.toList.map (eval w) = (List.range (pre.length + 1)).map (prefixPack N))
    hs ⟨fun v hv => by simp at hv; exact hv ▸ constant_bound 0 s, rfl, hb⟩ (fun w _ N _ => by simp [prefixPack])
    ?_).imp (fun p b _ _ h => ⟨h.1, by simpa using h.2.1⟩) fun w p _ h => by simpa using h
  intro pre x rest p q hxs hq ⟨hp, size, hbq⟩
  have at_x : bs.zipIdx[pre.length]? = some x := by rw [hxs]; simp
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at at_x
  obtain ⟨bit, hbit, rfl⟩ := at_x
  have lt : pre.length < bs.length := by
    have := congrArg List.length hxs
    simp only [List.length_zipIdx, List.length_append, List.length_cons] at this
    omega
  have mem : bit ∈ bs := List.mem_of_getElem? hbit
  simp only [Nat.zero_add]
  refine Checked.seq (mul_checked hq (hbq bit mem) (constant_bound _ q)) fun m t ht qt hm => ?_
  refine Checked.seq (add_checked ht (getElem!_bound (listBound_grow hp qt) _) hm) fun n u hu tu hn => ?_
  refine Checked.pure hu ⟨_, rfl, ?_, by simp [size], listBound_grow (listBound_grow hbq qt) tu⟩
    fun w _ addRead mulRead before => ⟨_, rfl, fun N bits => ?_⟩
  · intro v hv
    rw [Array.toList_push] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact listBound_grow (listBound_grow hp qt) tu v hv
    · exact List.mem_singleton.mp hv ▸ hn
  · have bitRead : eval w bit = if N.testBit pre.length then 1 else 0 := by
      obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hbit
      have e := List.getElem_of_eq bits (i := pre.length) (by simp; omega)
      rw [← hbe]
      simpa using e
    rw [Array.toList_push, List.map_append, before N bits, List.length_append, List.length_singleton,
      List.range_succ (n := pre.length + 1),
        List.map_append, List.map_singleton, List.map_singleton, addRead, mulRead, bitRead, eval_constant,
      getElem!_eval (before N bits) (Nat.lt_succ_self _)]
    rfl

private theorem map_of_forall₂ {α : Type} {f : α → E} {g : Val → E} {xs : List α} {ys : List Val}
    (h : List.Forall₂ (fun x y => g y = f x) xs ys) : ys.map g = xs.map f := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e, ih]

/-- `pack` where it records: the packed limbs of its bits. -/
theorem pack_checked' {s : Builder} (hs : Allocated s) (vs : List Val) (hb : ∀ a ∈ vs, ValBound a s) :
    Checked s (pack vs 0) ValBound (fun w v => eval w v = ofK (packedLimbs w vs 0)) := by
  by_cases fits : 0 + vs.length ≤ 64
  · exact pack_checked hs vs 0 fits hb
  · have fits : ¬vs.length ≤ 64 := by omega
    constructor
    intro a t he
    simp [pack, guard, fits, StateT.run_failure] at he

private theorem slot_width {depth count i : Nat} :
    min ((i + 1) * (192 / depth)) count - min (i * (192 / depth)) count ≤ 192 / depth := by
  rw [Nat.succ_mul]
  generalize i * (192 / depth) = a
  generalize 192 / depth = W
  omega

/-- A window reads as the integer of `d` bits of `N` from `a`, where the bits read as those of `N` and, with several
tree heights, the prefix packs read as `P_t` of `N` up to `a + d`. -/
private theorem windowAt_checked {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) {ids : List Word}
    (hids : ∀ j ∈ ids, j < s.values.size) {p : Array Val} (hp : ListBound p.toList s) (a d : Nat) :
    Checked s (windowAt heights (ids.map Val.ofWord) p a d) ValBound
      (fun w v => ∀ N, d ≤ 64 → a + d ≤ ids.length →
        ids.map w = (List.range ids.length).map (fun q => bitWord (N.testBit q)) →
        (heights.length ≠ 1 → ∃ m, a + d ≤ m ∧ p.toList.map (eval w) = (List.range (m + 1)).map (prefixPack N)) →
        eval w v = eOfNat ((N >>> a) % 2 ^ d)) := by
  unfold windowAt
  split
  · rename_i one
    rw [← List.map_drop, ← List.map_take]
    refine (pack_checked' hs _ fun v hv => ?_).imp (fun _ _ _ _ h => h)
      fun w v base read N hd fits bits _ => ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound hs (hids j (List.mem_of_mem_drop (List.mem_of_mem_take hj)))
    · rw [read, packed_window w ⟨base.zero, base.one⟩ bits hd fits]
  · rename_i several
    refine Checked.seq (add_checked hs (getElem!_bound hp _) (getElem!_bound hp _)) fun x t ht st hx => ?_
    refine (mul_checked ht hx (constant_bound _ t)).imp (fun _ _ _ _ h => h)
      fun w v _ mulRead addRead N hd _ _ packs => ?_
    obtain ⟨m, fits, read⟩ := packs several
    rw [mulRead, addRead, eval_constant, getElem!_eval read (by omega), getElem!_eval read (by omega),
      prefixPack_window N a hd]

private theorem slots_fit {heights : List (Nat × Nat)} {i : Nat} {x : (Nat × Nat) × Nat × Nat}
    (hx : x ∈ heights.zip (slotsAt heights i)) : (x.2.2 - x.2.1) * x.1.1 ≤ stopAt heights i := by
  obtain ⟨⟨depth, count⟩, start, stop⟩ := x
  exact List.le_max?_getD_of_mem (List.mem_map_of_mem hx)

/-- The windows of all heights from the bits and the prefix packs of one sample. -/
private theorem windowsMap_checked {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat)
    {windows : List (List Val)} (hw : ∀ ws ∈ windows, ListBound ws s) {ids : List Word}
    (hids : ∀ j ∈ ids, j < s.values.size) (stop : stopAt heights i ≤ ids.length) {p : Array Val}
    (hp : ListBound p.toList s) :
    Checked s (((heights.zip (slotsAt heights i)).zip windows).mapM fun (((depth, _), start, stop), ws) => do
        return ws ++ (← (List.range (stop - start)).mapM fun c =>
          windowAt heights (ids.map Val.ofWord) p (c * depth) depth))
      (fun out b => ∀ ws ∈ out, ListBound ws b)
      (fun w out => ∀ N, ids.map w = (List.range ids.length).map (fun q => bitWord (N.testBit q)) →
        (heights.length ≠ 1 → p.toList.map (eval w) = (List.range (stopAt heights i + 1)).map (prefixPack N)) →
        List.Forall₂ (fun (x : ((Nat × Nat) × Nat × Nat) × List Val) ws => x.1.1.1 ≤ 64 →
            ws.map (eval w) = x.2.map (eval w) ++ (List.range (x.1.2.2 - x.1.2.1)).map fun c =>
              eOfNat ((N >>> (c * x.1.1.1)) % 2 ^ x.1.1.1))
          ((heights.zip (slotsAt heights i)).zip windows) out) := by
  refine (Checked.mapM _ ListBound (fun w (x : ((Nat × Nat) × Nat × Nat) × List Val) ws => ∀ N,
      ids.map w = (List.range ids.length).map (fun q => bitWord (N.testBit q)) →
      (heights.length ≠ 1 → p.toList.map (eval w) = (List.range (stopAt heights i + 1)).map (prefixPack N)) →
      x.1.1.1 ≤ 64 → ws.map (eval w) = x.2.map (eval w) ++ (List.range (x.1.2.2 - x.1.2.1)).map fun c =>
        eOfNat ((N >>> (c * x.1.1.1)) % 2 ^ x.1.1.1))
    (fun _ _ _ h st => listBound_grow h st) _ hs ?_).imp (fun out b _ _ ⟨_, h⟩ => h)
    fun w out _ h N bits packs => h.imp fun _ _ f => f N bits packs
  rintro ⟨⟨⟨depth, count⟩, start, stop'⟩, ws⟩ hx t ht st
  have fit := slots_fit (List.of_mem_zip hx).1
  have hws := hw ws (List.of_mem_zip hx).2
  dsimp only at fit ⊢
  refine Checked.seq (Checked.mapM _ ValBound (fun w c v => ∀ N,
      ids.map w = (List.range ids.length).map (fun q => bitWord (N.testBit q)) →
      (heights.length ≠ 1 → p.toList.map (eval w) = (List.range (stopAt heights i + 1)).map (prefixPack N)) →
      depth ≤ 64 → eval w v = eOfNat ((N >>> (c * depth)) % 2 ^ depth))
    (fun _ _ _ h st => valBound_grow h st) _ ht fun c hc u hu tu => ?_) fun l u hu tu ⟨_, hl⟩ => ?_
  · have hc := List.mem_range.mp hc
    have le : c * depth + depth ≤ stopAt heights i := by
      have := Nat.mul_le_mul_right depth hc
      rw [Nat.succ_mul] at this
      omega
    refine (windowAt_checked hu heights (fun j hj => Nat.lt_of_lt_of_le (hids j hj) (st.trans tu))
      (listBound_grow hp (st.trans tu)) _ _).imp (fun _ _ _ _ h => h) fun w v _ h N bits packs hd => ?_
    exact h N hd (by omega) bits fun several => ⟨_, le, packs several⟩
  · refine Checked.pure hu (fun v hv => ?_) fun w _ windowsRead N bits packs hd => ?_
    · rcases List.mem_append.mp hv with hv | hv
      · exact listBound_grow (listBound_grow hws st) tu v hv
      · exact hl v hv
    · rw [List.map_append, map_of_forall₂ (windowsRead.imp fun _ _ f => f N bits packs hd)]

private theorem ofWord_inj {a b : Word} (e : Val.ofWord a = Val.ofWord b) : a = b := by
  simpa [Val.ofWord, Val.fromLimbs] using congrArg (fun v : Val => v.cells.map (·.toList)) e

private theorem slot_widths {heights : List (Nat × Nat)} {i : Nat} {x : (Nat × Nat) × Nat × Nat}
    (hx : x ∈ heights.zip (slotsAt heights i)) : (x.2.2 - x.2.1) * x.1.1 ≤ 192 := by
  induction heights with
  | nil => simp [slotsAt] at hx
  | cons h hs ih =>
    simp only [slotsAt, List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (Nat.mul_le_mul_right _ slot_width).trans (Nat.div_mul_le_self 192 _)
    · exact ih hx

private theorem bits_eval {w : Word → UInt64} (hz : w 0 = 0) {ids : List Word} {N L : Nat}
    (h : ids.map w = (List.range L).map fun q => bitWord (N.testBit q)) :
    (ids.map Val.ofWord).map (eval w) = (List.range L).map fun j => if N.testBit j then 1 else 0 := by
  rw [List.map_map, show eval w ∘ Val.ofWord = (fun x => ofK ⟨x⟩) ∘ w from funext fun i => ofWord_eval w hz i,
    ← List.map_map, h, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  show ofK ⟨bitWord (N.testBit q)⟩ = _
  cases N.testBit q <;> rfl

private theorem max?_getD_le {l : List Nat} {b : Nat} (h : ∀ a ∈ l, a ≤ b) : l.max?.getD 0 ≤ b := by
  cases e : l.max? with
  | none => simp
  | some m => exact h m (List.max?_mem e)

private theorem stopAt_le (heights : List (Nat × Nat)) (i : Nat) : stopAt heights i ≤ 192 := by
  refine max?_getD_le fun a ha => ?_
  obtain ⟨⟨⟨depth, count⟩, start, stop⟩, hx, rfl⟩ := List.mem_map.mp ha
  exact slot_widths hx

/-- The windows that sample `i` adds at each height of at most 64 bits read as the integers of the bits of the sample,
`192 / depth` windows of `depth` bits a sample. -/
theorem addWindows_checked {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat) {sample : Val}
    (hv : ValBound sample s) {windows : List (List Val)} (hw : ∀ ws ∈ windows, ListBound ws s) :
    Checked s (addWindows heights i sample windows) (fun out b => ∀ ws ∈ out, ListBound ws b)
      (fun w out => List.Forall₂ (fun (x : ((Nat × Nat) × Nat × Nat) × List Val) ws => x.1.1.1 ≤ 64 →
          ws.map (eval w) = x.2.map (eval w) ++ (List.range (x.1.2.2 - x.1.2.1)).map fun c =>
            eOfNat ((eToNat (eval w sample) >>> (c * x.1.1.1)) % 2 ^ x.1.1.1))
        ((heights.zip (slotsAt heights i)).zip windows) out) := by
  unfold addWindows
  refine Checked.seq (limbs_checked hs hv) fun ws b hb sb hws => ?_
  refine Checked.seq (limbBits_checked hb hws _) fun ys c hc bc ⟨ids, hflat, len, hids⟩ => ?_
  have stop : stopAt heights i ≤ ids.length := by
    have := stopAt_le heights i
    rw [len]
    omega
  have hidsC : ∀ j ∈ ids, j < c.values.size := hids
  have hwC : ∀ ws ∈ windows, ListBound ws c := fun ws h => listBound_grow (hw ws h) (sb.trans bc)
  have reads {ids' : List Word} (e : ids.map Val.ofWord = ids'.map Val.ofWord) : ids = ids' :=
    List.map_injective_iff.mpr (fun _ _ h => ofWord_inj h) e
  dsimp only
  rw [hflat]
  split
  · rename_i several
    have bound : ListBound ((ids.map Val.ofWord).take (stopAt heights i)) c := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
      exact ofWord_bound hc (hids j hj)
    refine Checked.seq (prefixPacks_checked hc _ bound) fun pk d hd cd ⟨hpk, _⟩ => ?_
    refine (windowsMap_checked hd heights i (fun ws h => listBound_grow (hwC ws h) cd)
      (fun j hj => Nat.lt_of_lt_of_le (hids j hj) cd) stop hpk).imp (fun _ _ _ _ h => h)
      fun w out base h packs ⟨ids', e, bitsRead⟩ limbsRead => ?_
    obtain rfl := reads e
    rw [limbsRead, ← len] at bitsRead
    have taken : ((ids.map Val.ofWord).take (stopAt heights i)).map (eval w) =
        (List.range ((ids.map Val.ofWord).take (stopAt heights i)).length).map
          fun j => if (eToNat (eval w sample)).testBit j then 1 else 0 := by
      rw [List.map_take, bits_eval base.zero bitsRead, ← List.map_take, List.take_range, List.length_take,
        List.length_map]
    have packsRead := packs _ taken
    rw [List.length_take, List.length_map, Nat.min_eq_left stop] at packsRead
    exact h _ bitsRead fun _ => packsRead
  · rename_i single
    rw [pure_bind]
    refine (windowsMap_checked hc heights i hwC hidsC stop (p := #[Val.constant 0])
      (fun v hv => by simp at hv; exact hv ▸ constant_bound 0 c)).imp (fun _ _ _ _ h => h)
      fun w out base h ⟨ids', e, bitsRead⟩ limbsRead => ?_
    obtain rfl := reads e
    rw [limbsRead, ← len] at bitsRead
    refine h _ bitsRead fun ne => ?_
    obtain rfl : heights = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [stopAt, prefixPack]
