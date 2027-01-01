module

public import VerifierCircuit.Proof.SizesUBaseReplay
public import VerifierCircuit.Proof.ComposePinsAssert
public import VerifierCircuit.Proof.WalkGateWires
import Batteries.Control.Lemmas

/-! # The cells of a selection

A selection over values that are zero or cells, where the values that are not zero are different, returns the selected
value or new cells (`select_newCells`). It reads only the entries of the one-hot that are constants. The last lemmas
give the cells of the differences in the guards of `assertEqIf` in the row count.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The value has cells whose first word is at least `n`. -/
def NewCells (n : Nat) (v : Val) : Prop := ∃ x, v.cells = some x ∧ n ≤ x[0]

theorem ValBound.first {v : Val} {s : Builder} (hv : ValBound v s) {x : Ext} (hx : v.cells = some x) :
    x[0] < s.values.size :=
  hv x hx x[0] (by simp)

theorem ofWord_inj {a b : Word} (e : Val.ofWord a = Val.ofWord b) : a = b := by
  simpa [Val.ofWord, Val.fromLimbs] using e

private theorem add_none_left {a : Val} (b : Val)
    (ha : a.cells = none) : a.add b = pure ⟨b.cells, a.offset + b.offset⟩ := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases ha
  cases bc <;> rfl

private theorem add_none_right (a : Val) {b : Val}
    (hb : b.cells = none) : a.add b = pure ⟨a.cells, a.offset + b.offset⟩ := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases hb
  cases ac <;> rfl

private theorem gate_new {s : Builder} (hs : Allocated s) {a b c : Ext} (ha : Bounded a s) (hb : Bounded b s)
    (hc : Bounded c s) : Replay s (gate a b c) fun d t => Bounded d t ∧ d[0] = s.values.size := by
  obtain ⟨d, t, run, ht, st, hd⟩ := gate_replay hs a b c ha hb hc
  exact ⟨d, t, run, ht, st, hd.1, gate_first run⟩

private theorem gate_newCells {s : Builder} (hs : Allocated s) {a b c : Ext} (ha : Bounded a s) (hb : Bounded b s)
    (hc : Bounded c s) (k : E) {n : Nat} (le : n ≤ s.values.size) :
    Replay s (do return Val.mk (some (← gate a b c)) k) fun v t => ValBound v t ∧ NewCells n v :=
  (gate_new hs ha hb hc).bind fun d _ ht _ ⟨hd, first⟩ =>
    Replay.pure ht ⟨fun _ e => by cases e; exact hd, d, rfl, first ▸ le⟩

/-- A sum of two values with different cells has new cells. -/
theorem add_apart {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    {x y : Ext}
    (hx : a.cells = some x) (hy : b.cells = some y) (ne : x ≠ y) {n : Nat} (le : n ≤ s.values.size) :
    Replay s (a.add b) fun v t => ValBound v t ∧ NewCells n v := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases hx
  cases hy
  simp only [Val.add, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false, ← bind_pure_comp, bind_assoc,
    pure_bind]
  exact gate_newCells hs (ha x rfl) (base_bounds hs).1 (hb y rfl) _ le

/-- A product with a value of cells and offset zero is zero, the value itself or new cells. -/
theorem mul_newCells {s : Builder} (hs : Allocated s) {a : Val} {y : Ext} (ha : ValBound a s) (hy : Bounded y s) :
    Replay s (a.mul (.fromLimbs y)) fun p t => ValBound p t ∧ (a = .constant 0 ∧ p = .constant 0 ∨
      a = .constant 1 ∧ p = .fromLimbs y ∨ NewCells s.values.size p) := by
  obtain ⟨ac, k⟩ := a
  cases ac with
  | none =>
    change Replay s (Val.scale y 0 k) _
    unfold Val.scale
    split
    · rename_i zero
      subst zero
      exact Replay.pure hs ⟨constant_bound 0 s, .inl ⟨rfl, rfl⟩⟩
    split
    · rename_i one
      subst one
      exact Replay.pure hs ⟨fun _ e => by cases e; exact hy, .inr (.inl ⟨rfl, rfl⟩)⟩
    refine (limbs_replay hs (.constant k) (constant_bound k s)).bind fun c t ht st hc => ?_
    exact (gate_newCells ht (hy.lift st) hc (base_bounds ht).2 _ st.size).imp fun _ _ _ _ h =>
      ⟨h.1, .inr (.inr h.2)⟩
  | some x =>
    have hx := ha x rfl
    simp only [Val.mul, Val.fromLimbs]
    split
    · rename_i one
      simp at one
    split
    · exact (gate_newCells hs hx hy hy 0 le_rfl).imp fun _ _ _ _ h => ⟨h.1, .inr (.inr h.2)⟩
    refine (limbs_replay hs _ ha).bind fun c t ht st hc => ?_
    simp only [zero_ne_one, ite_false, Val.limbs, ite_true, pure_bind]
    exact (gate_newCells ht hc (hy.lift st) (base_bounds ht).2 0 st.size).imp fun _ _ _ _ h =>
      ⟨h.1, .inr (.inr h.2)⟩

/-- Two cell vectors on the two sides of a word count differ. -/
theorem cells_ne {x y : Ext} {n : Nat} (hx : x[0] < n) (hy : n ≤ y[0]) : x ≠ y := by
  rintro rfl
  exact absurd hy (Nat.not_le_of_gt hx)

/-- The sum of the products `weight * value` in `select`, where the values are different cells below the word `n` and
each weight that is a constant reads as the indicator of `target`. The sum is `target` or new cells. -/
theorem products_replay (f : Val → Val × Val → Build Val) (hf : ∀ acc p, f acc p = do acc.add (← p.2.mul p.1))
    {n : Nat} {target : Val} (L : List (Val × Val))
    (pairs : ∀ p ∈ L, (∃ y, p.1 = .fromLimbs y ∧ y[0] < n) ∧ ∀ c, p.2 = .constant c → c = if p.1 = target then 1 else 0)
    (apart : L.Pairwise fun p q => p.1 ≠ q.1) {acc : Val} {u : Builder} (hu : Allocated u) (nu : n ≤ u.values.size)
    (bound : ∀ p ∈ L, ValBound p.1 u ∧ ValBound p.2 u) (ha : ValBound acc u)
    (inv : NewCells n acc ∨ acc = .constant 0 ∧ (target ≠ .constant 0 → target ∈ L.map Prod.fst) ∨
      acc = target ∧ (∃ y, target = .fromLimbs y ∧ y[0] < n) ∧ target ∉ L.map Prod.fst) :
    Replay u (L.foldlM f acc) fun v t => ValBound v t ∧ (NewCells n v ∨ v = target) := by
  induction L generalizing acc u with
  | nil =>
    refine Replay.pure hu ⟨ha, ?_⟩
    rcases inv with fresh | ⟨rfl, cover⟩ | ⟨rfl, -⟩
    · exact .inl fresh
    · exact .inr (by_contra fun ne => by simpa using cover (Ne.symm ne))
    · exact .inr rfl
  | cons p L ih =>
    obtain ⟨⟨y, hp, hy⟩, weight⟩ := pairs p List.mem_cons_self
    have next (acc' : Val) (t : Builder) (ht : Allocated t) (ut : u.values.size ≤ t.values.size) (ha' : ValBound acc' t)
        (inv' : NewCells n acc' ∨ acc' = .constant 0 ∧ (target ≠ .constant 0 → target ∈ L.map Prod.fst) ∨
          acc' = target ∧ (∃ y, target = .fromLimbs y ∧ y[0] < n) ∧ target ∉ L.map Prod.fst) :
        Replay t (L.foldlM f acc') fun v t => ValBound v t ∧ (NewCells n v ∨ v = target) :=
      ih (fun q hq => pairs q (.tail _ hq)) apart.of_cons ht (nu.trans ut)
        (fun q hq => ⟨valBound_grow (bound q (.tail _ hq)).1 ut, valBound_grow (bound q (.tail _ hq)).2 ut⟩) ha' inv'
    have hp1 := (bound p List.mem_cons_self).1
    rw [hp] at hp1
    rw [List.foldlM_cons, hf, hp, bind_assoc]
    refine (mul_newCells hu (bound p List.mem_cons_self).2 (hp1 y rfl)).bind fun m t ht st ⟨hm, form⟩ => ?_
    have ha₁ := ha.lift st
    rcases form with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | fresh
    · have ne : p.1 ≠ target := fun e => by simpa [e] using weight 0 h2
      rw [add_none_right _ rfl, pure_bind, show Val.mk acc.cells (acc.offset + (Val.constant 0).offset) = acc by
        simp [Val.constant]]
      refine next acc t ht st.size ha₁ ?_
      rcases inv with fresh | ⟨rfl, cover⟩ | ⟨rfl, hy', out⟩
      · exact .inl fresh
      · exact .inr (.inl ⟨rfl, fun ne' => (List.mem_cons.mp (by simpa using cover ne')).resolve_left (Ne.symm ne)⟩)
      · exact .inr (.inr ⟨rfl, hy', fun h => out (List.mem_cons_of_mem _ h)⟩)
    · have same : p.1 = target := by
        by_contra ne
        simpa [ne] using weight 1 h2
      rcases inv with ⟨x, hx, nx⟩ | ⟨rfl, -⟩ | ⟨-, -, out⟩
      · exact (add_apart ht ha₁ hm hx rfl (cells_ne (by omega) nx).symm (nu.trans st.size)).bind
          fun v c hc tc ⟨hv, fresh⟩ => next v c hc (st.size.trans tc.size) hv (.inl fresh)
      · rw [add_none_left _ rfl, pure_bind]
        refine next _ t ht st.size hm (.inr (.inr ⟨?_, ⟨y, hp ▸ same.symm, hy⟩, fun h => ?_⟩))
        · rw [← same, hp]
          simp [Val.constant, Val.fromLimbs]
        · obtain ⟨q, hq, e⟩ := List.mem_map.mp h
          exact List.rel_of_pairwise_cons apart hq (same.trans e.symm)
      · exact absurd (same ▸ List.mem_map_of_mem List.mem_cons_self) out
    · obtain ⟨z, hz, nz⟩ := fresh
      cases hc : acc.cells with
      | none =>
        rw [add_none_left _ hc, pure_bind]
        exact next _ t ht st.size (fun _ e => hm _ e) (.inl ⟨z, hz, nu.trans nz⟩)
      | some x =>
        exact (add_apart ht ha₁ hm hc hz (cells_ne (ha.first hc) nz)
          (nu.trans st.size)).bind fun v c hc tc ⟨hv, fresh⟩ => next v c hc (st.size.trans tc.size) hv (.inl fresh)

/-- A value that is not in the list is appended with its entry. -/
private theorem addTo_new {d : List (Val × Val)} {entry value : Val} (fresh : value ∉ d.map Prod.fst) :
    OneHot.addTo d entry value = pure (d ++ [(value, entry)]) := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨v, sum⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    rw [OneHot.addTo, ite_eq_right (Ne.symm fresh.1), ih fresh.2]
    simp

/-- The zero value changes no pair of a value that is not zero, and adds no other value. -/
private theorem addTo_zero {d d' : List (Val × Val)} {entry : Val} {s t : Builder}
    (run : (OneHot.addTo d entry (.constant 0)).run s = some (d', t)) :
    d'.filter (·.1 ≠ .constant 0) = d.filter (·.1 ≠ .constant 0) ∧
      ∀ k ∈ d'.map Prod.fst, k ∈ d.map Prod.fst ∨ k = .constant 0 := by
  induction d generalizing d' s t with
  | nil =>
    cases run
    simp
  | cons p d ih =>
    obtain ⟨v, sum⟩ := p
    rw [OneHot.addTo] at run
    split at run
    · rename_i zero
      subst zero
      obtain ⟨⟨x, u⟩, -, e⟩ := Option.bind_eq_some_iff.mp run
      cases e
      exact ⟨by simp, fun k hk => .inl (by simpa using hk)⟩
    · rename_i ne
      obtain ⟨⟨r, u⟩, hr, e⟩ := Option.bind_eq_some_iff.mp run
      cases e
      obtain ⟨filt, keys⟩ := ih hr
      refine ⟨by rw [List.filter_cons, List.filter_cons, filt], fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inl List.mem_cons_self
      · exact (keys k hk).imp_left (List.mem_cons_of_mem _)

/-- The pairs of the values that are not zero in the fold of `select`, where those values are different. -/
theorem distinct_replay (g : List (Val × Val) → Val × Val → Build (List (Val × Val)))
    (hg : ∀ d p, g d p = OneHot.addTo d p.1 p.2) (Z : List (Val × Val))
    (apart : Z.Pairwise fun p q => p.2 ≠ .constant 0 → p.2 ≠ q.2) {d : List (Val × Val)} {u : Builder}
    (hu : Allocated u) (hZ : ∀ p ∈ Z, ValBound p.1 u ∧ ValBound p.2 u) (hd : ∀ p ∈ d, ValBound p.1 u ∧ ValBound p.2 u)
    (fresh : ∀ p ∈ Z, p.2 ≠ .constant 0 → p.2 ∉ d.map Prod.fst) :
    Replay u (Z.foldlM g d) fun d' t => (∀ p ∈ d', ValBound p.1 t ∧ ValBound p.2 t) ∧
      d'.filter (·.1 ≠ .constant 0) = d.filter (·.1 ≠ .constant 0) ++ (Z.filter (·.2 ≠ .constant 0)).map Prod.swap := by
  induction Z generalizing d u with
  | nil => exact Replay.pure hu ⟨hd, by simp⟩
  | cons p Z ih =>
    obtain ⟨e, v⟩ := p
    have he := hZ _ List.mem_cons_self
    have tail (t : Builder) (st : Extends u t) : ∀ q ∈ Z, ValBound q.1 t ∧ ValBound q.2 t := fun q hq =>
      ⟨(hZ q (.tail _ hq)).1.lift st, (hZ q (.tail _ hq)).2.lift st⟩
    rw [List.foldlM_cons, hg]
    by_cases zero : v = .constant 0
    · subst zero
      obtain ⟨d₁, t, run, ht, st, hd₁⟩ := addTo_replay hu d e (.constant 0) hd he.1 he.2
      refine Replay.bind (P := fun d₁ t => (∀ p ∈ d₁, ValBound p.1 t ∧ ValBound p.2 t) ∧
          d₁.filter (·.1 ≠ .constant 0) = d.filter (·.1 ≠ .constant 0) ∧
          ∀ k ∈ d₁.map Prod.fst, k ∈ d.map Prod.fst ∨ k = .constant 0)
        ⟨d₁, t, run, ht, st, hd₁, addTo_zero run⟩ fun d₁ t ht st ⟨hd₁, filt, keys⟩ => ?_
      refine (ih (List.pairwise_cons.mp apart).2 ht (tail t st) hd₁ fun q hq nz k => ?_).imp
        fun _ _ _ _ ⟨hb, filt'⟩ => ⟨hb, by rw [filt', filt]; simp⟩
      exact fresh q (.tail _ hq) nz ((keys _ k).resolve_right nz)
    · rw [addTo_new (fresh _ List.mem_cons_self zero), pure_bind]
      refine (ih (List.pairwise_cons.mp apart).2 hu (fun q hq => hZ q (.tail _ hq)) (fun q hq => ?_)
        fun q hq nz => ?_).imp fun _ _ _ _ ⟨hb, filt⟩ => ⟨hb, by rw [filt]; simp [zero]⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact hd q hq
        · obtain rfl := List.mem_singleton.mp hq
          exact ⟨he.2, he.1⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
        exact ⟨fresh q (.tail _ hq) nz, fun e' => (List.rel_of_pairwise_cons apart hq zero) e'.symm⟩

/-- A selection over values that are zero or cells, where the values that are not zero are different, returns the
value at the index `j` that the entries read, or new cells. Only the entries that are constants are read. -/
theorem select_newCells {s : Builder} (hs : Allocated s) {o : OneHot} {values : List Val} {w : Word → UInt64}
    {j : Nat} (ho : OneHotBound o s) (hv : ListBound values s) (len : values.length = o.entries.length)
    (hj : j < values.length) (reads : o.entries.map (eval w) = indicator o.entries.length j)
    (form : ∀ v ∈ values, v = .constant 0 ∨ ∃ y, v = .fromLimbs y)
    (apart : ∀ i k (hi : i < values.length) (hk : k < values.length), values[i] = values[k] →
      values[i] ≠ .constant 0 → i = k) :
    Replay s (o.select values) fun v t => ValBound v t ∧ (v = values[j] ∨ NewCells s.values.size v) := by
  have entry (i : Nat) (hi : i < o.entries.length) : eval w o.entries[i] = if i = j then 1 else 0 := by
    have e := List.getElem_of_eq reads (i := i) (by simpa using hi)
    rw [List.getElem_map] at e
    simpa [indicator] using e
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hj))
  unfold OneHot.select
  simp only [len, guard_true, pure_bind]
  split
  · rename_i same
    exact Replay.pure hs ⟨hv first List.mem_cons_self,
      .inl (of_decide_eq_true (List.all_eq_true.mp same _ (List.getElem_mem hj))).symm⟩
  have mem (p : Val × Val) (hp : p ∈ o.entries.zip (first :: rest)) :
      ∃ i, ∃ (h1 : i < o.entries.length) (h2 : i < (first :: rest).length), p = (o.entries[i], (first :: rest)[i]) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    exact ⟨i, by omega, by omega, List.getElem_zip⟩
  have pairwise : (o.entries.zip (first :: rest)).Pairwise fun p q => p.2 ≠ .constant 0 → p.2 ≠ q.2 := by
    rw [List.pairwise_iff_getElem]
    intro i k hi hk lt
    simp only [List.length_zip] at hi hk
    rw [List.getElem_zip, List.getElem_zip]
    exact fun nz e => Nat.ne_of_lt lt (apart i k (by omega) (by omega) e nz)
  refine (distinct_replay _ (fun _ _ => rfl) _ pairwise hs (fun p hp => ?_) (fun _ h => by simp at h)
    fun _ _ _ => by simp).bind fun d t ht st ⟨_, filt⟩ => ?_
  · obtain ⟨i, h1, h2, rfl⟩ := mem p hp
    exact ⟨ho _ (List.getElem_mem _), hv _ (List.getElem_mem _)⟩
  rw [List.filter_nil, List.nil_append] at filt
  rw [filt]
  refine (products_replay _ (fun _ _ => rfl) (n := s.values.size) (target := (first :: rest)[j]) _ (fun p hp => ?_)
    ?_ ht st.size (fun p hp => ?_) (constant_bound 0 t) (.inr (.inl ⟨rfl, fun nz => ?_⟩))).imp
    fun _ _ _ _ ⟨hb, r⟩ => ⟨hb, r.symm⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq, nz⟩ := List.mem_filter.mp hq
    obtain ⟨i, h1, h2, rfl⟩ := mem q hq
    simp only [Prod.swap, ne_eq, decide_eq_true_eq] at nz ⊢
    refine ⟨?_, fun c e => ?_⟩
    · obtain ⟨y, hy⟩ := (form _ (List.getElem_mem h2)).resolve_left nz
      exact ⟨y, hy, (hv _ (List.getElem_mem h2)) y (by rw [hy]; rfl) y[0] (by simp)⟩
    · rw [← eval_constant w c, ← e, entry i h1]
      by_cases same : i = j
      · subst same
        simp
      · rw [ite_eq_right same, ite_eq_right fun eq => same (apart i j h2 hj eq nz)]
  · refine List.pairwise_map.mpr ((pairwise.filter _).imp_of_mem fun ha _ r => ?_)
    exact r (by simpa using (List.mem_filter.mp ha).2)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, h1, h2, rfl⟩ := mem q (List.mem_filter.mp hq).1
    exact ⟨(hv _ (List.getElem_mem h2)).lift st, (ho _ (List.getElem_mem h1)).lift st⟩
  · refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.getElem_mem (l := o.entries.zip (first :: rest)) (by simp [len] at hj ⊢; omega), ?_⟩, rfl⟩, ?_⟩
    · simpa [List.getElem_zip] using nz
    · simp [List.getElem_zip]

/-- `select` over the heights `low..=high` replays. -/
theorem selectHeights_replay {s : Builder} (hs : Allocated s) {height : OneHot} (hh : OneHotBound height s)
    (nonempty : 0 < height.entries.length) {f : Nat → Val} (hf : ∀ k ≤ height.high, ValBound (f k) s) :
    Replay s (height.select ((List.range' height.low (height.high + 1 - height.low)).map f)) ValBound := by
  refine oneHot_select_replay hs height _ hh (fun x hx => ?_) ?_ ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact hf k (by omega)
  · simp only [List.length_map, List.length_range', OneHot.high]
    omega
  · simp only [ne_eq, List.map_eq_nil_iff, List.range'_eq_nil_iff, OneHot.high]
    omega

/-- A selection over the heights of values that are zero or cells, where the values that are not zero are different,
returns the value at the height `h` that the one-hot reads, or new cells. -/
theorem selectHeights_newCells {s : Builder} (hs : Allocated s) {height : OneHot} (hh : OneHotBound height s)
    {f : Nat → Val} (hf : ∀ k ≤ height.high, ValBound (f k) s) {w : Word → UInt64} {h : Nat}
    (reads : OneHotReads w height h) (form : ∀ k ≤ height.high, f k = .constant 0 ∨ ∃ y, f k = .fromLimbs y)
    (apart : ∀ a ≤ height.high, ∀ b ≤ height.high, height.low ≤ a → height.low ≤ b → f a = f b →
      f a ≠ .constant 0 → a = b) :
    Replay s (height.select ((List.range' height.low (height.high + 1 - height.low)).map f))
      fun v t => ValBound v t ∧ (v = f h ∨ NewCells s.values.size v) := by
  obtain ⟨lo, hi, read⟩ := reads
  have top : height.high + 1 - height.low = height.entries.length := by
    simp only [OneHot.high]
    omega
  refine (select_newCells hs hh (w := w) (j := h - height.low) (fun x hx => ?_) (by simp [top]) (by simp [top]; omega)
    read (fun x hx => ?_) fun i k hi hk e nz => ?_).imp fun v _ _ _ ⟨hb, r⟩ => ⟨hb, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact hf k (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact form k (by omega)
  · simp only [List.length_map, List.length_range'] at hi hk
    simp only [List.getElem_map, List.getElem_range'] at e nz
    have := apart _ (by omega) _ (by omega) (by omega) (by omega) e (by simpa using nz)
    omega
  · simpa [Nat.add_sub_cancel' lo] using r

/-- A free value is new cells with offset zero. -/
theorem free_new {s t : Builder} {v : E} {x : Val} (run : (Val.free v).run s = some (x, t)) :
    ∃ d, x = .fromLimbs d ∧ s.values.size ≤ d[0] := by
  unfold Val.free at run
  obtain ⟨⟨d, u⟩, hd, e⟩ := Option.bind_eq_some_iff.mp run
  cases e
  have words := congrArg (·[0]?) (Pins.vector_frees hd).1
  exact ⟨d, rfl, by simp_all⟩

/-- A sum has cells where one side has cells that the other side does not have. -/
theorem add_isSome {s t : Builder} {a b d : Val} (has : a.cells.isSome ∨ b.cells.isSome)
    (apart : ∀ x, a.cells = some x → b.cells ≠ some x) (run : (a.add b).run s = some (d, t)) : d.cells.isSome := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases ac with
  | none =>
    rw [add_none_left _ rfl] at run
    cases run
    simpa using has
  | some x =>
    cases bc with
    | none =>
      rw [add_none_right _ rfl] at run
      cases run
      rfl
    | some y =>
      have ne : x ≠ y := fun e => apart x rfl (by rw [e])
      simp only [Val.add, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false, ← bind_pure_comp, bind_assoc,
        pure_bind] at run
      obtain ⟨⟨g, u⟩, -, e⟩ := Option.bind_eq_some_iff.mp run
      cases e
      rfl

theorem add_isSome_replay {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (has : a.cells.isSome ∨ b.cells.isSome) (apart : ∀ x, a.cells = some x → b.cells ≠ some x) :
    Replay s (a.add b) fun v t => ValBound v t ∧ v.cells.isSome := by
  obtain ⟨d, t, run, ht, e, hd⟩ := add_replay hs a b ha hb
  exact ⟨d, t, run, ht, e, hd, add_isSome has apart run⟩

/-- The bits of `booleans` are new words in order. -/
private theorem booleans_words {bs : List Bool} {s t : Builder} {out : List Val}
    (run : (booleans bs).run s = some (out, t)) :
    out = (List.range' s.values.size bs.length).map Val.ofWord := by
  unfold booleans at run
  obtain ⟨⟨ws, u⟩, hw, run⟩ := Option.bind_eq_some_iff.mp run
  have all := Pins.frees_run (bs.map fun b => if b = true then (1 : UInt64) else 0) s
  rw [List.mapM_map] at all
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans all))
  obtain ⟨⟨_, t'⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  simp

/-- The bits of `booleans` are different words. -/
theorem booleans_nodup {bs : List Bool} {s t : Builder} {ids : List Word}
    (run : (booleans bs).run s = some (ids.map Val.ofWord, t)) : ids.Nodup := by
  rw [List.map_injective_iff.mpr (fun _ _ => ofWord_inj) (booleans_words run)]
  exact List.nodup_range'

/-- In the row count, the selections of the bit at `h` and of the bit at `h - 1` have different cells. Each is the
bit itself or new cells after the other. -/
theorem rowCount_top_next_apart {ids : List Word} (nodup : ids.Nodup) {h floor m₂ m₄ m₅ m₁₆ : Nat}
    (hh : h < ids.length) (idsBound : ∀ i ∈ ids, i < m₂) (le₂ : m₂ ≤ m₄) (le₅ : m₅ ≤ m₁₆) {top next : Val}
    (topForm : top = (ids.map Val.ofWord)[h]! ∨ NewCells m₄ top) (topBound : ∀ X, top.cells = some X → X[0] < m₅)
    (nextForm : next = (if h > floor then (ids.map Val.ofWord)[h - 1]! else .constant 0) ∨ NewCells m₁₆ next) :
    ∀ X, top.cells = some X → next.cells ≠ some X := by
  intro X hX hY
  rcases nextForm with e | ⟨Y, hY', nY⟩
  · rw [e] at hY
    split at hY
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_map] at hY
      rcases topForm with e' | ⟨Z, hZ, nZ⟩
      · rw [e', getElem!_pos _ _ (by simp; omega), List.getElem_map] at hX
        have same : ids[h] = ids[h - 1] := by simpa [Val.ofWord, Val.fromLimbs] using hX.trans hY.symm
        have := (List.Nodup.getElem_inj_iff nodup).mp same
        omega
      · rw [hX] at hZ
        cases hZ
        have word : X = #v[ids[h - 1], 0, 0] := by simpa [Val.ofWord, Val.fromLimbs] using hY.symm
        rw [word] at nZ
        simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero] at nZ
        exact Nat.lt_irrefl _ ((idsBound _ (List.getElem_mem _)).trans_le (le₂.trans nZ))
    · simp [Val.constant] at hY
  · rw [hY] at hY'
    cases hY'
    exact Nat.lt_irrefl _ ((topBound X hX).trans_le (le₅.trans nY))

/-- A value that is a bit with cells or zero, or new cells, is zero or has cells. -/
theorem zero_or_cells {bit next : Val} {c : Prop} [Decidable c] {m : Nat} (bitSome : bit.cells.isSome)
    (form : next = (if c then bit else .constant 0) ∨ NewCells m next) : next = .constant 0 ∨ next.cells.isSome := by
  rcases form with rfl | ⟨Y, hY, -⟩
  · split
    · exact .inr bitSome
    · exact .inl rfl
  · exact .inr (by simp [hY])

/-- In the row count, the sum of the product of `below` with its free inverse and `next` has cells, or is zero. -/
theorem rowCount_inverse_cells {m₁₇ m₂₇ m₂₈ : Nat} {below next prod d : Val} {y : Ext} {s t : Builder}
    (prodForm : below = .constant 0 ∧ prod = .constant 0 ∨ below = .constant 1 ∧ prod = .fromLimbs y ∨
      NewCells m₂₈ prod)
    (hy : m₂₇ ≤ y[0]) (le₁₇ : m₁₇ ≤ m₂₇) (le₂₇ : m₂₇ ≤ m₂₈) (nextBound : ∀ Y, next.cells = some Y → Y[0] < m₁₇)
    (nextShape : next = .constant 0 ∨ next.cells.isSome) (run : (prod.add next).run s = some (d, t)) :
    d.cells.isSome ∨ d = .constant 0 := by
  rcases prodForm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨X, hX, nX⟩
  · rw [add_none_left _ rfl] at run
    cases run
    rcases nextShape with rfl | some
    · exact .inr (by simp [Val.constant])
    · exact .inl some
  · refine .inl (add_isSome (.inl rfl) (fun x hx hY => ?_) run)
    cases hx
    exact Nat.lt_irrefl _ ((nextBound _ hY).trans_le (le₁₇.trans hy))
  · refine .inl (add_isSome (.inl (by simp [hX])) (fun x hx hY => ?_) run)
    rw [hX] at hx
    cases hx
    exact Nat.lt_irrefl _ ((nextBound _ hY).trans_le ((le₁₇.trans le₂₇).trans nX))

end VerifierCircuit.Proof
