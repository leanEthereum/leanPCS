-- New here: `C1`'s words hold `q_flock`'s at its block.
module

public import Pi1.Ids.RingIn
public import Pi1.Complete.Core.Rel.Statement
import Base.Facts

/-!
# `C1`'s `q_flock` block holds `q_flock`'s words

`StackLayout.new` places its blocks one after the other (`blocks_seq`: each ends before the next starts), so
`fillStack` writes each block's words where no other block writes, and `C1`'s words at `q_flock`'s block (`qfOff`,
`2^(11 + h_SHA3)` words) are the words given for `q_flock` (**`c1Words_qflock`**; hypothesis `hq` of
`ringInnerHolds_dep`: **`c1Of_qflock`**).
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Ids Pi1.Sound.Code

/-! ## One block written -/

theorem getD_set! (a : Array K) (i p : ℕ) (v : K) :
    (a.set! i v).getD p 0 = if i = p ∧ i < a.size then v else a.getD p 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs with h1 h2 h2 <;> first | (simp_all; done) | omega

/-- Words written from index `k` at `off + j`. -/
def writeFrom (off : ℕ) : List K → ℕ → Array K → Array K
  | [], _, a => a
  | x :: l, k, a => writeFrom off l (k + 1) (a.set! (off + k) x)

theorem writeFrom_size (off : ℕ) : ∀ (l : List K) (k : ℕ) (a : Array K), (writeFrom off l k a).size = a.size
  | [], _, _ => rfl
  | x :: l, k, a => by rw [writeFrom, writeFrom_size off l (k + 1)]; simp

theorem writeFrom_out (off p : ℕ) : ∀ (l : List K) (k : ℕ) (a : Array K), (p < off + k ∨ off + k + l.length ≤ p) →
    (writeFrom off l k a).getD p 0 = a.getD p 0
  | [], _, _, _ => rfl
  | x :: l, k, a, h => by
    rw [writeFrom, writeFrom_out off p l (k + 1) _ (by simp at h; omega), Base.getD_set!]
    split_ifs with h1
    · simp at h; omega
    · rfl

theorem writeFrom_in (off p : ℕ) : ∀ (l : List K) (k : ℕ) (a : Array K), off + k ≤ p → p < off + k + l.length →
    p < a.size → (writeFrom off l k a).getD p 0 = l.getD (p - off - k) 0
  | [], _, _, _, h2, _ => by simp at h2; omega
  | x :: l, k, a, h1, h2, h3 => by
    rw [writeFrom]
    by_cases hp : p = off + k
    · rw [writeFrom_out off p l (k + 1) _ (by omega), Base.getD_set!]
      simp [hp, show off + k < a.size by omega]
    · rw [writeFrom_in off p l (k + 1) _ (by omega) (by simp at h2; omega) (by simp; omega)]
      rw [show p - off - k = (p - off - (k + 1)) + 1 by omega]
      rfl

theorem zipIdx_write (off : ℕ) (blk : Array K) (a : Array K) :
    blk.zipIdx.foldl (fun a (x, j) ↦ a.set! (off + j) x) a = writeFrom off blk.toList 0 a := by
  rw [← Array.foldl_toList, Array.toList_zipIdx]
  generalize blk.toList = l
  suffices ∀ k a, (l.zipIdx k).foldl (fun a (x, j) ↦ a.set! (off + j) x) a = writeFrom off l k a from this 0 a
  induction l with
  | nil => intro k a; rfl
  | cons x l ih => intro k a; rw [List.zipIdx_cons, List.foldl_cons, ih]; rfl

/-! ## The blocks one after the other -/

/-- A block ends where the next may start. -/
def Before (a b : Column × ℕ × ℕ × ℕ) : Prop := a.2.2.2 + 2 ^ a.2.2.1 ≤ b.2.2.2

theorem fold_seq : ∀ (P : List (Column × ℕ × ℕ)) (acc : List (Column × ℕ × ℕ × ℕ) × ℕ),
    acc.1.Pairwise Before → (∀ b ∈ acc.1, b.2.2.2 + 2 ^ b.2.2.1 ≤ acc.2) → (P.foldl blkStep acc).1.Pairwise Before
  | [], _, h, _ => h
  | x :: P, (blocks, offset), h, hin => by
    rw [List.foldl_cons]
    obtain ⟨c, l, v⟩ := x
    refine fold_seq P _ ?_ ?_
    · simp only [blkStep]
      exact List.pairwise_append.mpr ⟨h, by simp, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hin a ha⟩
    · simp only [blkStep, List.mem_append, List.mem_singleton]
      rintro b (hb | rfl)
      · exact (hin b hb).trans (Nat.le_add_right _ _)
      · exact le_rfl

/-- **`StackLayout.new`'s blocks one after the other.** -/
theorem blocks_seq (columns : List (Column × ℕ × Bool)) : (StackLayout.new columns).blocks.Pairwise Before := by
  rw [stackLayout_new_eq]
  exact fold_seq _ _ (by simp) (by simp)

/-! ## `fillStack` at a block -/

/-- The writes of `fillStack` from a list of blocks. -/
def fillWords (blocks : List (ℕ × Array K)) (a : Array K) : Array K :=
  blocks.foldl (fun (a : Array K) (offset, block) ↦ block.zipIdx.foldl (fun a (x, j) ↦ a.set! (offset + j) x) a) a

theorem fillWords_size : ∀ (blocks : List (ℕ × Array K)) (a : Array K), (fillWords blocks a).size = a.size
  | [], _ => rfl
  | (o, b) :: bs, a => by
    unfold fillWords
    rw [List.foldl_cons]
    have := fillWords_size bs (b.zipIdx.foldl (fun a (x, j) ↦ a.set! (o + j) x) a)
    unfold fillWords at this
    rw [this, zipIdx_write, writeFrom_size]

theorem fillWords_out (p : ℕ) : ∀ (blocks : List (ℕ × Array K)) (a : Array K),
    (∀ ob ∈ blocks, p < ob.1 ∨ ob.1 + ob.2.size ≤ p) → (fillWords blocks a).getD p 0 = a.getD p 0
  | [], _, _ => rfl
  | (o, b) :: bs, a, h => by
    unfold fillWords
    rw [List.foldl_cons]
    have := fillWords_out p bs (b.zipIdx.foldl (fun a (x, j) ↦ a.set! (o + j) x) a)
      (fun ob hob ↦ h ob (List.mem_cons_of_mem _ hob))
    unfold fillWords at this
    rw [this, zipIdx_write, writeFrom_out o p _ 0 _ (by have := h (o, b) List.mem_cons_self; simp at this ⊢; omega)]

/-- **A block's words in the stack**: the blocks before end before it, those after start after it. -/
theorem fillWords_at (pre post : List (ℕ × Array K)) (o : ℕ) (b : Array K) (n : ℕ) (x : ℕ) (hx : x < n)
    (hpre : ∀ ob ∈ pre, ob.1 + ob.2.size ≤ o) (hpost : ∀ ob ∈ post, o + n ≤ ob.1)
    (a : Array K) (ha : o + x < a.size) (h0 : a.getD (o + x) 0 = 0) :
    (fillWords (pre ++ (o, b) :: post) a).getD (o + x) 0 = b.getD x 0 := by
  unfold fillWords
  rw [List.foldl_append, List.foldl_cons]
  set a1 := pre.foldl (fun (a : Array K) (offset, block) ↦
    block.zipIdx.foldl (fun a (x, j) ↦ a.set! (offset + j) x) a) a
  have hs1 : a1.size = a.size := fillWords_size pre a
  have h1 : a1.getD (o + x) 0 = 0 := by
    rw [show a1 = fillWords pre a from rfl, fillWords_out _ pre a fun ob hob ↦ Or.inr ((hpre ob hob).trans
      (Nat.le_add_right _ _)), h0]
  have := fillWords_out (o + x) post (b.zipIdx.foldl (fun a (x, j) ↦ a.set! (o + j) x) a1)
    (fun ob hob ↦ Or.inl (lt_of_lt_of_le (by omega) (hpost ob hob)))
  unfold fillWords at this
  rw [this, zipIdx_write]
  by_cases hxb : x < b.size
  · rw [writeFrom_in o (o + x) _ 0 _ (by omega) (by simp; omega) (by omega)]
    simp
  · rw [writeFrom_out o (o + x) _ 0 _ (by simp; omega), h1]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : b.size ≤ x)]

/-- Below `2^n`, `fillStack` reads as `fillWords` over zeros. -/
theorem fillStack_getD (n : ℕ) (blocks : List (ℕ × Array K)) (p : ℕ) (hp : p < 2 ^ n) :
    (fillStack n blocks).toArray.getD p 0 = (fillWords blocks (Array.replicate (2 ^ n) 0)).getD p 0 := by
  unfold fillStack fillWords
  simp [Array.getD_eq_getD_getElem?, hp]

/-! ## `C1`'s `q_flock` block -/

/-- **`C1`'s words at `q_flock`'s block are the given `q_flock` words.** -/
theorem c1Words_qflock (trace : Trace) (z : Array K) (x : ℕ)
    (hx : x < 2 ^ (_root_.KeccakVm.kWords + kappa trace.shape)) :
    (c1Words trace z).toArray.getD (qfOff trace.shape + x) 0 = z.getD x 0 := by
  set D : Dep := ⟨trace.shape, default⟩
  have hb := qfBlock D
  have hL : Pi1.Ids.layoutOf trace.shape .c1 = StackLayout.new (c1Columns trace.shape) := rfl
  set L := StackLayout.new (c1Columns trace.shape) with hLdef
  set v := _root_.KeccakVm.kWords + kappa trace.shape
  set o := qfOff trace.shape
  have hlimbs : L.limbs .qflock = [(0, v, o)] := hb.limbs
  have hmem : (Column.qflock, 0, v, o) ∈ L.blocks := by
    have h : (0, v, o) ∈ L.limbs .qflock := by rw [hlimbs]; exact List.mem_singleton_self _
    unfold StackLayout.limbs at h
    obtain ⟨⟨c, l, v', o'⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hc := (List.mem_filter.mp hm).2
    simp only [beq_iff_eq] at hc
    subst hc
    exact (List.mem_filter.mp hm).1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hseq := blocks_seq (c1Columns trace.shape)
  rw [← hLdef, hsplit] at hseq
  obtain ⟨-, hseq2, hcross⟩ := List.pairwise_append.mp hseq
  have hpost := (List.pairwise_cons.mp hseq2).1
  have hinside : o + 2 ^ v ≤ 2 ^ L.vars := hb.inside
  have hpos : o + x < 2 ^ L.vars := by omega
  show (fillStack L.vars (L.blocks.map fun (column, _, vars, offset) ↦
    (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))).toArray.getD (o + x) 0 = _
  rw [fillStack_getD _ _ _ hpos, hsplit, List.map_append, List.map_cons]
  have key := fillWords_at
    (pre.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))
    (post.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))
    o ((c1ColumnWords trace z .qflock v).extract 0 (2 ^ v)) (2 ^ v) x hx
    (fun ob hob ↦ by
      obtain ⟨⟨c, l, v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have hb1 := hcross _ hm (Column.qflock, 0, v, o) List.mem_cons_self
      simp only [Before] at hb1
      dsimp only at hb1 ⊢
      simp only [Array.size_extract]
      rw [Nat.sub_zero]
      exact (Nat.add_le_add_left (Nat.min_le_left _ _) o').trans hb1)
    (fun ob hob ↦ by
      obtain ⟨⟨c, l, v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have := hpost _ hm
      simp only [Before] at this
      dsimp only at this ⊢
      exact this)
    (Array.replicate (2 ^ L.vars) 0) (by simpa using hpos) (by simp [Array.getD_eq_getD_getElem?, hpos])
  rw [key]
  simp only [c1ColumnWords, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs <;> simp_all

/-- **`hq`**: `C1`'s honest words at `q_flock`'s block are `q_flock`'s words' lanes. -/
theorem c1Of_qflock (trace : Trace) (x : ℕ) (hx : x < 2 ^ (11 + kappa trace.shape)) :
    (Core.c1Of trace).getD (qfOff trace.shape + x) 0 = K.ofLane ((qflockOf trace).map (·.lane))[x]! := by
  rw [Core.c1Of, c1Words_qflock trace _ x hx]
  simp only [Array.getD_eq_getD_getElem?, getElem!_def, Array.getElem?_map]
  cases (qflockOf trace)[x]? <;> rfl

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.c1Of_qflock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.c1Of_qflock
