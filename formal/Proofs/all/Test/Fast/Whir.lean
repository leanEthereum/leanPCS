module

public import Test.Fast.Base

/-!
# leanPCS's first fold rounds without their tables

`Spec.LeanPcs.Prover.proveWhir` starts WHIR's levels from two tables of `2^n` elements of `E`: the weight
`basisTableA` (the two claims' equality kernels, batched, at the rotated cube point) and the words `stackTableA`;
the first rounds fold both. In the rotated order entry `64 b + l` is the stack's position `b + 2^(n−6) l`, and an
equality kernel's entry there is a product taken bit by bit, the bits of `b` first: the kernel on the first `n − 6`
coordinates at `b` (`eqTable`'s table `H` of `2^(n−6)` entries), then the last six coordinates by `eqFrom`
(`eqTable_split`). So the 64 entries of block `b` of both tables are computed from `H`'s entry `b` and the words alone
(`blockW`, `blockP`), a fold of the tables is the fold of each block (`foldPairsA_blocks`), and a round's polynomial is
a sum over the blocks of their own (`sumCoeffs_blocks`). The first rounds (`lazyRounds`) compute each block when they
need it, and the tables are made once they are small (`LazySt.tables`); every value is the statement's, the products
in the same order (`lazyRounds_eq`).
-/

namespace Test.Fast

open Spec.Field Spec.Prover Spec.Verifier

@[expose] public section

/-! ## Equality kernels by blocks -/

/-- One step of `eqTable`: every entry times `1 + r`, then every entry times `r`. -/
def eqStep (out : Array E) (r : E) : Array E := out.map (· * (1 + r)) ++ out.map (· * r)

/-- `eqTable` from the entry `s`: `eqTable point = eqFrom 1 point`. -/
def eqFrom (s : E) (point : List E) : Array E := point.foldl eqStep #[s]

theorem eqTable_eq_eqFrom (point : List E) : eqTable point = eqFrom 1 point := rfl

theorem size_foldl_eqStep (z : List E) (A : Array E) : (z.foldl eqStep A).size = A.size * 2 ^ z.length := by
  induction z generalizing A with
  | nil => simp
  | cons r z ih =>
    simp only [List.foldl_cons, ih, eqStep, Array.size_append, Array.size_map, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ z.length) 2, ← Nat.mul_assoc, Nat.mul_two]

theorem getD_eqStep (A : Array E) (r : E) (x : Nat) :
    (eqStep A r).getD x 0 =
      if x < A.size then A.getD x 0 * (1 + r) else if x < 2 * A.size then A.getD (x - A.size) 0 * r else 0 := by
  simp only [eqStep, Array.getD_eq_getD_getElem?]
  by_cases h1 : x < A.size
  · simp [h1, Array.getElem?_append_left]
  · rw [Array.getElem?_append_right (by simp; omega)]
    by_cases h2 : x < 2 * A.size
    · simp [h1, h2, show x - A.size < A.size by omega]
    · simp [h1, h2, show ¬x - A.size < A.size by omega]

/-- **An equality kernel by blocks**: after the steps of `z`, entry `b + |A| l` of the table from `A` is entry `l` of
the table from `A`'s entry `b` alone. -/
theorem foldl_eqStep_block (z : List E) :
    ∀ (A : Array E) (b l : Nat), b < A.size → l < 2 ^ z.length →
      (z.foldl eqStep A).getD (b + A.size * l) 0 = (z.foldl eqStep #[A.getD b 0]).getD l 0 := by
  induction z with
  | nil =>
    intro A b l hb hl
    simp only [List.length_nil, Nat.pow_zero] at hl
    simp [show l = 0 by omega]
  | cons r z ih =>
    intro A b l hb hl
    simp only [List.length_cons, Nat.pow_succ] at hl
    simp only [List.foldl_cons]
    have hs : (eqStep A r).size = 2 * A.size := by simp [eqStep]; omega
    have hs2 : (eqStep #[A.getD b 0] r).size = 2 := by simp [eqStep]
    have e1 : b + A.size * l = (b + A.size * (l % 2)) + (eqStep A r).size * (l / 2) := by
      rw [hs]
      have h := Nat.mod_add_div l 2
      calc b + A.size * l = b + A.size * (l % 2 + 2 * (l / 2)) := by rw [h]
        _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc, Nat.mul_assoc]
    have e2 : l = l % 2 + (eqStep #[A.getD b 0] r).size * (l / 2) := by rw [hs2]; omega
    have hb' : b + A.size * (l % 2) < (eqStep A r).size := by
      rw [hs]
      have : A.size * (l % 2) ≤ A.size * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hl' : l / 2 < 2 ^ z.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hl)
    rw [e1, ih _ _ _ hb' hl']
    conv => rhs; rw [e2]
    rw [ih _ _ _ (by rw [hs2]; omega) hl']
    congr 2
    rw [getD_eqStep, getD_eqStep]
    by_cases h0 : l % 2 = 0
    · simp [h0, hb]
    · have h1 : l % 2 = 1 := by omega
      simp [h1, hb, show ¬b + A.size < A.size by omega, show b + A.size < 2 * A.size by omega]

/-- **`eqTable`'s entry at `b + 2^a l`**, `a` the first coordinates: entry `l` of the last coordinates' table from
the first ones' entry `b`. -/
theorem eqTable_split (z : List E) (a b l : Nat) (ha : a ≤ z.length) (hb : b < 2 ^ a)
    (hl : l < 2 ^ (z.length - a)) :
    (eqTable z).getD (b + 2 ^ a * l) 0 = (eqFrom ((eqTable (z.take a)).getD b 0) (z.drop a)).getD l 0 := by
  have hz : z = z.take a ++ z.drop a := (List.take_append_drop a z).symm
  have hsz : (eqTable (z.take a)).size = 2 ^ a := by
    rw [eqTable_eq_eqFrom, eqFrom, size_foldl_eqStep]; simp [List.length_take, Nat.min_eq_left ha]
  conv => lhs; rw [hz, eqTable_eq_eqFrom, eqFrom, List.foldl_append, ← eqFrom, ← eqTable_eq_eqFrom]
  rw [← hsz, foldl_eqStep_block _ _ _ _ (by omega) (by simp [List.length_drop]; exact hl)]
  rfl

/-! ## The starting tables -/

theorem getD_addSlice (off : Nat) (vals : Array E) (s : E) :
    ∀ k (acc : Array E) y, (addSlice off vals s k acc).size = acc.size ∧
      (addSlice off vals s k acc).getD y 0 =
        if off ≤ y ∧ y < off + k ∧ y < acc.size then acc.getD y 0 + s * vals.getD (y - off) 0 else acc.getD y 0
  | 0, acc, y => by simp [addSlice]; omega
  | k + 1, acc, y => by
    obtain ⟨h1, h2⟩ := getD_addSlice off vals s k (acc.modify (off + k) (· + s * vals.getD k 0)) y
    simp only [addSlice, Array.size_modify] at h1 h2 ⊢
    refine ⟨h1, ?_⟩
    rw [h2]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases hy : y = off + k
    · subst hy
      by_cases hs : off + k < acc.size
      · simp [hs, show off + k - off = k by omega]
      · simp [hs]
    · by_cases hr : off ≤ y ∧ y < off + k ∧ y < acc.size
      · simp only [hr, and_self, ite_true, show ¬off + k = y by omega, ite_false,
          show off ≤ y ∧ y < off + (k + 1) ∧ y < acc.size by omega]
      · simp only [hr, ite_false, show ¬off + k = y by omega,
          show ¬(off ≤ y ∧ y < off + (k + 1) ∧ y < acc.size) by omega]

theorem size_eqTable (z : List E) : (eqTable z).size = 2 ^ z.length := by
  rw [eqTable_eq_eqFrom, eqFrom, size_foldl_eqStep]; simp

/-- **The batched weight of two out-of-domain claims** at a position: `(0 + 1·eq(p, y)) + ε·eq(o, y)`. -/
theorem getD_basisNat (μ : Nat) (eps : E) (p o : List E) (hp : p.length = μ) (ho : o.length = μ) (y : Nat)
    (hy : y < 2 ^ μ) :
    (basisNat μ [1, eps] [.ood p 0, .ood o 0]).getD y 0 =
      0 + 1 * (eqTable p).getD y 0 + eps * (eqTable o).getD y 0 := by
  simp only [basisNat, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, addClaim, hp, ho,
    ite_true]
  have s1 := (getD_addSlice 0 (eqTable p) 1 (eqTable p).size (Array.replicate (2 ^ μ) 0) y)
  have s2 := (getD_addSlice 0 (eqTable o) eps (eqTable o).size
    (addSlice 0 (eqTable p) 1 (eqTable p).size (Array.replicate (2 ^ μ) 0)) y)
  rw [s2.2, s1.1, s1.2]
  simp [size_eqTable, hp, ho, hy, Array.getD_eq_getD_getElem?]

/-- Block `b`'s 64 entries of the weight table `basisTableA μ [1, ε] [.ood p 0, .ood o 0]`, from `hp`'s and `ho`'s
entry `b` (the kernels of `p`'s and `o`'s first `μ − 6` coordinates) and their last six coordinates `tp`, `to`. -/
def blockW (hp ho : Array E) (tp to : List E) (eps : E) (b : Nat) : Array E :=
  let e1 := eqFrom (hp.getD b 0) tp
  let e2 := eqFrom (ho.getD b 0) to
  Array.ofFn (n := 64) fun l ↦ 0 + 1 * e1.getD l.val 0 + eps * e2.getD l.val 0

/-- Block `b`'s 64 entries of the words' table `stackTableA μ words`, `B = 2^(μ−6)`. -/
def blockP (words : Array K) (B b : Nat) : Array E :=
  Array.ofFn (n := 64) fun l ↦ ofK (words.getD (b + B * l.val) 0)

/-- A table of `B` blocks of `c` entries, block `b` the array `blk b`. -/
def Blocked (T : Array E) (B c : Nat) (blk : Nat → Array E) : Prop :=
  T.size = B * c ∧ ∀ b, b < B → (blk b).size = c ∧ ∀ l, l < c → T.getD (c * b + l) 0 = (blk b).getD l 0

theorem blocked_basisTableA (μ : Nat) (eps : E) (p o : List E) (hμ : 6 ≤ μ) (hp : p.length = μ)
    (ho : o.length = μ) :
    Blocked (basisTableA μ [1, eps] [.ood p 0, .ood o 0]) (2 ^ (μ - 6)) 64
      (blockW (eqTable (p.take (μ - 6))) (eqTable (o.take (μ - 6))) (p.drop (μ - 6)) (o.drop (μ - 6)) eps) := by
  have hμ' : 2 ^ μ = 2 ^ (μ - 6) * 64 := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
  refine ⟨by simp [basisTableA, hμ, hμ'], fun b hb ↦ ⟨by simp [blockW], fun l hl ↦ ?_⟩⟩
  have hi : 64 * b + l < 2 ^ μ := by rw [hμ']; omega
  simp only [basisTableA, hμ, ite_true, blockW, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, hl]
  simp only [Option.getD_some, dite_true, show (64 * b + l) / 2 ^ 6 = b by omega,
    show (64 * b + l) % 2 ^ 6 = l by omega]
  rw [← Array.getD_eq_getD_getElem?, getD_basisNat μ eps p o hp ho _ (by
    have : 2 ^ (μ - 6) * l ≤ 2 ^ (μ - 6) * 63 := Nat.mul_le_mul_left _ (by omega)
    omega)]
  rw [eqTable_split p (μ - 6) b l (by omega) hb (by rw [hp, show μ - (μ - 6) = 6 by omega]; exact hl),
    eqTable_split o (μ - 6) b l (by omega) hb (by rw [ho, show μ - (μ - 6) = 6 by omega]; exact hl)]
  simp only [Array.getD_eq_getD_getElem?]

theorem blocked_stackTableA (μ : Nat) (words : Array K) (hμ : 6 ≤ μ) :
    Blocked (stackTableA μ words) (2 ^ (μ - 6)) 64 (blockP words (2 ^ (μ - 6))) := by
  have hμ' : 2 ^ μ = 2 ^ (μ - 6) * 64 := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
  refine ⟨by simp [stackTableA, hμ'], fun b hb ↦ ⟨by simp [blockP], fun l hl ↦ ?_⟩⟩
  have hi : 64 * b + l < 2 ^ μ := by rw [hμ']; omega
  simp only [stackTableA, blockP, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, hl, Option.getD_some,
    dite_true, show (64 * b + l) / 2 ^ 6 = b by omega, show (64 * b + l) % 2 ^ 6 = l by omega]

/-! ## Folds and rounds by blocks -/

theorem getD_foldPairsA (r : E) (t : Array E) (i : Nat) :
    (foldPairsA r t).getD i 0 =
      if i < t.size / 2 then t.getD (2 * i) 0 * (1 + r) + t.getD (2 * i + 1) 0 * r else 0 := by
  simp only [foldPairsA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · rename_i h
    simp only [Option.getD_some, Array.getElem?_eq_getElem (show 2 * i < t.size by omega),
      Array.getElem?_eq_getElem (show 2 * i + 1 < t.size by omega)]
  · simp_all

/-- **A fold by blocks**: the fold of a table of blocks of `2c` is the table of the blocks' folds. -/
theorem blocked_fold (T : Array E) (B c : Nat) (blk : Nat → Array E) (r : E) (h : Blocked T B (2 * c) blk) :
    Blocked (foldPairsA r T) B c (fun b ↦ foldPairsA r (blk b)) := by
  obtain ⟨hs, hb⟩ := h
  refine ⟨by simp [foldPairsA, hs]; rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega)], fun b hbB ↦ ?_⟩
  obtain ⟨hbs, hbe⟩ := hb b hbB
  refine ⟨by simp [foldPairsA, hbs], fun l hl ↦ ?_⟩
  have hlt : c * b + l < T.size / 2 := by
    rw [hs, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
    have : c * (b + 1) ≤ c * B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    rw [Nat.mul_comm B c]; omega
  rw [getD_foldPairsA, getD_foldPairsA]
  simp only [hlt, ite_true, show l < (blk b).size / 2 by rw [hbs]; omega]
  rw [show 2 * (c * b + l) = 2 * c * b + 2 * l by rw [Nat.mul_add, Nat.mul_assoc],
    show 2 * c * b + 2 * l + 1 = 2 * c * b + (2 * l + 1) by omega, hbe _ (by omega), hbe _ (by omega)]

theorem sumCoeffs_eq_foldCoeffs (k n : Nat) (v : Nat → List E) :
    sumCoeffs k n v = foldCoeffs v (List.replicate k 0) (List.range n) := rfl

theorem sumCoeffs_congr (k n : Nat) (f g : Nat → List E) (h : ∀ i, i < n → f i = g i) :
    sumCoeffs k n f = sumCoeffs k n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCoeffs_eq_foldCoeffs, foldCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih (fun i hi ↦ h i (by omega)), h n (by omega)]

theorem foldCoeffs_blocks (h : Nat) (v : Nat → List E) :
    ∀ B, foldCoeffs v [] (List.range (h * B)) =
      foldCoeffs (fun b ↦ foldCoeffs (fun u ↦ v (h * b + u)) [] (List.range h)) [] (List.range B)
  | 0 => rfl
  | B + 1 => by
    rw [Nat.mul_succ, List.range_add, foldCoeffs_append, foldCoeffs_blocks h v B, List.range_succ,
      foldCoeffs_append]
    congr 1
    simp only [foldCoeffs, List.foldl_map, List.foldl_cons, List.foldl_nil, addCoeffs_nil_left]

/-- **A sum by blocks**: the terms `0 … hB − 1` added block by block, each block's from `[]`. -/
theorem sumCoeffs_blocks (k h B : Nat) (v : Nat → List E) :
    sumCoeffs k (h * B) v = sumCoeffs k B (fun b ↦ sumCoeffs 0 h (fun u ↦ v (h * b + u))) := by
  simp only [sumCoeffs_eq_foldCoeffs]
  rw [foldCoeffs_acc, foldCoeffs_acc _ (List.replicate k 0), foldCoeffs_blocks]
  rfl

/-- A block's round polynomial (`prodRound`'s terms on the block), its sum from `[]`. -/
def blockRound (bw bp : Array E) : List E :=
  sumCoeffs 0 (bw.size / 2) fun u ↦
    let al := bw.getD (2 * u) 0
    let ad := al + bw.getD (2 * u + 1) 0
    let bl := bp.getD (2 * u) 0
    let bd := bl + bp.getD (2 * u + 1) 0
    [al * bl, al * bd + ad * bl, ad * bd]

/-- **A round by blocks**: `prodRound` of two tables of blocks of `2h` is the sum of the blocks' rounds. -/
theorem prodRound_blocked (w p : Array E) (B h : Nat) (bw bp : Nat → Array E) (hw : Blocked w B (2 * h) bw)
    (hp : Blocked p B (2 * h) bp) : prodRound (w, p) = sumCoeffs 3 B (fun b ↦ blockRound (bw b) (bp b)) := by
  have hsz : w.size / 2 = h * B := by
    rw [hw.1, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega), Nat.mul_comm]
  simp only [prodRound]
  rw [hsz, sumCoeffs_blocks]
  apply sumCoeffs_congr
  intro b hb
  obtain ⟨hws, hwe⟩ := hw.2 b hb
  obtain ⟨_, hpe⟩ := hp.2 b hb
  simp only [blockRound, hws, Nat.mul_div_cancel_left _ (show 0 < 2 by omega)]
  apply sumCoeffs_congr
  intro u hu
  have e0 : 2 * (h * b + u) = 2 * h * b + 2 * u := by rw [Nat.mul_add, Nat.mul_assoc]
  have e1 : 2 * h * b + 2 * u + 1 = 2 * h * b + (2 * u + 1) := by rw [Nat.add_assoc]
  rw [e0, e1, hwe _ (by omega), hwe _ (by omega), hpe _ (by omega), hpe _ (by omega)]

/-! ## The first rounds, lazily -/

/-- Folds `rs` of a table, in order. -/
def foldsOf (rs : List E) (t : Array E) : Array E := rs.foldl (fun t r ↦ foldPairsA r t) t

theorem blocked_folds (B : Nat) :
    ∀ (rs : List E) (T : Array E) (e : Nat) (blk : Nat → Array E), Blocked T B (2 ^ e) blk → rs.length ≤ e →
      Blocked (foldsOf rs T) B (2 ^ (e - rs.length)) (fun b ↦ foldsOf rs (blk b))
  | [], T, e, blk, h, _ => by simpa [foldsOf] using h
  | r :: rs, T, e, blk, h, hl => by
    simp only [List.length_cons] at hl
    have h2 : Blocked T B (2 * 2 ^ (e - 1)) blk := by
      have e2 : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← Nat.pow_succ']; congr 1; omega
      rw [e2]; exact h
    have := blocked_folds B rs (foldPairsA r T) (e - 1) _ (blocked_fold T B _ blk r h2) (by omega)
    simpa [foldsOf, show e - 1 - rs.length = e - (rs.length + 1) by omega] using this

theorem foldl_prodFold (rs : List E) (w p : Array E) :
    rs.foldl (fun wp r ↦ prodFold wp r) (w, p) = (foldsOf rs w, foldsOf rs p) := by
  induction rs generalizing w p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [show prodFold (w, p) r = (foldPairsA r w, foldPairsA r p) from rfl, ih]
    rfl

/-- The first rounds' state: the claims' kernels on the first `μ − 6` coordinates and their last six coordinates,
`ε`, the words, the blocks' count `2^(μ−6)`, the fold challenges so far. -/
structure LazySt where
  hp : Array E
  ho : Array E
  tp : List E
  to : List E
  eps : E
  words : Array K
  B : Nat
  rs : List E

/-- Block `b` of the weight table, folded. -/
def LazySt.blkW (st : LazySt) (b : Nat) : Array E := foldsOf st.rs (blockW st.hp st.ho st.tp st.to st.eps b)

/-- Block `b` of the words' table, folded. -/
def LazySt.blkP (st : LazySt) (b : Nat) : Array E := foldsOf st.rs (blockP st.words st.B b)

/-- The round's polynomial, the blocks' sums added (each block computed once, by `sumCoeffs`' tasks). -/
def LazySt.round (st : LazySt) : List E := sumCoeffs 3 st.B fun b ↦ blockRound (st.blkW b) (st.blkP b)

/-- One more fold. -/
def LazySt.fold (st : LazySt) (r : E) : LazySt := { st with rs := st.rs ++ [r] }

/-- The folded tables, made from the blocks (each block computed once, by tasks). -/
def LazySt.tables (st : LazySt) : Array E × Array E :=
  let c := 2 ^ (6 - st.rs.length)
  let blocks := parOfFn (n := st.B) fun b ↦ (st.blkW b.val, st.blkP b.val)
  (parOfFn (n := st.B * c) fun i ↦ (blocks.getD (i.val / c) default).1.getD (i.val % c) 0,
    parOfFn (n := st.B * c) fun i ↦ (blocks.getD (i.val / c) default).2.getD (i.val % c) 0)

/-- The statement's tables after the folds `rs`. -/
def specTables (μ : Nat) (eps : E) (p o : List E) (words : Array K) (rs : List E) : Array E × Array E :=
  rs.foldl (fun wp r ↦ prodFold wp r) (basisTableA μ [1, eps] [.ood p 0, .ood o 0], stackTableA μ words)

/-- The state of the claims at `p` and `o` on the words, `ε`, on `2^μ` words. -/
def LazySt.Inv (st : LazySt) (μ : Nat) (p o : List E) : Prop :=
  6 ≤ μ ∧ p.length = μ ∧ o.length = μ ∧ st.hp = eqTable (p.take (μ - 6)) ∧ st.ho = eqTable (o.take (μ - 6)) ∧
    st.tp = p.drop (μ - 6) ∧ st.to = o.drop (μ - 6) ∧ st.B = 2 ^ (μ - 6) ∧ st.rs.length ≤ 6

theorem LazySt.blocked (st : LazySt) (μ : Nat) (p o : List E) (h : st.Inv μ p o) :
    Blocked (specTables μ st.eps p o st.words st.rs).1 st.B (2 ^ (6 - st.rs.length)) st.blkW ∧
      Blocked (specTables μ st.eps p o st.words st.rs).2 st.B (2 ^ (6 - st.rs.length)) st.blkP := by
  obtain ⟨hμ, hp, ho, hhp, hho, htp, hto, hB, hrs⟩ := h
  have e1 : st.blkW = fun b ↦ foldsOf st.rs (blockW (eqTable (p.take (μ - 6))) (eqTable (o.take (μ - 6)))
      (p.drop (μ - 6)) (o.drop (μ - 6)) st.eps b) := by
    funext b; simp only [LazySt.blkW, hhp, hho, htp, hto]
  have e2 : st.blkP = fun b ↦ foldsOf st.rs (blockP st.words (2 ^ (μ - 6)) b) := by
    funext b; simp only [LazySt.blkP, hB]
  rw [e1, e2, hB]
  simp only [specTables, foldl_prodFold]
  exact ⟨blocked_folds _ st.rs _ 6 _ (blocked_basisTableA μ st.eps p o hμ hp ho) hrs,
    blocked_folds _ st.rs _ 6 _ (blocked_stackTableA μ st.words hμ) hrs⟩

theorem LazySt.round_eq (st : LazySt) (μ : Nat) (p o : List E) (h : st.Inv μ p o) (hl : st.rs.length < 6) :
    st.round = prodRound (specTables μ st.eps p o st.words st.rs) := by
  obtain ⟨hw, hp⟩ := st.blocked μ p o h
  have e : 2 ^ (6 - st.rs.length) = 2 * 2 ^ (5 - st.rs.length) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [e] at hw hp
  rw [LazySt.round, prodRound_blocked _ _ _ _ _ _ hw hp]

theorem blocked_tables (T : Array E) (B c : Nat) (blk : Nat → Array E) (h : Blocked T B c blk)
    (g : Fin B → Array E × Array E) (sel : Array E × Array E → Array E) (hsel : ∀ b : Fin B, sel (g b) = blk b.val) :
    (Array.ofFn (n := B * c) fun i ↦ (sel ((Array.ofFn g).getD (i.val / c) default)).getD (i.val % c) 0) = T := by
  obtain ⟨hs, he⟩ := h
  apply Array.ext
  · simp [hs]
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    have hc : 0 < c := by rcases Nat.eq_zero_or_pos c with h0 | h0 <;> simp_all
    have hib : i / c < B := by
      simp only [Array.size_ofFn] at h1
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have hbd : (Array.ofFn g).getD (i / c) default = g ⟨i / c, hib⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hib)]
      simp
    rw [hbd, hsel, ← (he _ hib).2 _ (Nat.mod_lt _ hc), Nat.div_add_mod, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h2, Option.getD_some]

theorem LazySt.tables_eq (st : LazySt) (μ : Nat) (p o : List E) (h : st.Inv μ p o) :
    st.tables = specTables μ st.eps p o st.words st.rs := by
  obtain ⟨hw, hp⟩ := st.blocked μ p o h
  simp only [LazySt.tables, parOfFn_eq]
  rw [blocked_tables _ _ _ _ hw _ (·.1) (fun _ ↦ rfl), blocked_tables _ _ _ _ hp _ (·.2) (fun _ ↦ rfl)]

/-- **The first `k` fold rounds, lazily**: `groundFoldRounds`'s messages from the blocks, the tables made at the end
(`lazyRounds_eq`). -/
def lazyRounds (bits : Nat) : Nat → LazySt → Script (Array E × Array E)
  | 0, st => return st.tables
  | k + 1, st => do
    Script.sendList (wire none st.round)
    Script.grindBits bits
    let alpha ← Script.sampleE
    lazyRounds bits k (st.fold alpha)

theorem lazyRounds_eq (bits μ : Nat) (p o : List E) :
    ∀ k (st : LazySt), st.Inv μ p o → st.rs.length + k ≤ 6 →
      lazyRounds bits k st =
        Spec.LeanPcs.Prover.groundFoldRounds bits k (specTables μ st.eps p o st.words st.rs).1
          (specTables μ st.eps p o st.words st.rs).2
  | 0, st, h, _ => by
    simp only [lazyRounds, Spec.LeanPcs.Prover.groundFoldRounds, st.tables_eq μ p o h]
  | k + 1, st, h, hk => by
    have ih : ∀ alpha, lazyRounds bits k (st.fold alpha) =
        Spec.LeanPcs.Prover.groundFoldRounds bits k (prodFold (specTables μ st.eps p o st.words st.rs) alpha).1
          (prodFold (specTables μ st.eps p o st.words st.rs) alpha).2 := by
      intro alpha
      have hinv : (st.fold alpha).Inv μ p o := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := h
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by simp [LazySt.fold]; omega⟩
      rw [lazyRounds_eq bits μ p o k _ hinv (by simp [LazySt.fold]; omega)]
      simp only [LazySt.fold, specTables, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [lazyRounds, Spec.LeanPcs.Prover.groundFoldRounds, st.round_eq μ p o h (by omega), ih]

/-! ## The opening -/

theorem script_bind_assoc {α β γ : Type} (s : Script α) (f : α → Script β) (g : β → Script γ) :
    (s.bind f).bind g = s.bind fun a ↦ (f a).bind g := by
  induction s with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem script_bind_eq {α β : Type} (x : Script α) (f : α → Script β) : x >>= f = x.bind f := rfl

theorem groundFoldRounds_add (bits k : Nat) :
    ∀ L (w p : Array E), Spec.LeanPcs.Prover.groundFoldRounds bits (L + k) w p =
      (Spec.LeanPcs.Prover.groundFoldRounds bits L w p).bind fun wp ↦ Spec.LeanPcs.Prover.groundFoldRounds bits k wp.1
        wp.2
  | 0, w, p => by simp only [Nat.zero_add, Spec.LeanPcs.Prover.groundFoldRounds]; rfl
  | L + 1, w, p => by
    rw [show L + 1 + k = (L + k) + 1 by omega]
    simp only [Spec.LeanPcs.Prover.groundFoldRounds, groundFoldRounds_add bits k L, script_bind_eq, script_bind_assoc]

/-! ## The query table by entries -/

/-- The product of `ws`' entries at the set bits `start, start + 1, …` of `i`, onto `acc`, in order. -/
def bitsProd : List K → Nat → Nat → K → K
  | [], _, _, acc => acc
  | w :: ws, i, c, acc => bitsProd ws i (c + 1) (if i.testBit c then acc * w else acc)

theorem bitsProd_append (ws : List K) (w : K) :
    ∀ (i c : Nat) (acc : K), bitsProd (ws ++ [w]) i c acc =
      let a := bitsProd ws i c acc
      if i.testBit (c + ws.length) then a * w else a := by
  induction ws with
  | nil => intro i c acc; simp [bitsProd]
  | cons v ws ih =>
    intro i c acc
    simp only [List.cons_append, bitsProd, ih, List.length_cons]
    rw [show c + 1 + ws.length = c + (ws.length + 1) by omega]

theorem bitsProd_congr (ws : List K) :
    ∀ (i j c : Nat) (acc : K), (∀ d, c ≤ d → d < c + ws.length → i.testBit d = j.testBit d) →
      bitsProd ws i c acc = bitsProd ws j c acc := by
  induction ws with
  | nil => intro i j c acc _; rfl
  | cons w ws ih =>
    intro i j c acc h
    simp only [bitsProd, List.length_cons] at h ⊢
    rw [h c (by omega) (by omega)]
    exact ih i j (c + 1) _ (fun d h1 h2 ↦ h d (by omega) (by omega))

theorem bitsProd_split (ws : List K) (k : Nat) (i c : Nat) (acc : K) :
    bitsProd ws i c acc = bitsProd (ws.drop k) i (c + k) (bitsProd (ws.take k) i c acc) := by
  induction ws generalizing k c acc with
  | nil => simp [bitsProd]
  | cons w ws ih =>
    cases k with
    | zero => simp [bitsProd]
    | succ k =>
      simp only [bitsProd, List.drop_succ_cons, List.take_succ_cons]
      rw [ih k (c + 1)]
      rw [show c + 1 + k = c + (k + 1) by omega]

theorem tensor_step (v : Array K) (w : K) (a i : Nat) (hv : v.size = 2 ^ a) :
    (v ++ v.map (· * w)).getD (i % 2 ^ (a + 1)) 0 =
      if i.testBit a then v.getD (i % 2 ^ a) 0 * w else v.getD (i % 2 ^ a) 0 := by
  have hr : i % 2 ^ (a + 1) < 2 ^ (a + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : i.testBit a = (i % 2 ^ (a + 1)).testBit a := by simp [Nat.testBit_mod_two_pow]
  have hm : i % 2 ^ (a + 1) % 2 ^ a = i % 2 ^ a :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ a))
  generalize i % 2 ^ (a + 1) = r at hr hb hm
  rw [hb, ← hm]
  rw [Nat.pow_succ] at hr
  by_cases h : r < 2 ^ a
  · rw [Nat.testBit_lt_two_pow h, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega),
      Nat.mod_eq_of_lt h]
    simp [Array.getD_eq_getD_getElem?]
  · have hr' : r = 2 ^ a + (r - 2 ^ a) := by omega
    have hbit : r.testBit a = true := by
      rw [hr', Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
    have hmod : r % 2 ^ a = r - 2 ^ a := by
      conv => lhs; rw [hr']
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hbit, hmod, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega), hv]
    simp only [ite_true, Array.getElem?_map, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_getElem (show r - 2 ^ a < v.size by omega)]
    rfl

theorem tensor_fold : ∀ (ws : List K) (v : Array K) (a : Nat), v.size = 2 ^ a →
    (ws.foldl (fun v w ↦ v ++ v.map (· * w)) v).size = 2 ^ (a + ws.length) ∧
      ∀ i, (ws.foldl (fun v w ↦ v ++ v.map (· * w)) v).getD (i % 2 ^ (a + ws.length)) 0 =
        bitsProd ws i a (v.getD (i % 2 ^ a) 0)
  | [], v, a, hv => ⟨by simpa using hv, fun i ↦ by simp [bitsProd]⟩
  | w :: ws, v, a, hv => by
    have hs : (v ++ v.map (· * w)).size = 2 ^ (a + 1) := by simp [hv, Nat.pow_succ]; omega
    obtain ⟨h1, h2⟩ := tensor_fold ws _ (a + 1) hs
    simp only [List.foldl_cons, List.length_cons, bitsProd]
    refine ⟨by rw [h1]; congr 1; omega, fun i ↦ ?_⟩
    rw [show a + (ws.length + 1) = a + 1 + ws.length by omega, h2, tensor_step v w a i hv]

/-- **`tensorA`'s entries**: entry `i` is the product of the factors at `i`'s set bits, the lowest first. -/
theorem tensorA_getD (ws : List K) (i : Nat) (hi : i < 2 ^ ws.length) :
    (tensorA ws).getD i 0 = bitsProd ws i 0 1 := by
  have h := (tensor_fold ws #[1] 0 rfl).2 i
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hi, Nat.pow_zero, Nat.mod_one] at h
  exact h

theorem queryTableA_fold (m : Nat) (i : Nat) (hi : i < 2 ^ m) :
    ∀ (l : List (E × Nat)) (acc : Array E), acc.size = 2 ^ m →
      (l.foldl (fun acc wq ↦ Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
        (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))) acc).size = 2 ^ m ∧
      (l.foldl (fun acc wq ↦ Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
        (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))) acc).getD i 0 =
        l.foldl (fun a wq ↦ a + wq.1 * ofK ((tensorA ((List.range m).map fun c ↦ hatAt c wq.2)).getD i 0))
          (acc.getD i 0)
  | [], acc, h => ⟨h, rfl⟩
  | wq :: l, acc, h => by
    have ht : (tensorA ((List.range m).map fun c ↦ hatAt c wq.2)).size = 2 ^ m := by
      have := (tensor_fold ((List.range m).map fun c ↦ hatAt c wq.2) #[1] 0 rfl).1
      simpa [tensorA] using this
    have hz : (Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc
        (tensorA ((List.range m).map fun c ↦ hatAt c wq.2))).size = 2 ^ m := by simp [h, ht]
    obtain ⟨h1, h2⟩ := queryTableA_fold m i hi l _ hz
    simp only [List.foldl_cons]
    refine ⟨h1, ?_⟩
    rw [h2]
    congr 1
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_zipWith,
      Array.getElem?_eq_getElem (show i < acc.size by omega),
      Array.getElem?_eq_getElem (show i < (tensorA ((List.range m).map fun c ↦ hatAt c wq.2)).size by omega)]
    rfl

/-- `queryTableA`'s entries computed one by one, by tasks: entry `i`'s tensor product of a query from the table of
its first `k ≤ 10` coordinates (each task's own) and its other set bits (`bitsProd`). -/
def queryTableE (m : Nat) (queries : List Nat) (queryWeights : List E) : Array E :=
  let k := min m 10
  parOfFnLocal (n := 2 ^ m)
    (fun _ ↦ (List.zip queryWeights queries).map fun wq ↦
      let hats := (List.range m).map fun c ↦ hatAt c wq.2
      (wq.1, tensorA (hats.take k), hats.drop k))
    fun env i ↦ env.foldl (fun a (w, T, his) ↦ a + mulEK w (bitsProd his i.val k (T.getD (i.val % 2 ^ k) 0))) 0

theorem tensor_entry (hats : List K) (k i : Nat) (hk : k ≤ hats.length) (hi : i < 2 ^ hats.length) :
    bitsProd (hats.drop k) i k ((tensorA (hats.take k)).getD (i % 2 ^ k) 0) = (tensorA hats).getD i 0 := by
  rw [tensorA_getD hats i hi, bitsProd_split hats k i 0 1, Nat.zero_add,
    tensorA_getD _ _ (by simp [List.length_take, Nat.min_eq_left hk]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  congr 1
  apply bitsProd_congr
  intro d _ hd
  simp only [List.length_take, Nat.min_eq_left hk, Nat.zero_add] at hd
  simp [Nat.testBit_mod_two_pow, hd]

@[csimp] theorem queryTableA_eqE : @queryTableA = @queryTableE := by
  funext m queries queryWeights
  simp only [queryTableE]
  symm
  rw [parOfFnLocal_eq _ _ (fun i ↦ (queryTableA m queries queryWeights).getD i.val 0)]
  · apply Array.ext
    · simp only [Array.size_ofFn, queryTableA]
      exact ((queryTableA_fold m 0 (Nat.two_pow_pos m) _ _ (by simp)).1).symm
    · intro i h1 h2
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
  · intro _ i
    rw [queryTableA, (queryTableA_fold m i.val i.isLt _ _ (by simp)).2, List.foldl_map]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, ite_true, Option.getD_some]
    congr 1
    funext a wq
    simp only [mul_ofK]
    have e := tensor_entry ((List.range m).map fun c ↦ hatAt c wq.2) (min m 10) i.val (by simp; omega)
      (by simp)
    simp only [Array.getD_eq_getD_getElem?] at e
    rw [e]

/-- `Spec.LeanPcs.Prover.levelsA` after the fold rounds of its first level. -/
def levelsAfter (mu : Nat) (level : Spec.Verifier.Whir.Level) (rest : List Spec.LeanPcs.Level) (wp : Array E × Array E)
    :
    Script Unit :=
  let (w, p) := wp
  let mu := mu - level.fold
  let depth := mu + level.logInvRate
  match rest with
  | [] => do
    Script.sendList p.toList
    Script.grindBits Spec.Verifier.Whir.queryGrindingBits
    let _ ← Script.follow (sampleQueries depth level.queries)
    let _ ← Script.queryS
    (foldRoundsA mu w p).bind fun _ ↦ .ret ()
  | ⟨next, _⟩ :: _ => do
    Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)
    let z ← Script.sampleN mu
    let e := eqTable z
    Script.sendE (dotA p e)
    Script.grindBits Spec.Verifier.Whir.queryGrindingBits
    let queries ← Script.follow (sampleQueries depth level.queries)
    let lam ← Script.sampleE
    let _ ← Script.queryS
    Spec.LeanPcs.Prover.levelsA mu rest (glueTablesA lam w [e, queryTableA mu queries (powers lam queries.length)]) p

theorem levelsA_cons (mu : Nat) (level : Spec.Verifier.Whir.Level) (bits : Nat) (rest : List Spec.LeanPcs.Level) (w p :
    Array E) :
    Spec.LeanPcs.Prover.levelsA mu (⟨level, bits⟩ :: rest) w p =
      (Spec.LeanPcs.Prover.groundFoldRounds bits level.fold w p).bind (levelsAfter mu level rest) := rfl

/-- The fold rounds made lazily on `2^n` words: the first ones while the tables are above `2^25` entries, six at
most. -/
def lazyFolds (n : Nat) : Nat := min 6 (n - 25)

/-- **`Spec.LeanPcs.Prover.proveWhir`**, its first level's first rounds lazily (`lazyRounds`), when the claims are on
all
`n ≥ 6` coordinates; the statement's otherwise. -/
def proveWhirPar (levels : List Spec.LeanPcs.Level) (n : Nat) (words : Array K) (point oodPoint : List E) :
    Script Unit := do
  let epsilon ← Script.sampleE
  if 6 ≤ n ∧ point.length = n ∧ oodPoint.length = n then
    match levels with
    | [] => return ()
    | ⟨level, bits⟩ :: rest =>
      let L := min level.fold (lazyFolds n)
      let st : LazySt := ⟨eqTable (point.take (n - 6)), eqTable (oodPoint.take (n - 6)), point.drop (n - 6),
        oodPoint.drop (n - 6), epsilon, words, 2 ^ (n - 6), []⟩
      (lazyRounds bits L st).bind fun wp ↦
        (Spec.LeanPcs.Prover.groundFoldRounds bits (level.fold - L) wp.1 wp.2).bind (levelsAfter n level rest)
  else
    Spec.LeanPcs.Prover.levelsA n levels (basisTableA n [1, epsilon] [.ood point 0, .ood oodPoint 0])
      (stackTableA n words)

@[csimp] theorem proveWhir_eq : @Spec.LeanPcs.Prover.proveWhir = @proveWhirPar := by
  funext levels n words point oodPoint
  simp only [Spec.LeanPcs.Prover.proveWhir, proveWhirPar]
  congr 1
  funext epsilon
  split
  · rename_i h
    obtain ⟨hn, hp, ho⟩ := h
    match levels with
    | [] => rfl
    | ⟨level, bits⟩ :: rest =>
      simp only
      have e := groundFoldRounds_add bits (level.fold - min level.fold (lazyFolds n)) (min level.fold (lazyFolds n))
        (basisTableA n [1, epsilon] [.ood point 0, .ood oodPoint 0]) (stackTableA n words)
      rw [show min level.fold (lazyFolds n) + (level.fold - min level.fold (lazyFolds n)) = level.fold by omega] at e
      rw [levelsA_cons, e, script_bind_assoc,
        lazyRounds_eq bits n point oodPoint _ _ ⟨hn, hp, ho, rfl, rfl, rfl, rfl, rfl, by simp⟩
          (by simp [lazyFolds]; omega)]
      rfl
  · rfl

/-- Two folds of a table of `K` at once, read off the words: `foldPairsA r1 (foldPairsK r0 t)` (`foldK2_eq`). -/
def foldK2 (r0 r1 : E) (t : Array K) : Array E :=
  parOfFn (n := t.size / 2 / 2) fun i ↦
    let a := ofK (t.getD (4 * i.val) 0) * (1 + r0) + ofK (t.getD (4 * i.val + 1) 0) * r0
    let b := ofK (t.getD (4 * i.val + 2) 0) * (1 + r0) + ofK (t.getD (4 * i.val + 3) 0) * r0
    a * (1 + r1) + b * r1

theorem getD_map_ofK (t : Array K) (j : Nat) : (t.map ofK).getD j 0 = ofK (t.getD j 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
  cases t[j]? <;> rfl

theorem foldK2_eq (r0 r1 : E) (t : Array K) : foldK2 r0 r1 t = foldPairsA r1 (foldPairsK r0 t) := by
  rw [← foldPairsA_map_ofK, foldK2, parOfFn_eq]
  apply Array.ext
  · simp [foldPairsA]
  · intro i h1 h2
    have hs : (foldPairsA r0 (t.map ofK)).size = t.size / 2 := by simp [foldPairsA]
    have hR : (foldPairsA r1 (foldPairsA r0 (t.map ofK)))[i] =
        (foldPairsA r1 (foldPairsA r0 (t.map ofK))).getD i 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    simp only [Array.size_ofFn] at h1
    rw [hR, getD_foldPairsA, hs, getD_foldPairsA, getD_foldPairsA, Array.size_map]
    simp only [h1, show 2 * i < t.size / 2 by omega, show 2 * i + 1 < t.size / 2 by omega, ite_true,
      Array.getElem_ofFn, getD_map_ofK, show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega]

/-- `mleKA` with its first two folds at once (`foldK2`). -/
def mleK2 (t : Array K) : List E → E
  | r0 :: r1 :: point => mleA (foldK2 r0 r1 t) point
  | point => mleKA t point

theorem mleK2_eq (t : Array K) (point : List E) : mleKA t point = mleK2 t point := by
  match point with
  | [] => rfl
  | [_] => rfl
  | r0 :: r1 :: point => simp only [mleK2, mleKA, mleA, List.foldl_cons, foldK2_eq]

/-- `Spec.LeanPcs.Prover.Committed.claimAt` on `mleK2`. -/
def claimAtP {shape : Spec.LeanPcs.Shape} (committed : Spec.LeanPcs.Prover.Committed shape) (point : Vector E shape.n) :
    Spec.LeanPcs.PcsClaim shape.n :=
  ⟨point, mleK2 committed.words.toArray point.toList⟩

@[csimp] theorem claimAt_eqP : @Spec.LeanPcs.Prover.Committed.claimAt = @claimAtP := by
  rw [claimAt_eq]
  funext shape committed point
  simp only [claimAtPar, claimAtP, mleK2_eq]

section Prove

variable {M : Type → Type} [Monad M] (π : Spec.Keccak.KeccakState → M Spec.Keccak.KeccakState)

/-- `Spec.LeanPcs.Prover.prove`, compiled after `proveWhir_eq`. -/
def provePar {shape : Spec.LeanPcs.Shape} (committed : Spec.LeanPcs.Prover.Committed shape) (point : Vector E shape.n) :
    M (Option Spec.Verifier.Compile.Proof) := do
  let some levels := Spec.LeanPcs.ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoint ← Spec.LeanPcs.oodPointWith π shape committed.commitment.root
  let seed ← Spec.LeanPcs.claimSeedWith π shape committed.commitment claim
  let verifier :=
    Spec.LeanPcs.verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
  let prover := Spec.LeanPcs.Prover.proveWhir levels shape.n committed.words.toArray point.toList oodPoint
  Spec.LeanPcs.Prover.runFrom π verifier (some prover) ⟨seed, [], none⟩ [(committed.tree, shape.lanes)]

end Prove

@[csimp] theorem prove_eq : @Spec.LeanPcs.Prover.prove = @provePar := rfl

end

end Test.Fast

/-- info: 'Test.Fast.proveWhir_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.proveWhir_eq

/-- info: 'Test.Fast.prove_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.prove_eq

/-- info: 'Test.Fast.queryTableA_eqE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.queryTableA_eqE
