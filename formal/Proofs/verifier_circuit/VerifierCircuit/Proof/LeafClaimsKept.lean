module

public import VerifierCircuit.Proof.LeafClaims
public import VerifierCircuit.Proof.SizesUBase
import VerifierCircuit.Proof.SizesUOrderStep
import VerifierCircuit.Proof.MerkleCap
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas

/-!
# The circuit of one opening of the hash pool, read entry by entry

A run of `Universal.Merkle.opening` that holds reads as `EntryReads` (`opening_reads`). The loop over the entries keeps
the bounds `EntriesBound` and the reading `EntriesRead`. One entry (`entry_checked`) reads its leaf words before the
last `row` as zero (`leaf_checked`) and its record as `recordOf` of its claim (`record_checked`). Its repeat bit
selects the index and the value of the entry before it.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters (ofK_injective ofK_zero ofK_one)

/-- The state of the loop over the entries. It holds the pool, the index and the value of the entry before, the rows
of the shuffle and the cells of the entries. -/
private abbrev Entries := Universal.Merkle.Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)

/-- The bounds of the loop state after `k` entries. The pool is `pool` with `k` more given records. -/
private structure EntriesBound (pool : Universal.Merkle.Pool) (k : ℕ) (st : Entries) (t : Builder) : Prop where
  fields : st.1 = {pool with gives := st.1.gives}
  gives : ∃ gs : List (Val × Val), st.1.gives = pool.gives ++ gs.toArray ∧ gs.length = k ∧ ∀ g ∈ gs, PackedBound g t
  before : PackedBound st.2.1 t
  rows : st.2.2.1.length = k ∧ ∀ r ∈ st.2.2.1, PackedBound r t
  cells : st.2.2.2.length = k ∧
    ∀ c ∈ st.2.2.2, c.1 < t.values.size ∧ (∀ i ∈ c.2.1, i < t.values.size) ∧ ValBound c.2.2 t

/-- The reading of the loop state under `w`, where `xs` are the values of its cells. -/
private structure EntriesRead (w : Word → UInt64) (pool : Universal.Merkle.Pool) (level : K) (row leafWords : ℕ)
    (fold : List K → E) (st : Entries) (xs : List EntryValue) : Prop where
  gives : st.1.gives.toList.map (valPair w) =
    pool.gives.toList.map (valPair w) ++ xs.map fun x => recordOf (x.claim level)
  rows : st.2.2.1.map (valPair w) = (carried fold 0 xs).map fun p => (eOfNat p.1, p.2)
  index : ∀ x ∈ xs.getLast?, eval w st.2.1.1 = eOfNat x.index
  value : eval w st.2.1.2 = ((carried fold 0 xs).getLast?.map (·.2)).getD 0
  first : ∀ x ∈ xs.head?, x.repeat = false
  repeats : xs.IsChain fun x y => y.repeat = true → y.index = x.index
  shape : ∀ x ∈ xs, ∃ words : List K, words.length = row ∧ x.leaf = List.replicate (leafWords - row) 0 ++ words

private theorem wordFree_checked {s : Builder} (hs : Allocated s) (v : UInt64) :
    Checked s (Word.free v) (fun i t => i < t.values.size) (fun _ _ => True) :=
  Checked.ofReplay ((free_replay hs v).imp fun _ _ _ _ h => h.1) fun w _ => Emits.reads (free_emits w v)

private theorem wordConstant_checked {s : Builder} (hs : Allocated s) (v : UInt64) :
    Checked s (Word.constant v) (fun i t => i < t.values.size) (fun w i => w i = v) :=
  Checked.ofReplay ((constant_replay hs v).imp fun _ _ _ _ h => h.1) fun w _ => Emits.reads (const_emits w v)

/-- A record reads a value as its limb 0. The two high limbs must be the word zero. -/
private theorem word_checked {s : Builder} (hs : Allocated s) {v : Val} (hv : ValBound v s) :
    Checked s (do
        let limbs ← v.limbs
        let pad ← Word.constant 0
        guard (limbs[1] = pad ∧ limbs[2] = pad)
        return limbs[0])
      (fun i t => i < t.values.size) (fun w i => eval w v = ofK ⟨w i⟩) := by
  refine Checked.seq (limbs_checked hs hv) fun limbs t ht st hl => ?_
  refine Checked.seq (wordConstant_checked ht 0) fun pad u hu tu hpad => ?_
  refine Checked.guard fun ⟨h1, h2⟩ => Checked.pure hu (Nat.lt_of_lt_of_le (hl _ (by simp)) tu) fun w _ hz e => ?_
  rw [← e, readExt, h1, h2, hz]
  rfl

/-- The record of a claim reads as `recordOf` of limb 0 of its level and of its index. -/
private theorem record_checked {s : Builder} (hs : Allocated s) {c : Universal.Merkle.Claim}
    (hd : Bounded c.digest s) (hi : ValBound c.index s) (hl : ValBound c.level s) :
    Checked s c.record PackedBound
      (fun w r => valPair w r = recordOf ⟨(eval w c.level).c0, (eval w c.index).c0, c.digest.map w⟩) := by
  unfold Universal.Merkle.Claim.record
  refine Checked.seq (word_checked hs hi) fun i t ht st hi' => ?_
  refine Checked.seq (word_checked ht (valBound_grow hl st)) fun l u hu tu hl' => ?_
  refine Checked.pure hu ⟨?_, ?_⟩ fun w _ el ei => ?_
  · rintro _ ⟨⟩ j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (hd _ (by simp)) (st.trans tu)
  · rintro _ ⟨⟩ j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (hd _ (by simp)) (st.trans tu)
    · exact Nat.lt_of_lt_of_le hi' tu
    · exact hl'
  rw [el, ei]
  simp [valPair, recordOf, eval, Val.fromLimbs, readExt, ofK]

/-- A level word passes the guards of `level`. -/
private theorem level_some {n d : ℕ} {a : K} (h : Universal.Merkle.level n d = some a) :
    n < 2 ^ 31 ∧ d < 64 ∧ a = g ^ (2 ^ 32 * n + d) := by
  unfold Universal.Merkle.level at h
  by_cases c : n < 2 ^ 31 ∧ d < 64
  · simp only [guard, c] at h
    exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · simp only [guard, c] at h
    exact nomatch h

/-- The level words of the depths of a one-hot are the constants `g ^ (2 ^ 32 n + h)`, and each depth is below 64. -/
private theorem levels_eq (n : ℕ) : ∀ (low len : ℕ) {levels : List Val},
    (List.range' low len).mapM (fun h => do return Val.constant (ofK (← Universal.Merkle.level n h))) =
      some levels → levels = (List.range' low len).map (fun h => Val.constant (ofK (g ^ (2 ^ 32 * n + h)))) ∧
        ∀ h ∈ List.range' low len, h < 64
  | _, 0, _, h => ⟨by simpa [eq_comm] using h, by simp⟩
  | low, len + 1, levels, h => by
    rw [List.range'_succ, List.mapM_cons] at h
    simp only [Option.bind_eq_bind] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain rfl : v :: rest = levels := Option.some.inj h
    obtain rfl : Val.constant (ofK a) = v := Option.some.inj hv
    obtain ⟨-, hd, rfl⟩ := level_some ha
    obtain ⟨hl, hds⟩ := levels_eq n (low + 1) len hrest
    refine ⟨by rw [hl, List.range'_succ, List.map_cons], fun h hh => ?_⟩
    rw [List.range'_succ, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact hd
    · exact hds h hh

private theorem carried_append (fold : List K → E) (before : E) (xs : List EntryValue) (x : EntryValue) :
    carried fold before (xs ++ [x]) = carried fold before xs ++
      [(x.index, if x.repeat then ((carried fold before xs).getLast?.map (·.2)).getD before else fold x.leaf)] := by
  induction xs generalizing before with
  | nil => simp [carried]
  | cons y ys ih =>
    simp only [List.cons_append, carried, ih, List.getLast?_cons]
    cases (carried fold (if y.repeat = true then before else fold y.leaf) ys).getLast? <;> rfl

/-- A fold whose step keeps an invariant of the processed prefix and the state. -/
private theorem Checked.foldlM {α β : Type} (f : β → α → Build β) (xs : List α) {s : Builder} (init : β)
    (B : List α → β → Builder → Prop) (P : (Word → UInt64) → List α → β → Prop) (hs : Allocated s)
    (h0 : B [] init s) (p0 : ∀ w, BaseWords w → P w [] init)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → B pre b q →
      Checked q (f b x) (B (pre ++ [x])) (fun w b' => P w pre b → P w (pre ++ [x]) b')) :
    Checked s (xs.foldlM f init) (B xs) (P · xs) := by
  suffices h : ∀ (ys pre : List α) (b : β) (q : Builder), xs = pre ++ ys → Allocated q →
      s.values.size ≤ q.values.size → B pre b q →
      Checked q (ys.foldlM f b) (B (pre ++ ys)) (fun w c => P w pre b → P w (pre ++ ys) c) by
    exact (h xs [] init s rfl hs (Nat.le_refl _) h0).imp (fun _ _ _ _ h => h) fun w _ base h => h (p0 w base)
  intro ys
  induction ys with
  | nil =>
    intro pre b q _ hq _ hb
    simpa using Checked.pure hq (B := B pre) (P := fun w c => P w pre b → P w pre c) hb fun _ _ h => h
  | cons x ys ih =>
    intro pre b q hxs hq sq hb
    rw [List.foldlM_cons]
    refine Checked.bind (Q := fun b' w c => P w (pre ++ [x]) b' → P w (pre ++ x :: ys) c)
      (step pre x ys b q hxs hq sq hb) (fun b' c hc qc hb' => ?_) fun w b' c _ p q h => q (p h)
    have k := ih (pre ++ [x]) b' c (by simp [hxs]) hc (sq.trans qc) hb'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at k
    exact k

/-- The words of a leaf before the last `row` read zero, where the one-hot of the row reads `row`. -/
private theorem leaf_checked {s : Builder} (hs : Allocated s) (path : LeanVM.Protocol.Compile.Opening) {rowWords :
                                                                                                         OneHot}
    (hrow : OneHotBound rowWords s) {leafWords : ℕ} (hlen : path.leaf.length = leafWords) :
    Checked s (Universal.Merkle.leaf path rowWords)
      (fun ws t => ws.length = leafWords ∧ ∀ i ∈ ws, i < t.values.size)
      (fun w ws => ∀ row, OneHotReads w rowWords row → ∃ words : List K, words.length = row ∧
        ws.map (K.ofLane ∘ w) = List.replicate (leafWords - row) 0 ++ words) := by
  unfold Universal.Merkle.leaf
  refine Checked.guard fun hhigh => ?_
  extract_lets firstFree
  refine Checked.seq (oneHot_mask_reads hs hrow) fun kept t ht st hkept => ?_
  refine Checked.seq (Checked.mapM _ (fun i b => i < b.values.size)
    (fun w (vj : K × ℕ) i => vj.2 < firstFree → w i = 0) (fun _ _ _ h g => Nat.lt_of_lt_of_le h g)
    path.leaf.zipIdx ht fun vj _ q hq _ => ?_) fun ws u hu tu ⟨hwl, hwb⟩ => ?_
  · obtain ⟨v, j⟩ := vj
    dsimp only
    split
    · exact (wordConstant_checked hq 0).imp (fun _ _ _ _ h => h) fun w _ _ h _ => h
    · rename_i hj
      exact (wordFree_checked hq _).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => absurd h hj
  refine Checked.seq (Checked.loop (ws.zipIdx.drop firstFree) PUnit.unit _
    (fun _ _ q => u.values.size ≤ q.values.size)
    (fun w pre _ => (∀ v, OneHotReads w rowWords v →
        kept.map (eval w) = (List.range rowWords.high).map fun j => if j < v then 1 else 0) →
      ∀ row, OneHotReads w rowWords row → ∀ p ∈ pre, row ≤ leafWords - 1 - p.2 → w p.1 = 0)
    hu (Nat.le_refl _) (fun _ _ _ _ _ _ hp => nomatch hp) fun pre x rest _ q hxs hq uq => ?_)
    fun _ v hv uv _ => ?_
  · obtain ⟨word, j⟩ := x
    have hword : word < q.values.size := by
      have hx : (word, j) ∈ ws.zipIdx := List.mem_of_mem_drop (by rw [hxs]; simp)
      exact Nat.lt_of_lt_of_le (hwb _ (List.fst_mem_of_mem_zipIdx hx)) uq
    dsimp only
    split
    · rename_i keep hkeep
      refine Checked.seq (add_checked hq (constant_bound 1 q)
        (valBound_grow (hkept keep (List.mem_of_getElem? hkeep)) (tu.trans uq))) fun sel q₁ hq₁ sq₁ hsel => ?_
      refine Checked.seq (assertEqIf_checked hq₁ hsel (ofWord_bound hq₁ (Nat.lt_of_lt_of_le hword sq₁))
        (constant_bound 0 q₁)) fun _ q₂ hq₂ sq₂ _ => ?_
      refine Checked.pure hq₂ ⟨_, rfl, uq.trans (sq₁.trans sq₂)⟩ fun w base hif hsel' hpre =>
        ⟨_, rfl, fun mask row hr p hp hle => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hpre mask row hr p hp hle
      rw [List.mem_singleton] at hp
      subst hp
      have hk := congrArg (·[leafWords - 1 - j]?) (mask row hr)
      simp only [List.getElem?_map, hkeep, Option.map_some] at hk
      dsimp only at hle ⊢
      have hl : leafWords - 1 - j < rowWords.high := by
        by_contra hn
        rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hn)] at hk
        exact nomatch hk
      rw [List.getElem?_range hl, Option.map_some, ite_eq_right (Nat.not_lt.mpr hle)] at hk
      have one : eval w sel = 1 := by rw [hsel', eval_constant, Option.some.inj hk, add_zero]
      have e := hif.2 one
      rw [ofWord_eval w base.zero, eval_constant] at e
      exact congrArg K.lane (ofK_injective (e.trans ofK_zero.symm))
    · exact ⟨fun he => by simp [StateT.run_failure] at he⟩
  have hff : firstFree = leafWords - rowWords.high := rfl
  refine Checked.pure hv ⟨by rw [hwl, List.length_zipIdx, hlen], fun i hi => Nat.lt_of_lt_of_le (hwb i hi) uv⟩
    fun w base hloop hmap mask row hr => ?_
  have hrh : row ≤ rowWords.high := hr.high
  have hz : ∀ j (hj : j < ws.length), j < leafWords - row → w ws[j] = 0 := by
    intro j hj hjr
    by_cases hf : j < firstFree
    · have := hmap.get (by rw [List.length_zipIdx]; rw [hwl, List.length_zipIdx] at hj; exact hj) hj
      simp only [List.get_eq_getElem, List.getElem_zipIdx] at this
      exact this (by omega)
    · refine hloop mask row hr (ws[j], j) ?_ (by dsimp only; omega)
      rw [List.mem_iff_getElem]
      refine ⟨j - firstFree, by rw [List.length_drop, List.length_zipIdx]; omega, ?_⟩
      simp only [List.getElem_drop, List.getElem_zipIdx, Prod.mk.injEq]
      exact ⟨by congr 1; omega, by omega⟩
  have hwsl : ws.length = leafWords := by rw [hwl, List.length_zipIdx, hlen]
  refine ⟨(ws.drop (leafWords - row)).map (K.ofLane ∘ w), by rw [List.length_map, List.length_drop]; omega, ?_⟩
  conv_lhs => rw [← List.take_append_drop (leafWords - row) ws]
  rw [List.map_append]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by rw [List.length_map, List.length_take]; omega, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
  rw [List.length_take] at hj
  rw [Function.comp_apply, List.getElem_take, hz j _ (by omega)]
  rfl

private theorem eOfNat_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : eOfNat a = eOfNat b) : a = b := by
  have := congrArg (fun k : K ↦ k.lane.toNat) (ofK_injective h)
  simp only [K.ofBits, UInt64.toNat_ofNat'] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- One more entry keeps the reading of the loop state. -/
private theorem EntriesRead.push {w : Word → UInt64} {pool p : Universal.Merkle.Pool} {level : K}
    {row leafWords : ℕ} {fold : List K → E} {before : Val × Val} {rows : List (Val × Val)}
    {cells cells' : List (Word × List Word × Val)} {xs : List EntryValue}
    (h : EntriesRead w pool level row leafWords fold (p, before, rows, cells) xs)
    (bound : ∀ y ∈ xs, y.index < 2 ^ 64) {x : EntryValue} (hx : x.index < 2 ^ 64) {g : Val × Val} {index value : Val}
    (hg : valPair w g = recordOf (x.claim level)) (hindex : eval w index = eOfNat x.index)
    (hrepeat : x.repeat = true → xs ≠ [] ∧ eval w index = eval w before.1)
    (hvalue : eval w value = if x.repeat then eval w before.2 else fold x.leaf)
    (hshape : ∃ words : List K, words.length = row ∧ x.leaf = List.replicate (leafWords - row) 0 ++ words) :
    EntriesRead w pool level row leafWords fold
      ({p with gives := p.gives.push g}, (index, value), rows ++ [(index, value)], cells') (xs ++ [x]) where
  gives := by
    simp only [Array.toList_push, List.map_append, List.map_singleton, h.gives, hg, List.append_assoc]
  rows := by
    rw [List.map_append, h.rows, carried_append, List.map_append, ← h.value, ← hvalue]
    simp [hindex]
  index y hy := by
    rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ hindex
  value := by
    rw [carried_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.getD_some, ← h.value, ← hvalue]
  first y hy := by
    rcases xs with _ | ⟨z, zs⟩
    · simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases e : x.repeat
      · rfl
      · exact absurd rfl (hrepeat e).1
    · exact h.first y (by simpa using hy)
  repeats := by
    rw [List.isChain_append]
    refine ⟨h.repeats, List.isChain_singleton _, fun y hy z hz e => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
    subst hz
    have hy' := List.mem_of_getLast? hy
    exact eOfNat_inj hx (bound y hy') (hindex.symm.trans ((hrepeat e).2.trans (h.index y hy)))
  shape y hy := by
    rcases List.mem_append.mp hy with hy | hy
    · exact h.shape y hy
    · rw [List.mem_singleton.mp hy]
      exact hshape

/-- One entry of an opening keeps the bounds and the reading of the loop state, where the repeat bit reads a bit. -/
private theorem entry_checked {s : Builder} (hs : Allocated s) {pool p : Universal.Merkle.Pool}
    {before : Val × Val} {rows : List (Val × Val)} {cells : List (Word × List Word × Val)} {k : ℕ}
    (hst : EntriesBound pool k (p, before, rows, cells) s) {rep : Val} (hrep : ValBound rep s)
    (hfirst : cells = [] → rep = Val.constant 0) (entry : Universal.Merkle.Entry) {rowWords : OneHot}
    (hrow : OneHotBound rowWords s) {leafWords : ℕ} (hleaf : entry.path.leaf.length = leafWords) {leafLevel : Val}
    (hlevel : ValBound leafLevel s) {fold : List Word → Build Val} {F : (Word → UInt64) → List UInt64 → E}
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w))) :
    Checked s (do
        let index ← Word.free entry.path.leafIndex.toUInt64
        let row ← Universal.Merkle.leaf entry.path rowWords
        assertEqIf rep (.ofWord index) before.1
        let value ← mux rep before.2 (← fold row)
        let p ← p.give ⟨← hashPrefix row rowWords, .ofWord index, ← (← (Val.constant 1).add rep).mul leafLevel⟩
        return (p, (Val.ofWord index, value), rows ++ [(Val.ofWord index, value)], cells ++ [(index, row, rep)]))
      (EntriesBound pool (k + 1))
      (fun w st => ∀ level row, eval w leafLevel = ofK level → OneHotReads w rowWords row →
        (eval w rep = 0 ∨ eval w rep = 1) →
        EntriesRead w pool level row leafWords (fun l => F w (l.map K.lane)) (p, before, rows, cells)
          (cells.map (EntryValue.ofCells w)) →
        EntriesRead w pool level row leafWords (fun l => F w (l.map K.lane)) st
          (st.2.2.2.map (EntryValue.ofCells w))) := by
  refine Checked.seq (wordFree_checked hs _) fun index s₁ hs₁ ss₁ hindex => ?_
  refine Checked.seq (leaf_checked hs₁ entry.path (hrow.grow ss₁) hleaf) fun row s₂ hs₂ ss₂ ⟨hrl, hrb⟩ => ?_
  have g₂ : s.values.size ≤ s₂.values.size := ss₁.trans ss₂
  refine Checked.seq (assertEqIf_checked hs₂ (valBound_grow hrep g₂) (ofWord_bound hs₂ (Nat.lt_of_lt_of_le hindex ss₂))
    (valBound_grow hst.before.1 g₂)) fun _ s₃ hs₃ ss₃ _ => ?_
  refine Checked.seq (hfold row s₃ hs₃ (g₂.trans ss₃) fun i hi => Nat.lt_of_lt_of_le (hrb i hi) ss₃)
    fun fv s₄ hs₄ ss₄ hfv => ?_
  have g₄ : s.values.size ≤ s₄.values.size := g₂.trans (ss₃.trans ss₄)
  refine Checked.seq (mux_checked hs₄ (valBound_grow hrep g₄) (valBound_grow hst.before.2 g₄) hfv)
    fun value s₅ hs₅ ss₅ hvalue => ?_
  have t₂₅ : s₂.values.size ≤ s₅.values.size := ss₃.trans (ss₄.trans ss₅)
  refine Checked.seq (Checked.ofReplay (hash_replay hs₅ row fun i hi => Nat.lt_of_lt_of_le (hrb i hi) t₂₅)
    fun w base => hash_reads w base row) fun d s₆ hs₆ ss₆ hd => ?_
  have g₆ : s.values.size ≤ s₆.values.size := g₄.trans (ss₅.trans ss₆)
  refine Checked.seq (add_checked hs₆ (constant_bound 1 s₆) (valBound_grow hrep g₆)) fun r₁ s₇ hs₇ ss₇ hr₁ => ?_
  refine Checked.seq (mul_checked hs₇ hr₁ (valBound_grow hlevel (g₆.trans ss₇))) fun lv s₈ hs₈ ss₈ hlv => ?_
  have t₁₈ : s₁.values.size ≤ s₈.values.size := ss₂.trans (t₂₅.trans (ss₆.trans (ss₇.trans ss₈)))
  simp only [Universal.Merkle.Pool.give, bind_assoc, pure_bind]
  refine Checked.seq (record_checked hs₈ (fun i hi => Nat.lt_of_lt_of_le (hd.1 i hi) (ss₇.trans ss₈))
    (ofWord_bound hs₈ (Nat.lt_of_lt_of_le hindex t₁₈)) hlv) fun g s₉ hs₉ ss₉ hg => ?_
  have g₉ : s.values.size ≤ s₉.values.size := g₆.trans (ss₇.trans (ss₈.trans ss₉))
  have t₅₉ : s₅.values.size ≤ s₉.values.size := ss₆.trans (ss₇.trans (ss₈.trans ss₉))
  have hindex₉ : index < s₉.values.size := Nat.lt_of_lt_of_le hindex (t₁₈.trans ss₉)
  obtain ⟨gs, hgs, hgl, hgb⟩ := hst.gives
  have hfields : p = {pool with gives := p.gives} := hst.fields
  refine Checked.pure hs₉ ⟨by rw [hfields], ⟨gs ++ [g], by dsimp only; rw [hgs]; simp, by simp [hgl], ?_⟩,
    ⟨ofWord_bound hs₉ hindex₉, valBound_grow hvalue t₅₉⟩, ⟨by simp [hst.rows.1], ?_⟩,
    ⟨by simp [hst.cells.1], ?_⟩⟩
    fun w base eg elv er₁ ed evalue efv eif eshape _ level rowN elevel erow ebit hread => ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hgb x hx).grow g₉
    · rw [List.mem_singleton.mp hx]
      exact hg
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hst.rows.2 r hr).grow g₉
    · rw [List.mem_singleton.mp hr]
      exact ⟨ofWord_bound hs₉ hindex₉, valBound_grow hvalue t₅₉⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨h₁, h₂, h₃⟩ := hst.cells.2 c hc
      exact ⟨Nat.lt_of_lt_of_le h₁ g₉, fun i hi => Nat.lt_of_lt_of_le (h₂ i hi) g₉, valBound_grow h₃ g₉⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨hindex₉, fun i hi => Nat.lt_of_lt_of_le (hrb i hi) (t₂₅.trans t₅₉), valBound_grow hrep g₉⟩
  dsimp only
  rw [List.map_append, List.map_singleton]
  have bit : ∀ c : Word × List Word × Val, (EntryValue.ofCells w c).index < 2 ^ 64 := fun c => (w c.1).toNat_lt
  have one : eval w (Val.ofWord index) = eOfNat (EntryValue.ofCells w (index, row, rep)).index := by
    rw [ofWord_eval w base.zero]
    simp only [eOfNat, K.ofBits, EntryValue.ofCells, UInt64.ofNat_toNat]
  rw [eval_constant] at er₁
  refine hread.push (fun y hy => ?_) (bit _) ?_ one (fun e => ?_) ?_ (eshape rowN erow)
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    exact bit c
  · have hlevelc : (eval w lv).c0 = if (EntryValue.ofCells w (index, row, rep)).repeat then 0 else level := by
      rw [elv, er₁, elevel]
      rcases ebit with e | e
      · simp only [EntryValue.ofCells, e, add_zero, one_mul]
        rw [ite_eq_right (by simp)]
        rfl
      · simp only [EntryValue.ofCells, e, CharTwo.add_self_eq_zero, zero_mul]
        rw [ite_eq_left (by simp)]
        rfl
    have hindexc : (eval w (Val.ofWord index)).c0 = K.ofBits (EntryValue.ofCells w (index, row, rep)).index := by
      rw [ofWord_eval w base.zero]
      simp only [EntryValue.ofCells, K.ofBits, UInt64.ofNat_toNat]
      rfl
    have hdigest : d.map w = keccak256 ((EntryValue.ofCells w (index, row, rep)).leaf.flatMap K.toBytes) := by
      rw [ed, EntryValue.ofCells, List.flatMap_map, List.flatMap_map]
      rfl
    rw [eg]
    dsimp only
    rw [hlevelc, hindexc, hdigest]
    rfl
  · have e1 : eval w rep = 1 := by
      rcases ebit with e0 | e1
      · simp [EntryValue.ofCells, e0] at e
      · exact e1
    refine ⟨fun hn => ?_, eif.2 e1⟩
    rw [hfirst (List.map_eq_nil_iff.mp hn), eval_constant] at e1
    exact zero_ne_one e1
  · rw [evalue, efv]
    simp only [EntryValue.ofCells, List.map_map]
    rcases ebit with e | e
    · simp only [e, zero_mul, zero_add]
      rw [ite_eq_right (by simp)]
      rfl
    · simp only [e, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [ite_eq_left (by simp)]

/-- The selector `Val.constant 0` and each word of `booleans` read a bit. -/
private theorem bit_eval {w : Word → UInt64} (base : BaseWords w) {ids : List Word} (h : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {r : Val} (hr : r ∈ Val.constant 0 :: ids.map Val.ofWord) : eval w r = 0 ∨ eval w r = 1 := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl (eval_constant w 0)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  rw [ofWord_eval w base.zero]
  rcases h i hi with e | e <;> rw [e]
  · exact Or.inl ofK_zero
  · exact Or.inr ofK_one

/-- The moved rows read as the query slots with the values that the opening returns. -/
private theorem slots_eq {w : Word → UInt64} : ∀ {moved : List (Val × Val)} {queries values : List Val},
    moved.length = queries.length →
    List.Forall₂ (fun (x : (Val × Val) × Val) v => eval w x.1.1 = eval w x.2 ∧ v = x.1.2) (moved.zip queries) values →
    moved.map (valPair w) = (queries.map (eval w)).zip (values.map (eval w))
  | [], [], _, _, .nil => rfl
  | [], _ :: _, _, hl, _ => nomatch hl
  | _ :: _, [], _, hl, _ => nomatch hl
  | m :: ms, q :: qs, _, hl, .cons ⟨e, rfl⟩ t => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.zip_cons_cons, slots_eq (Nat.succ.inj hl) t]
    simp only [valPair, Prod.map, e]

/-- A recorded opening that holds reads entry by entry as `EntryReads`. Where the activity bit, the height and the row
of the opening read `active`, `height` and `row`, the cells that it pushes, the records that it gives and takes, the
shapes of the leaves and the values of the query slots are those of `EntryReads`. -/
theorem opening_reads {s : Builder} (hs : Allocated s) (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (queries : List Val) (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords : ℕ)
    (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E)
    (hq : ListBound queries s) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s)
    (hleaf : ∀ e ∈ entries, e.path.leaf.length = leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w))) :
    Checked s (Universal.Merkle.opening pool tree queries entries rowWords fold)
      (fun r b => Appended pool r.2 tree rowWords queries entries.length b ∧ ListBound r.1 b ∧
        r.1.length = queries.length)
      (fun w r => ∀ (active : Bool) (height row : ℕ), eval w tree.active = (if active then 1 else 0) →
        OneHotReads w tree.height height → OneHotReads w rowWords row →
        ∃ xs, EntryReads w pool r.2 tree rowWords active height row leafWords (fun l => F w (l.map K.lane))
          queries r.1 xs) := by
  unfold Universal.Merkle.opening
  refine Checked.guard fun ⟨hne, hlen⟩ => ?_
  refine Checked.seq (Checked.option hs _) fun levels s₁ hs₁ ss₁ hlevels => ?_
  obtain ⟨hlv, hdeep⟩ := levels_eq _ _ _ hlevels
  refine Checked.seq (oneHot_select_reads hs₁ (hheight.grow ss₁) fun v hv => ?_) fun sel s₂ hs₂ ss₂ hsel => ?_
  · rw [hlv] at hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact constant_bound _ _
  refine Checked.seq (mul_checked hs₂ (valBound_grow hactive (ss₁.trans ss₂)) hsel)
    fun leafLevel s₃ hs₃ ss₃ hleafLevel => ?_
  refine Checked.seq (booleans_checked hs₃ _) fun repeats s₄ hs₄ ss₄ ⟨ids, hids, hidl, hidb⟩ => ?_
  subst hids
  have g₄ : s.values.size ≤ s₄.values.size := ss₁.trans (ss₂.trans (ss₃.trans ss₄))
  refine Checked.seq (Checked.foldlM _ _ _ (fun pre st t => EntriesBound pool pre.length st t)
    (fun w _ st => ∀ level row, eval w leafLevel = ofK level → OneHotReads w rowWords row →
      (∀ r ∈ Val.constant 0 :: ids.map Val.ofWord, eval w r = 0 ∨ eval w r = 1) →
      EntriesRead w pool level row leafWords (fun l => F w (l.map K.lane)) st (st.2.2.2.map (EntryValue.ofCells w)))
    hs₄ ⟨rfl, ⟨[], by simp, rfl, by simp⟩, ⟨constant_bound 0 s₄, constant_bound 0 s₄⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    (fun w _ level row _ _ _ => ⟨by simp, by simp [carried], by simp, by simp [carried], by simp, by simp, by simp⟩)
    fun pre x rest st q hxs hq sq hB => ?_) fun st s₅ hs₅ ss₅ hB => ?_
  · obtain ⟨rep, entry⟩ := x
    obtain ⟨p, before, rows, cells⟩ := st
    have hx : (rep, entry) ∈ (Val.constant 0 :: ids.map Val.ofWord).zip entries := by rw [hxs]; simp
    have hfirst : cells = [] → rep = Val.constant 0 := by
      intro hc
      have hp : pre = [] := List.eq_nil_of_length_eq_zero (hB.cells.1.symm.trans (by rw [hc]; rfl))
      subst hp
      cases entries with
      | nil => simp at hxs
      | cons e es =>
        simp only [List.zip_cons_cons, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hxs
        exact hxs.1.1.symm
    refine (entry_checked hq hB (valBound_grow (?_ : ValBound rep s₄) sq) hfirst entry
      (hrow.grow (g₄.trans sq)) (hleaf entry (List.of_mem_zip hx).2) (valBound_grow hleafLevel (ss₄.trans sq))
      fun ws q' hq' sq' hws => hfold ws q' hq' ((g₄.trans sq).trans sq') hws).imp
      (fun _ _ _ _ h => by rwa [List.length_append, List.length_singleton])
      fun w _ base h hpre level row hl hr hbits =>
        h level row hl hr (hbits rep (List.of_mem_zip hx).1) (hpre level row hl hr hbits)
    rcases List.mem_cons.mp (List.of_mem_zip hx).1 with rfl | hr
    · exact constant_bound 0 s₄
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact ofWord_bound hs₄ (hidb i hi)
  obtain ⟨p, before, rows, cells⟩ := st
  have g₅ : s.values.size ≤ s₅.values.size := g₄.trans ss₅
  dsimp only
  refine Checked.seq (Checked.option hs₅ _) fun top s₆ hs₆ ss₆ htop => ?_
  refine Checked.seq (mul_checked hs₆ (valBound_grow hactive (g₅.trans ss₆)) (constant_bound _ s₆))
    fun lv s₇ hs₇ ss₇ hlvb => ?_
  simp only [Universal.Merkle.Pool.take, bind_assoc, pure_bind]
  refine Checked.seq (record_checked hs₇ (fun i hi => Nat.lt_of_lt_of_le (hroot i hi) (g₅.trans (ss₆.trans ss₇)))
    (constant_bound 0 s₇) hlvb) fun rec s₈ hs₈ ss₈ hrec => ?_
  have t₅₈ : s₅.values.size ≤ s₈.values.size := ss₆.trans (ss₇.trans ss₈)
  refine Checked.seq (shuffle_checked hs₈ rows _ fun r hr => (hB.rows.2 r hr).grow t₅₈)
    fun moved s₉ hs₉ ss₉ ⟨hml, hmb⟩ => ?_
  refine Checked.seq (Checked.mapM _ ValBound (fun w (x : (Val × Val) × Val) v => eval w x.1.1 = eval w x.2 ∧ v = x.1.2)
    (fun _ _ _ h g => valBound_grow h g) (moved.zip queries) hs₉ fun x hx t ht st => ?_)
    fun values s₁₀ hs₁₀ ss₁₀ ⟨hvl, hvb⟩ => ?_
  · obtain ⟨⟨index, value⟩, query⟩ := x
    have hm := hmb _ (List.of_mem_zip hx).1
    dsimp only
    exact Checked.seq (Checked.assertEq ht (valBound_grow hm.1 st)
      (valBound_grow (hq query (List.of_mem_zip hx).2) ((g₅.trans (t₅₈.trans ss₉)).trans st))) fun _ u hu tu _ =>
        Checked.pure hu (valBound_grow hm.2 (st.trans tu)) fun _ _ e => ⟨e, rfl⟩
  obtain ⟨gs, hgs, hgl, hgb⟩ := hB.gives
  have hfields : p = {pool with gives := p.gives} := hB.fields
  have hzip : ((Val.constant 0 :: ids.map Val.ofWord).zip entries).length = entries.length := by
    have := List.length_pos_of_ne_nil hne
    simp only [List.length_map, List.length_drop] at hidl
    simp only [List.length_zip, List.length_cons, List.length_map, hidl]
    omega
  have hrl : rows.length = entries.length := hB.rows.1.trans hzip
  have hcl : cells.length = entries.length := hB.cells.1.trans hzip
  have hvq : values.length = queries.length := by
    rw [hvl, List.length_zip, hml, hrl, hlen, Nat.min_self]
  have htakes : p.takes = pool.takes := by rw [hfields]
  have hopen : p.openings = pool.openings := by rw [hfields]
  have hnodes : p.nodes = pool.nodes := by rw [hfields]
  have hunits : p.units = pool.units := by rw [hfields]
  obtain ⟨hn, -, rfl⟩ := level_some htop
  have t₅₁₀ : s₅.values.size ≤ s₁₀.values.size := t₅₈.trans (ss₉.trans ss₁₀)
  refine Checked.pure hs₁₀ ⟨⟨⟨gs, hgs, by rw [hgl, hzip], fun g hg => (hgb g hg).grow t₅₁₀⟩,
      ⟨rec, by rw [← htakes], hrec.grow (ss₉.trans ss₁₀)⟩, hnodes, hunits,
      ⟨cells, by rw [← hopen], hcl, fun c hc => ?_⟩⟩, hvb, hvq⟩
    fun w base hmap hperm hrecP hlvP _ hread ⟨ids', hids', hbits⟩ hleafP hselP _ active height row hact hh hr => ?_
  · obtain ⟨h₁, h₂, h₃⟩ := hB.cells.2 c hc
    exact ⟨Nat.lt_of_lt_of_le h₁ t₅₁₀, fun i hi => Nat.lt_of_lt_of_le (h₂ i hi) t₅₁₀, valBound_grow h₃ t₅₁₀⟩
  have hbits' : ∀ r ∈ Val.constant 0 :: ids.map Val.ofWord, eval w r = 0 ∨ eval w r = 1 :=
    fun r hr => bit_eval base hbits (by rwa [← hids'])
  have hin : height ∈ List.range' tree.height.low tree.height.entries.length :=
    List.mem_range'_1.mpr ⟨hh.1, hh.2.1⟩
  have hlevel : eval w leafLevel = ofK (if active then HashPool.Encoding.field.level tree.number height else 0) := by
    rw [hleafP, hselP height hh, hlv, hact, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' (by have := hh.1; have := hh.2.1; omega), Option.map_some, Option.getD_some, eval_constant,
      Nat.one_mul, Nat.add_sub_cancel' hh.1]
    cases active <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, ofK_zero]
    rfl
  have hread' := hread _ row hlevel hr hbits'
  refine ⟨_, ⟨cells, by rw [← hopen], rfl⟩, hread'.first, hread'.repeats,
    hread'.gives, ?_, hread'.shape, ?_, ⟨hvq, by rw [List.length_map, hcl, hlen]⟩, hn, hdeep height hin⟩
  · show (p.takes.push rec).toList.map (valPair w) = _
    rw [htakes, Array.toList_push, List.map_append, List.map_singleton, hrecP]
    have hlvc : (eval w lv).c0 = if active then HashPool.Encoding.field.level tree.number 0 else 0 := by
      rw [hlvP, hact, eval_constant]
      cases active <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;> rfl
    dsimp only
    rw [hlvc, eval_constant]
    rfl
  · rw [← hread'.rows, ← slots_eq (by rw [hml, hrl, hlen]) hmap]
    exact hperm

end VerifierCircuit.Proof.LeafClaims
