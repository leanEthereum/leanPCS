module

public import VerifierCircuit.Proof.PoolEmptyRowsPool
public import VerifierCircuit.Proof.PoolEmptyCursor
import VerifierCircuit.Proof.WhirOpeningUOpenEntries
import VerifierCircuit.Proof.WhirLevelUKeptRows

/-! # The rows of a level at the hints of the empty proof

`Whir.rows` opens the tree of a level under its activity bit. Where the bit reads one, the transcript reads and has no
proof byte, so the opening reads the paths of the zero labelling at the values of the query slots and the level adds
its tree to the pool (`open_live`). Where the bit reads zero, the opening reads zero rows with no sibling and gives and
takes dead claims (`open_dead`). The selections after the step keep the values, so the pool of the empty proof holds
after the level (`rows_emptyPool`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Level)

attribute [local irreducible] KeptRun

private instance : ShuffleInvariant allocatedKept where
  shuffle _ _ _ := ⟨⟨le_rfl, fun _ _ => rfl⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

private theorem KeptRun.run {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} (h : KeptRun s f P)
    {a : α} {t : Builder} (run : f.run s = some (a, t)) : Keeps s t ∧ P a t := by
  unfold KeptRun at h
  exact h run

open Spec.VerifierCircuit.Universal.Merkle (opening entries «open»)
private theorem emptyLevel_some {n d : ℕ} (hn : n < 2 ^ 31) (hd : d < 64) :
    Universal.Merkle.level n d = some (HashPool.Encoding.field.level n d) := by
  simp [Universal.Merkle.level, HashPool.Encoding.field, hd, show n < 2147483648 from hn]

private theorem HonestEntries.length {xs : List ℕ} {f : ℕ → LeanVM.Protocol.Compile.Opening}
    {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es) : es.length = xs.length := by
  simpa using he.slots.length_eq

/-- An opening runs its entries, then its records from the pool and the transcript after the entries. -/
private theorem open_entries {pool pool' : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree} {queries : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val} {t t' u : Transcript} {s b : Builder}
    {es : List Universal.Merkle.Entry} {r : List Val × Universal.Merkle.Pool}
    (entries : ((entries pool tree queries rowWords.value).run t).run s =
      some (((es, pool'), t'), s))
    (run : ((«open» pool tree queries rowWords fold).run t).run s = some ((r, u), b)) :
    u = t' ∧ (opening pool' tree queries es rowWords fold).run s = some (r, b) := by
  unfold «open» at run
  rw [run_bind_of entries] at run
  change (opening pool' tree queries es rowWords fold >>= fun a => pure (a, t')).run s =
    _ at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, d⟩, h, e⟩ := Option.bind_eq_some_iff.mp run
  cases e
  exact ⟨rfl, h⟩

/-- Where the values of the query slots are numbers below `2 ^ height`, their lanes are below `2 ^ height`. -/
private theorem lanes_below {w : Word → UInt64} {positions : List Val} {height : ℕ} (deep : height < 64)
    (small : ∀ p ∈ positions, ∃ x, x < 2 ^ height ∧ eval w p = eOfNat x) :
    ∀ q ∈ positions.map (fun v => (eval w v).c0.lane.toNat), q < 2 ^ height := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨x, hx, e⟩ := small p hp
  rw [e, eOfNat_toNat (hx.trans_le (Nat.pow_le_pow_right (by decide) deep.le))]
  exact hx

/-- The slots past the first `n` copy slot 0, so the values of the slots are the values of the first `n` slots. -/
private theorem lanes_count {w : Word → UInt64} {positions : List Val} {n : ℕ} (pos : 0 < n)
    (le : n ≤ positions.length) (copies : ∀ p ∈ positions.drop n, ∀ q ∈ positions.head?, eval w p = eval w q) :
    ∃ ys : List ℕ, ys.length = n ∧ ∀ x, x ∈ positions.map (fun v => (eval w v).c0.lane.toNat) ↔ x ∈ ys := by
  refine ⟨(positions.take n).map fun v => (eval w v).c0.lane.toNat, by simp [Nat.min_eq_left le], fun x => ?_⟩
  obtain ⟨p₀, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (pos.trans_le le))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [← List.take_append_drop (m + 1) (p₀ :: rest)] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_map_of_mem hp
    · rw [copies p hp p₀ rfl]
      simp
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_of_mem_take hp)

/-- Both live and nonreading entries inherit the actual path length. -/
private theorem HonestEntries.leaf_length {xs : List ℕ} {f : ℕ → LeanVM.Protocol.Compile.Opening}
    {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es) {n : ℕ}
    (size : ∀ q, (f q).leaf.length = n) : ∀ e ∈ es, e.path.leaf.length = n := by
  intro e hes
  rw [he.paths e hes]
  exact size _

/-- Where the transcript reads and has no proof byte, a level of the class opens the tree of the zero labelling at the
values of its query slots and adds it to the pool. -/
private theorem open_live {s : Builder} {t : Transcript} (hs : Allocated s) (cursor : EmptyCursor s t)
    {c : Config} {levels : List Level} {slot : Level} {tree : Universal.Merkle.Tree}
    (hslot : levels[tree.number]? = some slot) {pool : Universal.Merkle.Pool}
    (hpool : EmptyPool c levels tree.number pool s) (hk : tree.number < c.folds.length) (few : tree.number < 2 ^ 31)
    (hroot : Bounded tree.root s) (hactive : ValBound tree.active s) (hheight : OneHotBound tree.height s)
    (active : eval (hints s) tree.active = 1) {height : ℕ} (reads : OneHotReads (hints s) tree.height height)
    (deep : height < 64) (hclass : height = classHeight c tree.number) (hvalue : tree.height.value = height)
    {positions : List Val} (length : positions.length = slot.queries.length) (nonempty : positions ≠ [])
    (inside : ∀ q ∈ positions.map (fun v => (eval (hints s) v).c0.lane.toNat), q < 2 ^ height)
    (count : ∃ ys : List ℕ, ys.length = c.queries[tree.number]! ∧
      ∀ x, x ∈ positions.map (fun v => (eval (hints s) v).c0.lane.toNat) ↔ x ∈ ys)
    {rowWords : OneHot} (hrow : OneHotBound rowWords s)
    (rowAt : OneHotReads (hints s) rowWords rowWords.value) {fold : List Word → Build Val}
    (hfold : ∀ ws, @KeepsPorts allocatedKept _ (fold ws)) {r : List Val × Universal.Merkle.Pool} {u : Transcript}
    {b : Builder} (run : ((«open» pool tree positions rowWords fold).run t).run s =
      some ((r, u), b)) :
    EmptyCursor b u ∧ EmptyPool c levels (tree.number + 1) r.2 b := by
  set xs := positions.map fun v => (eval (hints s) v).c0.lane.toNat
  obtain ⟨es, nodes, c', proof, entries, he, perm⟩ := entries_empty (s := s) pool tree positions rowWords.value
    xs cursor.1 cursor.2 few (by omega) rfl (hvalue ▸ inside)
  obtain ⟨rfl, opening⟩ := open_entries entries run
  obtain ⟨-, nodesEq, -, bound, gives, takes⟩ :=
    KeptRun.run (opening_values (pool := { pool with nodes := pool.nodes ++ nodes.toArray })
      hs hpool.bound hfold hroot hactive
      hheight reads (.inr active) he.first hrow rowAt
      (HonestEntries.leaf_length he fun _ => by simp [emptyLeaf]) (emptyLevel_some few deep)
      (emptyLevel_some few (by omega))) opening
  simp only [active, ↓reduceIte] at gives takes
  let T : HashPool.Tree := ⟨tree.number, tree.root.map (hints s), height, xs, emptyLeaf rowWords.value⟩
  have small : ∀ q ∈ xs, q < 2 ^ 64 := fun q hq => (inside q hq).trans_le (Nat.pow_le_pow_right (by decide) deep.le)
  obtain ⟨frees, leaves⟩ := entryHints_leaves (T := T) he small rfl fun _ _ => rfl
  have fitsT : TreeFits c T (emptyNode rowWords.value xs) := ⟨hclass, deep.le, (by simpa [xs] using nonempty : xs ≠ []),
    inside, count, fun _ hq => emptyNode_leaves rowWords.value hq,
    fun l _ _ hq => emptyNode_parents rowWords.value l hq⟩
  rw [hvalue] at perm
  exact ⟨⟨cursor.1, proof⟩, hpool.live hslot hk bound rfl fitsT nodesEq perm gives
    (by rw [List.length_map, HonestEntries.length he, List.length_map, length]) leaves takes rfl⟩

/-- Where the transcript does not read, a level that the class does not have gives and takes dead claims and keeps the
transcript. -/
private theorem open_dead {s : Builder} {t : Transcript} (hs : Allocated s) (off : t.reads = false)
    {c : Config} {levels : List Level} {k : ℕ} {slot : Level} (hslot : levels[k]? = some slot)
    {pool : Universal.Merkle.Pool} (hpool : EmptyPool c levels k pool s) (hk : c.folds.length ≤ k)
    {tree : Universal.Merkle.Tree} (few : tree.number < 2 ^ 31) (hroot : Bounded tree.root s)
    (hactive : ValBound tree.active s) (hheight : OneHotBound tree.height s) (active : eval (hints s) tree.active = 0)
    {height : ℕ} (reads : OneHotReads (hints s) tree.height height) (deep : height < 64) {positions : List Val}
    (length : positions.length = slot.queries.length) {rowWords : OneHot}
    (hrow : OneHotBound rowWords s) (rowAt : OneHotReads (hints s) rowWords rowWords.value)
    {fold : List Word → Build Val} (hfold : ∀ ws, @KeepsPorts allocatedKept _ (fold ws))
    {r : List Val × Universal.Merkle.Pool} {u : Transcript} {b : Builder}
    (run : ((«open» pool tree positions rowWords fold).run t).run s = some ((r, u), b)) :
    u = t ∧ EmptyPool c levels (k + 1) r.2 b := by
  obtain ⟨es, entries, he⟩ := entries_inactive (s := s) pool tree positions rowWords.value off
  obtain ⟨rfl, opening⟩ := open_entries entries run
  obtain ⟨-, nodesEq, -, bound, gives, takes⟩ := KeptRun.run
    (opening_values hs hpool.bound hfold hroot hactive hheight reads
    (.inl active) he.first hrow rowAt
      (HonestEntries.leaf_length he fun _ => by simp) (emptyLevel_some few deep)
      (emptyLevel_some few (by omega))) opening
  have ne : ¬(0 : E) = 1 := by simp
  simp only [active, ne, ↓reduceIte] at gives takes
  exact ⟨rfl, hpool.dead hslot hk bound nodesEq gives
    (by rw [List.length_map, HonestEntries.length he, List.length_map, length]) takes⟩

/-- At the hints of the empty proof the rows of level `k` keep the values, the allocation and the cursor of the empty
proof, and the pool holds the trees of the levels of the class below `k + 1`. -/
theorem rows_emptyPool {s : Builder} {t : Transcript} (hs : Allocated s) (cursor : EmptyCursor s t)
    {c : Config} {levels : List Level} {k : ℕ} {slot : Level} (hslot : levels[k]? = some slot)
    {pool : Universal.Merkle.Pool} (hpool : EmptyPool c levels k pool s)
    {tree : Universal.Merkle.Tree} (number : tree.number = k) (few : k < 2 ^ 31)
    (hroot : Bounded tree.root s) (hactive : ValBound tree.active s) (hnot : tree.active ≠ .constant 0)
    (hheight : OneHotBound tree.height s)
    (active : eval (hints s) tree.active = if k < c.folds.length then 1 else 0)
    {height : ℕ} (reads : OneHotReads (hints s) tree.height height) (deep : height < 64)
    (fold : k < c.folds.length → height = classHeight c k ∧ tree.height.value = height ∧
      0 < c.queries[k]! ∧ c.queries[k]! ≤ slot.queries.length)
    {positions : List Val} (length : positions.length = slot.queries.length) (nonempty : positions ≠ [])
    (small : ∀ p ∈ positions, ∃ x, x < 2 ^ height ∧ eval (hints s) p = eOfNat x)
    (copies : k < c.folds.length → ∀ p ∈ positions.drop c.queries[k]!, ∀ q ∈ positions.head?,
      eval (hints s) p = eval (hints s) q)
    {rowWords : OneHot} (hrow : OneHotBound rowWords s)
    (rowAt : OneHotReads (hints s) rowWords rowWords.value) {fold : List Word → Build Val}
    (hfold : ∀ ws, @KeepsPorts allocatedKept _ (fold ws)) :
    ∀ {r : List Val × Universal.Merkle.Pool} {u : Transcript} {b : Builder},
      ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t).run s =
        some ((r, u), b) →
      Keeps s b ∧ Allocated b ∧ EmptyCursor b u ∧ EmptyPool c levels (k + 1) r.2 b := by
  -- The fold of the rows shadows the hypothesis `fold` on the levels of the class.
  rename_i classLevel
  intro r u b run
  subst number
  have ports : ∀ t₀, @KeepsPorts allocatedKept _
      ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t₀) :=
    switched_ports (inv := allocatedKept) _ _ (open_ports (inv := allocatedKept) pool tree positions rowWords
      fold hfold) fun a => Mux.prod_ports (Mux.list_ports fun a b => Mux.val_ports a _ b)
        (fun a _ => KeepsPorts.pure (inv := allocatedKept) a) a _
  obtain ⟨keeps, allocated⟩ := KeptRun.run (KeptRun.ofAllocated (ports t) hs) run
  refine ⟨keeps, allocated, ?_⟩
  have live (hk : tree.number < c.folds.length) {r : List Val × Universal.Merkle.Pool} {u : Transcript}
      {b : Builder} (run : ((«open» pool tree positions rowWords fold).run t).run s =
        some ((r, u), b)) : EmptyCursor b u ∧ EmptyPool c levels (tree.number + 1) r.2 b := by
    obtain ⟨hclass, hvalue, pos, le⟩ := classLevel hk
    exact open_live hs cursor hslot hpool hk few hroot hactive hheight (by simp [active, hk]) reads deep hclass
      hvalue length nonempty (lanes_below deep small) (lanes_count pos (length ▸ le) (copies hk)) hrow rowAt hfold run
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run
    have hk : tree.number < c.folds.length := by
      by_contra hk
      simp [one, hk] at active
    exact live hk run
  obtain ⟨y, v, d, sp, e, hr, hsp, hy, rfl⟩ := switched_run one hnot run
  have keepsOut : Keeps d b := (@KeepsPorts.eq valuesKept _ _ (Mux.sponge_ports _ _ _) _ _ _ hsp).trans
    (@KeepsPorts.eq valuesKept _ _ (Mux.prod_ports (Mux.list_ports fun a b => Mux.val_ports a _ b)
      (fun a _ => KeepsPorts.pure (inv := valuesKept) a) _ _) _ _ _ hy)
  rw [pairMux_pool hy]
  rw [readIf_run] at hr
  obtain ⟨⟨⟨y', v'⟩, d'⟩, step, ev⟩ := Option.map_eq_some_iff.mp hr
  clear hr
  simp only [Prod.mk.injEq] at ev
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ev
  by_cases hk : tree.number < c.folds.length
  · have on : tree.active.assigned (s.values[·]!) = 1 := show eval (hints s) tree.active = 1 by
      simp [active, hk]
    simp only [on, ↓reduceIte] at step
    obtain ⟨cur, opened⟩ := live hk step
    exact ⟨⟨cur.1, cur.2⟩, opened.keep keepsOut⟩
  · have zero : eval (hints s) tree.active = 0 := by simp [active, hk]
    have off : ¬tree.active.assigned (s.values[·]!) = 1 := fun h => by
      rw [show eval (hints s) tree.active = 1 from h] at zero
      simp at zero
    simp only [off, ↓reduceIte] at step
    obtain ⟨⟨⟨z, w⟩, d''⟩, dead, ew⟩ := Option.map_eq_some_iff.mp step
    clear step
    simp only [Prod.mk.injEq] at ew
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ew
    obtain ⟨-, opened⟩ := open_dead hs rfl hslot hpool (Nat.le_of_not_lt hk) few hroot hactive hheight zero reads deep
      length hrow rowAt hfold dead
    exact ⟨⟨cursor.1, cursor.2⟩, opened.keep keepsOut⟩

end VerifierCircuit.Proof
