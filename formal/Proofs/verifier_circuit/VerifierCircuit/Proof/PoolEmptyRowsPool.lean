module

public import VerifierCircuit.Proof.PoolEmptyClose
public import VerifierCircuit.Proof.PoolEmptyOpening
public import VerifierCircuit.Proof.PoolEmptyRead
import VerifierCircuit.Proof.WhirOpeningUOpen

/-! # One level of the pool at the hints of the empty proof

A level of the class adds one tree to the pool. The entries that do not repeat give the claims of its leaves
(`entryHints_leaves`), the take gives the claim of its root, and the reader adds the units of its labelling
(`EmptyPool.live`). A level that the class does not have gives and takes dead claims only (`EmptyPool.dead`). The facts
of the pool stay where the values stay (`EmptyPool.keep`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Level)
open Spec.VerifierCircuit.Universal.Merkle (Hint)
open LeanVM.Protocol.Compile (distinctPositions_pairwise mem_distinctPositions)
open HashPool (hintClaim hintsAt)

private theorem claimsAt_hints (s : Builder) (rs : Array (Val × Val)) :
    HashPool.claimsAt (s.values[·]!) rs = (hintsAt s rs).map hintClaim := by
  simp [HashPool.claimsAt, hintsAt]

private theorem hintsAt_length (s : Builder) (rs : Array (Val × Val)) : (hintsAt s rs).length = rs.size := by
  simp [hintsAt]

private theorem hintsAt_keep {s t : Builder} {rs : Array (Val × Val)} (hr : ∀ r ∈ rs, PackedBound r s)
    (keeps : Keeps s t) : hintsAt t rs = hintsAt s rs :=
  List.map_congr_left fun r hr' => by
    have hr := hr r (Array.mem_def.mpr hr')
    rw [eval_agrees hr.1 keeps.hints, eval_agrees hr.2 keeps.hints]

private theorem perm_two {α : Type} [DecidableEq α] {a b c d e f : List α} (h₁ : a.Perm (b ++ c))
    (h₂ : d.Perm (e ++ f)) : (a ++ d).Perm ((b ++ e) ++ (c ++ f)) := by
  rw [List.perm_iff_count] at *
  intro x
  simp only [List.count_append, h₁ x, h₂ x]
  omega

/-- The facts of the pool stay where the values stay. -/
theorem EmptyPool.keep {c : Config} {levels : List Level} {k : ℕ} {pool : Universal.Merkle.Pool} {s t : Builder}
    (h : EmptyPool c levels k pool s) (keeps : Keeps s t) : EmptyPool c levels k pool t := by
  obtain ⟨trees, extra, dead, node, opened, units, numbers, fits⟩ := h.trees
  refine ⟨⟨fun r hr => (h.bound.1 r hr).grow keeps.size, fun r hr => (h.bound.2 r hr).grow keeps.size⟩, h.gives,
    h.takes, trees, extra, dead, node, ⟨?_, ?_⟩, units, numbers, fits⟩
  · rw [claimsAt_hints, hintsAt_keep h.bound.1 keeps, ← claimsAt_hints]
    exact opened.gives
  · rw [claimsAt_hints, hintsAt_keep h.bound.2 keeps, ← claimsAt_hints]
    exact opened.takes

/-- A level gives one record for each query slot and takes one record. -/
private theorem counts_step {c : Config} {levels : List Level} {k : ℕ} {slot : Level}
    {pool pool' : Universal.Merkle.Pool} {s b : Builder} (h : EmptyPool c levels k pool s)
    (hslot : levels[k]? = some slot) {gs : List Hint} {th : Hint}
    (gives : hintsAt b pool'.gives = hintsAt s pool.gives ++ gs) (count : gs.length = slot.queries.length)
    (takes : hintsAt b pool'.takes = hintsAt s pool.takes ++ [th]) :
    pool'.gives.size = ((levels.take (k + 1)).map (·.queries.length)).sum ∧ pool'.takes.size = k + 1 := by
  have g := congrArg List.length gives
  have t := congrArg List.length takes
  simp only [hintsAt_length, List.length_append, List.length_singleton] at g t
  rw [List.take_add_one, hslot, g, t, h.gives, h.takes, count]
  simp

/-- A level that the class does not have gives claims and takes a claim at the level word zero. -/
theorem EmptyPool.dead {c : Config} {levels : List Level} {k : ℕ} {slot : Level}
    {pool pool' : Universal.Merkle.Pool} {s b : Builder} (h : EmptyPool c levels k pool s)
    (hslot : levels[k]? = some slot) (hk : c.folds.length ≤ k) (bound : HashPool.PoolBound pool' b)
    (nodes : pool'.nodes = pool.nodes) {gs : List Hint} (gives : hintsAt b pool'.gives = hintsAt s pool.gives ++ gs)
    (count : gs.length = slot.queries.length) {root : Digest256}
    (takes : hintsAt b pool'.takes = hintsAt s pool.takes ++ [⟨root, 0, 0⟩]) :
    EmptyPool c levels (k + 1) pool' b := by
  obtain ⟨gsize, tsize⟩ := counts_step h hslot gives count takes
  obtain ⟨trees, extra, dead, node, opened, units, numbers, fits⟩ := h.trees
  refine ⟨bound, gsize, tsize, trees, extra ++ gs.map hintClaim, dead ++ [(0, root)], node, ⟨?_, ?_⟩, nodes ▸ units,
    by rw [numbers, Nat.min_eq_right hk, Nat.min_eq_right (by omega)], fits⟩
  · rw [claimsAt_hints, gives, List.map_append, ← claimsAt_hints]
    simpa using perm_two opened.gives (List.Perm.refl (([] : List (HashPool.Claim K K)) ++ gs.map hintClaim))
  · have sink : hintClaim ⟨root, 0, 0⟩ = ⟨HashPool.Encoding.field.dead, 0, root⟩ := rfl
    rw [claimsAt_hints, takes, List.map_append, ← claimsAt_hints, List.map_singleton, sink]
    simpa using perm_two opened.takes
      (List.Perm.refl (([] : List (HashPool.Claim K K)) ++ [⟨HashPool.Encoding.field.dead, 0, root⟩]))

/-- A level of the class adds the tree `T` with the labelling `label`. The reader adds the units of `T`, the records of
the entries give the claims of its leaves and other claims, and the take gives the claim of its root. -/
theorem EmptyPool.live {c : Config} {levels : List Level} {k : ℕ} {slot : Level}
    {pool pool' : Universal.Merkle.Pool} {s b : Builder} (h : EmptyPool c levels k pool s)
    (hslot : levels[k]? = some slot) (hk : k < c.folds.length) (bound : HashPool.PoolBound pool' b)
    {T : HashPool.Tree} {label : ℕ → ℕ → Digest256} (number : T.number = k) (fits : TreeFits c T label)
    {nodes : List Universal.Merkle.Node} (hnodes : pool'.nodes = pool.nodes ++ nodes.toArray)
    (perm : (nodes.map HashPool.nodeModel).Perm (HashPool.treeNodes T label)) {gs : List Hint}
    (gives : hintsAt b pool'.gives = hintsAt s pool.gives ++ gs) (count : gs.length = slot.queries.length)
    {frees : List (HashPool.Claim K K)} (leaves : (gs.map hintClaim).Perm (T.leaves .field ++ frees)) {th : Hint}
    (takes : hintsAt b pool'.takes = hintsAt s pool.takes ++ [th]) (root : hintClaim th = T.rootClaim .field) :
    EmptyPool c levels (k + 1) pool' b := by
  obtain ⟨gsize, tsize⟩ := counts_step h hslot gives count takes
  obtain ⟨trees, extra, dead, node, opened, units, numbers, fitsAll⟩ := h.trees
  have below (t : HashPool.Tree) (ht : t ∈ trees) : t.number < k := by
    have := List.mem_range.mp (numbers ▸ List.mem_map_of_mem ht : t.number ∈ List.range (min k c.folds.length))
    omega
  let node' := fun n => if n = k then label else node n
  have old (t : HashPool.Tree) (ht : t ∈ trees) : node' t.number = node t.number := by
    simp [node', (below t ht).ne]
  have new : node' T.number = label := by simp [node', number]
  refine ⟨bound, gsize, tsize, trees ++ [T], extra ++ frees, dead, node', ⟨?_, ?_⟩, ?_, ?_, fun t ht => ?_⟩
  · rw [claimsAt_hints, gives, List.map_append, ← claimsAt_hints]
    simpa using perm_two opened.gives leaves
  · rw [claimsAt_hints, takes, List.map_append, ← claimsAt_hints, List.map_singleton, root]
    simpa using perm_two opened.takes (List.Perm.refl ([T.rootClaim .field] ++ []))
  · rw [hnodes, Array.toList_append, List.map_append, List.flatMap_append, List.flatMap_singleton, new,
      List.flatMap_congr fun t ht => by rw [old t ht]]
    exact units.append (by simpa using perm)
  · rw [List.map_append, numbers, Nat.min_eq_left hk.le, Nat.min_eq_left hk, List.map_singleton, number,
      List.range_succ]
  · rcases List.mem_append.mp ht with ht | ht
    · rw [old t ht]
      exact fitsAll t ht
    · rw [List.mem_singleton.mp ht, new]
      exact fits

/-- The entries of an opening at the values `xs` give the claims of the leaves of a tree at `xs` at its leaf level, and
other claims. -/
theorem entryHints_leaves {xs : List ℕ} {f : ℕ → LeanVM.Protocol.Compile.Opening} {es : List Universal.Merkle.Entry}
    (he : HonestEntries xs f es) (small : ∀ q ∈ xs, q < 2 ^ 64) {T : HashPool.Tree} (positions : T.positions = xs)
    (leaf : ∀ q ∈ xs, (f q).leaf = T.leafAt q) :
    ∃ frees, ((es.map (entryHint (HashPool.Encoding.field.level T.number T.height).lane)).map hintClaim).Perm
      (T.leaves .field ++ frees) := by
  set L := HashPool.Encoding.field.level T.number T.height
  have claim (e : Universal.Merkle.Entry) (hes : e ∈ es) (live : e.repeat = false) :
      hintClaim (entryHint L.lane e) =
        ⟨L, K.ofBits e.path.leafIndex, keccak256 ((T.leafAt e.path.leafIndex).flatMap K.toBytes)⟩ := by
    rw [← leaf _ (he.mem hes), ← congrArg (·.leaf) (he.paths e hes)]
    simp only [hintClaim, entryHint, live, Bool.false_eq_true, ↓reduceIte]
    rfl
  have chain : (entryValues 0 es).IsChain fun x y => y.repeat = true → y.index = x.index :=
    (List.isChain_map _).mpr (he.repeats.imp fun x y h r => congrArg (·.leafIndex) (h r))
  have head : ∀ x ∈ (entryValues 0 es).head?, x.repeat = false := by
    intro x hx
    rw [entryValues, List.head?_map] at hx
    obtain ⟨e, he', rfl⟩ := Option.mem_map.mp hx
    exact he.first e he'
  have first (q : ℕ) (hq : q ∈ xs) : ∃ e ∈ es, e.repeat = false ∧ e.path.leafIndex = q := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨e, hes, -, index⟩ := he.slot hj
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := entryValues 0 es) (p := fun x => decide (x.index = xs[j]))).mpr
        ⟨⟨e.path.leafIndex, LeafSelected.raw 0 e.path.leaf, e.repeat⟩, List.mem_map_of_mem hes, by simp [index]⟩)
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx)
    exact ⟨e', he', LeafClaims.first_entry head chain hx, by simpa using List.find?_some hx⟩
  have sub : (T.leaves .field).Subperm ((es.map (entryHint L.lane)).map hintClaim) := by
    refine List.Nodup.subperm ?_ fun c hc => ?_
    · refine List.Nodup.map_on (fun a ha b hb e => ?_) (distinctPositions_pairwise _).nodup
      exact LeafClaims.ofBits_inj (small a (positions ▸ mem_distinctPositions.mp ha))
        (small b (positions ▸ mem_distinctPositions.mp hb)) (congrArg HashPool.Claim.index e)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      obtain ⟨e, hes, live, rfl⟩ := first q (positions ▸ mem_distinctPositions.mp hq)
      exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hes, claim e hes live⟩
  obtain ⟨l, hl, hsub⟩ := sub
  obtain ⟨m, hm⟩ := hsub.exists_perm_append
  exact ⟨m, hm.trans (hl.append_right m)⟩

end VerifierCircuit.Proof
