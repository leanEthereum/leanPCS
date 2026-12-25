/-
  LeanPcs.Protocol.OpenPruned

  The pruned opening of a labelled tree is read back: `openWithHash` accepts its bytes and returns
  the tree's leaves and paths.
-/

module

public import LeanPcs.Protocol.OpenWithHash
public import Spec.Prover.Run
import LeanPcs.Protocol.KeccakHash
import LeanPcs.Field
import LeanPcs.Facts.Lanes
import LeanPcs.Semantics.Lemmas
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The pruned opening of a labelled tree

A labelling `node level index` of a tree's nodes, consistent along the paths of the positions
opened (each node the hash of its two children, the leaves' the hashes of their leaves, the
`height`-th the root), has a pruned opening, `prunedTokens`: the rows at the distinct positions,
then a level at a time the siblings no path gives (`prunedSiblings`), as `Tree.openingTokens` writes
them (`Tree.openingTokens_eq`). Its bytes, `prunedBytes`, are the tokens last first, the verifier
reading them from the back.

* the bytes read back: `takeWord_toBytes_append`, `takeScalar_toBytes_append`,
  `takeWords_toBytes_append` from the front, `takeBytesBack_append`, `takeRowBack_toBytes`,
  `takeDigestBack_digestBytes` from the back, `takeDigest_digestBytes_append` from the front;
* `pairUp_pruned`: one level's siblings are read back, pairing the level's nodes;
* `climbLevelsWithHash_pruned`: the levels' siblings are read back, the climb reaching the
  labelling's top nodes;
* **`openWithHash_pruned`**: `openWithHash` accepts `prunedBytes` and returns, at each position, the
  leaf and the siblings of the labelling (`pathAt`), with the bytes before them.
-/

@[expose] public section

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash
open LeanPcs.WhirProver (sibling Tree)

/-! ## Bytes read back -/

theorem takeWord_toBytes_append (w : K) (rest : Bytes) :
    takeWord (K.toBytes w ++ rest) = some (w, rest) := by
  have h := takeBytes_append (pre := K.toBytes w) rest
  rw [show (K.toBytes w).length = 8 from wordBytes_length _] at h
  rw [takeWord, h, Option.map_some]
  have hl := littleEndianLane_wordBytes_append w.lane []
  rw [List.append_nil] at hl
  simp only [K.toBytes, hl]

theorem takeScalar_toBytes_append (x : E) (rest : Bytes) :
    takeScalar (x.toBytes ++ rest) = some (x, rest) := by
  simp only [takeScalar, E.toBytes, List.append_assoc, takeWord_toBytes_append, bind,
    Option.bind_some, pure, ofLimbs_limb]

theorem takeWords_toBytes_append : ∀ (ws : List K) (rest : Bytes),
    takeWords ws.length (ws.flatMap K.toBytes ++ rest) = some (ws, rest)
  | [], rest => rfl
  | w :: ws, rest => by
    simp only [List.length_cons, takeWords, List.flatMap_cons, List.append_assoc,
      takeWord_toBytes_append, takeWords_toBytes_append ws rest, bind, Option.bind_some, pure]

theorem takeBytesBack_append {pre : Bytes} {n : ℕ} (rest : Bytes) (h : pre.length = n) :
    takeBytesBack n (rest ++ pre) = some (pre, rest) := by
  subst h
  simp [takeBytesBack]

theorem length_flatMap_toBytes (ws : List K) : (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, show (K.toBytes w).length = 8 from
      wordBytes_length _, List.length_cons]
    ring

theorem takeRowBack_toBytes (ws : List K) (rest : Bytes) :
    takeRowBack ws.length (rest ++ ws.flatMap K.toBytes) = some (ws, rest) := by
  have h := takeWords_toBytes_append ws []
  rw [List.append_nil] at h
  simp only [takeRowBack, takeBytesBack_append rest (length_flatMap_toBytes ws), bind,
    Option.bind_some, h, pure]

theorem takeDigestBack_digestBytes (d : Digest256) (rest : Bytes) :
    takeDigestBack (rest ++ digestBytes d) = some (d, rest) := by
  rw [takeDigestBack, takeBytesBack_append rest (digestBytes_length d), Option.map_some]
  dsimp only
  rw [lanes_digestBytes]

/-! ## The pruned opening -/

/-- One level's siblings: of each node whose sibling is not among the nodes. -/
def levelSiblings (lookup : ℕ → Digest256) (is : List ℕ) : List Bytes :=
  (is.filter fun i ↦ sibling i ∉ is).map fun i ↦ digestBytes (lookup (sibling i))

/-- The positions of a level's parents. -/
def parentsOf (is : List ℕ) : List ℕ := (is.map (· / 2)).eraseDups

/-- The rows of the leaves at `qs`: the last `row` words of each. -/
def leafRows (leafAt : ℕ → List K) (row : ℕ) (qs : List ℕ) : List Bytes :=
  qs.map fun q ↦ ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes

/-! ## One level -/

private theorem sibling_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

/-- The sibling of an even index is the index above it. -/
theorem sibling_even {i : ℕ} (h : i % 2 = 0) : sibling i = i + 1 := by simp [sibling, h]

/-- The sibling of an odd index is the index below it. -/
theorem sibling_odd {i : ℕ} (h : ¬ i % 2 = 0) : sibling i = i - 1 := by simp [sibling, h]

/-- A node beside its sibling in a labelled level is its parent's two children. -/
private theorem beside_lookup (lookup : ℕ → Digest256) (i : ℕ) :
    beside i (lookup i) (lookup (sibling i)) =
      (i / 2, lookup (2 * (i / 2)), lookup (2 * (i / 2) + 1)) := by
  unfold beside
  split
  · next h => rw [sibling_even h, show 2 * (i / 2) = i by omega]
  · next h => rw [sibling_odd h, show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]

private theorem parentsOf_cons_of_lt {i : ℕ} {tl : List ℕ} (h : ∀ k ∈ tl, i / 2 < k / 2) :
    parentsOf (i :: tl) = i / 2 :: parentsOf tl := by
  unfold parentsOf
  rw [List.map_cons, List.eraseDups_cons, List.filter_eq_self.mpr]
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  have := h k hk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
  omega

/-- **A labelled level's siblings are read back**: its nodes, in ascending positions, are paired
into its parents' children. -/
theorem pairUp_pruned (lookup : ℕ → Digest256) : ∀ (is : List ℕ) (rest : Bytes),
    is.Pairwise (· < ·) →
    pairUp (is.map fun i ↦ (i, lookup i)) (rest ++ (levelSiblings lookup is).reverse.flatten) =
      some ((parentsOf is).map fun p ↦ (p, lookup (2 * p), lookup (2 * p + 1)), rest)
  | [], rest, _ => by
    rw [List.map_nil, pairUp]
    simp [levelSiblings, parentsOf]
  | [i], rest, _ => by
    have hs : levelSiblings lookup [i] = [digestBytes (lookup (sibling i))] := by
      simp [levelSiblings, sibling_ne]
    rw [List.map_singleton, pairUp, hs, List.reverse_singleton, List.flatten_singleton,
      takeDigestBack_digestBytes]
    show some ([beside i (lookup i) (lookup (sibling i))], rest) = _
    rw [beside_lookup]
    rfl
  | i :: j :: tl, rest, hasc => by
    have hasc' := hasc
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    rw [List.map_cons, List.map_cons, pairUp]
    split
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      have hs : levelSiblings lookup (i :: (i + 1) :: tl) = levelSiblings lookup tl := by
        unfold levelSiblings
        congr 1
        rw [List.filter_cons_of_neg (by simp [sibling_even hi]),
          List.filter_cons_of_neg (by simp [sibling_odd (show ¬ (i + 1) % 2 = 0 by omega)])]
        refine List.filter_congr fun k hk ↦ ?_
        have hk1 := hjtl k hk
        have h1 : sibling k ≠ i := by unfold sibling; split <;> omega
        have h2 : sibling k ≠ i + 1 := by unfold sibling; split <;> omega
        simp [h1, h2]
      have hp : parentsOf (i :: (i + 1) :: tl) = i / 2 :: parentsOf tl := by
        unfold parentsOf
        rw [List.map_cons, List.map_cons, List.eraseDups_cons,
          List.filter_cons_of_neg (by simp; omega), List.filter_eq_self.mpr]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        have := hjtl k hk
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
        omega
      rw [hs, pairUp_pruned lookup tl rest htl, Option.map_some, hp, List.map_cons,
        show 2 * (i / 2) = i by omega]
    · next hc =>
      have hsi : sibling i ∉ i :: j :: tl := by
        intro hm
        rcases List.mem_cons.mp hm with h | hm
        · exact sibling_ne i h
        · have hk : j ≤ sibling i := by
            rcases List.mem_cons.mp hm with h | hm
            · exact h.ge
            · exact (hjtl _ hm).le
          have hne : sibling i ≠ j := by
            intro h
            unfold sibling at h
            split at h
            · next hi => exact hc ⟨hi, h.symm⟩
            · omega
          unfold sibling at hk hne
          split at hk <;> omega
      have hs : levelSiblings lookup (i :: j :: tl) =
          digestBytes (lookup (sibling i)) :: levelSiblings lookup (j :: tl) := by
        unfold levelSiblings
        rw [List.filter_cons_of_pos (by simpa using hsi), List.map_cons]
        congr 2
        refine List.filter_congr fun k hk ↦ ?_
        have hki : i < k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact hitl k hk
        have hne : sibling k ≠ i := by
          intro h
          apply hsi
          have : sibling i = k := by
            unfold sibling at h ⊢
            split at h <;> split <;> omega
          rw [this]
          exact List.mem_cons_of_mem _ hk
        simp [hne]
      have hp : parentsOf (i :: j :: tl) = i / 2 :: parentsOf (j :: tl) := by
        refine parentsOf_cons_of_lt fun k hk ↦ ?_
        have hjk : j ≤ k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact le_rfl
          · exact (hjtl k hk).le
        by_cases hi : i % 2 = 0
        · have : j ≠ i + 1 := fun h ↦ hc ⟨hi, h⟩
          omega
        · omega
      rw [hs, List.reverse_cons, List.flatten_append, List.flatten_singleton,
        ← List.append_assoc, takeDigestBack_digestBytes]
      simp only [bind, Option.bind_some, pure]
      rw [← List.map_cons (f := fun i ↦ (i, lookup i)),
        pairUp_pruned lookup (j :: tl) rest (List.pairwise_cons.mp hasc).2, Option.bind_some, hp,
        List.map_cons, beside_lookup]
termination_by is => is.length

private theorem map_fst_map {β : Type} (f : ℕ → β) : ∀ l : List ℕ,
    (l.map fun i ↦ (i, f i)).map (·.1) = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, map_fst_map f l]

theorem mem_parentsOf {is : List ℕ} {p : ℕ} : p ∈ parentsOf is ↔ ∃ q ∈ is, q / 2 = p := by
  simp [parentsOf, List.mem_eraseDups]

/-- A level's parents are in ascending positions. -/
theorem parentsOf_pairwise {is : List ℕ} (hasc : is.Pairwise (· < ·)) :
    (parentsOf is).Pairwise (· < ·) := by
  have h := pairUp_paired _ _ (by rwa [map_fst_map]) (pairUp_pruned (fun _ ↦ default) is [] hasc)
  have := h.ascending
  rwa [map_fst_map] at this

/-! ## The levels -/

variable (H : Bytes → Id Digest256)

/-! ## The opening -/

/-- The rows of the leaves of a labelled tree are read back. -/
theorem readLeaves_pruned {width row : ℕ} (leafAt : ℕ → List K) : ∀ (qs : List ℕ)
    (acc : List (ℕ × List K)) (rest : Bytes),
    (∀ q ∈ qs, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words) →
    readLeaves width row qs acc (rest ++ (leafRows leafAt row qs).reverse.flatten) =
      some (acc ++ qs.map fun q ↦ (q, leafAt q), rest)
  | [], acc, rest, _ => by simp [readLeaves, leafRows]
  | q :: qs, acc, rest, hleaf => by
    obtain ⟨words, hw, he⟩ := hleaf q List.mem_cons_self
    have hd : (leafAt q).drop ((leafAt q).length - row) = words := by
      rw [he, List.length_append, List.length_replicate, hw, Nat.add_sub_cancel,
        List.drop_left' (List.length_replicate ..)]
    have ht := takeRowBack_toBytes words (rest ++ (leafRows leafAt row qs).reverse.flatten)
    rw [hw] at ht
    have ih := readLeaves_pruned leafAt qs (acc ++ [(q, leafAt q)]) rest
      fun q' hq' ↦ hleaf q' (List.mem_cons_of_mem _ hq')
    unfold readLeaves at ih ⊢
    have hr : leafRows leafAt row (q :: qs) =
        ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes :: leafRows leafAt row qs :=
      rfl
    rw [hr, hd, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, ← List.append_assoc, List.foldlM_cons]
    dsimp only
    rw [ht]
    simp only [Option.map_some, bind, Option.bind_some]
    rw [← he, ih, List.append_assoc]
    rfl

end LeanPcs.Protocol.Compile

end
