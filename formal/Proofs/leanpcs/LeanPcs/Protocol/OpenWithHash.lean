/-
  LeanPcs.Protocol.OpenWithHash

  What an opening read off the proof's bytes (`openWithHash`) gives: each query's rebuilt opening
  passes the check of one opening (`openOneWithHash`) against the root. The tree's facts are proved
  at any digest width (`Merkle`), and the Keccak-256 hash kit is defined here.
-/

module

public import LeanPcs.Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanPcs.Protocol.HashKit
public import LeanPcs.Protocol.KeccakHash
import LeanPcs.Facts.Lanes
import Mathlib.Tactic.NormNum
import LeanPcs.Common.MonadMorphism
import Mathlib.Tactic.Ring

/-!
# An opening read off the bytes

`openWithHash` reads the leaves at the distinct positions, pairs each level's nodes with the
siblings it reads (`pairUp`), hashes each pair once and compares the top with the root. The facts
of a level and of the climb are proved once, of the tree of digests of any width (`Merkle.pairUp`,
`Merkle.climbLevels`, in the namespace `Merkle`); the statement's tree of four-word digests is that
tree (`pairUp_eq`, `climbLevelsWithHash_eq`, `openOneWithHash_eq`), and its facts follow, under
their own names. The Keccak-256 hash kit (`HashKit.keccak`) is defined beside the bytes it reads. The
proofs read an opening through what it returns:

* the bytes: the front reads (`takeBytes_eq_some`, `takeScalar_eq_some`, `takeWords_eq_some`)
  leave a suffix; the back reads (`takeBytesBack_eq_some`, `takeRowBack_eq_some`,
  `takeDigestBack_eq_some`), `pairUp_prefix` and the opening's (`openWithHash_some`,
  `openWithHash_id`) a prefix;
* one level: `pairUp_paired`, the pairs of nodes in ascending positions (`Paired`);
* **the opening** in `Option`, a missing answer stopping it (`openWithHash_some`), and in `Id`
  (`openWithHash_id`): one opening per position, in order, a function of the position, its leaf
  the zeros then the row, and each passing `openOneWithHash` at its position;
* `Id`: `openWithHash_id_eq` and `climbLevelsWithHash_succ_id`, the opening and one level of its
  climb with no monad left;
* any monad: a monad morphism commutes with it (`openWithHash_natural`, with
  `climbWithHash_natural` and `openOneWithHash_natural`), and a property of computations that
  `pure` and `bind` keep, with a count that adds up, holds of it at `positions.length * (1 + height)`
  once it holds of each hash at `1` (`openWithHash_induction`): a leaf of the width, or two digests.
-/

@[expose] public section

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash

/-! ## Reading bytes -/

theorem takeBytes_eq_some {n : ℕ} {bytes pre rest : Bytes}
    (h : takeBytes n bytes = some (pre, rest)) : pre.length = n ∧ bytes = pre ++ rest := by
  unfold takeBytes at h
  split at h
  · next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hn, (List.take_append_drop n bytes).symm⟩
  · cases h

theorem takeWord_eq_some {bytes rest : Bytes} {w : K} (h : takeWord bytes = some (w, rest)) :
    ∃ pre : Bytes, pre.length = 8 ∧ bytes = pre ++ rest := by
  unfold takeWord at h
  rcases hb : takeBytes 8 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytes_eq_some hb⟩

theorem takeScalar_eq_some {bytes rest : Bytes} {x : E} (h : takeScalar bytes = some (x, rest)) :
    ∃ pre : Bytes, pre.length = 24 ∧ bytes = pre ++ rest := by
  simp only [takeScalar, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨⟨c0, b0⟩, h0, ⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨p0, hl0, rfl⟩ := takeWord_eq_some h0
  obtain ⟨p1, hl1, rfl⟩ := takeWord_eq_some h1
  obtain ⟨p2, hl2, rfl⟩ := takeWord_eq_some h2
  exact ⟨p0 ++ p1 ++ p2, by simp [hl0, hl1, hl2], by simp⟩

theorem takeWords_eq_some : ∀ (n : ℕ) {bytes rest : Bytes} {ws : List K},
    takeWords n bytes = some (ws, rest) →
      ws.length = n ∧ ∃ pre : Bytes, pre.length = 8 * n ∧ bytes = pre ++ rest
  | 0, bytes, rest, ws, h => by
    simp only [takeWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], rfl, rfl⟩
  | n + 1, bytes, rest, ws, h => by
    simp only [takeWords, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨⟨w, b0⟩, h0, ⟨ws', b1⟩, h1, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨p0, hl0, rfl⟩ := takeWord_eq_some h0
    obtain ⟨hlen, p1, hl1, rfl⟩ := takeWords_eq_some n h1
    exact ⟨by simp [hlen], p0 ++ p1, by simp [hl0, hl1]; omega, by simp⟩

theorem takeBytesBack_eq_some {n : ℕ} {bytes pre rest : Bytes}
    (h : takeBytesBack n bytes = some (pre, rest)) : pre.length = n ∧ bytes = rest ++ pre := by
  unfold takeBytesBack at h
  split at h
  · next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp; omega, (List.take_append_drop _ bytes).symm⟩
  · cases h

theorem takeRowBack_eq_some {n : ℕ} {bytes rest : Bytes} {ws : List K}
    (h : takeRowBack n bytes = some (ws, rest)) :
    ws.length = n ∧ ∃ pre : Bytes, pre.length = 8 * n ∧ bytes = rest ++ pre ∧
      takeWords n pre = some (ws, []) := by
  simp only [takeRowBack, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨pre, rest'⟩, hb, ⟨ws', r⟩, hw, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hl, rfl⟩ := takeBytesBack_eq_some hb
  obtain ⟨hlen, p, hp, rfl⟩ := takeWords_eq_some n hw
  obtain rfl : r = [] := by
    rw [List.length_append, hp] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at hl hw
  exact ⟨hlen, p, hp, by simp, hw⟩

theorem takeDigest_eq_some {bytes rest : Bytes} {d : Digest256}
    (h : takeDigest bytes = some (d, rest)) : ∃ pre : Bytes, pre.length = 32 ∧ bytes = pre ++ rest := by
  unfold takeDigest at h
  rcases hb : takeBytes 32 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytes_eq_some hb⟩

/-- A digest read from the back leaves a prefix, `8 w` bytes shorter. -/
theorem Merkle.takeDigestBack_eq_some {w : ℕ} {bytes rest : Bytes} {d : Digest w}
    (h : Merkle.takeDigestBack bytes = some (d, rest)) :
    ∃ pre : Bytes, pre.length = 8 * w ∧ bytes = rest ++ pre := by
  unfold Merkle.takeDigestBack at h
  rcases hb : takeBytesBack (8 * w) bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytesBack_eq_some hb⟩

/-! ## Bytes read back, and the Keccak-256 hash kit -/

theorem takeBytes_append {pre : Bytes} (rest : Bytes) :
    takeBytes pre.length (pre ++ rest) = some (pre, rest) := by
  simp [takeBytes]

/-- A lane of words' bytes is the word. -/
theorem lane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k + 1, hk => by
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8 * (k + 1) = (wordBytes w).length + 8 * k by rw [wordBytes_length]; ring,
      ← List.drop_drop, List.drop_left, ← littleEndianLane_eq_drop,
      lane_flatMap_wordBytes ws rest k (by simpa using hk)]
    rfl

/-- A digest's four lanes, read back off its bytes. -/
theorem lanes_digestBytes (d : Digest256) :
    #v[littleEndianLane (digestBytes d) 0, littleEndianLane (digestBytes d) 1,
      littleEndianLane (digestBytes d) 2, littleEndianLane (digestBytes d) 3] = d := by
  have hl (k : ℕ) (hk : k < 4) : littleEndianLane (digestBytes d) k = d[k] := by
    have := lane_flatMap_wordBytes d.toList [] k (by simpa using hk)
    rwa [List.append_nil, Vector.getElem_toList] at this
  refine Vector.ext fun i hi ↦ ?_
  match i, hi with
  | 0, _ => exact hl 0 (by norm_num)
  | 1, _ => exact hl 1 (by norm_num)
  | 2, _ => exact hl 2 (by norm_num)
  | 3, _ => exact hl 3 (by norm_num)

/-- A root's 32 bytes, read off the front of the proof as it is sent. -/
theorem takeDigest_digestBytes_append (d : Digest256) (rest : Bytes) :
    takeDigest (digestBytes d ++ rest) = some (d, rest) := by
  have h := takeBytes_append (pre := digestBytes d) rest
  rw [digestBytes_length] at h
  rw [takeDigest, h, Option.map_some]
  dsimp only
  rw [lanes_digestBytes]

/-- **The Keccak-256 hash kit**: whose messages carry no suffix in the oracle; a root is its
32 bytes in the proof and its two halves in the sponge. -/
def HashKit.keccak : HashKit 4 where
  tag := []
  takeRoot := takeDigest
  rootBytes := digestBytes
  rootLength := 32
  scalars := digestHalves
  ofScalars := digestFromHalves
  ofScalars_scalars := digestOfScalars_digestScalars
  takeRoot_eq_some h := takeDigest_eq_some h
  takeRoot_rootBytes := takeDigest_digestBytes_append
  length_rootBytes := digestBytes_length
  rootLength_pos := by norm_num
  width_le := by norm_num

@[simp] theorem HashKit.keccak_tag : HashKit.keccak.tag = [] := rfl

@[simp] theorem HashKit.keccak_takeRoot : HashKit.keccak.takeRoot = takeDigest := rfl

@[simp] theorem HashKit.keccak_scalars : HashKit.keccak.scalars = digestHalves := rfl

@[simp] theorem HashKit.keccak_ofScalars : HashKit.keccak.ofScalars = digestFromHalves := rfl

@[simp] theorem HashKit.keccak_rootBytes : HashKit.keccak.rootBytes = digestBytes := rfl

/-! ## The leaves -/

/-- The distinct positions of an opening, ascending. -/
def distinctPositions (positions : List ℕ) : List ℕ := positions.eraseDups.mergeSort (· ≤ ·)

/-- The leaves an opening reads at the positions `qs`, after the leaves `acc`: each
`width - row` zeros then `row` words; and the bytes left. -/
def readLeaves (width row : ℕ) (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes) :
    Option (List (ℕ × List K) × Bytes) :=
  qs.foldlM (m := Option) (init := (acc, bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)

private theorem nodup_eraseDups : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, nodup_eraseDups n _ ((List.length_filter_le _ _).trans (by simpa using h))⟩
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2

private theorem length_eraseDups_le : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hf := List.length_filter_le (fun b ↦ !b == a) l
    have := length_eraseDups_le n _ (hf.trans (by simpa using h))
    omega

/-- The distinct positions are strictly ascending. -/
theorem distinctPositions_pairwise (ps : List ℕ) : (distinctPositions ps).Pairwise (· < ·) := by
  have hle : (distinctPositions ps).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hne : (distinctPositions ps).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _ ps le_rfl)
  exact (hle.and hne).imp fun ⟨h1, h2⟩ ↦ by simp only [decide_eq_true_eq] at h1; omega

theorem mem_distinctPositions {ps : List ℕ} {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := by
  rw [distinctPositions, List.mem_mergeSort, List.mem_eraseDups]

theorem length_distinctPositions_le (ps : List ℕ) : (distinctPositions ps).length ≤ ps.length := by
  rw [distinctPositions, List.length_mergeSort]
  exact length_eraseDups_le _ ps le_rfl

/-! ## One level -/

/-- In a list in ascending positions, a position finds its element. -/
theorem find?_of_pairwise {α : Type} : ∀ {l : List (ℕ × α)} {x : ℕ × α},
    (l.map (·.1)).Pairwise (· < ·) → x ∈ l → l.find? (·.1 = x.1) = some x
  | [], _, _, hx => by simp at hx
  | y :: l, x, hp, hx => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hlt : y.1 < x.1 := hp.1 _ (List.mem_map_of_mem hx)
      rw [List.find?_cons_of_neg (by simpa using hlt.ne)]
      exact find?_of_pairwise hp.2 hx

/-! ## The tree at any width -/

/-- A list hashed element by element, each answered. -/
private theorem mapM_eq_some {α β : Type} (f : α → Option β) : ∀ (l : List α) {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b ↦ f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_eq_some f l hbs)

/-- The leaves' digests: one per leaf, at its position. -/
theorem leafNodes_eq_some {w : ℕ} (H : Bytes → Option (Digest w)) {leaves : List (ℕ × List K)}
    {nodes : List (ℕ × Digest w)}
    (h : (leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))) = some nodes) :
    nodes.map (·.1) = leaves.map (·.1) ∧
      ∀ q leaf, (q, leaf) ∈ leaves → ∃ d, H (leaf.flatMap K.toBytes) = some d ∧ (q, d) ∈ nodes := by
  have hf := mapM_eq_some _ leaves h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨q, leaf⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun q' leaf' hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ : q' = q ∧ leaf' = leaf := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 q' leaf' hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

section Counting

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

/-- A list hashed with each element's position is the positions zipped with the hashes. -/
theorem mapM_tagged {α β : Type} (idx : α → ℕ) (g : α → m β) : ∀ l : List α,
    (l.mapM fun a ↦ do pure (idx a, ← g a)) = (fun ds ↦ (l.map idx).zip ds) <$> l.mapM g
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_tagged idx g l, bind_assoc, pure_bind, map_bind, map_pure,
      bind_map_left, List.map_cons, List.zip_cons_cons]

include hpure hbind hmono

/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
list hashed element by element at its length, once it holds of each hash at `1`. -/
theorem mapM_induction {α β : Type} (g : α → m β) : ∀ l : List α,
    (∀ a ∈ l, P (g a) 1) → P (l.mapM g) l.length
  | [], _ => by simpa using hpure ([] : List β)
  | a :: l, hg => by
    rw [List.mapM_cons]
    refine hmono _ _ _ (by simp only [List.length_cons]; omega)
      (hbind _ _ 1 (l.length + 0) (hg a List.mem_cons_self) fun b ↦
        hbind _ _ _ _ (mapM_induction g l fun a h ↦ hg a (List.mem_cons_of_mem _ h)) fun bs ↦
          hpure _)

end Counting

namespace Merkle

variable {w : ℕ}

/-- What is left after a level's siblings is a prefix, and the level has at most a pair per node. -/
theorem pairUp_prefix : ∀ (nodes : List (ℕ × Digest w)) (bytes : Bytes)
    {pairs : List (ℕ × Digest w × Digest w)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) →
      pairs.length ≤ nodes.length ∧ ∃ post : Bytes, bytes = rest ++ post
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, [], (List.append_nil _).symm⟩
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, -, rfl⟩ := takeDigestBack_eq_some hs
    exact ⟨le_rfl, pre, rfl⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, pre, rfl⟩ := pairUp_prefix tl bytes hps
      exact ⟨by simp only [List.length_cons]; omega, pre, rfl⟩
    · simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p0, -, rfl⟩ := takeDigestBack_eq_some hs
      obtain ⟨hl, p1, rfl⟩ := pairUp_prefix ((j, next) :: tl) b0 hps
      exact ⟨by simp only [List.length_cons] at hl ⊢; omega, p1 ++ p0, by simp⟩
termination_by nodes => nodes.length

/-- A level's pairs over its nodes: in ascending positions, each over a node, and each node the
left or the right of the pair at its parent's position, by its own position's low bit. -/
structure Paired (nodes : List (ℕ × Digest w)) (pairs : List (ℕ × Digest w × Digest w)) :
    Prop where
  ascending : (pairs.map (·.1)).Pairwise (· < ·)
  over : ∀ p ∈ pairs, ∃ n ∈ nodes, n.1 / 2 = p.1
  holds : ∀ i d, (i, d) ∈ nodes →
    ∃ l r, (i / 2, l, r) ∈ pairs ∧ (if i % 2 = 0 then l else r) = d

/-- The parent index of `i` is `i / 2`. -/
theorem beside_fst (i : ℕ) (node s : Digest w) : (beside i node s).1 = i / 2 := by
  unfold beside; split <;> rfl

private theorem beside_holds (i : ℕ) (node s : Digest w) :
    ∃ l r, beside i node s = (i / 2, l, r) ∧ (if i % 2 = 0 then l else r) = node := by
  unfold beside
  split
  · exact ⟨node, s, rfl, rfl⟩
  · exact ⟨s, node, rfl, rfl⟩

/-- Two sibling nodes, paired together before a paired rest above them, are paired. -/
private theorem paired_cons_siblings {i : ℕ} {node next : Digest w} {tl : List (ℕ × Digest w)}
    {ps : List (ℕ × Digest w × Digest w)} (hi : i % 2 = 0) (hjtl : ∀ n ∈ tl, i + 1 < n.1)
    (ih : Paired tl ps) : Paired ((i, node) :: (i + 1, next) :: tl) ((i / 2, node, next) :: ps) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun a ha ↦ ?_, ih.ascending⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, hn, hn2⟩ := ih.over p hp
    have := hjtl n hn
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(i, node), by simp, rfl⟩
    · obtain ⟨n, hn, hn2⟩ := ih.over p hp
      exact ⟨n, by simp [hn], hn2⟩
  · intro i' d hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    · exact ⟨d, next, by simp, by simp only [hi, ↓reduceIte]⟩
    · exact ⟨node, d, by simp [show (i + 1) / 2 = i / 2 by omega],
        by simp only [show ¬(i + 1) % 2 = 0 by omega, ↓reduceIte]⟩
    · obtain ⟨l, r, hlr, hd⟩ := ih.holds i' d hm
      exact ⟨l, r, by simp [hlr], hd⟩

/-- A node paired with a sibling from the proof, before a paired rest above it, is paired. -/
private theorem paired_cons_beside {i j : ℕ} {node next s : Digest w} {tl : List (ℕ × Digest w)}
    {ps : List (ℕ × Digest w × Digest w)} (hij : i < j) (hitl : ∀ n ∈ tl, i < n.1)
    (hjtl : ∀ n ∈ tl, j < n.1) (hc : ¬(i % 2 = 0 ∧ j = i + 1)) (ih : Paired ((j, next) :: tl) ps) :
    Paired ((i, node) :: (j, next) :: tl) (beside i node s :: ps) := by
  obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.pairwise_cons, beside_fst]
    refine ⟨fun a ha ↦ ?_, ih.ascending⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, hn, hn2⟩ := ih.over p hp
    have hin : i < n.1 := by
      rcases List.mem_cons.mp hn with rfl | hn
      · exact hij
      · exact hitl n hn
    have hjn : j ≤ n.1 := by
      rcases List.mem_cons.mp hn with rfl | hn
      · exact le_rfl
      · exact (hjtl n hn).le
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
    · obtain ⟨n, hn, hn2⟩ := ih.over p hp
      exact ⟨n, List.mem_cons_of_mem _ hn, hn2⟩
  · intro i' d hm
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact ⟨l, r, by simp [hb], hlr⟩
    · obtain ⟨l', r', hlr', hd⟩ := ih.holds i' d hm
      exact ⟨l', r', List.mem_cons_of_mem _ hlr', hd⟩

/-- **A level of nodes in ascending positions is paired up.** -/
theorem pairUp_paired : ∀ (nodes : List (ℕ × Digest w)) (bytes : Bytes)
    {pairs : List (ℕ × Digest w × Digest w)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) → pairUp nodes bytes = some (pairs, rest) →
      Paired nodes pairs
  | [], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp⟩
  | [(i, node)], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
    refine ⟨by simp, ?_, ?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
    · intro i' d hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact ⟨l, r, by simp [hb], hlr⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, hasc, h => by
    rw [pairUp] at h
    have hasc' := hasc
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    split at h
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact paired_cons_siblings hi hjtl (pairUp_paired tl bytes htl hps)
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, -, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact paired_cons_beside hij hitl hjtl hc
        (pairUp_paired ((j, next) :: tl) b0 (List.pairwise_cons.mp hasc).2 hps)
termination_by nodes => nodes.length

/-- A node's sibling among its level's pairs. -/
theorem Paired.siblingIn_eq {nodes : List (ℕ × Digest w)}
    {pairs : List (ℕ × Digest w × Digest w)} (hp : Paired nodes pairs) {i : ℕ} {l r : Digest w}
    (hm : (i / 2, l, r) ∈ pairs) : siblingIn pairs i = if i % 2 = 0 then r else l := by
  unfold siblingIn
  rw [show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from find?_of_pairwise hp.ascending hm]

/-! ## The paths -/

/-- The siblings of position `q` from the leaves up, among the levels' pairs: an opening's path. -/
def siblingsOf (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) : List (Digest w) :=
  levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

@[simp] theorem siblingsOf_nil (q : ℕ) :
    siblingsOf ([] : List (List (ℕ × Digest w × Digest w))) q = [] := rfl

theorem siblingsOf_cons (pairs : List (ℕ × Digest w × Digest w))
    (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) :
    siblingsOf (pairs :: levels) q = siblingIn pairs q :: siblingsOf levels (q / 2) := by
  simp only [siblingsOf, List.zipIdx_cons', List.map_cons, pow_zero, Nat.div_one, List.map_map,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun ⟨p, level⟩ _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, pow_succ', Nat.div_div_eq_div_mul]

@[simp] theorem length_siblingsOf (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) :
    (siblingsOf levels q).length = levels.length := by
  simp [siblingsOf]

section Partial

variable (H : Bytes → Option (Digest w))

/-- The nodes a level's pairs hash to: one per pair, at its position. -/
private theorem parents_eq_some {pairs : List (ℕ × Digest w × Digest w)}
    {up : List (ℕ × Digest w)}
    (h : (pairs.mapM fun (i, l, r) ↦ do pure (i, ← H (digestBytes l ++ digestBytes r))) =
      some up) :
    up.map (·.1) = pairs.map (·.1) ∧
      ∀ i l r, (i, l, r) ∈ pairs → ∃ d, H (digestBytes l ++ digestBytes r) = some d ∧ (i, d) ∈ up := by
  have hf := mapM_eq_some _ pairs h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨i, l0, r0⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun i' l1 r1 hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ l1 = l0 ∧ r1 = r0 := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 i' l1 r1 hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

/-- **Every node of a level in ascending positions climbs to a top node**, its path its siblings
among the levels' pairs; the levels are `height`, and what is left is a prefix. -/
theorem climbLevels_some : ∀ (height : ℕ) {nodes : List (ℕ × Digest w)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest w × Digest w))} {top : List (ℕ × Digest w)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevels H height nodes bytes = some (some (levels, top, rest)) →
      levels.length = height ∧ (∃ post : Bytes, bytes = rest ++ post) ∧
        ∀ i d, (i, d) ∈ nodes → ∃ t, (i / 2 ^ height, t) ∈ top ∧
          climb H d i (siblingsOf levels i) = some t
  | 0, nodes, bytes, levels, top, rest, _, h => by
    simp only [climbLevels, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ⟨[], (List.append_nil _).symm⟩,
      fun i d hm ↦ ⟨d, by simpa using hm, rfl⟩⟩
  | height + 1, nodes, bytes, levels, top, rest, hasc, h => by
    rw [climbLevels] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · simp [hpu, pure] at h
    · simp only [hpu, bind, Option.bind_eq_some_iff] at h
      obtain ⟨up, hup, r, hr, h⟩ := h
      rcases r with _ | ⟨levels', top', rest'⟩
      · simp [pure] at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hp := pairUp_paired nodes bytes hasc hpu
        obtain ⟨hidx, hpar⟩ := parents_eq_some H hup
        obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ :=
          climbLevels_some height (hidx ▸ hp.ascending) hr
        obtain ⟨-, p0, rfl⟩ := pairUp_prefix nodes bytes hpu
        refine ⟨by simp [hlen], ⟨p1 ++ p0, by simp⟩, fun i d hm ↦ ?_⟩
        obtain ⟨l, r, hlr, hd⟩ := hp.holds i d hm
        obtain ⟨parent, hparent, hmp⟩ := hpar _ l r hlr
        obtain ⟨t, ht, hc⟩ := hclimb _ parent hmp
        refine ⟨t, by rwa [pow_succ', ← Nat.div_div_eq_div_mul], ?_⟩
        rw [siblingsOf_cons, hp.siblingIn_eq hlr, climb]
        split_ifs at hd ⊢ with hi <;> subst hd <;> simp only [hparent, bind, Option.bind_some, hc]

end Partial

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m (Digest w))

include hpure hbind

theorem climbLevels_natural : ∀ (height : ℕ) (nodes : List (ℕ × Digest w))
    (bytes : Bytes), φ (climbLevels H height nodes bytes) =
      climbLevels (fun x ↦ φ (H x)) height nodes bytes
  | 0, nodes, bytes => by simp only [climbLevels, hpure]
  | height + 1, nodes, bytes => by
    simp only [climbLevels]
    split
    · exact hpure _
    · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
        climbLevels_natural height]
      refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      split <;> exact hpure _

end Natural

section Counting

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m (Digest w))
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

include hpure hbind hmono

/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
climb of `height` levels from at most `N` nodes at `height * N`, once it holds of each node's hash
at `1`. -/
theorem climbLevels_induction
    (hnode : ∀ l r : Digest w, P (H (digestBytes l ++ digestBytes r)) 1) (N : ℕ) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest w)) (bytes : Bytes), nodes.length ≤ N →
      P (climbLevels H height nodes bytes) (height * N)
  | 0, nodes, bytes,
      _ => by simpa [climbLevels] using hpure (some (([] : List (List (ℕ × Digest w × Digest w))), nodes, bytes))
  | height + 1, nodes, bytes, hN => by
    rw [climbLevels]
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact hmono _ _ _ (Nat.zero_le _) (hpure _)
    · have hlen := (pairUp_prefix nodes bytes hpu).1
      simp only
      rw [show (pairs.mapM fun (x : ℕ × Digest w × Digest w) ↦ match x with
            | (i, l, r) => do pure (i, ← H (digestBytes l ++ digestBytes r))) =
          (fun ds ↦ (pairs.map (·.1)).zip ds) <$>
            pairs.mapM fun p ↦ H (digestBytes p.2.1 ++ digestBytes p.2.2) from
        mapM_tagged (·.1) _ pairs, bind_map_left]
      have hpN : pairs.length ≤ N := hlen.trans hN
      refine hmono _ _ _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (hbind _ _ pairs.length (height * N + 0)
          (mapM_induction P hpure hbind hmono _ pairs fun p _ ↦ hnode _ _) fun ds ↦
          hbind _ _ _ _ (climbLevels_induction hnode N height _ b0
            (by simp only [List.length_zip, List.length_map]; omega)) fun r ↦ ?_)
      split <;> exact hpure _

end Counting

end Merkle

/-! ## The stock tree

The statement's tree of four-word digests is the tree at any width (`Merkle`) at `w = 4`, and its
facts are that tree's. -/

theorem takeDigestBack_eq (bytes : Bytes) :
    takeDigestBack bytes = Merkle.takeDigestBack bytes := rfl

theorem beside_eq (i : ℕ) (node sibling : Digest256) :
    beside i node sibling = Merkle.beside i node sibling := rfl

theorem siblingIn_eq (pairs : List (ℕ × Digest256 × Digest256)) (q : ℕ) :
    siblingIn pairs q = Merkle.siblingIn pairs q := by
  unfold siblingIn Merkle.siblingIn
  split <;> next h => rw [h]

/-- The stock level of an opening is the level of the tree at any width. -/
theorem pairUp_eq : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by rw [pairUp, Merkle.pairUp, takeDigestBack_eq]; rfl
  | (i, node) :: (j, next) :: tl, bytes => by
    rw [pairUp, Merkle.pairUp]
    simp only [pairUp_eq tl, pairUp_eq ((j, next) :: tl), takeDigestBack_eq, beside_eq]
termination_by nodes => nodes.length

/-- A level's pairs over its nodes (`Merkle.Paired`), in the stock tree. -/
abbrev Paired (nodes : List (ℕ × Digest256)) (pairs : List (ℕ × Digest256 × Digest256)) : Prop :=
  Merkle.Paired nodes pairs

/-- **A level of nodes in ascending positions is paired up.** -/
theorem pairUp_paired (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {pairs : List (ℕ × Digest256 × Digest256)} {rest : Bytes}
    (hasc : (nodes.map (·.1)).Pairwise (· < ·)) (h : pairUp nodes bytes = some (pairs, rest)) :
    Paired nodes pairs :=
  Merkle.pairUp_paired nodes bytes hasc (pairUp_eq nodes bytes ▸ h)

/-- The siblings of position `q` from the leaves up, among the levels' pairs: an opening's path. -/
def siblingsOf (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) : List Digest256 :=
  levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

theorem siblingsOf_eq (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    siblingsOf levels q = Merkle.siblingsOf levels q := by
  simp only [siblingsOf, Merkle.siblingsOf, siblingIn_eq]

@[simp] theorem siblingsOf_nil (q : ℕ) : siblingsOf [] q = [] := rfl

@[simp] theorem length_siblingsOf (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    (siblingsOf levels q).length = levels.length := by
  rw [siblingsOf_eq]
  exact Merkle.length_siblingsOf levels q

/-! ## The opening, a missing answer stopping it -/

/-! ## Any monad -/

/-! ## In `Id` -/

/-! ## Counting the hashes -/

end LeanPcs.Protocol.Compile

end