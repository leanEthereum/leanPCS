module

public import VerifierCircuit.Proof.ComposeSerializeU
public import VerifierCircuit.Proof.MerkleLabels
public import VerifierCircuit.Proof.PoolChain
public import Spec.VerifierCircuit.Universal.SerializePool

/-! # The serializer of a circuit with a pool of Merkle openings

`rawTokensPool` gives the tokens of `PoolEncoding.tokens` at raw words. They are the tokens of the front words
(`rawTokensU`), then the back tokens of each opening of the pool (`rawTreeTokens`). Cells that read as `w` serialize
the tokens of `rawTokensPool` at `w` (`serializePool_raw`), and the honest witness serializes them at the hints
(`serializePool_honest`).

An opening of a tree that the class does not have gives no token (`rawTreeTokens_inactive`). The back tokens of an
opening of the class are the pruned opening of a tree of the value model (`rawTreeTokens_pruned`). The tree reads each
leaf from the first entry of its index (`firstLeaf`), and `labels` reads the nodes from the units of the pool
(`poolNodes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (PoolEncoding)
open LeanVM.Protocol.Compile (distinctPositions distinctPositions_pairwise mem_distinctPositions parentsOf leafRows)
open LeanVM.Prover (sibling)

/-- The words that the serializer reads in one opening of the pool. These are the cells of its activity bit, of the
entries after entry 0 of its two one-hots, of its query slots and of the selectors of its entries, and the index and
the leaf words of each entry. -/
def TreeWords (o : Universal.Merkle.OpeningCells) (P : Spec.VerifierCircuit.Word → Prop) : Prop :=
  (∀ v ∈ o.tree.active :: o.tree.height.entries.drop 1 ++ o.rowWords.entries.drop 1 ++ o.queries ++
      o.entries.map (·.2.2),
    ∀ c ∈ v.cells, ∀ i ∈ c.toList, P i) ∧
  ∀ x ∈ o.entries, P x.1 ∧ ∀ i ∈ x.2.1, P i

/-- The words that the serializer reads in one unit of the pool, which are the digests of its children and the words
of its place. -/
def UnitWords (u : Universal.Merkle.UnitCells) (P : Spec.VerifierCircuit.Word → Prop) : Prop :=
  (∀ d ∈ u.children.toList, ∀ i ∈ d.toList, P i) ∧ P u.index ∧ P u.level

/-- The words that the serializer of a pool encoding reads. -/
def EncodingWordsPool (e : PoolEncoding) (P : Spec.VerifierCircuit.Word → Prop) : Prop :=
  EncodingWordsU e.toFront P ∧ (∀ o ∈ e.pool.openings, TreeWords o P) ∧ ∀ u ∈ e.pool.units, UnitWords u P

/-- `EncodingWordsPool` of `P` gives it for each weaker `Q`. -/
theorem EncodingWordsPool.imp {e : PoolEncoding} {P Q : Spec.VerifierCircuit.Word → Prop} (h : EncodingWordsPool e P)
    (f : ∀ i, P i → Q i) : EncodingWordsPool e Q :=
  ⟨h.1.imp f, fun o ho => ⟨fun v hv c hc i hi => f _ ((h.2.1 o ho).1 v hv c hc i hi),
      fun x hx => ⟨f _ ((h.2.1 o ho).2 x hx).1, fun i hi => f _ (((h.2.1 o ho).2 x hx).2 i hi)⟩⟩,
    fun u hu => ⟨fun d hd i hi => f _ ((h.2.2 u hu).1 d hd i hi), f _ (h.2.2 u hu).2.1, f _ (h.2.2 u hu).2.2⟩⟩

/-- The value of a one-hot at raw words, as `PoolEncoding.oneHot` reads it from the entries after entry 0. -/
def oneHotAt (w : Spec.VerifierCircuit.Word → UInt64) (o : OneHot) : Option ℕ :=
  some (o.low + (((o.entries.drop 1).map (eval w)).findIdx? (· = 1)).elim 0 (· + 1))

/-- The positions of an opening at raw words, the values of its query slots. -/
def positionsAt (w : Spec.VerifierCircuit.Word → UInt64) (o : Universal.Merkle.OpeningCells) : List ℕ :=
  o.queries.map fun query => (eval w query).c0.lane.toNat

/-- The leaf of position `q` at raw words, which is the words of the first entry of index `q` whose `repeat` reads
zero. -/
def firstLeaf (w : Spec.VerifierCircuit.Word → UInt64) (o : Universal.Merkle.OpeningCells) (q : ℕ) : List K :=
  match o.entries.find? fun x => (w x.1).toNat = q ∧ eval w x.2.2 = 0 with
  | some x => x.2.1.map (K.ofLane ∘ w)
  | none => []

/-- The tree of the value model that an opening serves at raw words, with the height `height`. -/
def openingTree (w : Spec.VerifierCircuit.Word → UInt64) (o : Universal.Merkle.OpeningCells)
    (height : ℕ) : HashPool.Tree :=
  ⟨o.tree.number, o.tree.root.map w, height, positionsAt w o,
    fun q => (firstLeaf w o q).take ((oneHotAt w o.rowWords).getD 0)⟩

/-- The node of the value model that a unit holds at raw words. -/
def unitNode (w : Spec.VerifierCircuit.Word → UInt64) (u : Universal.Merkle.UnitCells) : HashPool.Node K K :=
  ⟨K.ofLane (w u.level), K.ofLane (w u.index), u.children[0].map w, u.children[1].map w⟩

/-- The units of the pool at raw words, as the nodes of the value model. -/
def poolNodes (pool : Universal.Merkle.Pool) (w : Spec.VerifierCircuit.Word → UInt64) : List (HashPool.Node K K) :=
  pool.units.toList.map (unitNode w)

/-- The back tokens of one opening at raw words, as `PoolEncoding.treeTokens` reads them. -/
def rawTreeTokens (pool : Universal.Merkle.Pool) (w : Spec.VerifierCircuit.Word → UInt64)
    (o : Universal.Merkle.OpeningCells) :
    Option (List Token) := do
  if eval w o.tree.active ≠ 1 then return []
  let height ← oneHotAt w o.tree.height
  let row ← oneHotAt w o.rowWords
  let positions := o.queries.map fun query => (eval w query).c0.lane.toNat
  let entries := o.entries.map fun (index, words, sel) => ((w index).toNat, words.map w, eval w sel)
  let units := pool.units.toList.map fun u => (u.children.map (·.map w), w u.index, w u.level)
  let node := fun (k i : Nat) => do
    let level ← Universal.Merkle.level o.tree.number (height - (k + 1))
    let (children, _) ← units.find? fun (_, index, l) => index = (K.ofBits (i / 2)).lane ∧ l = level.lane
    return if i % 2 = 0 then children[0] else children[1]
  let paths ← (positions.eraseDups.mergeSort (· ≤ ·)).mapM fun q => do
    let (_, words, _) ← entries.find? fun (index, _, sel) => index = q ∧ sel = 0
    let siblings ← (List.range height).mapM fun l => node l (sibling (q / 2 ^ l))
    return (⟨q, (words.take row).flatMap wordBytes, siblings⟩ : Path)
  openingTokens paths

/-- The facts of a witness that the serializer of an active opening needs. The one-hots read `height` and `row`, the
tree number and the height fit the level words, each position has a first entry, and the pool has a unit at each node
of the path of each position. -/
structure TreeReads (pool : Universal.Merkle.Pool) (w : Spec.VerifierCircuit.Word → UInt64)
    (o : Universal.Merkle.OpeningCells)
    (height row : ℕ) : Prop where
  active : eval w o.tree.active = 1
  heightAt : oneHotAt w o.tree.height = some height
  rowAt : oneHotAt w o.rowWords = some row
  number : o.tree.number < 2 ^ 31
  deep : height ≤ 64
  firsts : ∀ q ∈ positionsAt w o, ∃ x ∈ o.entries, (w x.1).toNat = q ∧ eval w x.2.2 = 0
  length : ∀ q ∈ positionsAt w o, ((openingTree w o height).leafAt q).length = row
  nodes : ∀ q ∈ positionsAt w o, ∀ d < height, ∃ n ∈ poolNodes pool w,
    n.place = (HashPool.Encoding.field.level o.tree.number d, HashPool.Encoding.field.index (q / 2 ^ (height - d)))

private theorem vector_reads {α β : Type} {n : ℕ} {f : α → Option β} {g : α → β} (v : Vector α n)
    (h : ∀ x ∈ v.toList, f x = some (g x)) : v.mapM f = some (v.map g) := by
  have lift : Array.toList <$> (Vector.toArray <$> v.mapM f) = v.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  rw [mapM_reads _ h] at lift
  cases hv : v.mapM f with
  | none => simp [hv] at lift
  | some y =>
    simp only [hv] at lift
    exact congrArg some (Vector.toList_inj.mp (by rw [Vector.toList_map]; exact Option.some.inj lift))

private theorem eraseDups_of_lt : ∀ {l : List ℕ}, l.Pairwise (· < ·) → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.eraseDups_cons, List.filter_eq_self.mpr fun b hb => by
      have := (List.pairwise_cons.mp h).1 b hb; simp; omega, eraseDups_of_lt (List.pairwise_cons.mp h).2]

private theorem prunedSiblings_nil (node : ℕ → ℕ → Digest256) : ∀ l h, prunedSiblings node l h [] = []
  | _, 0 => rfl
  | l, h + 1 => by simp [prunedSiblings, levelSiblings, parentsOf, prunedSiblings_nil node (l + 1) h]

private theorem sibling_half (q l : ℕ) : sibling (q / 2 ^ l) / 2 = q / 2 ^ (l + 1) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  generalize q / 2 ^ l = i
  unfold sibling
  split <;> omega

private theorem labels_of_find {nodes : List (HashPool.Node K K)} {t : HashPool.Tree} {k i : ℕ}
    {n : HashPool.Node K K} (hk : k < t.height)
    (found : nodes.find? (fun n => n.level = HashPool.Encoding.field.level t.number (t.height - (k + 1)) ∧
      n.index = HashPool.Encoding.field.index (i / 2)) = some n) :
    HashPool.labels .field nodes t k i = if i % 2 = 0 then n.left else n.right := by
  unfold HashPool.labels
  simp only [hk, ↓reduceIte]
  rw [found]

private theorem ofLane_eq {a : UInt64} {b : K} : K.ofLane a = b ↔ a = b.lane := by
  cases b; simp

/-- An opening of a tree that the class does not have gives no token. -/
theorem rawTreeTokens_inactive (pool : Universal.Merkle.Pool) (w : Spec.VerifierCircuit.Word → UInt64)
    (o : Universal.Merkle.OpeningCells)
    (inactive : eval w o.tree.active ≠ 1) : rawTreeTokens pool w o = some [] := by
  simp [rawTreeTokens, inactive]

/-- The back tokens of an active opening are the pruned opening of its tree, with the nodes that the units of the
pool give and the leaves of the first entries. -/
theorem rawTreeTokens_pruned {pool : Universal.Merkle.Pool} {w : Spec.VerifierCircuit.Word → UInt64}
    {o : Universal.Merkle.OpeningCells}
    {height row : ℕ} (reads : TreeReads pool w o height row) :
    rawTreeTokens pool w o = some ((prunedTokens (HashPool.labels .field (poolNodes pool w) (openingTree w o height))
      (openingTree w o height).leafAt height (positionsAt w o)).map (Token.mk .back)) := by
  obtain ⟨active, heightAt, rowAt, number, deep, firsts, _, nodes⟩ := reads
  unfold rawTreeTokens
  simp only [active, heightAt, rowAt, ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  set label := HashPool.labels .field (poolNodes pool w) (openingTree w o height) with hlabel
  rw [show ((o.queries.map fun query => (eval w query).c0.lane.toNat).eraseDups.mergeSort
    fun x1 x2 => decide (x1 ≤ x2)) = distinctPositions (positionsAt w o) from rfl]
  rw [mapM_reads (g := fun q => (⟨q, ((firstLeaf w o q).take row).flatMap K.toBytes,
    pathAt label height q⟩ : Path)) _ (fun q hq => ?_)]
  · rw [Option.bind_some]
    rcases hd : distinctPositions (positionsAt w o) with _ | ⟨a, rest⟩
    · simp [prunedTokens, leafRows, hd, prunedSiblings_nil, openingTokens]
    · rw [← hd]
      refine openingTokens_pruned label (openingTree w o height).leafAt height _ _ (by simp [hd]) ?_ ?_ ?_
      · intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        rfl
      · intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        simp only [openingTree, rowAt, Option.getD_some]
      · simp only [List.map_map, Function.comp_def, List.map_id']
        exact eraseDups_of_lt (distinctPositions_pairwise _)
  · have hq' := mem_distinctPositions.mp hq
    obtain ⟨x, hx, hxq, hx0⟩ := firsts q hq'
    obtain ⟨y, hy⟩ : ∃ y, o.entries.find? (fun x => decide ((w x.1).toNat = q ∧ eval w x.2.2 = 0)) = some y :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx, by simp [hxq, hx0]⟩)
    have leaf : firstLeaf w o q = y.2.1.map (K.ofLane ∘ w) := by unfold firstLeaf; rw [hy]
    simp only [List.find?_map, Function.comp_def, hy, Option.map_some, Option.bind_some]
    rw [mapM_reads (g := fun l => label l (sibling (q / 2 ^ l))) _ (fun l hl => ?_)]
    · simp [leaf, pathAt, ← List.map_take, List.flatMap_map, K.toBytes, Function.comp_def]
    have hl' := List.mem_range.mp hl
    rw [show Universal.Merkle.level o.tree.number (height - (l + 1)) =
        some (HashPool.Encoding.field.level o.tree.number (height - (l + 1))) by
      simp [Universal.Merkle.level, HashPool.Encoding.field, show o.tree.number < 2147483648 from number,
        show height - (l + 1) < 64 by omega],
      Option.bind_some]
    obtain ⟨n, hn, hplace⟩ := nodes q hq' (height - (l + 1)) (by omega)
    rw [show height - (height - (l + 1)) = l + 1 by omega, ← sibling_half] at hplace
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
    obtain ⟨v, hv⟩ : ∃ v, pool.units.toList.find? (fun x => decide
        ((unitNode w x).level = HashPool.Encoding.field.level o.tree.number (height - (l + 1)) ∧
          (unitNode w x).index = HashPool.Encoding.field.index (sibling (q / 2 ^ l) / 2))) = some v :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨u, hu, by simpa [HashPool.Node.place] using hplace⟩)
    have spec : pool.units.toList.find? (fun x => decide (w x.index = (K.ofBits (sibling (q / 2 ^ l) / 2)).lane ∧
        w x.level = (HashPool.Encoding.field.level o.tree.number (height - (l + 1))).lane)) = some v := by
      rw [← hv]
      congr 1
      funext x
      simp only [unitNode, ofLane_eq]
      exact decide_eq_decide.mpr and_comm
    have model : (poolNodes pool w).find? (fun n => decide
        (n.level = HashPool.Encoding.field.level o.tree.number (height - (l + 1)) ∧
          n.index = HashPool.Encoding.field.index (sibling (q / 2 ^ l) / 2))) =
        some (unitNode w v) := by
      rw [poolNodes, List.find?_map, Function.comp_def, hv, Option.map_some]
    rw [spec, hlabel, labels_of_find (t := openingTree w o height) hl' model]
    simp [unitNode, Vector.getElem_map]

/-- Cells that read as `w` give the back tokens of `rawTreeTokens`. -/
theorem treeTokens_raw (e : PoolEncoding) (cells : Array UInt64) (w : Spec.VerifierCircuit.Word → UInt64)
    (o : Universal.Merkle.OpeningCells) (tree : TreeWords o (fun i => e.read cells i = some (w i)))
    (units : ∀ u ∈ e.pool.units, UnitWords u (fun i => e.read cells i = some (w i))) :
    e.treeTokens cells o = rawTreeTokens e.pool w o := by
  obtain ⟨vals, entries⟩ := tree
  have value (v : Val) (hv : v ∈ o.tree.active :: o.tree.height.entries.drop 1 ++ o.rowWords.entries.drop 1 ++
      o.queries ++ o.entries.map (·.2.2)) : e.value cells v = some (eval w v) :=
    encodingValue_reads e.toFront cells w v (vals v hv)
  have oneHot (h : OneHot) (hh : ∀ v ∈ h.entries.drop 1, e.value cells v = some (eval w v)) :
      e.oneHot cells h = oneHotAt w h := by
    simp only [PoolEncoding.oneHot, oneHotAt, mapM_reads _ hh, Option.bind_eq_bind, Option.bind_some]; rfl
  unfold PoolEncoding.treeTokens rawTreeTokens
  dsimp only
  rw [value o.tree.active (by simp),
    oneHot o.tree.height (fun v hv => value v (by simp only [List.mem_cons, List.mem_append]; tauto)),
    oneHot o.rowWords (fun v hv => value v (by simp only [List.mem_cons, List.mem_append]; tauto)),
    mapM_reads (g := fun query => (eval w query).c0.lane.toNat) o.queries (fun q hq => ?_),
    mapM_reads (g := fun x => ((w x.1).toNat, x.2.1.map w, eval w x.2.2)) o.entries (fun x hx => ?_),
    mapM_reads (g := fun u => (u.children.map (·.map w), w u.index, w u.level)) e.pool.units.toList
      (fun u hu => ?_)]
  · simp only [Option.bind_eq_bind, Option.bind_some]
  · obtain ⟨children, index, level⟩ := units u (Array.mem_toList_iff.mp hu)
    simp [index, level, vector_reads u.children (g := (·.map w)) fun d hd => vector_reads d (children d hd)]
  · obtain ⟨index, words⟩ := entries x hx
    simp [index, mapM_reads x.2.1 words, value x.2.2 (List.mem_append_right _ (List.mem_map_of_mem hx))]
  · simp [value q (by simp [hq])]

/-- The back tokens of the pool at raw words, one list for each opening. -/
def rawPoolTokens (pool : Universal.Merkle.Pool) (w : Spec.VerifierCircuit.Word → UInt64) :
    Option (List (List Token)) :=
  pool.openings.toList.mapM (rawTreeTokens pool w)

/-- The tokens of a pool encoding at raw words. The tokens of `rawTokensU` come first, then the back tokens of the
pool. -/
def rawTokensPool (e : PoolEncoding) (w : Spec.VerifierCircuit.Word → UInt64) : Option (List Token) := do
  let back ← rawPoolTokens e.pool w
  return (← rawTokensU e.toFront w) ++ back.flatten

/-- The proof bytes of the raw tokens are the bytes of the active front words, then the bytes of the back tokens of
the front and of the pool. -/
theorem rawTokensPool_bytes {e : PoolEncoding} {w : Spec.VerifierCircuit.Word → UInt64} {back trees : List (List Token)}
    (front : backTokens e.toFront (some ∘ w) = some back) (pool : rawPoolTokens e.pool w = some trees) :
    ∃ ts, rawTokensPool e w = some ts ∧ serializeTokens ts =
      frontBytes w (activeWords w e.units.toList 0 e.front.toList) ++ serializeTokens (back.flatten ++ trees.flatten) :=
  ⟨_, by rw [rawTokensPool, pool, rawTokensU, front]; rfl, rfl⟩

/-- The bytes of the back tokens of a pruned opening are its pruned bytes. -/
theorem serializeTokens_pruned (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (height : ℕ)
    (positions : List ℕ) : serializeTokens ((prunedTokens node leafAt height positions).map (Token.mk .back)) =
      prunedBytes node leafAt height positions := by
  rw [prunedBytes]
  generalize prunedTokens node leafAt height positions = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton, ← ih]
    rfl

private theorem filterMapM_reads {α β : Type} {f : α → Option (Option β)} {g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.filterMapM f = some (xs.filterMap g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filterMapM_cons, h a (by simp)]
    cases ga : g a <;> simp [ih (fun x hx => h x (.tail _ hx)), ga]

private theorem skipped_all (w : Spec.VerifierCircuit.Word → UInt64) (units : List (Nat × Nat × Val)) (j : Nat) :
    ((units.filterMap fun x => if eval w x.2.2 = 1 then none else some (x.1, x.2.1)).all
      fun y => decide (j < y.1 ∨ y.2 ≤ j)) = activeAt w units j := by
  induction units with
  | nil => rfl
  | cons x units ih =>
    by_cases hx : eval w x.2.2 = 1 <;>
      simp only [List.filterMap_cons, hx, ↓reduceIte, List.all_cons, ih] <;> simp [activeAt, hx]

/-- Cells that read as `w` give the tokens of `rawTokensU`. -/
theorem tokensU_raw (e : Universal.Encoding) (cells : Array UInt64) (w : Spec.VerifierCircuit.Word → UInt64)
    (eq : EncodingWordsU e (fun i => e.read cells i = some (w i))) : e.tokens cells = rawTokensU e w := by
  obtain ⟨⟨front, words, _⟩, units⟩ := eq
  have skipped := filterMapM_reads (f := fun x : Nat × Nat × Val => do
      let v ← e.value cells x.2.2; pure (if v = 1 then none else some (x.1, x.2.1)))
    (g := fun x => if eval w x.2.2 = 1 then none else some (x.1, x.2.1)) e.units.toList
    (fun x hx => by simp [encodingValue_reads e cells w x.2.2 (units x (Array.mem_toList_iff.mp hx))])
  have kept := List.filter_congr (l := e.front.toList.zipIdx) (fun y _ => skipped_all w e.units.toList y.2)
  have reads := mapM_reads (f := fun y : Spec.VerifierCircuit.Word × Nat => e.read cells y.1) (g := fun y => w y.1)
    (e.front.toList.zipIdx.filter fun y => activeAt w e.units.toList y.2) (fun y hy => by
      obtain ⟨_, bound, entry⟩ := List.mem_zipIdx (List.mem_filter.mp hy).1
      rw [entry]
      exact front _ (Array.mem_toList_iff.mp (List.getElem_mem _)))
  simp only [Universal.Encoding.tokens]
  rw [skipped, show (e.openings.toList.mapM fun o => do openingTokens (← o.pathsAt (e.read cells))) =
    backTokens e (e.read cells) from rfl, (backReads e).congr (g := some ∘ w) words]
  simp only [Option.bind_eq_bind, Option.bind_some, kept, reads, rawTokensU]
  cases backTokens e (some ∘ w) <;> simp [activeWords, frontBytes, List.flatMap_map, Function.comp_def]

/-- Cells that read as `w` serialize the tokens of `rawTokensPool` and the bytecode claim. -/
theorem serializePool_raw (e : PoolEncoding) (cells : Array UInt64) (w : Spec.VerifierCircuit.Word → UInt64)
    (eq : EncodingWordsPool e (fun i => e.read cells i = some (w i))) :
    e.serialize cells = (rawTokensPool e w).map (fun ts => (serializeTokens ts, rawClaim e.toEncoding w)) := by
  obtain ⟨front, trees, units⟩ := eq
  have back : e.pool.openings.toList.mapM (e.treeTokens cells) = rawPoolTokens e.pool w :=
    mapM_congr _ fun o ho => treeTokens_raw e cells w o (trees o (Array.mem_toList_iff.mp ho)) units
  simp only [PoolEncoding.serialize, PoolEncoding.tokens, back, tokensU_raw e.toFront cells w front,
    bytecodeClaim_reads e.toEncoding cells w front.1.2.2, rawTokensPool]
  cases rawPoolTokens e.pool w <;> cases rawTokensU e.toFront w <;> rfl

/-- The honest witness serializes the tokens of `rawTokensPool` at the hints. -/
theorem serializePool_honest {b : Builder} (r : FinishReady b) (honest : Holds (hints b) b)
    (e : PoolEncoding) (wires : e.wires = b.finishWithWires.wires)
    (covered : EncodingWordsPool e (fun i => i < b.parent.size ∧ Addressable b i)) :
    e.serialize b.finishWithWires.witness =
      (rawTokensPool e (hints b)).map (fun ts => (serializeTokens ts, rawClaim e.toEncoding (hints b))) := by
  apply serializePool_raw
  exact covered.imp fun i hi => finish_descriptor r honest e.toEncoding wires i hi.1 hi.2

end VerifierCircuit.Proof
