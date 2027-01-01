module

public import VerifierCircuit.Proof.WhirOpeningUOpenEntries
import VerifierCircuit.Proof.MerkleParse

/-! # The Merkle reader at the empty proof

At the empty proof each read of the transcript gives zero bytes. The pruned reader then reads zero rows and zero
siblings, and its paths are the paths of the labelling `emptyNode`: the hash of each node on a path, the zero digest at
each other node. Its top is not the root of the proof, which the pool does not need. The entries of an opening read
these paths, and the pool reader adds the units of the labelling (`entries_empty`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Compile
open LeanVM.Prover (sibling)

/-- The leaf of the empty proof has `width` zero words. -/
def emptyLeaf (width : ℕ) (_ : ℕ) : List K := List.replicate width 0

/-- The labels that the pruned reader computes from zero bytes at the positions `ps`: the hash of each node on a path
of `ps`, the zero digest at each other node. -/
def emptyNode (width : ℕ) (ps : List ℕ) : ℕ → ℕ → Digest256
  | 0, i => if i ∈ ps then keccak256 ((emptyLeaf width i).flatMap K.toBytes) else default
  | l + 1, i => if ∃ q ∈ ps, q / 2 ^ (l + 1) = i then
      keccak256 (digestBytes (emptyNode width ps l (2 * i)) ++ digestBytes (emptyNode width ps l (2 * i + 1)))
    else default

theorem emptyNode_leaves (width : ℕ) {ps : List ℕ} {q : ℕ} (hq : q ∈ ps) :
    emptyNode width ps 0 q = keccak256 ((emptyLeaf width q).flatMap K.toBytes) := by
  simp [emptyNode, hq]

theorem emptyNode_parents (width : ℕ) {ps : List ℕ} (k : ℕ) {q : ℕ} (hq : q ∈ ps) :
    emptyNode width ps (k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (emptyNode width ps k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (emptyNode width ps k (2 * (q / 2 ^ (k + 1)) + 1))) := by
  have on : ∃ q' ∈ ps, q' / 2 ^ (k + 1) = q / 2 ^ (k + 1) := ⟨q, hq, rfl⟩
  simp only [emptyNode, on, ↓reduceIte]

/-- Off the paths of `ps` the label is the zero digest. -/
private theorem emptyNode_off (width : ℕ) (ps : List ℕ) : ∀ (l i : ℕ), (∀ q ∈ ps, q / 2 ^ l ≠ i) →
    emptyNode width ps l i = default
  | 0, i, h => by
    have : i ∉ ps := fun hi => h i hi (by simp)
    simp [emptyNode, this]
  | l + 1, i, h => by
    have off : ¬∃ q ∈ ps, q / 2 ^ (l + 1) = i := fun ⟨q, hq, e⟩ => h q hq e
    simp only [emptyNode, off, ↓reduceIte]

private theorem wordBytes_zero : ∀ x ∈ wordBytes 0, x = 0 := by decide

private theorem digestBytes_default : ∀ x ∈ digestBytes (default : Digest256), x = 0 := by decide

/-- The pruned bytes of the empty labelling are zero bytes. -/
theorem prunedBytes_empty (width height : ℕ) (ps : List ℕ) :
    ∀ x ∈ prunedBytes (emptyNode width ps) (emptyLeaf width) height ps, x = 0 := by
  have rows : ∀ tok ∈ leafRows (emptyLeaf width) row (distinctPositions ps), ∀ x ∈ tok, x = 0 := by
    intro tok htok x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp htok
    obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
    rw [emptyLeaf, List.drop_replicate] at hk
    rw [List.eq_of_mem_replicate hk] at hx
    exact wordBytes_zero x hx
  have siblings : ∀ (h l : ℕ) (is : List ℕ), (∀ i, i ∈ is ↔ ∃ q ∈ ps, q / 2 ^ l = i) →
      ∀ tok ∈ prunedSiblings (emptyNode width ps) l h is, ∀ x ∈ tok, x = 0 := by
    intro h
    induction h with
    | zero => simp [prunedSiblings]
    | succ h ih =>
      intro l is members tok htok x hx
      rcases List.mem_append.mp htok with level | above
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp level
        obtain ⟨-, off⟩ := List.mem_filter.mp hi
        have absent : sibling i ∉ is := by simpa using off
        rw [emptyNode_off width ps l (sibling i) fun q hq e => absent ((members _).mpr ⟨q, hq, e⟩)] at hx
        exact digestBytes_default x hx
      · refine ih (l + 1) (parentsOf is) (fun p => ?_) tok above x hx
        rw [mem_parentsOf]
        constructor
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨q, hq, rfl⟩ := (members i).mp hi
          exact ⟨q, hq, by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q / 2 ^ l, (members _).mpr ⟨q, hq, rfl⟩, by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]⟩
  intro x hx
  obtain ⟨tok, htok, hx⟩ := List.mem_flatten.mp hx
  rcases List.mem_append.mp (List.mem_reverse.mp htok) with row | sib
  · exact rows tok row x hx
  · exact siblings height 0 _ (fun i => by simp [mem_distinctPositions]) tok sib x hx

/-- At a cursor with no byte the reader reads zero bytes. Where the stock reader accepts the zero bytes that it
consumes, the reader returns its openings and leaves a cursor with no byte. -/
theorem readPaths_short {s : Builder} {t : Transcript} (sorted : List ℕ) (height leaf : ℕ)
    (hsorted : sorted.Pairwise (· ≤ ·)) (proof : t.cursor.proof = []) {root : Digest256} {back : Bytes}
    {openings : List LeanVM.Protocol.Compile.Opening} (zeros : ∀ x ∈ back, x = 0)
    (hopen : Id.run (openWith (m := Id) keccakF1600 root height leaf sorted back) = some (openings, [])) :
    ∃ c : Cursor, c.proof = [] ∧
      ((Merkle.readPaths sorted height leaf).run t).run s = some ((openings, { t with cursor := c }), s) := by
  have hD : distinctPositions sorted = sorted.eraseDups :=
    List.mergeSort_of_pairwise ((hsorted.sublist (eraseDups_sublist sorted)).imp decide_eq_true)
  have hasc : sorted.eraseDups.Pairwise (· < ·) := hD ▸ distinctPositions_pairwise sorted
  unfold openWith at hopen
  dsimp only [Id.run, bind] at hopen
  split at hopen
  · cases hopen
  next leaves mid hl =>
  rw [List.mapM_pure] at hopen
  split at hopen
  · cases hopen
  next levels top tail hc =>
  split at hopen
  swap
  · cases hopen
  cases hopen
  obtain ⟨hidx, p1, hmid, hl1, hr1⟩ := readLeaves_reads leaf _ _ _
    (show readLeaves leaf sorted.eraseDups [] back = some (leaves, mid) from hD ▸ hl)
  have hnodes : List.map (fun x : ℕ × Digest256 => x.1)
      (List.map (fun x => (x.1, merkleLeafDigestWith (m := Id) keccakF1600 x.2)) leaves) =
      sorted.eraseDups := by
    simp [List.map_map, Function.comp_def, hidx]
  obtain ⟨_, rfl, hl2, hr2⟩ := climbLevels_reads height _ _
    (show List.Pairwise (· < ·) (List.map (fun x : ℕ × Digest256 => x.1)
      (List.map (fun x => (x.1, merkleLeafDigestWith (m := Id) keccakF1600 x.2)) leaves)) from
      hnodes ▸ hasc) hc
  change mid.length =
    siblingBytes height (List.map (fun x : ℕ × Digest256 => x.1) (List.map _ leaves)) at hl2
  rw [hnodes] at hl2
  obtain rfl : back = mid ++ p1 := by simpa using hmid
  let c := (t.cursor.read .back (mid ++ p1).length).2
  have hc' : c.proof = [] := by
    simp only [c, Cursor.read, Side.take, takeBytesBack, proof, List.length_nil]
    split <;> simp_all
  refine ⟨c, hc', ?_⟩
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_siblingBytes, List.length_range']
  have hread : (Transcript.read .back (8 * row * sorted.eraseDups.length +
      siblingBytes height sorted.eraseDups)).run t = pure (mid ++ p1, { t with cursor := c }) := by
    rw [← hl1, ← hl2, Nat.add_comm, ← List.length_append]
    have bytes : (t.cursor.read .back (mid ++ p1).length).1 = mid ++ p1 := by
      rw [List.eq_replicate_iff.mpr ⟨rfl, zeros⟩]
      simp only [Cursor.read, Side.take, takeBytesBack, proof, List.length_nil]
      split <;> simp_all
    have e : (Transcript.read .back (mid ++ p1).length).run t =
        pure ((t.cursor.read .back (mid ++ p1).length).1, { t with cursor := c }) := rfl
    rw [e, bytes]
  have h2 : (climbLevels (m := Id) keccakF1600 height (leaves.toArray.toList.map fun x =>
      (x.1, (merkleLeafDigestWith (m := Id) keccakF1600 x.2).run)) mid).run =
      some (levels, top, []) := by
    rw [List.toList_toArray]
    exact hr2 []
  rw [StateT.run_bind, hread, pure_bind,
    forIn_rows ?_ sorted.eraseDups #[] (mid ++ p1) (hr1 mid), pure_bind]
  rotate_left
  · intro q st ws tail h
    rw [h]
  simp only [h2, List.isEmpty_nil, guard_true, pure_bind]
  refine run_mapM _ _ fun q hq => ?_
  obtain ⟨x, hx⟩ : ∃ x, leaves.find? (fun x => decide (x.1 = q)) = some x := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp
      (show q ∈ leaves.map (·.1) by simpa [hidx, List.mem_eraseDups] using hq)
    exact ⟨y, hy, by simp⟩
  rw [show leaves.find? (fun x => x.1 == q) = some x from hx, hx]
  rfl

/-- The tree of the zero labelling at the positions `xs`, with its top as root. -/
def emptyTree (number height width : ℕ) (xs : List ℕ) : HashPool.Tree :=
  ⟨number, emptyNode width xs height 0, height, xs, emptyLeaf width⟩

/-- At the empty proof, where the transcript reads, the entries read the zero leaves at the values `xs` of the query
slots, keep the builder and add the units of the zero labelling to the pool. -/
theorem entries_empty {s : Builder} {t : Transcript} (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (queries : List Val) (row : ℕ) (xs : List ℕ) (reads : t.reads = true) (proof : t.cursor.proof = [])
    (few : tree.number < 2 ^ 31) (deep : tree.height.value ≤ 64)
    (lanes : queries.map (fun v => (eval (hints s) v).c0.lane.toNat) = xs)
    (below : ∀ q ∈ xs, q < 2 ^ tree.height.value) :
    ∃ (es : List Universal.Merkle.Entry) (nodes : List Universal.Merkle.Node) (c : Cursor), c.proof = [] ∧
      ((Universal.Merkle.entries pool tree queries row).run t).run s =
        some (((es, { pool with nodes := pool.nodes ++ nodes.toArray }), { t with cursor := c }), s) ∧
      HonestEntries xs (fun q => ⟨q, emptyLeaf row q, pathAt (emptyNode row xs) tree.height.value q⟩) es ∧
      (nodes.map HashPool.nodeModel).Perm
        (HashPool.treeNodes (emptyTree tree.number tree.height.value row xs) (emptyNode row xs)) := by
  have sorted := sort_zipIdx (xs := xs)
    (order := xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) rfl
  have hmem : ∀ q, q ∈ (xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1) ↔
      q ∈ xs := fun q => sorted.2.mem_iff
  have accepted := openWith_pruned (emptyNode leafWords xs) (emptyLeaf leafWords)
    (emptyNode leafWords xs tree.height.value 0) tree.height.value leafWords _ []
    (fun _ _ => ⟨List.replicate row 0, by simp, by
      rw [emptyLeaf, ← List.replicate_add, Nat.sub_add_cancel fits]⟩)
    (fun q hq => emptyNode_leaves leafWords ((hmem q).mp hq))
    (fun k _ q hq => emptyNode_parents leafWords k ((hmem q).mp hq))
    (fun q hq => by rw [Nat.div_eq_of_lt (below q ((hmem q).mp hq))])
  have zeros := prunedBytes_members (emptyNode leafWords xs) (emptyLeaf leafWords) tree.height.value hmem ▸
    prunedBytes_empty leafWords tree.height.value xs
  obtain ⟨c, hc, paths⟩ := readPaths_short (s := s) _ tree.height.value leafWords sorted.1 proof zeros
    (by rw [List.nil_append] at accepted; exact accepted)
  have pathsU : ((Universal.Merkle.readPaths ((xs.zipIdx.mergeSort fun a b =>
      a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1)) tree.height.value row).run t).run s =
      some ((((xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1)).map fun q =>
        ⟨q, emptyLeaf leafWords q, pathAt (emptyNode leafWords xs) tree.height.value q⟩,
          { t with cursor := c }), s) := by
    unfold Universal.Merkle.readPaths
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    have on : (!t.reads) = false := by simp [reads]
    simp only [on, Bool.false_eq_true, ↓reduceIte]
    exact paths
  obtain ⟨nodes, hread, hnodes⟩ := HashPool.read_honest pool (emptyTree tree.number tree.height.value leafWords xs)
    (emptyNode leafWords xs) hmem few deep
    (fun q hq => (below q hq).trans_le (Nat.pow_le_pow_right (by decide) deep))
    (fun q hq => emptyNode_leaves leafWords hq) (fun k _ q hq => emptyNode_parents leafWords k hq)
  refine ⟨_, nodes, c, hc, ?_, honestEntries xs _ fun _ => rfl, hnodes⟩
  unfold Universal.Merkle.entries
  rw [run_bind_of (lanes_run t s queries), lanes]
  dsimp only
  rw [run_bind_of pathsU]
  simp only [emptyTree] at hread
  rw [hread]
  rfl

end VerifierCircuit.Proof
