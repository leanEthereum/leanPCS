module

public import VerifierCircuit.Proof.WhirLevelUForward
public import VerifierCircuit.Proof.LeafClaimsOpen

/-! # The entries of an honest Merkle opening of a WHIR level

The universal reader of the entries (`Universal.Merkle.entries`) reads the stock opening of a tree at the sorted query
values (`readPaths_stock`), and the pool reader adds the units of the stock paths (`HashPool.read_honest`). The entries
then have the hypotheses of the honest opening, and an entry that does not repeat has a larger index than each entry
before it (`HonestEntries`, `honestEntries`, `entries_active`). Where the transcript does not read, the
paths are zero rows with no sibling, and the reader adds no unit (`entries_inactive`). The opening folds only leaves of
its entries (`opening_fold_congr`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (distinctPositions distinctPositions_pairwise mem_distinctPositions)

private theorem foldlM_congr_mem {α β : Type} {m : Type → Type} [Monad m] {f g : β → α → m β} :
    ∀ (l : List α) (init : β), (∀ b, ∀ x ∈ l, f b x = g b x) → l.foldlM f init = l.foldlM g init
  | [], _, _ => rfl
  | x :: l, init, h => by
    rw [List.foldlM_cons, List.foldlM_cons, h init x List.mem_cons_self]
    congr 1
    funext b
    exact foldlM_congr_mem l b fun b y hy => h b y (List.mem_cons_of_mem _ hy)

theorem mapM_length {α β : Type} {f : α → Build β} : ∀ {xs : List α} {s t : Builder} {ys : List β},
    (xs.mapM f).run s = some (ys, t) → ys.length = xs.length
  | [], _, _, _, hrun => by cases hrun; rfl
  | x :: xs, s, t, ys, hrun => by
    rw [List.mapM_cons, StateT.run_bind] at hrun
    obtain ⟨⟨y, u⟩, -, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    rw [StateT.run_bind] at hrun
    obtain ⟨⟨zs, v⟩, hz, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    simp [mapM_length hz]

private theorem run_bind_some {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {b : β}
    (run : (f >>= g).run s = some (b, t)) : ∃ a u, f.run s = some (a, u) ∧ (g a).run u = some (b, t) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, u⟩, hf, hg⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a, u, hf, hg⟩

/-- The words of a leaf are as many as the words of its path. -/
private theorem leaf_length (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot) (leafWords : ℕ)
    {s t : Builder} {row : List Word} (run : (Universal.Merkle.leaf path rowWords).run s = some (row, t)) :
    row.length = path.leaf.length := by
  unfold Universal.Merkle.leaf at run
  dsimp only at run
  obtain ⟨_, u₁, -, run⟩ := run_bind_some run
  obtain ⟨kept, u₂, -, run⟩ := run_bind_some run
  obtain ⟨row', u₃, hrow, run⟩ := run_bind_some run
  obtain ⟨_, u₄, -, run⟩ := run_bind_some run
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj run)
  exact (mapM_length hrow).trans (by simp)

private theorem bind_congr_of {α β : Type} {f : Build α} {g g' : α → Build β} {P : α → Prop}
    (hf : ∀ s a t, f.run s = some (a, t) → P a) (h : ∀ a, P a → g a = g' a) : f >>= g = f >>= g' := by
  funext s
  change (f >>= g).run s = (f >>= g').run s
  rw [StateT.run_bind, StateT.run_bind]
  rcases hfs : f.run s with _ | ⟨a, t⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, h a (hf s a t hfs)]

/-- The opening folds only leaves of its entries, so two folds that agree on lists of `leafWords` words give one
opening. -/
theorem opening_fold_congr {pool : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree} {queries : List Val}
    {entries : List Universal.Merkle.Entry} {rowWords : OneHot} {leafWords : ℕ} {fold fold' : List Word → Build Val}
    (hleaf : ∀ e ∈ entries, e.path.leaf.length = leafWords) (h : ∀ ws, ws.length = leafWords → fold ws = fold' ws) :
    Universal.Merkle.opening pool tree queries entries rowWords fold =
      Universal.Merkle.opening pool tree queries entries rowWords fold' := by
  unfold Universal.Merkle.opening
  dsimp only
  refine bind_congr fun _ => bind_congr fun levels => bind_congr fun d => bind_congr fun leafLevel =>
    bind_congr fun repeats => ?_
  refine congrArg (· >>= _) (foldlM_congr_mem _ _ fun b x hx => ?_)
  obtain ⟨pool, before, rows, cells⟩ := b
  obtain ⟨rep, entry⟩ := x
  dsimp only
  refine bind_congr fun index => bind_congr_of (P := fun row => row.length = leafWords) (fun s row t run => ?_)
    fun row hrow => ?_
  · rw [leaf_length _ _ _ run]
    exact hleaf entry (List.of_mem_zip hx).2
  · rw [h row hrow]

theorem run_bind_of {α β : Type} {s : Builder} {t t' : Transcript} {f : Walk α} {g : α → Walk β}
    {a : α} (h : (f.run t).run s = some ((a, t'), s)) : ((f >>= g).run t).run s = ((g a).run t').run s := by
  rw [StateT.run_bind, StateT.run_bind, h]
  rfl

/-- The universal reader reads the values of the query slots at the hints and keeps the transcript and the builder. -/
theorem lanes_run (t : Transcript) (s : Builder) : ∀ queries : List Val,
    ((queries.mapM fun query => do return (← query.value).c0.lane.toNat : Walk (List ℕ)).run t).run s =
      some ((queries.map fun v => (eval (hints s) v).c0.lane.toNat, t), s)
  | [] => rfl
  | v :: vs => by
    rw [List.mapM_cons, run_bind_of (a := (eval (hints s) v).c0.lane.toNat) rfl,
      run_bind_of (lanes_run t s vs)]
    rfl

theorem sort_zipIdx {xs : List ℕ} {order : List (ℕ × ℕ)}
    (h : order = xs.zipIdx.mergeSort fun a b => decide (a.1 < b.1) || a.1 == b.1 && decide (a.2 ≤ b.2)) :
    (order.map Prod.fst).Pairwise (· ≤ ·) ∧ (order.map Prod.fst).Perm xs := by
  have hp : order.Perm xs.zipIdx := h ▸ List.mergeSort_perm _ _
  refine ⟨?_, by simpa [List.zipIdx_map_fst] using hp.map Prod.fst⟩
  subst h
  refine List.pairwise_map.mpr ((List.pairwise_mergeSort ?_ ?_ _).imp ?_)
  · intro a b c hab hbc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    omega
  · intro a b hab
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hab
    omega

private theorem foldlM_fixed {α β : Type} {f : β → α → Option β} {a : β} :
    ∀ l : List α, (∀ x ∈ l, f a x = some a) → l.foldlM f a = some a
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldlM_cons, h x List.mem_cons_self, Option.bind_eq_bind, Option.bind_some,
      foldlM_fixed l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The reader of the pool adds no unit for paths with no sibling. -/
private theorem read_zero (p : Universal.Merkle.Pool) (tree : ℕ) (leaf : List K) (qs : List ℕ) :
    p.read tree (qs.map fun q => ⟨q, leaf, []⟩) = some p := by
  unfold Universal.Merkle.Pool.read
  rw [foldlM_fixed (qs.map fun q => (⟨q, leaf, []⟩ : LeanVM.Protocol.Compile.Opening)) ?h]
  · rfl
  · intro path hpath
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hpath
    rfl

/-- The facts of the entries of an opening at the values `values` of the query slots, where the path of each value `q`
is `f q`. -/
structure HonestEntries (values : List ℕ) (f : ℕ → LeanVM.Protocol.Compile.Opening)
    (es : List Universal.Merkle.Entry) : Prop where
  slots : (es.map (·.slot)).Perm (List.range values.length)
  first : ∀ e ∈ es.head?, e.repeat = false
  repeats : es.IsChain fun x y => y.repeat = true → y.path = x.path
  index : ∀ e ∈ es, values[e.slot]? = some e.path.leafIndex
  paths : ∀ e ∈ es, e.path = f e.path.leafIndex
  ordered : es.Pairwise fun x y => y.repeat = false → x.path.leafIndex < y.path.leafIndex

/-- Where the path of each sorted value depends on the value alone and has that value as its index, the entries of an
opening have the facts of `HonestEntries`. -/
theorem honestEntries (values : List ℕ) (f : ℕ → LeanVM.Protocol.Compile.Opening)
    (hf : ∀ q, (f q).leafIndex = q) :
    let order := values.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
    let sorted := order.map (·.1)
    let repeats := false :: (sorted.zip sorted.tail).map fun (before, index) => before == index
    HonestEntries values f
      ((order.zip (repeats.zip (sorted.map f))).map fun ((_, slot), r, path) => ⟨slot, r, path⟩) := by
  intro order sorted repeats
  let es : List Universal.Merkle.Entry :=
    (order.zip (repeats.zip (sorted.map f))).map fun ((_, slot), r, path) => ⟨slot, r, path⟩
  show HonestEntries values f es
  obtain ⟨ascending, -⟩ := sort_zipIdx (xs := values) (order := order) rfl
  have horder : order.length = values.length := by simp [order]
  have hsorted : sorted.length = values.length := by simp [sorted, horder]
  have hrepeats : values.length ≤ repeats.length := by
    rcases Nat.eq_zero_or_pos values.length with h | h
    · simp [h]
    · simp [repeats, hsorted]
      omega
  have hlen : es.length = values.length := by
    simp only [es, List.length_map, List.length_zip, horder, hsorted]
    omega
  have hget : ∀ k (hk : k < es.length), es[k] = ⟨(order[k]'(by omega)).2, repeats[k]'(by omega),
      f (sorted[k]'(by omega))⟩ := by
    intro k hk
    simp [es]
  refine ⟨?_, ?_, ?_, ?_, fun e he => ?_, List.pairwise_iff_getElem.mpr fun i j hi hj hij hr => ?_⟩
  · have slots : es.map (·.slot) = order.map (·.2) :=
      List.ext_getElem (by simp [hlen, horder]) fun k h₁ _ => by
        simp only [List.getElem_map]
        rw [hget k (by simpa using h₁)]
    rw [slots, List.range_eq_range', ← List.zipIdx_map_snd]
    exact (List.mergeSort_perm _ _).map _
  · intro e he
    have h0 : 0 < es.length := List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_of_mem_head? he⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.mem_def, Option.some.injEq] at he
    rw [← he, hget 0 h0]
    rfl
  · rw [List.isChain_iff_getElem]
    intro k hk hr
    have e₁ := hget k (by omega)
    have e₂ := hget (k + 1) hk
    rw [e₂] at hr
    rw [e₁, e₂]
    have hs : sorted[k]'(by omega) = sorted[k + 1]'(by omega) := by
      simpa [repeats, List.getElem_zip] using hr
    simp only [hs]
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [hget k hk]
    have hmem : order[k]'(by omega) ∈ values.zipIdx := (List.mergeSort_perm _ _).subset (List.getElem_mem _)
    simpa [hf, sorted] using List.mem_zipIdx_iff_getElem?.mp hmem
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [hget k hk, hf]
  rw [hget i hi, hget j hj, hf, hf]
  rw [hget j hj] at hr
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have ne : sorted[j]'(by omega) ≠ sorted[j + 1]'(by omega) := by
    simpa [repeats, List.getElem_zip] using hr
  have le : ∀ a b (ha : a < sorted.length) (hb : b < sorted.length), a ≤ b → sorted[a] ≤ sorted[b] := by
    intro a b ha hb hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp ascending a b ha hb hab
  have := le i j (by omega) (by omega) (by omega)
  have := le j (j + 1) (by omega) (by omega) (by omega)
  omega

/-- The universal reader reads the stock reader's paths where the transcript reads. -/
private theorem readPathsU_stock {s : Builder} {t : Transcript} (reads : t.reads = true) (sorted : List ℕ)
    (height row : ℕ) (hsorted : sorted.Pairwise (· ≤ ·)) {root : Digest256} {rest back : Bytes}
    {openings : List LeanVM.Protocol.Compile.Opening} (hproof : t.cursor.proof = rest ++ back)
    (hopen : Id.run (openWith (m := Id) keccakF1600 root height row sorted (rest ++ back)) =
      some (openings, rest)) :
    ((Universal.Merkle.readPaths sorted height row).run t).run s =
      some ((openings, { t with cursor := { t.cursor with proof := rest } }), s) := by
  unfold Universal.Merkle.readPaths
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have on : (!t.reads) = false := by simp [reads]
  simp only [on, Bool.false_eq_true, ↓reduceIte]
  exact readPaths_stock sorted height row hsorted hproof hopen

/-- Where the transcript does not read, the universal reader gives zero rows with no sibling. -/
private theorem readPathsU_off {s : Builder} {t : Transcript} (reads : t.reads = false) (sorted : List ℕ)
    (height row : ℕ) :
    ((Universal.Merkle.readPaths sorted height row).run t).run s =
      some ((sorted.map fun q => ⟨q, List.replicate row 0, []⟩, t), s) := by
  unfold Universal.Merkle.readPaths
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  simp only [reads, Bool.not_false, ↓reduceIte]
  rfl

/-- Where the transcript reads and the back of the proof holds a stock opening of `honest` at the values `xs` of the
query slots, the entries read it, keep the builder, and add the units of the stock paths to the pool. -/
theorem entries_active {s : Builder} {t : Transcript} (pool : Universal.Merkle.Pool)
    (tree : Universal.Merkle.Tree) (queries : List Val) (row leafWords : ℕ) (honest : HashPool.Tree)
    (node : ℕ → ℕ → Digest256) {rest : Bytes} {openings : List LeanVM.Protocol.Compile.Opening} (xs : List ℕ)
    (reads : t.reads = true) (number : tree.number = honest.number) (few : honest.number < 2 ^ 31)
    (height : tree.height.value = honest.height) (deep : honest.height ≤ 64)
    (lanes : queries.map (fun v => (eval (hints s) v).c0.lane.toNat) = xs)
    (members : ∀ q, q ∈ xs ↔ q ∈ honest.positions) (below : ∀ q ∈ honest.positions, q < 2 ^ honest.height)
    (stock : StockOpened honest leafWords row node t.cursor.proof rest openings) :
    ∃ (es : List Universal.Merkle.Entry) (nodes : List Universal.Merkle.Node),
      ((Universal.Merkle.entries pool tree queries row).run t).run s =
        some (((es, { pool with nodes := pool.nodes ++ nodes.toArray }),
          { t with cursor := { t.cursor with proof := rest } }), s) ∧
      HonestEntries xs (fun q => ⟨q, honest.leafAt q, pathAt node honest.height q⟩) es ∧
      (nodes.map HashPool.nodeModel).Perm (HashPool.treeNodes honest node) := by
  have sorted := sort_zipIdx (xs := xs) (order := xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
    rfl
  have hmem : ∀ q, q ∈ (xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1) ↔
      q ∈ honest.positions := fun q => sorted.2.mem_iff.trans (members q)
  have bytes : t.cursor.proof = rest ++ prunedBytes node honest.leafAt honest.height
      ((xs.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1)) := by
    rw [stock.bytes, prunedBytes_members node honest.leafAt honest.height fun q => (hmem q).symm]
  have accepted := openWith_pruned node honest.leafAt honest.root honest.height leafWords _ rest
    (fun q hq => stock.shape q ((hmem q).mp hq)) (fun q hq => stock.labelled.leaves q ((hmem q).mp hq))
    (fun k hk q hq => stock.labelled.parents k hk q ((hmem q).mp hq))
    (fun q hq => stock.labelled.roots q ((hmem q).mp hq))
  have paths := readPathsU_stock (s := s) reads _ honest.height row sorted.1 bytes accepted
  obtain ⟨nodes, hread, hnodes⟩ := HashPool.read_honest pool honest node hmem few deep
    (fun q hq => (below q hq).trans_le (Nat.pow_le_pow_right (by decide) deep)) stock.labelled.leaves
    stock.labelled.parents
  refine ⟨_, nodes, ?_, honestEntries xs _ fun _ => rfl, hnodes⟩
  unfold Universal.Merkle.entries
  rw [run_bind_of (lanes_run t s queries), lanes]
  dsimp only
  rw [height, run_bind_of paths, number]
  dsimp only
  rw [hread]
  rfl

/-- Where the transcript does not read, the entries read zero rows with no sibling, keep the transcript and the builder,
and add no unit. -/
theorem entries_inactive {s : Builder} {t : Transcript} (pool : Universal.Merkle.Pool)
    (tree : Universal.Merkle.Tree) (queries : List Val) (row : ℕ) (reads : t.reads = false) :
    ∃ es, ((Universal.Merkle.entries pool tree queries row).run t).run s = some (((es, pool), t), s) ∧
      HonestEntries (queries.map fun v => (eval (hints s) v).c0.lane.toNat)
        (fun q => ⟨q, List.replicate row 0, []⟩) es := by
  refine ⟨_, ?_, honestEntries _ _ fun _ => rfl⟩
  unfold Universal.Merkle.entries
  rw [run_bind_of (lanes_run t s queries)]
  dsimp only
  rw [run_bind_of (readPathsU_off reads _ _ _), read_zero]
  rfl

/-- The universal opening runs its entries, then its opening from the pool and the transcript after the entries. -/
theorem open_run {pool pool' : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree} {queries : List Val}
    {rowWords : OneHot} {leafWords : ℕ} {fold : List Word → Build Val} {t t' : Transcript} {s b : Builder}
    {es : List Universal.Merkle.Entry} {a : List Val × Universal.Merkle.Pool}
    (entries : ((Universal.Merkle.entries pool tree queries rowWords.value).run t).run s =
      some (((es, pool'), t'), s))
    (opening : (Universal.Merkle.opening pool' tree queries es rowWords fold).run s = some (a, b)) :
    ((Universal.Merkle.open pool tree queries rowWords fold).run t).run s = some ((a, t'), b) := by
  unfold Universal.Merkle.open
  rw [run_bind_of entries]
  exact walk_lift_run opening

end VerifierCircuit.Proof
