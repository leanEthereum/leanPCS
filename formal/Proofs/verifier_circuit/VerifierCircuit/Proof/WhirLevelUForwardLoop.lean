module

public import VerifierCircuit.Proof.WhirLevelUForwardLast
public import VerifierCircuit.Proof.WhirLevelUForwardPast
public import VerifierCircuit.Proof.WhirLevelUKeptLevel
public import VerifierCircuit.Proof.LeafClaimsOpen

/-! # The level loop from an accepting stock run

Each level replays the stock (`levelStep_forward`, `levelLast_forward`, `levelPast_forward`). The extract direction
of the same run (`level_keptU`) gives the stock state after the level: the stock is deterministic, so the stock run of
the extract direction over the bytes that the level reads is the given stock run.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- Two parts that one opening adds at `w`, with the same trees, have the same free claims. -/
theorem LeafClaims.Adds.frees_perm {w : Word → UInt64} {before after : Universal.Merkle.Pool}
    {part part' : HashPool.Pool K K} (h : LeafClaims.Adds w before after part)
    (h' : LeafClaims.Adds w before after part') (trees : part.trees = part'.trees) : part.frees.Perm part'.frees := by
  have p := (List.perm_append_left_iff _).mp (h.gives.symm.trans h'.gives)
  have q := p.map fun r => HashPool.hintClaim (HashPool.hintOf r)
  simp only [List.map_map, Function.comp_def, LeafClaims.hintClaim_recordOf, List.map_id'] at q
  simp only [HashPool.Pool.gives, h.nodes, h'.nodes, trees, List.map_nil, List.nil_append] at q
  exact (List.perm_append_right_iff _).mp q

/-- What one opening adds is what the levels add with one part. -/
theorem LeafClaims.Adds.all {w : Word → UInt64} {before after : Universal.Merkle.Pool} {part : HashPool.Pool K K}
    (h : LeafClaims.Adds w before after part) : AddsAll w before after [part] where
  nodes _ hp := by rw [List.mem_singleton.mp hp]; exact h.nodes
  gives := by simpa using h.gives
  takes := by simpa using h.takes

/-- Positions with the same members give the same nodes of a tree. -/
theorem treeNodes_members {t t' : HashPool.Tree} (node : Nat → Nat → Digest256) (number : t.number = t'.number)
    (height : t.height = t'.height) (members : ∀ x, x ∈ t.positions ↔ x ∈ t'.positions) :
    HashPool.treeNodes t node = HashPool.treeNodes t' node := by
  rw [HashPool.treeNodes, HashPool.treeNodes, number, height,
    (LeanVM.Protocol.Compile.distinctPositions_pairwise t.positions).eq_of_mem_iff
      (LeanVM.Protocol.Compile.distinctPositions_pairwise t'.positions) fun q => by
      rw [LeanVM.Protocol.Compile.mem_distinctPositions, LeanVM.Protocol.Compile.mem_distinctPositions, members]]

/-- A stock run of the extract direction over the bytes that a run of the recording reads is the given stock run from a
synchronized state: the same result, and the roots that it appends. -/
theorem BackRunU.run_eq {β : Type} {w : Word → UInt64} {s b : Builder} {t u : Transcript}
    {q q' : VerifierProgramState} {added : Roots} {back : Bytes} {p : VerifierProgram β} {y y' : β}
    (sync : Synchronized s t q) (pre : PrefixU s t b u back) (hw : Agrees w b)
    (h : BackRunU w t u q.roots added back p y) (run : stockRun p q = some (y', q')) :
    y' = y ∧ q'.roots = q.roots ++ added := by
  obtain ⟨cells, units, hfront, hunits, -, bytes⟩ := pre.bytes
  obtain ⟨cells', units', hfront', hunits', -, runs⟩ := h
  obtain rfl : cells' = cells := List.append_cancel_left (hfront'.symm.trans hfront)
  obtain rfl : units' = units := List.append_cancel_left (hunits'.symm.trans hunits)
  obtain ⟨log', hrun⟩ := runs u.cursor.proof q.read
  have state : stockState w t (frontBytes w (activeWords w units' t.front.size cells') ++ u.cursor.proof ++ back)
      q.roots q.read = q := by
    rw [← bytes w hw, ← sync.proof, stockState, ← sync.sponge w (pre.agrees w hw)]
  rw [state, run] at hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
  exact ⟨rfl, rfl⟩

/-- The levels add one part where they add what one opening adds. -/
theorem AddsAll.single {w : Word → UInt64} {before after : Universal.Merkle.Pool} {part : HashPool.Pool K K}
    (h : AddsAll w before after [part]) : LeafClaims.Adds w before after part where
  nodes := h.nodes part List.mem_cons_self
  gives := by simpa using h.gives
  takes := by simpa using h.takes

/-- The extract direction of a run of level `k` (`level_keptU`): the bounds after the level and, at each assignment that
agrees with the end, the stock run of the level of the class `c` over the bytes `back`. Where `c` has the level, the
recording adds a part with dead free claims whose tree the bytes `back` open. -/
theorem level_runs (kept : OpenKept) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (opening : Universal.Opening) {top : Config} (htop : opening.ladder.top = some top)
    (shape : LadderShape opening.ladder) (cells : LadderCells opening.ladder s) {k : Nat}
    (hk : k < opening.ladder.levels.length) (st : FoldState) (pool : Universal.Merkle.Pool)
    (hb : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s)
    (hfolds : st.folds.length = (top.folds.take k).sum) (hpool : PoolBoundU pool s)
    (_hlanes : opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) {c : Config} {lanes : Nat}
    (hL : ∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes)
    (_hle : lanes ≤ 2 ^ c.folds[0]!) (size : pool.openings.size = k)
    {r : FoldState × Universal.Merkle.Pool} {u : Transcript} {b : Builder} {back : Bytes}
    (run : ((FoldState.level st Universal.Merkle.openings pool opening.ladder k).run t).run s = some ((r, u), b))
    (honest : Honest b) (agrees : ∀ w, Agrees w b → Agrees w s)
    (mine : ∀ w, Agrees w b → k < c.folds.length → ∃ o part, r.2.openings[pool.openings.size]? = some o ∧
      LeafClaims.Adds w pool r.2 part ∧ (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
      part.trees = [openingTree w o (classHeight c k)] ∧
      OpensAt (openingTree w o (classHeight c k)) (classRow c lanes k) back) :
    FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) r.1 b ∧
      r.1.folds.length = (top.folds.take (k + 1)).sum ∧ PoolBoundU r.2 b ∧
      ∀ w, Agrees w b → LevelRuns w c lanes k st r.1 t u back := by
  obtain ⟨alloc, -, ⟨-, fsb, flen, pbu, -, osize⟩, law⟩ :=
    (level_keptU kept hs ht opening htop shape cells k hk st pool hb hfolds hpool).check run
  refine ⟨fsb, flen, pbu, fun w hw => ?_⟩
  obtain ⟨hLw, hlw⟩ := hL w (agrees w hw)
  obtain ⟨-, parts, hlen, hadds, hopen, hruns⟩ :=
    (law w (baseWords_of_agrees alloc hw) (honest w hw)).2 c lanes hLw hlw (fun _ => size)
      (fun h => by omega)
  dsimp only at osize hlen hopen hruns
  refine hruns back fun part tree hp htr => ?_
  have hpos := (List.getElem?_eq_some_iff.mp hp).1
  have hlt : pool.openings.size < r.2.openings.size := by omega
  obtain ⟨o, ho⟩ : ∃ o, r.2.openings[pool.openings.size]? = some o := ⟨_, Array.getElem?_eq_getElem hlt⟩
  have lev := hopen o part ho hp
  rw [size] at lev
  by_cases hkc : k < c.folds.length
  · obtain ⟨o', part', ho', hadds', hdead', htrees', opens'⟩ := mine w hw hkc
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    have htree := (lev.active hkc).2.1
    rw [htree] at htr
    obtain rfl := (List.cons.inj htr).1
    have one : parts = [part] := by
      match parts, hp, hlen with
      | [p], hp, _ => simpa using hp
      | _ :: _ :: _, _, hlen => simp at hlen; omega
    rw [one] at hadds
    refine ⟨opens', fun x hx q _ e => ?_⟩
    have dead := hdead' x ((LeafClaims.Adds.frees_perm hadds.single hadds' (htree.trans htrees'.symm)).subset hx)
    exact HashPool.Encoding.field_exact.level_ne_dead _ _ ((Prod.mk.inj e).1.symm.trans dead)
  · rw [(lev.inactive (by omega)).2] at htr
    cases htr

/-- The stock state before level `k` of the opening of the class `c` at the assignments that agree with `s`. Before
the last level of `c`, the stock state `ss` of the levels from `k` on, and these levels and the part after them run
from `q` to `q'`. After it, what the last level read, with the slots past its queries copies of slot 0, and the part
after the levels runs from `q` to `q'`. -/
def StockAt (c : Config) (lanes : Nat) (G : List E → E) (k : Nat) (st : FoldState) (s : Builder)
    (q q' : VerifierProgramState) : Prop :=
  (k < c.folds.length → ∃ ss, (∀ w, Agrees w s → LevelMatchU w c lanes k st ss q.roots) ∧
    stockRun (whirLevels c.logN c.folds[0]! G k (c.levels.drop k) ss) q = some ((), q')) ∧
  (c.folds.length ≤ k → ∃ last : LastRead, 0 < last.queries.length ∧
    (∀ w, Agrees w s → LastMatchU w c st last ∧ SlotCopies w st last.queries.length) ∧
    stockRun (stockLastTail c.logN c.folds[0]! (c.folds.length - 1) c.folds[c.folds.length - 1]! G last) q = some ((), q'))

/-- What level `k` of the class `c` adds at `w` from the pool `pool` to `after`, with the units `nodes`, the labelling
`node` and the bytes `back` of its tree: a part of the value model with dead free claims, the opening of the level, the
units of the stock paths of its tree, and for its tree the stock labelling, the positions of the class's queries and
the stock bytes. -/
structure LevelPart (w : Word → UInt64) (c : Config) (lanes k : Nat) (pool after : Universal.Merkle.Pool)
    (nodes : List Universal.Merkle.Node) (node : Nat → Nat → Digest256) (back : Bytes) (part : HashPool.Pool K K) :
    Prop where
  adds : LeafClaims.Adds w pool after part
  dead : ∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead
  opening : ∃ o, after.openings[pool.openings.size]? = some o ∧ LevelOpening w c lanes k o part
  units : (nodes.map HashPool.nodeModel).Perm (part.trees.flatMap fun tree => HashPool.treeNodes tree node)
  trees : ∀ tree, part.trees = [tree] → Labelled tree node ∧ tree.positions ≠ [] ∧
    (∀ x ∈ tree.positions, x < 2 ^ tree.height) ∧
    (∃ xs : List Nat, xs.length = c.queries[k]! ∧ ∀ x, x ∈ tree.positions ↔ x ∈ xs) ∧
    back = prunedBytes node tree.leafAt tree.height tree.positions
  empty : part.trees = [] → back = []

/-- A run of level `k` of the opening from `s`, `t` and the pool `pool` to `b`, `u` and `r`, which reads the bytes
`back` from the end of the proof: the sponge stays clear, the bounds and the constant zero hold, the pool has one more
opening and taken record and the records of the query slots of the level, and its units and its part are those of
the level. -/
structure LevelDone (opening : Universal.Opening) (top c : Config) (lanes k : Nat) (pool : Universal.Merkle.Pool)
    (s : Builder) (t : Transcript) (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder)
    (back : Bytes) : Prop where
  clear : Clear u.sponge
  reads : u.reads = true
  bytes : PrefixU s t b u back
  zero : b.constants[(0 : UInt64)]? = some 0
  bound : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) r.1 b
  folds : r.1.folds.length = (top.folds.take (k + 1)).sum
  records : PoolBoundU r.2 b
  openings : ∃ o, r.2.openings = pool.openings.push o
  takes : r.2.takes.size = pool.takes.size + 1
  gives : ∃ slot, opening.ladder.levels[k]? = some slot ∧ r.2.gives.size = pool.gives.size + slot.queries.length
  parts : ∃ (nodes : List Universal.Merkle.Node) (node : Nat → Nat → Digest256),
    r.2.nodes = pool.nodes ++ nodes.toArray ∧
    ∀ w, Agrees w b → ∃ part, LevelPart w c lanes k pool r.2 nodes node back part

/-- Slots that read alike are copies alike. -/
theorem SlotCopies.congr {w : Word → UInt64} {st st' : FoldState} {n : Nat} (h : SlotCopies w st n)
    (values : st'.values.map (eval w) = st.values.map (eval w))
    (normalized : st'.normalized.map (List.map (eval w)) = st.normalized.map (List.map (eval w))) :
    SlotCopies w st' n := by
  intro j v cs hj hv hcs
  have ev : (st.values.map (eval w))[j]? = some (eval w v) := by rw [← values, List.getElem?_map, hv]; rfl
  have ecs : (st.normalized.map (List.map (eval w)))[j]? = some (cs.map (eval w)) := by
    rw [← normalized, List.getElem?_map, hcs]; rfl
  rw [List.getElem?_map] at ev ecs
  obtain ⟨v₁, hv₁, ev₁⟩ := Option.map_eq_some_iff.mp ev
  obtain ⟨cs₁, hcs₁, ecs₁⟩ := Option.map_eq_some_iff.mp ecs
  obtain ⟨v₀, cs₀, hv₀, hcs₀, e, ecs₀⟩ := h j v₁ cs₁ hj hv₁ hcs₁
  have f : (st'.values.map (eval w))[0]? = some (eval w v₀) := by rw [values, List.getElem?_map, hv₀]; rfl
  have fcs : (st'.normalized.map (List.map (eval w)))[0]? = some (cs₀.map (eval w)) := by
    rw [normalized, List.getElem?_map, hcs₀]; rfl
  rw [List.getElem?_map] at f fcs
  obtain ⟨v₀', hv₀', ev₀'⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨cs₀', hcs₀', ecs₀'⟩ := Option.map_eq_some_iff.mp fcs
  exact ⟨v₀', cs₀', hv₀', hcs₀', by rw [← ev₁, e, ev₀'], by rw [← ecs₁, ecs₀, ecs₀']⟩

/-- The stock positions with copies of the first have the members of the stock positions. -/
private theorem mem_copied {xs : List Nat} (n : Nat) (nonempty : xs ≠ []) (x : Nat) :
    x ∈ xs ++ List.replicate n (xs.headD 0) ↔ x ∈ xs := by
  refine ⟨fun h => ?_, fun h => List.mem_append_left _ h⟩
  rcases List.mem_append.mp h with h | h
  · exact h
  · obtain rfl := List.eq_of_mem_replicate h
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons a l => exact List.mem_cons_self

/-- A run of an active level of the class `c` from its replay (`levelStep_forward`, `levelLast_forward`): what the
level adds, and at each agreeing assignment the stock run of the level from the extract direction. -/
theorem active_done (kept : OpenKept) {s : Builder} {t : Transcript} {q : VerifierProgramState}
    (sync : Synchronized s t q) (zero : s.constants[(0 : UInt64)]? = some 0) (opening : Universal.Opening)
    {top : Config} (htop : opening.ladder.top = some top) (shape : LadderShape opening.ladder)
    (cells : LadderCells opening.ladder s) {c : Config} {lanes : Nat}
    (hL : ∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes)
    (lanesTop : opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) (hle : lanes ≤ 2 ^ c.folds[0]!) {k : Nat}
    (hk : k < opening.ladder.levels.length) (hkc : k < c.folds.length) {slot : Level}
    (hslot : opening.ladder.levels[k]? = some slot) (st : FoldState) (pool : Universal.Merkle.Pool)
    (hb : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s)
    (hfolds : st.folds.length = (top.folds.take k).sum) (hpool : PoolBoundU pool s) (size : pool.openings.size = k)
    {r : FoldState × Universal.Merkle.Pool} {u : Transcript} {b : Builder} {node : Nat → Nat → Digest256}
    {leafAt : Nat → List K} {xs : List Nat} {rowWords : OneHot} {positions : List Val}
    (run : ((FoldState.level st Universal.Merkle.openings pool opening.ladder k).run t).run s = some ((r, u), b))
    (honest : Honest b) (clear : Clear u.sponge) (reads : u.reads = true)
    (bytes : PrefixU s t b u (prunedBytes node leafAt (classHeight c k) xs))
    (xsLength : xs.length = c.queries[k]!) (positive : 0 < c.queries[k]!)
    (below : ∀ x ∈ xs, x < 2 ^ classHeight c k) (rowEq : rowWords.value = classRow c lanes k)
    (posLength : positions.length = slot.queries.length)
    (opened : LevelOpened pool r.2 ⟨k, st.root, slot.height, slot.active⟩ rowWords positions (classLeaf c k)
      ⟨k, st.root.map (hints s), classHeight c k, xs, leafAt⟩ node b) :
    LevelDone opening top c lanes k pool s t r u b
        (prunedBytes node leafAt (classHeight c k) xs) ∧
      ∀ w, Agrees w b →
        LevelRuns w c lanes k st r.1 t u (prunedBytes node leafAt (classHeight c k) xs) := by
  have nonempty : xs ≠ [] := fun h0 => by rw [h0, List.length_nil] at xsLength; omega
  obtain ⟨cells', hopen, -, -⟩ := opened.appended.openings
  obtain ⟨gs, hgives, hgl, -⟩ := opened.appended.gives
  obtain ⟨tk, htakes, -⟩ := opened.appended.takes
  have shape' : ∀ x ∈ xs, (leafAt x).length = classRow c lanes k := by
    rw [← rowEq]
    exact opened.shape
  have perW (w : Word → UInt64) (hw : Agrees w b) : ∃ o part, r.2.openings[pool.openings.size]? = some o ∧
      o.tree.number = k ∧ LeafClaims.Adds w pool r.2 part ∧
      (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
      part.trees = [openingTree w o (classHeight c k)] ∧
      OpeningFits w o (classHeight c k) (classLeaf c k) (classRow c lanes k) ∧
      (∀ x, x ∈ positionsAt w o ↔ x ∈ xs) ∧ Labelled (openingTree w o (classHeight c k)) node ∧
      prunedBytes node leafAt (classHeight c k) xs =
        prunedBytes node (openingTree w o (classHeight c k)).leafAt (classHeight c k) (classRow c lanes k)
          (openingTree w o (classHeight c k)).positions ∧
      OpensAt (openingTree w o (classHeight c k)) (classRow c lanes k)
        (prunedBytes node leafAt (classHeight c k) xs) := by
    obtain ⟨o, part, hback, hadds, htrees, hdead, hfits, hleaves, hpos⟩ := opened.parts w hw
    rw [hopen, Array.back?_push] at hback
    have eo := Option.some.inj hback
    have members : ∀ x, x ∈ positionsAt w o ↔ x ∈ xs := by
      rw [hpos]
      exact mem_copied _ nonempty
    obtain ⟨lab, same, opens⟩ := openedTree (t := openingTree w o (classHeight c k)) opened.labelled shape'
      (by rw [openingTree, ← eo]; exact (Bounded.map_hints hb.root (bytes.agrees w hw)).symm) rfl members
      (fun x hx => by simp only [openingTree, hfits.rowAt, Option.getD_some]; exact hleaves x hx)
    exact ⟨o, part, by rw [hopen, ← eo]; simp, by rw [← eo], hadds, hdead, htrees, rowEq ▸ hfits, members, lab, same,
      opens⟩
  obtain ⟨fsb, flen, pbu, runs⟩ := level_runs kept sync.allocated sync.ready opening htop shape cells hk st pool hb
    hfolds hpool lanesTop hL hle size run honest bytes.agrees fun w hw _ => by
      obtain ⟨o, part, ho, -, hadds, hdead, htrees, -, -, -, -, opens⟩ := perW w hw
      exact ⟨o, part, ho, hadds, hdead, htrees, opens⟩
  obtain ⟨nodes, hnodes, hperm⟩ := opened.nodes
  refine ⟨⟨clear, reads, bytes, KeepsPorts.eq (inv := zeroCached) (level_zero st pool opening.ladder k t) run zero,
    fsb, flen, pbu, ⟨_, hopen⟩, by simp [htakes], ⟨slot, hslot, by simp [hgives, hgl, posLength]⟩,
    nodes, node, hnodes, fun w hw => ?_⟩, runs⟩
  obtain ⟨o, part, ho, hnum, hadds, hdead, htrees, hfits, members, lab, same, opens⟩ := perW w hw
  refine ⟨part, hadds, hdead, ⟨o, ho, fun h => absurd h (by omega), fun _ => ⟨hnum, htrees, hfits⟩⟩, ?_,
    fun tree htr => ?_, fun h => by rw [htrees] at h; cases h⟩
  · rw [htrees, List.flatMap_singleton, treeNodes_members (t := openingTree w o (classHeight c k))
      (t' := ⟨k, st.root.map (hints s), classHeight c k, xs, leafAt⟩) node hnum rfl members]
    exact hperm
  · rw [htrees] at htr
    obtain rfl := (List.cons.inj htr).1.symm
    refine ⟨lab, fun h => ?_, fun x hx => below x ((members x).mp hx), ⟨xs, xsLength, members⟩, same⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs nonempty
    have h' : positionsAt w o = [] := h
    have := (members a).mpr ha
    rw [h'] at this
    cases this

/-- Level `k` of the opening from an accepting stock run of the class `c`: the run of the level, what it adds, and the
stock state after it. -/
theorem level_forwardU (queries : QueriesForward) (merkle : OpenForward) (kept : OpenKept) {s : Builder}
    {t : Transcript} {q q' : VerifierProgramState} (sync : Synchronized s t q) (clear : Clear t.sponge)
    (reads : t.reads = true) (zero : s.constants[(0 : UInt64)]? = some 0) (opening : Universal.Opening)
    {top : Config} (htop : opening.ladder.top = some top) (shape : LadderShape opening.ladder)
    (cells : LadderCells opening.ladder s) {c : Config} {lanes : Nat} {G : List E → E}
    (hc : c ∈ opening.ladder.configs.flatten)
    (hL : ∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes)
    (lanesValue : opening.ladder.lanes.value = lanes)
    (lanesHigh : 0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (lanesTop : opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) (hle : lanes ≤ 2 ^ c.folds[0]!)
    (heights : ∀ i slot, opening.ladder.levels[i]? = some slot → i < c.folds.length →
      slot.height.value = classHeight c i)
    (deepAll : ∀ slot ∈ opening.ladder.levels, slot.height.value ≤ 64)
    (inK : ∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0) {k : Nat}
    (hk : k < opening.ladder.levels.length) (st : FoldState) (pool : Universal.Merkle.Pool)
    (hb : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s)
    (hfolds : st.folds.length = (top.folds.take k).sum) (hpool : PoolBoundU pool s) (size : pool.openings.size = k)
    (stock : StockAt c lanes G k st s q q') :
    ∃ r u b back, ((FoldState.level st Universal.Merkle.openings pool opening.ladder k).run t).run s = some ((r, u), b) ∧
      LevelDone opening top c lanes k pool s t r u b back ∧
      ∃ q₁, Synchronized b u q₁ ∧ StockAt c lanes G (k + 1) r.1 b q₁ q' := by
  obtain ⟨slot, hslot⟩ : ∃ slot, opening.ladder.levels[k]? = some slot := ⟨_, List.getElem?_eq_getElem hk⟩
  have mem := List.mem_of_getElem? hslot
  have hlev : c.levels.length = c.folds.length := by simp [Config.folds]
  by_cases hkc : k < c.folds.length
  · obtain ⟨ss, hm, hrun⟩ := stock.1 hkc
    have hl : c.levels[k]? = some c.levels[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨-, -, -, -, -, queriesEq, positive, -, -⟩ := levelNumbers htop shape hslot hc hkc hl
    rw [List.drop_eq_getElem_cons (by omega : k < c.levels.length)] at hrun
    by_cases hk1 : k + 1 < c.folds.length
    · rw [List.drop_eq_getElem_cons (by omega : k + 1 < c.levels.length), whirLevels_step] at hrun
      obtain ⟨ss₁, q₁, h₁, h₂⟩ := stockRun_bind_some hrun
      obtain ⟨r, u, b, node, leafAt, xs, run, sync', clear', reads', bytes, xsLen, below, rowWords, positions, rowEq,
        posLen, opened⟩ := levelStep_forward queries merkle sync clear reads zero htop shape cells hslot hc
          (fun w hw => (hL w hw).1) (fun w hw => (hL w hw).2) lanesValue lanesHigh (heights k slot hslot hkc)
          (inK slot mem) (hnot slot mem) hb hfolds pool hm hk1 hl h₁
      obtain ⟨done, runs⟩ := active_done kept sync zero opening htop shape cells hL lanesTop hle hk hkc hslot st pool
        hb hfolds hpool size run sync'.honest clear' reads' bytes xsLen (queriesEq ▸ positive) below rowEq posLen
        opened
      refine ⟨r, u, b, _, run, done, q₁, sync', fun _ => ⟨ss₁, fun w hw => ?_,
        by rw [List.drop_eq_getElem_cons (by omega : k + 1 < c.levels.length)]; exact h₂⟩, fun h => absurd h (by omega)⟩
      have hwb : Agrees w b := hw
      obtain ⟨ss', added, brun, hm'⟩ := (runs w hwb).step hk1 _ _ ss q.roots hl
        (List.getElem?_eq_getElem (by omega)) (hm w (bytes.agrees w hwb))
      obtain ⟨rfl, hroots⟩ := BackRunU.run_eq sync bytes hwb brun h₁
      rw [hroots]
      exact hm'
    · have hk1' : k + 1 = c.folds.length := by omega
      rw [List.drop_eq_nil_of_le (by omega : c.levels.length ≤ k + 1), whirLevels_last] at hrun
      obtain ⟨last, q₁, h₁, h₂⟩ := stockRun_bind_some hrun
      obtain ⟨r, u, b, node, leafAt, run, sync', clear', reads', bytes, xsLen, below,
        ⟨rowWords, positions, rowEq, posLen, opened⟩, copies⟩ := levelLast_forward queries merkle sync clear reads
          zero htop shape cells hslot hc (fun w hw => (hL w hw).1) (fun w hw => (hL w hw).2) lanesValue lanesHigh
          (heights k slot hslot hkc) (inK slot mem) (hnot slot mem) hb hfolds pool hm hk1' hl h₁
      obtain ⟨done, runs⟩ := active_done kept sync zero opening htop shape cells hL lanesTop hle hk hkc hslot st pool
        hb hfolds hpool size run sync'.honest clear' reads' bytes xsLen (queriesEq ▸ positive) below rowEq posLen
        opened
      refine ⟨r, u, b, _, run, done, q₁, sync', fun h => absurd h (by omega), fun _ => ⟨last, ?_,
        fun w hw => ⟨?_, copies w hw⟩, by
          have he : c.folds[k]! = c.levels[k].fold := by simp [Config.folds, List.getElem!_eq_getElem?_getD, hl]
          rw [show c.folds.length - 1 = k by omega, he]
          exact h₂⟩⟩
      · rw [xsLen, queriesEq]
        exact positive
      · obtain ⟨last', brun, hlm⟩ := (runs w hw).last hk1' _ ss q.roots hl (hm w (bytes.agrees w hw))
        obtain ⟨rfl, -⟩ := BackRunU.run_eq sync bytes hw brun h₁
        exact hlm
  · have hcpos : 0 < c.folds.length := by
      obtain ⟨_, -, hladder⟩ := shape.stock c hc
      simpa [Config.folds, List.length_pos_iff] using (ladder_levels hladder).1
    obtain ⟨last, lpos, hlm, hrun⟩ := stock.2 (by omega)
    obtain ⟨r, u, b, run, sync', clear', reads', bytes, nodesEq, ⟨rowWords, positions, posLen, app⟩, parts⟩ :=
      levelPast_forward queries merkle sync clear reads zero htop shape cells hslot (fun w hw => (hL w hw).1) hcpos
        (by omega) (deepAll slot mem) (inK slot mem) (hnot slot mem) hb hfolds pool
    obtain ⟨fsb, flen, pbu, runs⟩ := level_runs kept sync.allocated sync.ready opening htop shape cells hk st pool hb
      hfolds hpool lanesTop hL hle size run sync'.honest bytes.agrees (back := []) fun _ _ h => absurd h hkc
    obtain ⟨cells', hopen, -, -⟩ := app.openings
    obtain ⟨gs, hgives, hgl, -⟩ := app.gives
    obtain ⟨tk, htakes, -⟩ := app.takes
    refine ⟨r, u, b, [], run, ⟨clear', reads', bytes,
      KeepsPorts.eq (inv := zeroCached) (level_zero st pool opening.ladder k t) run zero, fsb, flen, pbu,
      ⟨_, hopen⟩, by simp [htakes], ⟨slot, hslot, by simp [hgives, hgl, posLen]⟩, [], fun _ _ => default,
      by simp [nodesEq], fun w hw => ?_⟩, q, sync', fun h => absurd h (by omega), fun _ => ⟨last, lpos,
        fun w hw => ⟨((runs w hw).after (by omega) last (hlm w (bytes.agrees w hw)).1).2,
          (hlm w (bytes.agrees w hw)).2.congr (parts w hw).2.1 (parts w hw).2.2⟩, hrun⟩⟩
    obtain ⟨⟨o, part, hback, hadds, htrees, hdead, hact⟩, -⟩ := parts w hw
    rw [hopen, Array.back?_push] at hback
    have eo := Option.some.inj hback
    refine ⟨part, hadds, hdead, ⟨o, by rw [hopen, ← eo]; simp, fun _ => ⟨hact, htrees⟩,
      fun h => absurd h hkc⟩, by simp [htrees], fun tree h => absurd (htrees.symm.trans h) (by simp), fun _ => rfl⟩

/-- The facts of the part `part` of level `j` of the class `c` at `w`, with the units `nodes`, the labelling `node` and
the bytes `back` of its tree: dead free claims, the units of the stock paths, at most one tree, and for its tree the
number `j`, the stock labelling, the positions of the class's queries and the stock bytes. -/
structure PartFacts (w : Word → UInt64) (c : Config) (lanes j : Nat) (nodes : List Universal.Merkle.Node)
    (node : Nat → Nat → Digest256) (back : Bytes) (part : HashPool.Pool K K) : Prop where
  dead : ∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead
  units : (nodes.map HashPool.nodeModel).Perm (part.trees.flatMap fun tree => HashPool.treeNodes tree node)
  trees : ∀ tree, part.trees = [tree] → tree.number = j ∧ Labelled tree node ∧ tree.positions ≠ [] ∧
    (∀ x ∈ tree.positions, x < 2 ^ tree.height) ∧
    (∃ xs : List Nat, xs.length = c.queries[j]! ∧ ∀ x, x ∈ tree.positions ↔ x ∈ xs) ∧
    back = prunedBytes node tree.leafAt tree.height tree.positions
  empty : part.trees = [] → back = []
  single : part.trees = [] ∨ ∃ tree, part.trees = [tree]

theorem LevelPart.facts {w : Word → UInt64} {c : Config} {lanes k : Nat} {pool after : Universal.Merkle.Pool}
    {nodes : List Universal.Merkle.Node} {node : Nat → Nat → Digest256} {back : Bytes} {part : HashPool.Pool K K}
    (h : LevelPart w c lanes k pool after nodes node back part) : PartFacts w c lanes k nodes node back part := by
  obtain ⟨o, -, lev⟩ := h.opening
  by_cases hk : k < c.folds.length
  · obtain ⟨number, trees, -⟩ := lev.active hk
    refine ⟨h.dead, h.units, fun tree ht => ?_, h.empty, .inr ⟨_, trees⟩⟩
    obtain rfl := (List.cons.inj (trees.symm.trans ht)).1
    exact ⟨number, h.trees _ ht⟩
  · have none := (lev.inactive (by omega)).2
    exact ⟨h.dead, h.units, fun tree ht => absurd (none.symm.trans ht) (by simp), h.empty, .inl none⟩

end VerifierCircuit.Proof
