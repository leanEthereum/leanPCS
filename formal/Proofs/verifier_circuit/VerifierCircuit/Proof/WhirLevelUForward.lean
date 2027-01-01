module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.WalkSwitchForward
public import VerifierCircuit.Proof.PoolForwardRead

/-! # The WHIR level loop from an accepting stock run

The replay direction of `levelsAndLast`. From an accepting stock opening of the class `c` that the ladder reads, the
recording succeeds and stays synchronized with the stock state. It reads the active front words and, from the end of
the proof, the stock bytes of the opened trees (`PrefixU`). The pool after the levels holds a part of the value model
for each opening: the tree of each level of `c` with its stock labelling and its stock bytes, dead claims, and the
units of the stock paths (`LevelsAndLastForward`).

The query slots and the Merkle opening of a level enter as hypotheses (`QueriesForward`,
`OpenForward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A run of `f` continues as a run of `g`. -/
theorem walk_bind_run {α β : Type} {f : Walk α} {g : α → Walk β} {t u : Transcript} {s b : Builder}
    {a : α} (h : (f.run t).run s = some ((a, u), b)) : ((f >>= g).run t).run s = ((g a).run u).run b := by
  change ((f.run t).run s).bind _ = _
  rw [h]
  rfl

/-- A lifted run of `g` keeps the transcript. -/
theorem walk_lift_run {α : Type} {g : Build α} {t : Transcript} {s b : Builder} {a : α}
    (h : g.run s = some (a, b)) : ((liftM g : Walk α).run t).run s = some ((a, t), b) := by
  show (g >>= fun a => pure (a, t)).run s = _
  rw [StateT.run_bind, h]
  rfl

/-- The proof bytes from `t` to `u`: the active front words that the recording appends, then the bytes that are left,
then `back` from the end of the proof. The reads flag stays. -/
structure PrefixU (s : Builder) (t : Transcript) (b : Builder) (u : Transcript) (back : Bytes) : Prop where
  size : s.values.size ≤ b.values.size
  agrees : ∀ w, Agrees w b → Agrees w s
  reads : u.reads = t.reads
  bytes : ∃ cells units, u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
    (∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size) ∧
    ∀ w, Agrees w b → t.cursor.proof = frontBytes w (activeWords w units t.front.size cells) ++ u.cursor.proof ++ back

/-- The labelling `node` of the tree `t` that the stock reader accepts: each opened leaf hashes to its label, the label
of each parent on a path is the hash of the labels of its children, and each path ends at the root. -/
structure Labelled (t : HashPool.Tree) (node : Nat → Nat → Digest256) : Prop where
  leaves : ∀ q ∈ t.positions, node 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes)
  parents : ∀ k < t.height, ∀ q ∈ t.positions, node (k + 1) (q / 2 ^ (k + 1)) =
    keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++ digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1)))
  roots : ∀ q ∈ t.positions, node t.height (q / 2 ^ t.height) = t.root

/-- The stock reader accepts `bytes` as the opening of the tree `t` with leaves of `width` words, of which it reads the
last `row`, and leaves `rest` (`openWith_labelled`). `node` labels the tree, each opened leaf has zero words before
its row, and `bytes` are `rest` followed by the pruned bytes of the labelling. -/
structure StockOpened (t : HashPool.Tree) (width row : Nat) (node : Nat → Nat → Digest256) (bytes rest : Bytes)
    (openings : List Compile.Opening) : Prop where
  accepted : Id.run (openWith (m := Id) keccakF1600 t.root t.height width t.positions bytes) =
    some (openings, rest)
  shape : ∀ q ∈ t.positions, ∃ words : List K, words.length = row ∧
    t.leafAt q = List.replicate (width - row) 0 ++ words
  labelled : Labelled t node
  openings : openings = t.positions.map fun q => ⟨q, t.leafAt q, pathAt node t.height q⟩
  bytes : bytes = rest ++ prunedBytes node t.leafAt t.height t.positions

/-- The query slots of a level in the replay direction (`queriesU_forward` and `queriesU_forward_off` with
`sampleQueriesFrom`). Where the masks read `count` queries in a tree of height `height`, the slots replay the stock
positions after the first sample `first` and read them, with slot 0 copied past `count`. Where each sample mask reads
zero, the stock reads nothing, and where `first` also reads zero, each slot reads zero. -/
structure QueriesForward : Prop where
  on : ∀ {s : Builder} {t : Transcript}, t.sponge.pending = [] → ∀ {first : Val}, ValBound first s →
    ∀ {slot : Level}, OneHotBound slot.height s → ListBound slot.samples s → ListBound slot.queries s →
    slot.height.entries.length = slot.counts.length → ∀ {height count : Nat},
    0 < count → 0 < height ∧ height ≤ 64 → count ≤ slot.counts.getD (height - slot.height.low) 0 →
    sampleCount height count ≤ slot.samples.length → count ≤ slot.queries.length →
    OneHotReads (hints s) slot.height height →
    slot.samples.map (eval (hints s)) = ones slot.samples.length (sampleCount height count) →
    slot.queries.map (eval (hints s)) = ones slot.queries.length count →
    ForwardU s t (Universal.Whir.queries first slot) (sampleQueriesFrom height count (eval (hints s) first))
      (fun positions b => ListBound positions b ∧ positions.length = slot.queries.length)
      (fun w positions xs => positions.map (eval w) =
          (xs ++ List.replicate (slot.queries.length - xs.length) (xs.headD 0)).map eOfNat ∧
        ∀ x ∈ xs, x < 2 ^ height)
  off : ∀ {s : Builder} {t : Transcript}, t.sponge.pending = [] → ∀ {first : Val}, ValBound first s →
    ∀ {slot : Level}, OneHotBound slot.height s → ListBound slot.samples s → ListBound slot.queries s →
    slot.height.entries.length = slot.counts.length → 0 < slot.counts.length →
    (slot.counts.length = 1 → slot.height.low ≤ 64) → 0 < slot.queries.length →
    (∀ sel ∈ slot.samples, eval (hints s) sel = 0) →
    ForwardU s t (Universal.Whir.queries first slot) (pure ())
      (fun positions b => ListBound positions b ∧ positions.length = slot.queries.length)
      (fun w positions _ => eval w first = 0 → ∀ v ∈ positions, eval w v = 0)

/-- The honest Merkle opening of a level (`opening_honest` with the reading of the entries). Where the
activity bit reads one and the back of the proof holds a stock opening of the tree `honest`, the recording reads it
and returns the fold of the leaf at each slot. The pool gets the units of the stock paths and a part of the value model
with the tree of the opening, which has the positions and the leaves of `honest`. The part gives the leaves of the tree
and dead claims, and takes the root. Where the activity bit reads zero and the transcript reads no proof byte, the
recording reads nothing, and the part has no tree. -/
structure OpenForward : Prop where
  active : ∀ {s : Builder} {t : Transcript} (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (queries : List Val) (rowWords : OneHot) (leafWords : Nat) (fold : List Word → Build Val)
    (F : (Word → UInt64) → List UInt64 → E) (honest : HashPool.Tree) (row : Nat) (node : Nat → Nat → Digest256)
    {rest : Bytes} {openings : List Compile.Opening},
    Allocated s → s.constants[(0 : UInt64)]? = some 0 → t.reads = true → ListBound queries s →
    Bounded tree.root s → ValBound tree.active s → OneHotBound tree.height s → OneHotBound rowWords s →
    LeafClaims.InK tree.active → (∀ x ∈ tree.height.entries, LeafClaims.InK x) →
    tree.height.low + tree.height.entries.length ≤ 64 → 0 < rowWords.high → rowWords.high ≤ leafWords →
    tree.number = honest.number → tree.number < 2 ^ 31 → tree.root.map (hints s) = honest.root →
    tree.height.value = honest.height → rowWords.value = row →
    eval (hints s) tree.active = 1 → OneHotReads (hints s) tree.height honest.height →
    OneHotReads (hints s) rowWords row → honest.positions ≠ [] → (∀ q ∈ honest.positions, q < 2 ^ honest.height) →
    queries.map (eval (hints s)) = (honest.positions ++
      List.replicate (queries.length - honest.positions.length) honest.positions[0]!).map eOfNat →
    StockOpened honest leafWords row node t.cursor.proof rest openings →
    (∀ ws q, Allocated q → q.constants[(0 : UInt64)]? = some 0 → s.values.size ≤ q.values.size →
      (∀ i ∈ ws, i < q.values.size) → ws.length = leafWords →
      Replay q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w b → eval w v = F w (ws.map w))) →
    ∃ r b, ((Universal.Merkle.open pool tree queries rowWords fold).run t).run s =
        some ((r, { t with cursor := { t.cursor with proof := rest } }), b) ∧
      Allocated b ∧ s.values.size ≤ b.values.size ∧ (∀ i < s.values.size, b.values[i]! = s.values[i]!) ∧
      (∀ w, Agrees w b → Holds w s → Holds w b) ∧
      b.constants[(0 : UInt64)]? = some 0 ∧
      LeafClaims.Appended { pool with nodes := r.2.nodes } r.2 tree rowWords queries queries.length b ∧
      ListBound r.1 b ∧ r.1.length = queries.length ∧
      (∃ nodes : List Universal.Merkle.Node, r.2.nodes = pool.nodes ++ nodes.toArray ∧
        (nodes.map HashPool.nodeModel).Perm (HashPool.treeNodes honest node)) ∧
      ∀ w, Agrees w b → Holds w s → ∃ o part, r.2.openings.back? = some o ∧ LeafClaims.Adds w pool r.2 part ∧
        part.trees = [openingTree w o honest.height] ∧ (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
        OpeningFits w o honest.height leafWords row ∧ (∀ q ∈ honest.positions, firstLeaf w o q = honest.leafAt q) ∧
        r.1.map (eval w) = (positionsAt w o).map fun q => F w ((firstLeaf w o q).map K.lane)
  inactive : ∀ {s : Builder} {t : Transcript} (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (queries : List Val) (rowWords : OneHot) (leafWords : Nat) (fold : List Word → Build Val)
    (F : (Word → UInt64) → List UInt64 → E),
    Allocated s → s.constants[(0 : UInt64)]? = some 0 → t.reads = false → ListBound queries s → queries ≠ [] →
    Bounded tree.root s → ValBound tree.active s → OneHotBound tree.height s → OneHotBound rowWords s →
    LeafClaims.InK tree.active → (∀ x ∈ tree.height.entries, LeafClaims.InK x) →
    tree.height.low + tree.height.entries.length ≤ 64 → 0 < tree.height.entries.length →
    0 < rowWords.high → rowWords.high ≤ leafWords → tree.number < 2 ^ 31 → tree.height.value ≤ 64 →
    rowWords.value ≤ leafWords → (∃ height, OneHotReads (hints s) tree.height height) →
    (∃ row, OneHotReads (hints s) rowWords row) →
    eval (hints s) tree.active = 0 → (∀ v ∈ queries, eval (hints s) v = 0) →
    (∀ ws q, Allocated q → q.constants[(0 : UInt64)]? = some 0 → s.values.size ≤ q.values.size →
      (∀ i ∈ ws, i < q.values.size) → ws.length = leafWords →
      Replay q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w b → eval w v = F w (ws.map w))) →
    ∃ r b, ((Universal.Merkle.open pool tree queries rowWords fold).run t).run s = some ((r, t), b) ∧
      Allocated b ∧ s.values.size ≤ b.values.size ∧ (∀ i < s.values.size, b.values[i]! = s.values[i]!) ∧
      (∀ w, Agrees w b → Holds w s → Holds w b) ∧
      b.constants[(0 : UInt64)]? = some 0 ∧ LeafClaims.Appended pool r.2 tree rowWords queries queries.length b ∧
      ListBound r.1 b ∧ r.1.length = queries.length ∧ r.2.nodes = pool.nodes ∧
      ∀ w, Agrees w b → Holds w s → ∃ part, LeafClaims.Adds w pool r.2 part ∧ part.trees = [] ∧
        ∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead

/-- The replay direction of the levels and the last part. Take an accepting stock opening of a class `c` with level-0
rows of `lanes` words, from a stock state synchronized with the start, whose only root is the root of the opening.
Where the ladder reads as `c` at each assignment that agrees with the start, and the hints of the height one-hots of
the levels of `c` and of the lanes are the heights and `lanes`, the recording succeeds and ends synchronized with the
end of the stock run. It reads the active front words, and the stock bytes of the opened trees from the end of the
proof, the last level's bytes first. Each level adds one opening, with a given record for each query slot and one taken
record. At each assignment that agrees with the end, the pool after the levels holds a part of the value model for
each opening (`LevelOpening`), with dead free claims. The tree of each level of `c` has the stock labelling `node` of
its number, the positions of the class's queries and the stock bytes of its level, and the units of the pool are the
units of the stock paths of these trees. -/
def LevelsAndLastForward : Prop :=
  ∀ {s : Builder} {t : Transcript} {q q' : VerifierProgramState} (opening : Universal.Opening) (c : Config)
    (lanes : Nat) (G : List E → E),
    Synchronized s t q → t.sponge.pending = [] → t.reads = true → s.constants[(0 : UInt64)]? = some 0 →
    ValBound opening.target s → Bounded opening.root s → LadderCells opening.ladder s → LadderShape opening.ladder →
    (∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0) →
    (∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x) →
    (∀ slot ∈ opening.ladder.levels, slot.height.value ≤ 64) →
    (∀ top, opening.ladder.top = some top → opening.ladder.lanes.high ≤ 2 ^ top.folds[0]!) →
    0 < opening.ladder.lanes.high →
    (∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q → pt.length = opening.ladder.stack.high →
      q.constants[(0 : UInt64)]? = some 0 →
      Replay q (opening.basis pt) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) →
    (∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes ∧
      WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G ∧
      q.roots = [(opening.root.map w, classHeight c 0, classLeaf c 0, lanes)]) →
    opening.ladder.lanes.value = lanes →
    (∀ i slot, opening.ladder.levels[i]? = some slot → i < c.folds.length → slot.height.value = classHeight c i) →
    lanes ≤ 2 ^ c.folds[0]! →
    stockRun (whirLevels c.logN c.folds[0]! G 0 c.levels ⟨eval (hints s) opening.target, [], []⟩) q = some ((), q') →
    ∃ r u b back, ((levelsAndLast opening).run t).run s = some ((r, u), b) ∧ Synchronized b u q' ∧
      PrefixU s t b u back ∧ b.constants[(0 : UInt64)]? = some 0 ∧ HashPool.PoolBound r.2 b ∧ r.2.units = #[] ∧
      r.2.openings.size = opening.ladder.levels.length ∧ r.2.takes.size = opening.ladder.levels.length ∧
      r.2.gives.size = (opening.ladder.levels.map (·.queries.length)).sum ∧
      ∀ w, Agrees w b →
        ∃ parts, parts.length = r.2.openings.size ∧ AddsAll w {} r.2 parts ∧
          (∀ i o part, r.2.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) ∧
          (∀ part ∈ parts, ∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
          ∃ (node : Nat → Nat → Nat → Digest256) (backs : List Bytes), backs.length = c.folds.length ∧
            back = backs.reverse.flatten ∧
            (∀ i part tree, parts[i]? = some part → part.trees = [tree] → Labelled tree (node i) ∧
              tree.positions ≠ [] ∧ (∀ x ∈ tree.positions, x < 2 ^ tree.height) ∧
              (∃ xs : List Nat, xs.length = c.queries[i]! ∧ ∀ x, x ∈ tree.positions ↔ x ∈ xs) ∧
              backs.getD i [] = prunedBytes (node i) tree.leafAt tree.height tree.positions) ∧
            (r.2.nodes.toList.map HashPool.nodeModel).Perm
              ((parts.flatMap (·.trees)).flatMap fun tree => HashPool.treeNodes tree (node tree.number))

end VerifierCircuit.Proof
