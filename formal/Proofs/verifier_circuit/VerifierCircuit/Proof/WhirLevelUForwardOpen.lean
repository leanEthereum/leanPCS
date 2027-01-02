module

public import VerifierCircuit.Proof.WhirLevelUNaturalWeights

public import VerifierCircuit.Proof.WhirLevelUForwardLevel
public import VerifierCircuit.Proof.WhirForward
public import VerifierCircuit.Proof.MerkleHonestTree
public import VerifierCircuit.Proof.WhirLevelURecordsRows

/-! # The opening of an active level from an accepting stock run

The switched opening of the tree of a level whose activity bit reads one, from the stock opening of its commitment at
the back of the proof (`rowsOpen_forward`), and the tree of the opening at each assignment as the stock tree
(`openedTree`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

private theorem queryOpenings_run {i : Nat} {xs : List Nat} {q q' : VerifierProgramState}
    {words : List (List K)} (h : stockRun (VerifierProgram.queryOpenings i xs) q = some (words, q')) :
    ∃ root height width openings, q.roots[i]? = some (root, height, width) ∧
      Id.run (openWith (m := Id) keccakF1600 root height width xs q.proof) = some (openings, q'.proof) ∧
      words = openings.map (·.leaf) ∧ q'.sponge = q.sponge ∧ q'.roots = q.roots := by
  simp only [stockRun, VerifierProgram.queryOpenings, LeanVM.Protocol.Compile.run] at h
  split at h
  · rename_i root height width hr
    simp only [bind] at h
    split at h
    · rename_i openings rest ho
      cases h
      exact ⟨root, height, width, openings, hr, ho, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- The query slots of `st` from `count` on read as slot 0 at `w`. -/
def SlotCopies (w : Word → UInt64) (st : FoldState) (count : Nat) : Prop :=
  ∀ j v cs, count ≤ j → st.values[j]? = some v → st.normalized[j]? = some cs →
    ∃ v₀ cs₀, st.values[0]? = some v₀ ∧ st.normalized[0]? = some cs₀ ∧ eval w v = eval w v₀ ∧
      cs.map (eval w) = cs₀.map (eval w)

/-- The stock positions with slot 0 copied hold slot 0 past the stock positions. -/
private theorem copied_getElem {α : Type} {xs : List α} {d : α} (n : Nat) (nonempty : xs ≠ []) {j : Nat}
    (hj : xs.length ≤ j) (hjn : j < xs.length + (n - xs.length)) :
    (xs ++ List.replicate (n - xs.length) (xs.headD d))[j]? =
      (xs ++ List.replicate (n - xs.length) (xs.headD d))[0]? := by
  rw [List.getElem?_append_right hj, List.getElem?_replicate_of_lt (by omega)]
  cases xs with
  | nil => exact absurd rfl nonempty
  | cons a l => rfl

/-- After the sums of a level whose last bit reads one, from sums that read zero, the slots from `count` on read as
slot 0 where the rows and the coordinates of the opened slots from `count` on read as slot 0. -/
theorem slotCopies_sums {w : Word → UInt64} {state r : FoldState} {last : Val} {values : List Val}
    {normalized : List (List Val)} {count rounds : Nat} (one : eval w last = 1)
    (zeros : (∀ x ∈ state.values, eval w x = 0) ∧ ∀ cs ∈ state.normalized, ∀ x ∈ cs, eval w x = 0)
    (lengths : r.values.length = state.values.length ∧ state.values.length = state.normalized.length ∧
      ∀ cs ∈ state.normalized, cs.length = rounds)
    (hne : values ≠ []) (hnl : normalized.length = values.length)
    (copyValues : ∀ j, count ≤ j → j < values.length → (values.map (eval w))[j]? = (values.map (eval w))[0]?)
    (copyCoords : ∀ j, count ≤ j → j < normalized.length →
      (normalized.map (List.map (eval w)))[j]? = (normalized.map (List.map (eval w)))[0]?)
    (sums : ∀ j v₀ cs₀, state.values[j]? = some v₀ → state.normalized[j]? = some cs₀ →
      ∀ y ys, values[if j < values.length then j else 0]? = some y →
        normalized[if j < values.length then j else 0]? = some ys →
      ∃ v cs, r.values[j]? = some v ∧ r.normalized[j]? = some cs ∧
        eval w v = eval w v₀ + eval w last * eval w y ∧
        cs.map (eval w) = List.zipWith (fun a b => a + eval w last * b) (cs₀.map (eval w))
          (ys.map (eval w)) ++ (cs₀.drop ys.length).map (eval w)) :
    SlotCopies w r count := by
  obtain ⟨zv, zn⟩ := zeros
  obtain ⟨lv, lvn, lcs⟩ := lengths
  have pick (i : Nat) : (if i < values.length then i else 0) < values.length := by
    split
    · assumption
    · exact List.length_pos_of_ne_nil hne
  have slot (i : Nat) (hi : i < r.values.length) : ∃ v cs, r.values[i]? = some v ∧ r.normalized[i]? = some cs ∧
      (values.map (eval w))[if i < values.length then i else 0]? = some (eval w v) ∧
      ∃ ys, (normalized.map (List.map (eval w)))[if i < values.length then i else 0]? = some ys ∧
        cs.map (eval w) = List.zipWith (fun a b => a + 1 * b) (List.replicate rounds 0) ys ++
          (List.replicate rounds (0 : E)).drop ys.length := by
    have hi₀ : i < state.values.length := lv ▸ hi
    have hi₁ : i < state.normalized.length := lvn ▸ hi₀
    have hp := pick i
    obtain ⟨v, cs, hv, hcs, ev, ecs⟩ := sums i _ _ (List.getElem?_eq_getElem hi₀) (List.getElem?_eq_getElem hi₁) _ _
      (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem (hnl ▸ hp))
    have z₀ : (state.normalized[i]).map (eval w) = List.replicate rounds 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨by rw [List.length_map, lcs _ (List.getElem_mem _)], fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact zn _ (List.getElem_mem _) y hy
    refine ⟨v, cs, hv, hcs, ?_, _, by rw [List.getElem?_map, List.getElem?_eq_getElem (hnl ▸ hp)]; rfl, ?_⟩
    · rw [List.getElem?_map, List.getElem?_eq_getElem hp, ev, zv _ (List.getElem_mem _), one, zero_add, one_mul]
      rfl
    · rw [ecs, List.map_drop, z₀, one, List.length_map]
  intro j v cs hj hv hcs
  have hjr : j < r.values.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨v', cs', hv', hcs', ev, ys, hys, ecs⟩ := slot j hjr
  obtain ⟨v₀, cs₀, hv₀, hcs₀, ev₀, ys₀, hys₀, ecs₀⟩ := slot 0 (by omega)
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  obtain rfl := Option.some.inj (hcs.symm.trans hcs')
  have zero : (if 0 < values.length then 0 else 0) = 0 := by split <;> rfl
  rw [zero] at ev₀ hys₀
  have same : (values.map (eval w))[if j < values.length then j else 0]? = (values.map (eval w))[0]? ∧
      (normalized.map (List.map (eval w)))[if j < values.length then j else 0]? =
        (normalized.map (List.map (eval w)))[0]? := by
    split
    · exact ⟨copyValues j hj ‹_›, copyCoords j hj (hnl ▸ ‹_›)⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨v₀, cs₀, hv₀, hcs₀, Option.some.inj ((ev.symm.trans same.1).trans ev₀), ?_⟩
  obtain rfl := Option.some.inj ((hys.symm.trans same.2).trans hys₀)
  rw [ecs, ecs₀]

/-- What the opening of a level's tree adds to the pool `pool`, which gives `after`, at the builder `b`: the stock tree
`honest` with the labelling `node` and the committed row of each leaf, the records, the units of the stock
paths, and at each agreeing assignment a part of the value model with the tree of the opening and dead free claims.
The tree of the opening has the stock leaves at the stock positions, and its positions are these positions with slot 0
copied. -/
structure LevelOpened (pool after : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (rowWords : OneHot)
    (positions : List Val) (leafWords : Nat) (honest : HashPool.Tree) (node : Nat → Nat → Digest256) (b : Builder) :
    Prop where
  labelled : Labelled honest node
  shape : ∀ x ∈ honest.positions, (honest.leafAt x).length = rowWords.value
  appended : LeafClaims.Appended { pool with nodes := after.nodes } after tree rowWords positions positions.length b
  nodes : ∃ nodes : List Universal.Merkle.Node, after.nodes = pool.nodes ++ nodes.toArray ∧
    (nodes.map HashPool.nodeModel).Perm (HashPool.treeNodes honest node)
  parts : ∀ w, Agrees w b → ∃ o part, after.openings.back? = some o ∧ LeafClaims.Adds w pool after part ∧
    part.trees = [openingTree w o honest.height] ∧ (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
    OpeningFits w o honest.height leafWords rowWords.value ∧
    (∀ x ∈ honest.positions, (firstLeaf w o x).take rowWords.value = honest.leafAt x) ∧
    positionsAt w o = honest.positions ++
      List.replicate (positions.length - honest.positions.length) (honest.positions.headD 0)

theorem LevelOpened.grow {pool after : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree} {rowWords : OneHot}
    {positions : List Val} {leafWords : Nat} {honest : HashPool.Tree} {node : Nat → Nat → Digest256} {b c : Builder}
    (h : LevelOpened pool after tree rowWords positions leafWords honest node b) (size : b.values.size ≤ c.values.size)
    (agrees : ∀ w, Agrees w c → Agrees w b) : LevelOpened pool after tree rowWords positions leafWords honest node c :=
  ⟨h.labelled, h.shape, h.appended.grow size, h.nodes, fun w hw => h.parts w (agrees w hw)⟩

/-- The switched opening of a level's tree where the activity bit reads one, from a stock opening of commitment `i`
at the queries `xs`. The recording reads the stock bytes of a labelled tree from the back of the proof and ends
synchronized with the stock. At each agreeing assignment the pool part has the tree of the opening, whose positions are
the queries with slot 0 copied and whose leaves are the stock leaves. -/
theorem rowsOpen_forward (merkle : OpenForward) {s : Builder} {t : Transcript} {q q' : VerifierProgramState}
    (sync : Synchronized s t q) (empty : t.sponge.pending = []) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    {positions : List Val} {rowWords : OneHot} {leafWords : Nat} {fold : List Word → Build Val}
    {F : (Word → UInt64) → List UInt64 → E} {i : Nat} {xs : List Nat} {words : List (List K)}
    (stock : stockRun (VerifierProgram.queryOpenings i xs) q = some (words, q'))
    (hroot : q.roots[i]? = some (((tree.root.map (hints s)), tree.height.value, rowWords.value)))
    (hpos : ListBound positions s) (hr : Bounded tree.root s) (hact : ValBound tree.active s)
    (hh : OneHotBound tree.height s) (hrw : OneHotBound rowWords s) (kact : LeafClaims.InK tree.active)
    (kh : ∀ x ∈ tree.height.entries, LeafClaims.InK x) (fits : tree.height.low + tree.height.entries.length ≤ 64)
    (rows : rowWords.high ≤ leafWords) (number : tree.number < 2 ^ 31)
    (hnot : tree.active ≠ .constant 0) (act : eval (hints s) tree.active = 1)
    (height : OneHotReads (hints s) tree.height tree.height.value)
    (row : OneHotReads (hints s) rowWords rowWords.value) (nonempty : xs ≠ [])
    (below : ∀ x ∈ xs, x < 2 ^ tree.height.value)
    (values : positions.map (eval (hints s)) =
      (xs ++ List.replicate (positions.length - xs.length) (xs.headD 0)).map eOfNat)
    (hfold : ∀ ws q, Allocated q → q.constants[(0 : UInt64)]? = some 0 → s.values.size ≤ q.values.size →
      (∀ i ∈ ws, i < q.values.size) → ws.length = rowWords.high →
      Replay q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w b → eval w v = F w (ws.map w))) :
    ∃ (z : List Val × Universal.Merkle.Pool) (v : Transcript) (e : Builder) (node : Nat → Nat → Digest256)
      (leafAt : Nat → List K),
      ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t).run s =
        some ((z, v), e) ∧ Synchronized e v q' ∧ Clear v.sponge ∧ v.reads = t.reads ∧
      PrefixU s t e v (prunedBytes node leafAt tree.height.value xs) ∧
      ListBound z.1 e ∧ z.1.length = positions.length ∧
      LevelOpened pool z.2 tree rowWords positions leafWords
        ⟨tree.number, tree.root.map (hints s), tree.height.value, xs, leafAt⟩ node e ∧
      ∀ w, Agrees w e → ∀ j, xs.length ≤ j → j < positions.length →
        (z.1.map (eval w))[j]? = (z.1.map (eval w))[0]? := by
  obtain ⟨root, h', row', openings, hri, ho, -, sp, -⟩ := queryOpenings_run stock
  have e := hri.symm.trans hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [sync.proof] at ho
  obtain ⟨node, leafAt, shape, leaves, parents, roots, hopen, bytes⟩ := openWith_labelled ho
  have first : positions.map (eval (hints s)) = (xs ++ List.replicate (positions.length - xs.length)
      xs[0]!).map eOfNat := by
    rw [values]
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons a l => rfl
  obtain ⟨r, b, run, hb, sb, kept, holds, -, app, hrb, hrl, nodes, adds⟩ := merkle.active pool tree positions
    rowWords leafWords fold F ⟨tree.number, tree.root.map (hints s), tree.height.value, xs, leafAt⟩
    rowWords.value node sync.allocated zero reads hpos hr hact hh hrw kact kh fits rows rfl number rfl rfl
    rfl act height row nonempty below first ⟨ho, shape, ⟨leaves, parents, roots⟩, hopen, bytes⟩ hfold
  have agrees (w : Word → UInt64) (hw : Agrees w b) : Agrees w s := fun j hj => (hw j (by omega)).trans (kept j hj)
  obtain ⟨z, v, e, zrun, hz, he, be, agrees', honest, hv, hzb, hzl, vcursor, vfront, vreads, ⟨us, hus, rus⟩,
      vpending, law⟩ := rows_run sync.ready hact hnot empty (.inr act)
    (u := { t with cursor := { t.cursor with proof := q'.proof } }) (by rw [ite_eq_left act]; exact run)
    (by rw [ite_eq_left act]) hb sb agrees (fun w hw => holds w hw (sync.honest w (agrees w hw)))
    (sync.ready.grow sb) hrb hrl
  rw [ite_eq_left act] at vcursor
  have back (w : Word → UInt64) (hw : Agrees w e) : Agrees w s := agrees w (agrees' w hw)
  have parts (w : Word → UInt64) (hw : Agrees w e) : ∃ o part, z.2.openings.back? = some o ∧
      LeafClaims.Adds w pool z.2 part ∧ part.trees = [openingTree w o tree.height.value] ∧
      (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧
      OpeningFits w o tree.height.value leafWords rowWords.value ∧
      (∀ x ∈ xs, (firstLeaf w o x).take rowWords.value = leafAt x) ∧
      positionsAt w o = xs ++ List.replicate (positions.length - xs.length) (xs.headD 0) ∧
      z.1.map (eval w) = (positionsAt w o).map fun x => F w ((firstLeaf w o x).map K.lane) := by
    obtain ⟨o, part, ho', hadds, htrees, hdead, hfits, hleaf, hvals⟩ := adds w (agrees' w hw)
      (sync.honest w (back w hw))
    obtain ⟨cells, hopen', -⟩ := app.openings
    rw [hopen', Array.back?_push] at ho'
    obtain rfl := Option.some.inj ho'
    refine ⟨_, part, by rw [hz, hopen', Array.back?_push], hz ▸ hadds, htrees, hdead, hfits, hleaf, ?_, ?_⟩
    · have same : positions.map (eval w) = positions.map (eval (hints s)) :=
        List.map_congr_left fun x hx => eval_agrees (hpos x hx) (back w hw)
      have small : ∀ x ∈ xs ++ List.replicate (positions.length - xs.length) (xs.headD 0), x < 2 ^ 64 := by
        intro x hx
        have deep := hfits.deep
        rcases List.mem_append.mp hx with hx | hx
        · exact (below x hx).trans_le (Nat.pow_le_pow_right (by decide) deep)
        · obtain rfl := List.eq_of_mem_replicate hx
          cases xs with
          | nil => exact absurd rfl nonempty
          | cons a l => exact (below a List.mem_cons_self).trans_le (Nat.pow_le_pow_right (by decide) deep)
      have e : positions.map (fun x => (eval w x).c0.lane.toNat) =
          (xs ++ List.replicate (positions.length - xs.length) (xs.headD 0)).map
            fun x => (eOfNat x).c0.lane.toNat := by
        have := congrArg (List.map fun y : E => y.c0.lane.toNat) (same.trans values)
        simpa only [List.map_map, Function.comp_def] using this
      show positions.map (fun x => (eval w x).c0.lane.toNat) = _
      rw [e]
      exact (List.map_congr_left fun x hx => eOfNat_toNat (small x hx)).trans (by simp)
    · rw [← hvals]
      simpa [act] using (law w hw).2
  refine ⟨z, v, e, node, leafAt, zrun, ⟨he, hv, honest, by rw [vcursor], by rw [vcursor]; exact sync.live,
    fun w hw => by rw [sp, (law w hw).1]; exact sync.sponge w (back w hw)⟩, ⟨vpending, hv.2⟩, vreads,
    ⟨sb.trans be, back, vreads, [], us, by simp [vfront], hus, fun x hx => by simp [vfront, (rus x hx).1, (rus x hx).2],
      fun w _ => by simp [activeWords, frontBytes, vcursor, bytes]⟩, hzb, hzl,
    ⟨⟨leaves, parents, roots⟩, shape, hz ▸ app.grow be, hz ▸ nodes, fun w hw => ?_⟩, fun w hw j hj hjl => ?_⟩
  · obtain ⟨o, part, a, b, c, d, f, g, h, -⟩ := parts w hw
    exact ⟨o, part, a, b, c, d, f, g, h⟩
  obtain ⟨o, -, -, -, -, -, -, -, hpos', hvals⟩ := parts w hw
  rw [hvals, hpos', List.getElem?_map, List.getElem?_map, copied_getElem _ nonempty hj (by omega)]

/-- Positions with the same members and leaves that agree at them give the same pruned bytes. -/
theorem prunedBytes_congr (node : Nat → Nat → Digest256) {leafAt leafAt' : Nat → List K} (height : Nat)
    {ps qs : List Nat} (members : ∀ x, x ∈ ps ↔ x ∈ qs) (leaves : ∀ x ∈ ps, leafAt x = leafAt' x) :
    prunedBytes node leafAt height ps = prunedBytes node leafAt' height qs := by
  have rows : LeanVM.Protocol.Compile.leafRows leafAt (LeanVM.Protocol.Compile.distinctPositions qs) =
      LeanVM.Protocol.Compile.leafRows leafAt' (LeanVM.Protocol.Compile.distinctPositions qs) :=
    List.map_congr_left fun x hx => by
      rw [leaves x ((members x).mpr (LeanVM.Protocol.Compile.mem_distinctPositions.mp hx))]
  rw [prunedBytes_members node leafAt height members, prunedBytes, prunedTokens, prunedBytes, prunedTokens, rows]

/-- A tree with the root and the height of a labelled stock tree, the stock positions `xs` as its members and the
stock leaves at them is labelled as the stock tree and has its pruned bytes, and the stock reader accepts them. -/
theorem openedTree {node : Nat → Nat → Digest256} {leafAt : Nat → List K} {number height row : Nat}
    {root : Digest256} {xs : List Nat} {t : HashPool.Tree}
    (labelled : Labelled ⟨number, root, height, xs, leafAt⟩ node)
    (shape : ∀ x ∈ xs, (leafAt x).length = row)
    (hroot : t.root = root) (hheight : t.height = height) (members : ∀ x, x ∈ t.positions ↔ x ∈ xs)
    (leaves : ∀ x ∈ xs, t.leafAt x = leafAt x) :
    Labelled t node ∧ prunedBytes node leafAt height xs = prunedBytes node t.leafAt t.height t.positions ∧
      OpensAt t row (prunedBytes node leafAt height xs) := by
  subst hroot hheight
  have tree : Labelled t node :=
    ⟨fun x hx => by rw [leaves x ((members x).mp hx)]; exact labelled.leaves x ((members x).mp hx),
      fun k hk x hx => labelled.parents k hk x ((members x).mp hx),
      fun x hx => labelled.roots x ((members x).mp hx)⟩
  have same := prunedBytes_congr node t.height (fun x => (members x).symm) fun x hx => (leaves x hx).symm
  refine ⟨tree, same, fun rest => ⟨t.positions.map fun x => ⟨x, t.leafAt x, pathAt node t.height x⟩, ?_, by simp⟩⟩
  rw [same]
  exact openWith_pruned node t.leafAt t.root t.height row t.positions rest
    (fun x hx => by rw [leaves x ((members x).mp hx)]; exact shape x ((members x).mp hx)) tree.leaves tree.parents
    tree.roots

/-- The row selector returned by `rows_choice` in a level of the ladder. -/
abbrev levelRowWords (k count : Nat) (lanes : OneHot) : OneHot :=
  if k = 0 then lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩

/-- The opening and the end of an active level after its head `h`, from the stock opening of commitment `k` at the
queries `xs`. -/
theorem levelTail_forward (merkle : OpenForward) {s : Builder} {t : Transcript} {q q' : VerifierProgramState}
    (sync : Synchronized s t q) (clear : Clear t.sponge) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) (state : FoldState) (pool : Universal.Merkle.Pool) (slot : Level)
    (k count logN leafWords : Nat) (lanes : OneHot) (h : LevelHead) {xs : List Nat} {words : List (List K)}
    (stock : stockRun (VerifierProgram.queryOpenings k xs) q = some (words, q'))
    (hroot : q.roots[k]? = some (((state.root.map (hints s)), slot.height.value, (levelRowWords k count lanes).value)))
    (hleaf : leafWords = if k = 0 then 2 ^ count else 3 * 2 ^ count)
    (head : HeadBound slot state.folds.length count h s) {rounds slots : Nat}
    (hb : FoldShapeBound logN rounds slots state s)
    (hresLength : 4 * slot.blocks.length ≤ 2 ^ rounds)
    (hoodLength : h.lambda ≠ .constant 0 → h.rounds.2.length + h.next.1.2.length = logN)
    (cells : SlotBound slot s) (kact : LeafClaims.InK slot.active)
    (kh : ∀ x ∈ slot.height.entries, LeafClaims.InK x) (fits : slot.height.low + slot.height.entries.length ≤ 64)
    (hrw : OneHotBound (levelRowWords k count lanes) s)
    (rows : (levelRowWords k count lanes).high ≤ leafWords)
    (number : k < 2 ^ 31)
    (hnot : slot.active ≠ .constant 0) (act : eval (hints s) slot.active = 1)
    (height : OneHotReads (hints s) slot.height slot.height.value)
    (row : OneHotReads (hints s) (levelRowWords k count lanes) (levelRowWords k count lanes).value) (nonempty : xs ≠ [])
    (below : ∀ x ∈ xs, x < 2 ^ slot.height.value)
    (values : h.positions.map (eval (hints s)) =
      (xs ++ List.replicate (h.positions.length - xs.length) (xs.headD 0)).map eOfNat) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder) (node : Nat → Nat → Digest256)
      (leafAt : Nat → List K),
      (((liftM (levelWeights k (levelRowWords k count lanes) h.eq) : Walk (List Val)) >>= fun factors =>
        Universal.Whir.rows Universal.Merkle.openings pool ⟨k, state.root, slot.height, slot.active⟩ h.positions
        (levelRowWords k count lanes) (rowFold k factors) >>= fun opened =>
        levelEnd state slot logN h.rounds.1 h.rounds.2 h.last.1
        h.next.1.1 h.next.1.2 h.next.2.1 h.lambda h.positions opened.1 opened.2).run t).run s = some ((r, u), b) ∧
      Synchronized b u q' ∧ Clear u.sponge ∧ u.reads = t.reads ∧
      PrefixU s t b u (prunedBytes node leafAt slot.height.value xs) ∧
      LevelOpened pool r.2 ⟨k, state.root, slot.height, slot.active⟩ (levelRowWords k count lanes) h.positions leafWords
        ⟨k, state.root.map (hints s), slot.height.value, xs, leafAt⟩ node b ∧
      ∀ w, Agrees w b → eval w slot.last = 1 → (∀ x ∈ state.values, eval w x = 0) →
        (∀ cs ∈ state.normalized, ∀ x ∈ cs, eval w x = 0) → SlotCopies w r.1 xs.length := by
  let rowWords := levelRowWords k count lanes
  have later (hk : k ≠ 0) : rowWords.high = leafWords := by
    simp [rowWords, levelRowWords, hk, OneHot.high, hleaf]
  have first (h0 : k = 0) : rowWords.entries ≠ [] ∧ rowWords.high ≤ h.eq.length := by
    simp only [rowWords]
    refine ⟨List.ne_nil_of_length_pos (by have := row.1; have := row.2.1; omega), ?_⟩
    rw [head.eq.2]
    simpa only [hleaf, ite_eq_left h0] using rows
  obtain ⟨factors, bw, runw, hbw, sw, hf, flen, _⟩ :=
    levelWeights_replay sync.allocated k hrw head.eq.1 first fun hk => by
      rw [later hk, hleaf, ite_eq_right hk, head.eq.2]
  have zw := KeepsPorts.eq (inv := zeroCached) (levelWeights_ports (inv := zeroCached) k rowWords h.eq) runw zero
  have syncw : Synchronized bw t q :=
    ⟨hbw, sync.ready.lift sw, sw.honest sync.honest, sync.proof, sync.live, fun w hw => sync.sponge w (sw.agrees hw)⟩
  have hw : Agrees (hints bw) s := sw.agrees (fun _ _ => rfl)
  have same := hb.root.map_hints hw
  rw [same] at hroot
  have valuesw : h.positions.map (eval (hints bw)) =
      (xs ++ List.replicate (h.positions.length - xs.length) (xs.headD 0)).map eOfNat :=
    (List.map_congr_left fun x hx => eval_agrees (head.positions.1 x hx) hw).trans values
  obtain ⟨z, v, e, node, leafAt, zrun, sync', clear', vreads, pre, hz1, hzl, opened, copies⟩ :=
    rowsOpen_forward merkle syncw clear.1 reads zw pool ⟨k, state.root, slot.height, slot.active⟩
    (fold := rowFold k factors) (F := fun w ws => LeanVM.Protocol.Verifier.dot (factors.map (eval w)) (rowLanes k ws))
    stock hroot
    (listBound_grow head.positions.1 sw.size) (hb.root.grow sw.size) (valBound_grow cells.1 sw.size)
    (cells.2.2.2.1.grow sw.size) (hrw.grow sw.size) kact kh fits rows number hnot
    ((eval_agrees cells.1 hw).trans act) (OneHotReads.agrees cells.2.2.2.1 height hw)
    (OneHotReads.agrees hrw row hw) nonempty below valuesw
    (fun ws q hq zq sq hws hl => rowFold_replay hq zq k rowWords.high (listBound_grow hf sq) flen ws hws hl)
  have ne : z.1 ≠ [] := by
    have := congrArg List.length values
    simp only [List.length_map, List.length_append] at this
    have : xs.length ≠ 0 := fun h0 => nonempty (List.length_eq_zero_iff.mp h0)
    intro hz
    rw [hz, List.length_nil] at hzl
    omega
  have se := sw.size.trans pre.size
  obtain ⟨⟨r, u⟩, b, run, alloc, ext, hu, hr⟩ := levelEnd_lifted (t := v) sync'.allocated state slot logN h.next.1.1
    h.rounds.2 h.next.1.2 z.1 z.2 (valBound_grow head.claim se) (valBound_grow head.value se)
    (valBound_grow head.lambda.1 se) (valBound_grow cells.2.1 se) (listBound_grow cells.2.2.2.2.2.1 se)
    (listBound_grow head.positions.1 se) head.positions.2 (listBound_grow hb.residual.1 se)
    (listBound_grow hb.values.1 se) (fun cs hcs => listBound_grow (hb.normalized.1 cs hcs).1 se)
    (listBound_grow head.residual.1 se) hz1 hzl ne
  dsimp only at hu hr
  subst hu
  have law := ((levelEnd_kept sync'.allocated sync'.ready state slot h.rounds.1 h.rounds.2 h.last.1 h.next.1.1
    h.next.1.2 h.next.2.1 h.lambda h.positions z.1 z.2 (hb.grow se) (valBound_grow head.claim se)
    (listBound_grow head.folds.1 se) (listBound_grow head.residual.1 se) (by rw [head.residual.2]; exact hresLength)
    (head.root.grow se) (listBound_grow head.ood.1 se) (by rw [head.ood.2] at hoodLength ⊢; exact hoodLength)
    (valBound_grow head.value se) (valBound_grow head.lambda.1 se) (listBound_grow head.positions.1 se) hz1
    (valBound_grow cells.2.1 se) (listBound_grow cells.2.2.2.2.2.1 se)).check run).2.2
  obtain ⟨cells', units, hfront, hunits, hrange, bytes⟩ := pre.bytes
  refine ⟨r, u, b, node, leafAt, (walk_bind_run (walk_lift_run runw)).trans ((walk_bind_run zrun).trans run),
    ⟨alloc, sync'.ready.lift ext,
    ext.honest sync'.honest, sync'.proof, sync'.live, fun w hw => sync'.sponge w (ext.agrees hw)⟩, clear', vreads,
    ⟨se.trans ext.size, fun w hw => sw.agrees (pre.agrees w (ext.agrees hw)),
      pre.reads, cells', units, hfront, hunits, hrange,
      fun w hw => bytes w (ext.agrees hw)⟩, by rw [hr, same]; exact opened.grow ext.size fun w hw => ext.agrees hw,
    fun w hw one zv zn => ?_⟩
  obtain ⟨-, -, -, -, normalized, coords, hnl, sums⟩ :=
    (law.2 w (baseWords_of_agrees alloc hw) (ext.honest sync'.honest w hw)).2
  have ws : Agrees w s := sw.agrees (pre.agrees w (ext.agrees hw))
  have reads : h.positions.map (eval w) =
      (xs ++ List.replicate (h.positions.length - xs.length) (xs.headD 0)).map eOfNat :=
    (List.map_congr_left fun x hx => eval_agrees (head.positions.1 x hx) ws).trans values
  have plen := congrArg List.length values
  simp only [List.length_map, List.length_append, List.length_replicate] at plen
  refine slotCopies_sums (values := z.1) (rounds := rounds) one ⟨zv, zn⟩
    ⟨law.1.2.2.1.values.2.trans hb.values.2.symm, hb.values.2.trans hb.normalized.2.symm,
      fun cs hcs => (hb.normalized.1 cs hcs).2⟩ ne (hnl.trans hzl.symm)
    (fun j hj hjl => copies w (ext.agrees hw) j hj (hzl ▸ hjl)) (fun j hj hjl => ?_) sums
  rw [coords _ reads, List.getElem?_map, List.getElem?_map, copied_getElem _ nonempty hj (by omega)]

end VerifierCircuit.Proof
