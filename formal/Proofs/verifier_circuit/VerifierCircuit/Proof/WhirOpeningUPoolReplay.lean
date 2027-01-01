module

public import VerifierCircuit.Proof.WhirLevelUForward
public import VerifierCircuit.Proof.WhirOpeningUPool
public import VerifierCircuit.Proof.WhirOpeningUPoolFits
public import VerifierCircuit.Proof.PoolForward
import VerifierCircuit.Proof.WhirLevelUKeptOpen
public import VerifierCircuit.Proof.MerkleTruncate

open LeanPCS

/-! # The close of the pool from an accepting stock run

The replay direction of `verifyWhir` on the pool (`verifyWhir_forwardU`). After the levels, the pool holds the units
of the stock paths of the trees of the class and the claims of their openings (`LevelsAndLastForward`). These fit the
sizes of the pool (`HashPool.fits_of_labelled`, with `Ladder.pool_fits` for the units), so the close holds at the
honest witness (`HashPool.pool_forward`). The units of the closed pool start with the units of the stock paths, so the
serializer writes the stock bytes of each tree (`HashPool.prunedBytes_read`), which are the back bytes of the levels.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder)
open LeanPcs.Protocol.Compile (distinctPositions distinctPositions_pairwise mem_distinctPositions)

private theorem run_bind_eq {α β : Type} {f : Walk α} {g : α → Walk β} {t t' : Transcript} {s s' : Builder} {a : α}
    (h : (f.run t).run s = some ((a, t'), s')) : ((f >>= g).run t).run s = ((g a).run t').run s' := by
  rw [StateT.run_bind, StateT.run_bind, h]
  rfl

private theorem lift_run {α : Type} {g : Build α} {t : Transcript} {s b : Builder} {a : α}
    (h : g.run s = some (a, b)) : ((liftM g : Walk α).run t).run s = some ((a, t), b) := by
  show (g >>= fun a => pure (a, t)).run s = _
  rw [StateT.run_bind, h]
  rfl

/-- The sizes of the pool of a ladder are its units, one root for each level and one entry for each query slot. -/
private theorem pool_new {ladder : Ladder} {sizes : Universal.Merkle.Sizes} (h : ladder.pool = some sizes) :
    Universal.Merkle.Sizes.new sizes.units ladder.levels.length (ladder.levels.map (·.queries.length)).sum =
      some sizes := by
  unfold Universal.Whir.Ladder.pool at h
  obtain ⟨units, -, h⟩ := Option.bind_eq_some_iff.mp h
  have e := h
  unfold Universal.Merkle.Sizes.new at e
  by_cases fits : units < 2 ^ 31 ∧ (List.length ladder.levels ≤ 2 ^ 31)
  · simp only [fits, guard, and_self, ↓reduceIte] at e
    cases e
    exact h
  · simp only [guard, fits, ↓reduceIte] at e
    simp at e

/-- A sum over the trees of parts whose part `i` adds at most `bound i` below `n` and nothing from `n` on. -/
private theorem trees_sum_le (f : HashPool.Tree → ℕ) (bound : ℕ → ℕ) (n : ℕ) :
    ∀ (parts : List (HashPool.Pool K K)) (k : ℕ),
      (∀ i part, parts[i]? = some part → (part.trees.map f).sum ≤ if k + i < n then bound (k + i) else 0) →
      ((parts.flatMap (·.trees)).map f).sum ≤ ((List.range' k (n - k)).map bound).sum
  | [], _, _ => Nat.zero_le _
  | part :: parts, k, h => by
    have h0 := h 0 part rfl
    have ih := trees_sum_le f bound n parts (k + 1) fun i p hp => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) p hp
    rw [List.flatMap_cons, List.map_append, List.sum_append]
    by_cases hk : k < n
    · rw [show n - k = n - (k + 1) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]
      simp only [Nat.add_zero, hk, ↓reduceIte] at h0
      omega
    · simp only [Nat.add_zero, hk, ↓reduceIte] at h0
      rw [show n - (k + 1) = 0 by omega] at ih
      rw [show n - k = 0 by omega]
      simp only [List.range'_zero, List.map_nil, List.sum_nil] at ih ⊢
      omega

private theorem pathNodes_members {h : ℕ} {ps ps' : List ℕ} (hm : ∀ q, q ∈ ps ↔ q ∈ ps') :
    HashPool.pathNodes h ps = HashPool.pathNodes h ps' := by
  unfold HashPool.pathNodes
  rw [distinctPositions_eq hm]

private theorem guard_walk_run {p : Prop} [Decidable p] (hp : p) (t : Transcript) (s : Builder) :
    ((guard p : Walk Unit).run t).run s = some (((), t), s) := by
  simp only [guard, hp, ↓reduceIte]
  rfl

/-- The replay direction of `verifyWhir` on the pool. Take an accepting stock opening of the class `c` with the
hypotheses of `LevelsAndLastForward`. The recording succeeds and ends synchronized with the end of the stock run. It
reads the active front words and, from the end of the proof, the bytes `back`. At each assignment that agrees with the
end, `back` are the bytes of the back tokens of the closed pool. -/
theorem verifyWhir_forwardU (levels : LevelsAndLastForward) {s : Builder} {t : Transcript}
    {q q' : VerifierProgramState} (opening : Universal.Opening) (c : Config) (lanes : Nat) (G : List E → E)
    (sync : Synchronized s t q) (pending : t.sponge.pending = []) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) (target : ValBound opening.target s) (root : Bounded opening.root s)
    (cells : LadderCells opening.ladder s) (shape : LadderShape opening.ladder)
    (active : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0)
    (inK : ∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (heights : ∀ slot ∈ opening.ladder.levels, slot.height.value ≤ 64)
    (lanesTop : ∀ top, opening.ladder.top = some top → opening.ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (lanesHigh : 0 < opening.ladder.lanes.high)
    (basis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → q.constants[(0 : UInt64)]? = some 0 →
      Replay q (opening.basis pt) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0))
    (readsAt : ∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes ∧
      WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G ∧
      q.roots = [(opening.root.map w, classHeight c 0, classLeaf c 0, lanes)])
    (lanesValue : opening.ladder.lanes.value = lanes)
    (heightValues : ∀ i slot, opening.ladder.levels[i]? = some slot → i < c.folds.length →
      slot.height.value = classHeight c i)
    (lanesFit : lanes ≤ 2 ^ c.folds[0]!)
    (run : stockRun (whirLevels c.logN c.folds[0]! G 0 c.levels ⟨eval (hints s) opening.target, [], []⟩) q =
      some ((), q')) :
    ∃ r u b back, ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b) ∧
      Synchronized b u q' ∧ PrefixU s t b u back ∧
      ∀ w, Agrees w b → ∃ trees, rawPoolTokens r.2 w = some trees ∧ back = serializeTokens trees.flatten := by
  obtain ⟨⟨state, pool⟩, u, b, back, lrun, sync', pre, zb, bound, units, osize, tsize, gsize, parts⟩ :=
    levels opening c lanes G sync pending reads zero target root cells shape active inK heights lanesTop lanesHigh
      basis readsAt lanesValue heightValues lanesFit run
  dsimp only at bound units osize tsize gsize parts
  have mem : c ∈ opening.ladder.configs.flatten := by
    obtain ⟨k, -, hk⟩ := (readsAt (hints s) fun _ _ => rfl).1.rate
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp hk
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hrow, List.mem_of_getElem? hc⟩
  obtain ⟨top, -, hlen, -, prefixes, -⟩ := shape.top
  have hfolds : c.folds.length ≤ opening.ladder.levels.length := hlen ▸ (prefixes c mem).1.length_le
  have hpos : 0 < c.folds.length := by
    obtain ⟨r, -, hr⟩ := shape.stock c mem
    simpa [Universal.Whir.Config.folds, List.length_pos_iff] using (ladder_levels hr).1
  obtain ⟨sizes, hsizes⟩ := Option.isSome_iff_exists.mp shape.pool
  -- Part `i` at `w` has a tree only below the levels of `c`, the tree of its opening at the height of the level.
  have tree_of : ∀ (w : Word → UInt64) (parts : List (HashPool.Pool K K)), parts.length = pool.openings.size →
      (∀ i o part, pool.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) →
      ∀ i part, parts[i]? = some part → ∀ tree ∈ part.trees, i < c.folds.length ∧ part.trees = [tree] ∧
        ∃ o, pool.openings[i]? = some o ∧ tree = openingTree w o (classHeight c i) ∧ o.tree.number = i ∧
          OpeningFits w o (classHeight c i) (classLeaf c i) (classRow c lanes i) := by
    intro w parts hlen hopen i part hp tree ht
    have hi : i < pool.openings.size := hlen ▸ (List.getElem?_eq_some_iff.mp hp).1
    have lo := hopen i _ part (Array.getElem?_eq_getElem hi) hp
    by_cases hc : i < c.folds.length
    · obtain ⟨number, trees, fits⟩ := lo.active hc
      rw [trees, List.mem_singleton] at ht
      exact ⟨hc, ht ▸ trees, _, Array.getElem?_eq_getElem hi, ht, number, fits⟩
    · simp [(lo.inactive (by omega)).2] at ht
  -- Each tree of the parts at `w` is the tree of part `i` with the number `i` at the height of level `i`.
  have facts : ∀ (w : Word → UInt64) (parts : List (HashPool.Pool K K)), parts.length = pool.openings.size →
      (∀ i o part, pool.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) →
      ∀ tree ∈ parts.flatMap (·.trees), ∃ i part, parts[i]? = some part ∧ part.trees = [tree] ∧
        i < c.folds.length ∧ tree.number = i ∧ tree.height = classHeight c i ∧ tree.height ≤ 64 := by
    intro w parts hlen hopen tree ht
    obtain ⟨part, hpart, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpart
    obtain ⟨hc, one, o, -, rfl, number, fits⟩ := tree_of w parts hlen hopen i _ (List.getElem?_eq_getElem hi) _ ht
    exact ⟨i, _, List.getElem?_eq_getElem hi, one, hc, number, rfl, fits.deep⟩
  have numbers : ∀ (w : Word → UInt64) (parts : List (HashPool.Pool K K)), parts.length = pool.openings.size →
      (∀ i o part, pool.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) →
      ((parts.flatMap (·.trees)).map HashPool.Tree.number).Nodup := by
    intro w parts hlen hopen
    refine ((numbers_sublist parts 0 fun i part hp => ?_).nodup (List.nodup_range' ..))
    refine ⟨?_, fun tree ht => ?_⟩
    · by_cases ht : ∃ tree, tree ∈ part.trees
      · obtain ⟨tree, ht⟩ := ht
        simp [(tree_of w parts hlen hopen i part hp tree ht).2.1]
      · simp only [not_exists] at ht
        simp [List.eq_nil_iff_forall_not_mem.mpr ht]
    · obtain ⟨-, -, o, -, rfl, number, -⟩ := tree_of w parts hlen hopen i part hp tree ht
      simpa [openingTree] using number
  -- The plan of the close fits at the hints of the end of the levels.
  have fits : HashPool.PlanFits sizes pool.nodes.toList (HashPool.hintsAt b pool.gives)
      (HashPool.hintsAt b pool.takes) := by
    obtain ⟨parts, hlen, hadds, hopen, dead, node, backs, -, -, trees, hunits⟩ := parts (hints b) fun _ _ => rfl
    have facts := facts (hints b) parts hlen hopen
    refine HashPool.fits_of_labelled (node := node) hadds.opened (fun x hx => ?_) hunits (fun tree ht => ?_)
      (fun tree ht => ?_) (fun tree ht => ?_) (fun tree ht => ?_) (fun tree ht => ?_) ?_ ?_
    · obtain ⟨part, hpart, hx⟩ := List.mem_flatMap.mp hx
      exact dead part hpart x hx
    · obtain ⟨i, part, hp, one, -, -, -, deep⟩ := facts tree ht
      exact ⟨deep, (trees i part tree hp one).2.2.1⟩
    · obtain ⟨i, part, hp, one, -⟩ := facts tree ht
      exact (trees i part tree hp one).2.1
    · obtain ⟨i, part, hp, one, -, number, -⟩ := facts tree ht
      exact number ▸ (trees i part tree hp one).1.leaves
    · obtain ⟨i, part, hp, one, -, number, -⟩ := facts tree ht
      exact number ▸ (trees i part tree hp one).1.parents
    · obtain ⟨i, part, hp, one, -, number, -⟩ := facts tree ht
      exact number ▸ (trees i part tree hp one).1.roots
    · refine le_trans ?_ (Ladder.pool_fits hsizes mem)
      refine (trees_sum_le _ (fun i => HashPool.unionBound (classHeight c i) c.queries[i]!) c.folds.length parts 0
        fun i part hp => ?_).trans (le_of_eq (by simp [classUnits, List.range_eq_range']))
      rw [Nat.zero_add]
      by_cases ht : ∃ tree, tree ∈ part.trees
      · obtain ⟨tree, ht⟩ := ht
        obtain ⟨hc, one, o, -, rfl, -, -⟩ := tree_of (hints b) parts hlen hopen i part hp _ ht
        obtain ⟨-, -, inside, ⟨xs, hxs, hmem⟩, -⟩ := trees i part _ hp one
        simp only [one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hc, ↓reduceIte]
        rw [pathNodes_members hmem, ← hxs]
        exact HashPool.pathNodes_length_le _ xs fun x hx => inside x ((hmem x).mpr hx)
      · simp only [not_exists] at ht
        simp [List.eq_nil_iff_forall_not_mem.mpr ht]
    · rw [tsize, gsize]
      exact pool_new hsizes
  obtain ⟨closed, b', crun, hb', kb', ⟨hclosed, planned, frees, sinks, hplan, hunitsEq⟩, hholds⟩ :=
    HashPool.pool_forward sync'.allocated zb pool sizes bound fits
  refine ⟨(state.folds, closed), u, b', back, ?_, ⟨hb', sync'.ready.grow kb'.size,
    fun w hw => (hholds w hw (sync'.honest w (kb'.agrees hw)) trivial).1, sync'.proof, sync'.live,
    fun w hw => sync'.sponge w (kb'.agrees hw)⟩, ?_, fun w hw => ?_⟩
  · have ne : (!opening.ladder.levels.isEmpty) = true := by
      have : opening.ladder.levels ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hpos hfolds)
      simpa [List.isEmpty_iff] using this
    rw [verifyWhir_split, run_bind_eq (guard_walk_run ne t s), run_bind_eq lrun,
      run_bind_eq (show ((liftM opening.ladder.pool : Walk _).run u).run b = some ((sizes, u), b) by
        rw [hsizes]; rfl),
      run_bind_eq (lift_run crun)]
    rfl
  · obtain ⟨cs, us, hf, hu, hr, hbytes⟩ := pre.bytes
    exact ⟨pre.size.trans kb'.size, fun w hw => pre.agrees w (kb'.agrees hw), pre.reads, cs, us, hf, hu, hr,
      fun w hw => hbytes w (kb'.agrees hw)⟩
  -- The serializer at an assignment that agrees with the end.
  have hwb := kb'.agrees hw
  obtain ⟨parts, hlen, hadds, hopen, -, node, backs, hbl, hback, trees, hunits⟩ := parts w hwb
  have facts := facts w parts hlen hopen
  obtain ⟨-, ⟨post, hpost⟩, -⟩ := HashPool.plan_spec hplan
  have nodes : poolNodes closed w = pool.nodes.toList.map HashPool.nodeModel ++ post.map HashPool.nodeModel := by
    obtain ⟨us, hus, -, ubound⟩ := hclosed.units
    rw [units] at hus hunitsEq
    rw [← List.map_append, hpost, ← hunitsEq]
    simp only [Array.size_empty, List.drop_zero]
    unfold poolNodes
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨c0, c1, hi, hl⟩ := ubound x (by simpa [hus] using hx)
    simp only [unitNode, HashPool.unitNode, hw _ hi, hw _ hl, c0.map_hints hw, c1.map_hints hw]
  have few : ∀ tree ∈ parts.flatMap (·.trees), tree.number < 2 ^ 31 := by
    intro tree ht
    obtain ⟨i, -, -, -, hc, number, -⟩ := facts tree ht
    have := shape.numbers
    omega
  have inside : ∀ tree ∈ parts.flatMap (·.trees), tree.height ≤ 64 ∧ ∀ x ∈ tree.positions, x < 2 ^ tree.height := by
    intro tree ht
    obtain ⟨i, part, hp, one, -, -, -, deep⟩ := facts tree ht
    exact ⟨deep, (trees i part tree hp one).2.2.1⟩
  -- The back tokens of each opening of the closed pool.
  let tokens : ℕ → List Token := fun i => match pool.openings[i]? with
    | some o => if i < c.folds.length then (prunedTokens (HashPool.labels .field (poolNodes closed w)
        (openingTree w o (classHeight c i))) (firstLeaf w o) (classHeight c i) (classRow c lanes i)
        (positionsAt w o)).map (Token.mk .back) else []
    | none => []
  have raw : rawPoolTokens closed w = some ((List.range' 0 pool.openings.size).map tokens) := by
    unfold rawPoolTokens
    rw [hclosed.openings, ← Array.length_toList]
    refine mapM_index tokens _ 0 fun i o ho => ?_
    rw [Nat.zero_add]
    have ho' : pool.openings[i]? = some o := by simpa using ho
    have hi : i < parts.length := by rw [hlen]; exact (Array.getElem?_eq_some_iff.mp ho').1
    obtain ⟨part, hp⟩ : ∃ part, parts[i]? = some part := ⟨_, List.getElem?_eq_getElem hi⟩
    have lo := hopen i o part ho' hp
    simp only [tokens, ho']
    by_cases act : i < c.folds.length
    · obtain ⟨number, ptrees, fits⟩ := lo.active act
      simp only [act, ↓reduceIte]
      refine rawTreeTokens_pruned ⟨fits.active, fits.heightAt, fits.rowAt, fits.number, fits.deep, fits.firsts,
        fun q hq d hd => ⟨HashPool.honestNode .field i (classHeight c i) (node i) (classHeight c i - 1 - d)
          (q / 2 ^ (classHeight c i - d)), ?_, ?_⟩⟩
      · rw [nodes]
        refine List.mem_append_left _ (hunits.mem_iff.mpr (List.mem_flatMap.mpr ⟨openingTree w o (classHeight c i),
          List.mem_flatMap.mpr ⟨part, List.mem_of_getElem? hp, by simp [ptrees]⟩, ?_⟩))
        refine HashPool.mem_treeNodes.mpr ⟨classHeight c i - 1 - d, by simp only [openingTree]; omega, q, hq, ?_⟩
        simp only [openingTree, number, show classHeight c i - 1 - d + 1 = classHeight c i - d by omega]
      · simp only [HashPool.Node.place, HashPool.honestNode, number,
          show classHeight c i - (classHeight c i - 1 - d + 1) = d by omega]
    · simp only [act, ↓reduceIte]
      rw [rawTreeTokens_inactive]
      rw [(lo.inactive (by omega)).1]
      decide
  refine ⟨_, raw, ?_⟩
  have sides : ∀ l ∈ (List.range' 0 pool.openings.size).map tokens, ∀ tk ∈ l, tk.side = .back := by
    intro l hl tk htk
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    simp only [tokens] at htk
    split at htk
    · split at htk
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp htk
        rfl
      · simp at htk
    · simp at htk
  have each : ∀ i < pool.openings.size, serializeTokens (tokens i) = backs.getD i [] := by
    intro i hi
    obtain ⟨part, hp⟩ : ∃ part, parts[i]? = some part := ⟨_, List.getElem?_eq_getElem (hlen ▸ hi)⟩
    have ho : pool.openings[i]? = some pool.openings[i] := Array.getElem?_eq_getElem hi
    have lo := hopen i _ part ho hp
    simp only [tokens, ho]
    by_cases act : i < c.folds.length
    · obtain ⟨number, ptrees, -⟩ := lo.active act
      simp only [act, ↓reduceIte, serializeTokens_pruned, nodes]
      have ht : openingTree w pool.openings[i] (classHeight c i) ∈ parts.flatMap (·.trees) :=
        List.mem_flatMap.mpr ⟨part, List.mem_of_getElem? hp, by simp [ptrees]⟩
      refine (HashPool.prunedBytes_read (post := post.map HashPool.nodeModel) hunits (numbers w parts hlen hopen)
        few inside ht (classRow c lanes i)).trans ?_
      rw [(trees i part _ hp ptrees).2.2.2.2]
      simp only [openingTree, number]
    · simp only [act, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  have eq : (List.range' 0 pool.openings.size).map (serializeTokens ∘ tokens) =
      (List.range pool.openings.size).map fun i => backs.getD i [] := by
    rw [← List.range_eq_range']
    exact List.map_congr_left fun i hi => each i (List.mem_range.mp hi)
  rw [serializeTokens_flatten _ sides, List.map_map, hback, eq,
    ← flatten_take ((List.range pool.openings.size).map fun i => backs.getD i []) backs.length fun i hi => ?_]
  · congr 2
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    exact List.ext_getElem (by simp) fun k h₁ h₂ => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
        Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hn : i < pool.openings.size
    · rw [List.getElem?_range hn]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    · rw [List.getElem?_eq_none (by simpa using hn)]
      rfl

end VerifierCircuit.Proof
