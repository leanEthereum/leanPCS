module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.PoolKept
public import VerifierCircuit.Proof.PoolOpens
public import VerifierCircuit.Proof.WhirLevel
import Batteries.Control.Lemmas

open LeanPCS

/-! # The balance of the pool after the WHIR levels

The levels give their claims to one pool, and `verifyWhir` closes the pool once after them. Each assignment that
satisfies the closed pool balances a pool of the value model that holds the trees of the levels of the class
(`HashPool.pool_kept`, part PL-4). A balanced pool opens each tree (`Pool.Balanced.opens`) and has no free claim at an
opened leaf (`Pool.Balanced.free_off_path`), which are the conditions of the stock run of the levels
(`LevelsAndLastKept`). The serializer writes the same bytes from the units of the closed pool (`rawPoolTokens`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile

/-- `verifyWhir` on the pool is the levels and the last part, then the close of the pool. -/
theorem verifyWhir_split (opening : Universal.Opening) :
    Universal.Whir.verifyWhir Universal.Merkle.openings opening = (do
      guard !opening.ladder.levels.isEmpty
      let (state, pool) ← levelsAndLast opening
      let sizes ← liftM opening.ladder.pool
      let pool ← (Universal.Merkle.Pool.close pool sizes : Build _)
      return (state.folds, pool)) := by
  unfold Universal.Whir.verifyWhir levelsAndLast
  simp only [bind_assoc, pure_bind]
  rfl

/-- The pool sizes of a ladder have fewer than `2 ^ 31` units. -/
theorem Ladder.pool_units {ladder : Universal.Whir.Ladder} {sizes : Universal.Merkle.Sizes}
    (h : ladder.pool = some sizes) : sizes.units < 2 ^ 31 := by
  unfold Universal.Whir.Ladder.pool at h
  obtain ⟨units, -, h⟩ := Option.bind_eq_some_iff.mp h
  unfold Universal.Merkle.Sizes.new at h
  by_cases fits : units < 2 ^ 31 ∧ (List.length ladder.levels ≤ 2 ^ 31)
  · simp only [fits, guard, and_self, ↓reduceIte] at h
    cases h
    exact fits.1
  · simp only [guard, fits, ↓reduceIte] at h
    simp at h

/-- The claim of the record of a claim is the claim. -/
theorem hintClaim_recordOf (c : HashPool.Claim K K) :
    HashPool.hintClaim (HashPool.hintOf (LeafClaims.recordOf c)) = c := by
  obtain ⟨level, index, digest⟩ := c
  simp only [HashPool.hintClaim, HashPool.hintOf, LeafClaims.recordOf]
  congr 1
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem flatMap_append_perm {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap g ++ xs.flatMap f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    exact ((List.Perm.append_left (f a) (List.Perm.append_left (g a) ih)).trans
      (List.perm_append_comm_assoc _ _ _)).trans (List.Perm.append_left (g a) (List.perm_append_comm_assoc _ _ _))

/-- The claims that the levels add to the empty pool are the claims of the openings of `pool_kept`: the leaves of the
trees and the free claims of the parts, the roots of the trees and the sinks of the parts. -/
theorem AddsAll.opened {w : Word → UInt64} {p : Universal.Merkle.Pool} {parts : List (HashPool.Pool K K)}
    (h : AddsAll w {} p parts) :
    HashPool.Opened w p (parts.flatMap (·.trees)) (parts.flatMap (·.frees)) (parts.flatMap (·.sinks)) := by
  have claims (records : Array (Val × Val)) :
      HashPool.claimsAt w records = (records.toList.map (valPair w)).map (HashPool.hintClaim ∘ HashPool.hintOf) := by
    simp [HashPool.claimsAt, Function.comp_def]
  have back (cs : List (HashPool.Claim K K)) :
      (cs.map LeafClaims.recordOf).map (HashPool.hintClaim ∘ HashPool.hintOf) = cs := by
    simp [Function.comp_def, hintClaim_recordOf]
  constructor
  · rw [claims]
    refine ((h.gives.map _).trans ?_)
    simp only [List.nil_append, back, List.map_nil]
    refine (List.Perm.of_eq (List.flatMap_congr fun part hp => ?_)).trans
      ((flatMap_append_perm parts (·.frees) fun part => part.trees.flatMap (HashPool.Tree.leaves .field)).trans ?_)
    · simp [HashPool.Pool.gives, h.nodes part hp]
    · simp [List.flatMap_assoc]
  · rw [claims]
    refine ((h.takes.map _).trans ?_)
    simp only [List.nil_append, back, List.map_nil]
    refine (List.Perm.of_eq (List.flatMap_congr fun part hp => ?_)).trans
      ((flatMap_append_perm parts (fun part => part.sinks.map fun d => ⟨HashPool.Encoding.field.dead, d.1, d.2⟩)
        fun part => part.trees.map (HashPool.Tree.rootClaim .field)).trans ?_)
    · simp [HashPool.Pool.takes, h.nodes part hp]
    · simp [List.map_flatMap]

/-- The tree numbers of parts whose tree at index `i` has the number `k + i` are distinct. -/
theorem numbers_sublist : ∀ (parts : List (HashPool.Pool K K)) (k : Nat),
    (∀ i part, parts[i]? = some part → part.trees.length ≤ 1 ∧ ∀ t ∈ part.trees, t.number = k + i) →
    ((parts.flatMap (·.trees)).map (·.number)).Sublist (List.range' k parts.length)
  | [], _, _ => by simp
  | part :: parts, k, h => by
    have rest := numbers_sublist parts (k + 1) fun i p hp => by
      obtain ⟨one, num⟩ := h (i + 1) p hp
      exact ⟨one, fun t ht => by rw [num t ht]; omega⟩
    obtain ⟨one, num⟩ := h 0 part rfl
    rw [List.flatMap_cons, List.map_append, List.length_cons, List.range'_succ]
    match htrees : part.trees, one with
    | [], _ => exact (by simpa using rest.cons k)
    | [t], _ => simpa [num t (by simp [htrees])] using rest.cons_cons k

/-- The bytes of lists of back tokens are the bytes of each list, the last list first. -/
theorem serializeTokens_flatten : ∀ (ts : List (List Token)), (∀ l ∈ ts, ∀ tk ∈ l, tk.side = .back) →
    serializeTokens ts.flatten = (ts.map serializeTokens).reverse.flatten
  | [], _ => rfl
  | l :: ts, h => by
    rw [List.flatten_cons, serializeTokens_back (h l (by simp)),
      serializeTokens_flatten ts fun l' hl => h l' (by simp [hl])]
    simp

/-- A list of empty lists after the first `n` entries adds nothing to the reversed flattening. -/
theorem flatten_take {α : Type} (xs : List (List α)) (n : Nat) (h : ∀ i, n ≤ i → xs.getD i [] = []) :
    (xs.take n).reverse.flatten = xs.reverse.flatten := by
  have empty : (xs.drop n).reverse.flatten = [] := by
    simp only [List.flatten_eq_nil_iff, List.mem_reverse]
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hlt : n + i < xs.length := by rw [List.length_drop] at hi; omega
    have := h (n + i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this
    rw [List.getElem_drop]
    exact this
  conv => rhs; rw [← List.take_append_drop n xs]
  rw [List.reverse_append, List.flatten_append, empty, List.nil_append]

/-- The opening function of a list reads as `g` at each index. -/
theorem mapM_index {α β : Type} {f : α → Option β} (g : Nat → β) :
    ∀ (xs : List α) (k : Nat), (∀ i x, xs[i]? = some x → f x = some (g (k + i))) →
      xs.mapM f = some ((List.range' k xs.length).map g)
  | [], _, _ => rfl
  | x :: xs, k, h => by
    rw [List.mapM_cons, h 0 x rfl, mapM_index g xs (k + 1) fun i y hy => by
      rw [h (i + 1) y hy]; congr 2; omega]
    simp [List.range'_succ]

/-- After the close of the pool, each satisfying assignment that reads a class `c` gives the back tokens of the pool
and back bytes that open the tree of each level of `c`, with no free claim at an opened leaf. -/
theorem levels_closed {w : Word → UInt64} {ladder : Universal.Whir.Ladder} {pool closed : Universal.Merkle.Pool}
    {sizes : Universal.Merkle.Sizes} {b : Builder} (hsizes : ladder.pool = some sizes)
    (hclosed : HashPool.Closed pool sizes closed b) (units : pool.units = #[])
    (close : ∀ trees extra dead, HashPool.Opened w pool trees extra dead → ∃ m : HashPool.Pool K K,
      m.nodes = (poolNodes closed w).drop pool.units.size ∧ m.trees = trees ∧
        (∀ c ∈ extra, c ∈ m.frees) ∧ m.Balanced .field)
    {c : Universal.Whir.Config} {lanes : Nat} {parts : List (HashPool.Pool K K)}
    (hlen : parts.length = pool.openings.size) (hadds : AddsAll w {} pool parts)
    (hopen : ∀ i o part, pool.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) :
    ∃ trees, rawPoolTokens closed w = some trees ∧ ∃ backs : List Bytes, backs.length ≤ c.folds.length ∧
      (∀ i part tree, parts[i]? = some part → part.trees = [tree] →
        OpensAt tree (classLeaf c i) (classRow c lanes i) (backs.getD i []) ∧ FreeOff part tree) ∧
      backs.reverse.flatten = serializeTokens trees.flatten := by
  obtain ⟨m, hnodes, htrees, hfrees, hbal⟩ := close _ _ _ hadds.opened
  have nodes : m.nodes = poolNodes closed w := by
    rw [hnodes, units]
    simp
  have fewNodes : m.nodes.length < 2 ^ 32 := by
    obtain ⟨us, hus, hlen', -⟩ := hclosed.units
    have := Ladder.pool_units hsizes
    have size : closed.units.toList.length = sizes.units := by rw [hus, units]; simp [hlen']
    rw [nodes]
    simp only [poolNodes, List.length_map, size]
    omega
  -- Each part of an index below the openings has its opening, and its tree is the tree of the opening.
  have opening_of (i : Nat) (part : HashPool.Pool K K) (hp : parts[i]? = some part) :
      ∃ o, pool.openings[i]? = some o ∧ LevelOpening w c lanes i o part := by
    have hi : i < pool.openings.size := hlen ▸ (List.getElem?_eq_some_iff.mp hp).1
    exact ⟨_, Array.getElem?_eq_getElem hi, hopen i _ part (Array.getElem?_eq_getElem hi) hp⟩
  have tree_of (i : Nat) (part : HashPool.Pool K K) (hp : parts[i]? = some part) :
      ∀ t ∈ part.trees, ∃ o, pool.openings[i]? = some o ∧ i < c.folds.length ∧
        t = openingTree w o (classHeight c i) ∧ part.trees = [t] ∧ o.tree.number = i ∧
        OpeningFits w o (classHeight c i) (classLeaf c i) (classRow c lanes i) := by
    intro t ht
    obtain ⟨o, ho, lo⟩ := opening_of i part hp
    by_cases hi : i < c.folds.length
    · obtain ⟨number, trees, fits⟩ := lo.active hi
      rw [trees, List.mem_singleton] at ht
      exact ⟨o, ho, hi, ht, ht ▸ trees, number, fits⟩
    · simp [(lo.inactive (by omega)).2] at ht
  have member (i : Nat) (part : HashPool.Pool K K) (hp : parts[i]? = some part) {t : HashPool.Tree}
      (ht : t ∈ part.trees) : t ∈ m.trees := by
    rw [htrees]
    exact List.mem_flatMap.mpr ⟨part, List.mem_of_getElem? hp, ht⟩
  have numbers : (m.trees.map HashPool.Tree.number).Nodup := by
    rw [htrees]
    refine ((numbers_sublist parts 0 fun i part hp => ?_).nodup (List.nodup_range' ..))
    refine ⟨?_, fun t ht => ?_⟩
    · by_cases hi : ∃ t, t ∈ part.trees
      · obtain ⟨t, ht⟩ := hi
        obtain ⟨-, -, -, -, one, -⟩ := tree_of i part hp t ht
        simp [one]
      · simp only [not_exists] at hi
        simp [List.eq_nil_iff_forall_not_mem.mpr hi]
    · obtain ⟨o, -, -, rfl, -, number, -⟩ := tree_of i part hp t ht
      simpa [openingTree] using number
  have fewTrees : ∀ t ∈ m.trees, t.number < 2 ^ 31 := by
    intro t ht
    rw [htrees] at ht
    obtain ⟨part, hpart, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpart
    obtain ⟨o, -, -, rfl, -, -, fits⟩ := tree_of i _ (List.getElem?_eq_getElem hi) t ht
    exact fits.number
  have positions (o : Universal.Merkle.OpeningCells) : ∀ q ∈ positionsAt w o, q < 2 ^ 64 := by
    intro q hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
    exact UInt64.toNat_lt _
  -- The back tokens of each opening of the closed pool.
  let tokens (i : Nat) : List Token := match pool.openings[i]? with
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
    by_cases active : i < c.folds.length
    · obtain ⟨-, trees, fits⟩ := lo.active active
      have ht : openingTree w o (classHeight c i) ∈ m.trees := member i part hp (by simp [trees])
      simp only [active, ↓reduceIte]
      rw [rawTreeTokens_pruned ⟨fits.active, fits.heightAt, fits.rowAt, fits.number, fits.deep,
        fits.firsts, fun q hq d hd => ?_⟩]
      obtain ⟨n, hn, place⟩ := hbal.exists_node HashPool.Encoding.field_exact fewNodes fewTrees ht fits.deep hq
        (positions o q hq) hd
      exact ⟨n, nodes ▸ hn, place⟩
    · simp only [active, ↓reduceIte]
      rw [rawTreeTokens_inactive]
      rw [(lo.inactive (by omega)).1]
      decide
  refine ⟨_, raw, (List.range (min pool.openings.size c.folds.length)).map (serializeTokens ∘ tokens), by simp,
    fun i part tree hp htree => ?_, ?_⟩
  · obtain ⟨o, ho, hi, rfl, -, -, fits⟩ := tree_of i part hp tree (by simp [htree])
    have ht : openingTree w o (classHeight c i) ∈ m.trees := member i part hp (by simp [htree])
    have hsize : i < pool.openings.size := (Array.getElem?_eq_some_iff.mp ho).1
    have back : ((List.range (min pool.openings.size c.folds.length)).map (serializeTokens ∘ tokens)).getD i [] =
        prunedBytes (HashPool.labels .field m.nodes (openingTree w o (classHeight c i)))
          (openingTree w o (classHeight c i)).leafAt (openingTree w o (classHeight c i)).height (classRow c lanes i)
          (openingTree w o (classHeight c i)).positions := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, Function.comp_apply, tokens, ho, hi, ↓reduceIte,
        serializeTokens_pruned, nodes]
      rfl
    refine ⟨fun rest => ⟨_, back ▸ hbal.opens HashPool.Encoding.field_exact fewNodes numbers fewTrees ht fits.deep
      (positions o) fits.shape rest, by simp⟩, fun cl hcl q hq hplace => ?_⟩
    have free : cl ∈ m.frees := hfrees cl (List.mem_flatMap.mpr ⟨part, List.mem_of_getElem? hp, hcl⟩)
    exact hbal.free_off_path HashPool.Encoding.field_exact fewNodes fewTrees ht fits.deep hq (positions o q hq)
      numbers le_rfl free (by simpa [HashPool.Claim.place, HashPool.Encoding.field] using hplace)
  · have back : ∀ l ∈ (List.range' 0 pool.openings.size).map tokens, ∀ tk ∈ l, tk.side = .back := by
      intro l hl tk htk
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      simp only [tokens] at htk
      split at htk
      · split at htk
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp htk
          rfl
        · simp at htk
      · simp at htk
    have empty : ∀ i, c.folds.length ≤ i →
        ((List.range pool.openings.size).map (serializeTokens ∘ tokens)).getD i [] = [] := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      by_cases hiN : i < pool.openings.size
      · rw [List.getElem?_range hiN]
        simp only [Option.map_some, Option.getD_some, Function.comp_apply, tokens]
        split
        · simp only [show ¬ i < c.folds.length by omega, ↓reduceIte]
          rfl
        · rfl
      · rw [List.getElem?_eq_none (by simpa using hiN)]
        rfl
    rw [serializeTokens_flatten _ back, List.map_map, ← List.range_eq_range', ← flatten_take _ _ empty,
      ← List.map_take, List.take_range, Nat.min_comm]

private theorem guard_walked {s : Builder} (hs : Allocated s) (t : Transcript) (p : Prop) [Decidable p] :
    Walked s t (guard p) (fun r b => r.2 = t ∧ b = s) (fun _ _ => True) := by
  constructor
  intro a b run
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte] at run
    cases run
    exact ⟨hs, le_rfl, ⟨rfl, rfl⟩, fun _ _ h => ⟨h, trivial⟩⟩
  · simp only [guard, hp, ↓reduceIte] at run
    exact absurd run (by simp [StateT.run_failure])

private theorem option_walked {α : Type} {s : Builder} (hs : Allocated s) (t : Transcript) (o : Option α) :
    Walked s t (liftM o) (fun r b => r.2 = t ∧ b = s ∧ o = some r.1) (fun _ _ => True) := by
  constructor
  intro a b run
  cases o with
  | none => cases run
  | some x =>
    cases run
    exact ⟨hs, le_rfl, ⟨rfl, rfl, rfl⟩, fun _ _ h => ⟨h, trivial⟩⟩

/-- The extract direction of `verifyWhir` on the pool. Each satisfying assignment that reads the ladder as a class `c`
with level-0 rows of `lanes` words gives the back tokens of the pool, and the stock opening of `c` runs over the active
front words and the bytes of these tokens. -/
theorem verifyWhir_keptU (levels : LevelsAndLastKept) {s : Builder} {t : Transcript}
    (hs : Allocated s) (ht : Ready t s) (opening : Universal.Opening) (target : ValBound opening.target s)
    (root : Bounded opening.root s) (cells : LadderCells opening.ladder s) (shape : LadderShape opening.ladder)
    (lanes : ∀ top, opening.ladder.top = some top → opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!)
    (basis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      Checked q (opening.basis pt) ValBound (fun _ _ => True)) :
    Walked s t (Universal.Whir.verifyWhir Universal.Merkle.openings opening) (fun r b => Ready r.2 b)
      (fun w r => ∀ c lanes, LadderReads w opening.ladder c → OneHotReads w opening.ladder.lanes lanes →
        lanes ≤ 2 ^ c.folds[0]! → ∃ trees, rawPoolTokens r.1.2 w = some trees ∧
          ∀ G, WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G → ∃ added,
            BackRunU w t r.2 [(opening.root.map w, classHeight c 0, classLeaf c 0, lanes)] added
              (serializeTokens trees.flatten)
              (whirLevels c.logN c.folds[0]! G 0 c.levels ⟨eval w opening.target, [], []⟩) ()) := by
  rw [verifyWhir_split]
  refine Walked.seq (guard_walked hs t _) ?_
  rintro _ u₀ b₀ hb₀ sb₀ ⟨rfl, rfl⟩
  refine Walked.seq (levels hs ht opening target root cells shape lanes basis) ?_
  rintro ⟨state, pool⟩ u b hb sb ⟨ready, gives, takes, units⟩
  refine Walked.seq (option_walked hb u opening.ladder.pool) ?_
  rintro sizes u₁ b₁ hb₁ sb₁ ⟨hu, hb', hsizes⟩
  dsimp only at hu hsizes
  subst hu hb'
  refine Walked.seq (Walked.lift u₁ (HashPool.pool_kept hb₁ pool sizes ⟨gives, takes⟩)) ?_
  rintro closed u₂ b₂ hb₂ sb₂ ⟨hu₂, hclosed⟩
  dsimp only at hu₂
  subst hu₂
  refine Walked.pure hb₂ u₂ (ready.grow sb₂) fun w base => ?_
  intro hclose _ hlevels _ c lanes hreads hlanes hle
  obtain ⟨parts, hlen, hadds, hopen, hrun⟩ := hlevels c lanes hreads hlanes hle
  obtain ⟨trees, raw, backs, hbl, hbacks, heq⟩ := levels_closed hsizes hclosed units hclose hlen hadds hopen
  refine ⟨trees, raw, fun G hG => ?_⟩
  obtain ⟨added, run⟩ := hrun backs hbl hbacks G hG
  exact ⟨added, heq ▸ run⟩

end VerifierCircuit.Proof
