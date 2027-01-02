module

public import VerifierCircuit.Proof.PoolKept
public import VerifierCircuit.Proof.PoolForwardLabels

/-! # Stock openings fit the pool

The reader of the pool (`Pool.read`) gives one unit for each parent of the stock walk of an opening that the stock
reader accepts. These are the units of the honest pool of the value model (`read_honest`, `treeNodes`). With the
claims of the openings at the honest witness, the units fit a pool whose size holds the paths (`fits_of_labelled`).
Then the plan exists and its sinks are dead, so the close holds at the honest witness (`pool_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile LeanPcs.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Prover (sibling)
open Spec.VerifierCircuit.Universal.Merkle (Hint Sizes plan)

/-- The unit of the reader at `j` levels above the leaf of position `q`, in tree `τ` of height `h` with the
labelling `node`. -/
private def pathUnit (τ h : ℕ) (node : ℕ → ℕ → Digest256) (q j : ℕ) : Universal.Merkle.Node where
  children := #v[node j (2 * (q / 2 ^ (j + 1))), node j (2 * (q / 2 ^ (j + 1)) + 1)]
  index := (q / 2 ^ (j + 1)).toUInt64
  level := (g ^ (2 ^ 32 * τ + (h - 1 - j))).lane

private def place (u : Universal.Merkle.Node) : UInt64 × UInt64 := (u.index, u.level)

/-- One unit of the reader, added unless a unit at its place is there. -/
private def addUnit (acc : Array Universal.Merkle.Node × List (UInt64 × UInt64)) (u : Universal.Merkle.Node) :
    Array Universal.Merkle.Node × List (UInt64 × UInt64) :=
  if acc.2.contains (place u) then acc else (acc.1.push u, place u :: acc.2)

private theorem zipIdx_range' (f : ℕ → Digest256) : ∀ (k j : ℕ),
    ((List.range' j k).map f).zipIdx j = (List.range' j k).map fun l ↦ (f l, l)
  | 0, _ => rfl
  | k + 1, j => by
    rw [List.range'_succ, List.map_cons, List.zipIdx_cons, zipIdx_range' f k (j + 1), List.map_cons]

/-- The reader adds the units of a list in order, each unless a unit at its place is there. -/
private theorem fold_addUnit (init : Array Universal.Merkle.Node) : ∀ (us new : List Universal.Merkle.Node),
    (new.map place).Nodup →
    ∃ more : List Universal.Merkle.Node,
      us.foldl addUnit (init ++ new.toArray, (new.map place).reverse) =
        (init ++ (new ++ more).toArray, ((new ++ more).map place).reverse) ∧
      ((new ++ more).map place).Nodup ∧ (∀ u ∈ more, u ∈ us) ∧ ∀ u ∈ us, ∃ v ∈ new ++ more, place v = place u
  | [], new, nodup => ⟨[], by simp, by simpa using nodup, by simp, by simp⟩
  | u :: us, new, nodup => by
    by_cases mem : place u ∈ new.map place
    · have step : addUnit (init ++ new.toArray, (new.map place).reverse) u =
          (init ++ new.toArray, (new.map place).reverse) := by
        simp [addUnit, List.mem_reverse, mem]
      obtain ⟨more, fold, nodup', sub, cover⟩ := fold_addUnit init us new nodup
      refine ⟨more, by rw [List.foldl_cons, step, fold], nodup', fun v hv ↦ List.mem_cons_of_mem _ (sub v hv),
        fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨w, hw, e⟩ := List.mem_map.mp mem
        exact ⟨w, List.mem_append_left _ hw, e⟩
      · exact cover v hv
    · have step : addUnit (init ++ new.toArray, (new.map place).reverse) u =
          (init ++ (new ++ [u]).toArray, ((new ++ [u]).map place).reverse) := by
        simp [addUnit, List.mem_reverse, mem]
      obtain ⟨more, fold, nodup', sub, cover⟩ := fold_addUnit init us (new ++ [u])
        (by simpa [List.nodup_append] using ⟨nodup, fun a ha e ↦ mem (e ▸ List.mem_map_of_mem ha)⟩)
      refine ⟨u :: more, by rw [List.foldl_cons, step, fold]; simp, by simpa using nodup',
        fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨v, by simp, rfl⟩
        · obtain ⟨w, hw, e⟩ := cover v hv
          exact ⟨w, by simpa using hw, e⟩

/-- The reader walks one path from the leaf up, adding the unit of each level. -/
private theorem walk_fold {G : Array Universal.Merkle.Node × List (UInt64 × UInt64) × Digest256 → Digest256 × ℕ →
      Option (Array Universal.Merkle.Node × List (UInt64 × UInt64) × Digest256)}
    {unit : ℕ → Universal.Merkle.Node} {cur sib : ℕ → Digest256} {h : ℕ}
    (hG : ∀ nodes places l, l < h → G (nodes, places, cur l) (sib l, l) =
      some ((addUnit (nodes, places) (unit l)).1, (addUnit (nodes, places) (unit l)).2, cur (l + 1))) :
    ∀ k j nodes places, j + k ≤ h →
      ((List.range' j k).map fun l ↦ (sib l, l)).foldlM G (nodes, places, cur j) =
        some ((((List.range' j k).map unit).foldl addUnit (nodes, places)).1,
          (((List.range' j k).map unit).foldl addUnit (nodes, places)).2, cur (j + k))
  | 0, j, nodes, places, _ => by simp
  | k + 1, j, nodes, places, hk => by
    rw [List.range'_succ, List.map_cons, List.foldlM_cons, hG nodes places j (by omega), Option.bind_eq_bind,
      Option.bind_some, walk_fold hG k (j + 1) _ _ (by omega), List.map_cons, List.foldl_cons,
      show j + 1 + k = j + (k + 1) by omega]

private theorem foldlM_some {α β : Type} {f : α → β → Option α} {g : α → β → α} :
    ∀ (l : List β) (a : α), (∀ x ∈ l, ∀ a, f a x = some (g a x)) → l.foldlM f a = some (l.foldl g a)
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldlM_cons, h x List.mem_cons_self a, Option.bind_eq_bind, Option.bind_some, List.foldl_cons,
      foldlM_some l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private theorem pathUnit_model {τ h : ℕ} {node : ℕ → ℕ → Digest256} {q j : ℕ} (hj : j < h) :
    nodeModel (pathUnit τ h node q j) = honestNode .field τ h node j (q / 2 ^ (j + 1)) := by
  simp only [nodeModel, pathUnit, honestNode, Encoding.field, Node.mk.injEq]
  exact ⟨by rw [show h - 1 - j = h - (j + 1) by omega], rfl, rfl, rfl⟩

private theorem pathUnit_place {τ h : ℕ} {node : ℕ → ℕ → Digest256} {q q' j j' : ℕ} (fewTrees : τ < 2 ^ 31)
    (hj : j < h) (hj' : j' < h) (height : h ≤ 64) (small : q / 2 ^ (j + 1) < 2 ^ 64)
    (small' : q' / 2 ^ (j' + 1) < 2 ^ 64)
    (e : place (pathUnit τ h node q j) = place (pathUnit τ h node q' j')) :
    pathUnit τ h node q j = pathUnit τ h node q' j' := by
  simp only [place, pathUnit, Prod.mk.injEq] at e
  have hlevel : g ^ (2 ^ 32 * τ + (h - 1 - j)) = g ^ (2 ^ 32 * τ + (h - 1 - j')) := congrArg K.ofLane e.2
  have := (Encoding.field_exact.level_injective fewTrees fewTrees (by omega) (by omega) hlevel).2
  obtain rfl : j = j' := by omega
  have hindex : q / 2 ^ (j + 1) = q' / 2 ^ (j + 1) := by
    have below : q / 2 ^ (j + 1) < 18446744073709551616 := small
    have below' : q' / 2 ^ (j + 1) < 18446744073709551616 := small'
    simpa [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt below'] using congrArg UInt64.toNat e.1
  simp only [pathUnit, hindex]

private theorem nodeModel_injective : Function.Injective nodeModel := by
  rintro ⟨cu, iu, lu⟩ ⟨cv, iv, lv⟩ e
  simp only [nodeModel, Node.mk.injEq, K.ofLane.injEq] at e
  obtain ⟨rfl, rfl, e0, e1⟩ := e
  simp only [Universal.Merkle.Node.mk.injEq, and_true]
  refine Vector.ext fun i hi ↦ ?_
  match i, hi with
  | 0, _ => exact e0
  | 1, _ => exact e1

/-- The reader of the pool gives the honest units of an opening that the stock reader accepts. The stock reader
returns the paths of the labelling `node` at the sorted positions (`openWith_labelled`), which have the members of the
positions of `t`. -/
theorem read_honest (p : Universal.Merkle.Pool) (t : Tree) (node : ℕ → ℕ → Digest256) {positions : List ℕ}
    (members : ∀ q, q ∈ positions ↔ q ∈ t.positions) (fewTrees : t.number < 2 ^ 31) (height : t.height ≤ 64)
    (small : ∀ q ∈ t.positions, q < 2 ^ 64)
    (leaves : ∀ q ∈ t.positions, node 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes))
    (parents : ∀ k < t.height, ∀ q ∈ t.positions, node (k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1)))) :
    ∃ nodes : List Universal.Merkle.Node,
      p.read t.number (positions.map fun q ↦ ⟨q, t.leafAt q, pathAt node t.height q⟩) =
        some { p with nodes := p.nodes ++ nodes.toArray } ∧
      (nodes.map nodeModel).Perm (treeNodes t node) := by
  unfold Universal.Merkle.Pool.read
  rw [List.foldlM_map, foldlM_some (g := fun acc q ↦
    ((List.range t.height).map (pathUnit t.number t.height node q)).foldl addUnit acc)]
  · have fold := fold_addUnit p.nodes
      (positions.flatMap fun q ↦ (List.range t.height).map (pathUnit t.number t.height node q)) [] List.nodup_nil
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Array.append_empty,
      List.foldl_flatMap] at fold
    obtain ⟨more, hfold, nodup, sub, cover⟩ := fold
    refine ⟨more, by rw [hfold]; rfl, (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_⟩
    · exact (List.Nodup.of_map _ (by simpa using nodup)).map nodeModel_injective
    · exact treeNodes_nodup node fewTrees height small
    replace small : ∀ q ∈ t.positions, ∀ j, q / 2 ^ (j + 1) < 2 ^ 64 := fun q hq j ↦
      lt_of_le_of_lt (Nat.div_le_self _ _) (small q hq)
    rw [mem_treeNodes]
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, hu'⟩ := List.mem_flatMap.mp (sub u hu)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu'
      exact ⟨j, List.mem_range.mp hj, q, (members q).mp hq, pathUnit_model (List.mem_range.mp hj)⟩
    · rintro ⟨l, hl, q, hq, rfl⟩
      obtain ⟨v, hv, e⟩ := cover _
        (List.mem_flatMap.mpr ⟨q, (members q).mpr hq, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩)
      obtain ⟨q', hq', hv'⟩ := List.mem_flatMap.mp (sub v hv)
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hv'
      rw [← pathUnit_model hl, ← pathUnit_place fewTrees (List.mem_range.mp hj') hl height
        (small q' ((members q').mp hq') j')
        (small q hq l) e]
      exact List.mem_map_of_mem hv
  · intro q hq ⟨nodes, places⟩
    replace hq := (members q).mp hq
    have hleaf : keccak256 ((t.leafAt q).flatMap K.toBytes) = node 0 (q / 2 ^ 0) := by
      rw [Nat.pow_zero, Nat.div_one, leaves q hq]
    simp only [hleaf, pathAt, List.range_eq_range', zipIdx_range']
    rw [walk_fold (h := t.height) (unit := pathUnit t.number t.height node q) (cur := fun l ↦ node l (q / 2 ^ l))
      (sib := fun l ↦ node l (sibling (q / 2 ^ l))) ?_ t.height 0 nodes places (by omega)]
    · rfl
    · intro nodes places l hl
      have hlevel : Universal.Merkle.level t.number (t.height - 1 - l) =
          some (g ^ (2 ^ 32 * t.number + (t.height - 1 - l))) := by
        have small : t.number < 2147483648 := fewTrees
        simp [Universal.Merkle.level, small, show t.height - 1 - l < 64 by omega]
      have hunit : (⟨if q.testBit l = true then #v[node l (sibling (q / 2 ^ l)), node l (q / 2 ^ l)]
            else #v[node l (q / 2 ^ l), node l (sibling (q / 2 ^ l))], (q / 2 ^ (l + 1)).toUInt64,
          (g ^ (2 ^ 32 * t.number + (t.height - 1 - l))).lane⟩ : Universal.Merkle.Node) =
          pathUnit t.number t.height node q l := by
        have half : q / 2 ^ (l + 1) = q / 2 ^ l / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [pathUnit, half, Nat.testBit_eq_decide_div_mod_eq]
        unfold sibling
        rcases Nat.even_or_odd' (q / 2 ^ l) with ⟨k, hk | hk⟩ <;> rw [hk]
        · simp
        · simp [show (2 * k + 1) / 2 = k by omega]
      have hdigest : (pathUnit t.number t.height node q l).claims.1.digest = node (l + 1) (q / 2 ^ (l + 1)) :=
        (parents l hl q hq).symm
      simp only [List.length_map, List.length_range', hlevel, Option.bind_eq_bind, Option.bind_some, hunit, hdigest]
      have hplace : place (pathUnit t.number t.height node q l) =
          ((q / 2 ^ (l + 1)).toUInt64, (g ^ (2 ^ 32 * t.number + (t.height - 1 - l))).lane) := rfl
      simp only [addUnit, hplace]
      split <;> rfl

/-- The hint of a claim, the inverse of `hintClaim`. -/
private def claimHint (c : Claim K K) : Hint := ⟨c.digest, c.index.lane, c.level.lane⟩

private theorem claimHint_hintClaim (h : Hint) : claimHint (hintClaim h) = h := rfl

private theorem perm_of_claims {a b : List Hint} (h : (a.map hintClaim).Perm (b.map hintClaim)) : a.Perm b := by
  simpa [List.map_map, Function.comp_def, claimHint_hintClaim] using h.map claimHint

/-- The claims of a unit of the plan are the claims of its node in the value model. -/
private theorem unitGives_claims (nodes : List Universal.Merkle.Node) :
    (unitGives nodes).map hintClaim = (nodes.map nodeModel).map Node.gives := by
  simp only [unitGives, List.map_map]
  rfl

private theorem unitTakes_claims (nodes : List Universal.Merkle.Node) :
    (unitTakes nodes).map hintClaim = (nodes.map nodeModel).flatMap (Node.takes .field) := by
  simp only [unitTakes, List.map_flatMap, List.flatMap_map]
  refine congrArg (List.flatMap · nodes) (funext fun n ↦ ?_)
  simp only [List.map_cons, List.map_nil, Node.takes, Encoding.field, nodeModel, hintClaim,
    Universal.Merkle.Node.claims]
  refine congrArg₂ _ ?_ rfl
  simp only [Claim.mk.injEq, Bool.false_eq_true, ite_false, and_true, true_and]
  exact congrArg K.ofLane UInt64.xor_zero.symm

/-- The free claims of the honest pool of the trees, the children that the walks do not hold. -/
private def honestFrees (trees : List Tree) (node : ℕ → ℕ → ℕ → Digest256) : List (Claim K K) :=
  trees.flatMap fun t ↦ (walkLevels 0 t.height (distinctPositions t.positions)).flatMap fun (l, is) ↦
    ((parentsOf is).flatMap fun p ↦ (freeChild is p).toList).map (nodeClaim .field t.number t.height (node t.number) l)

private theorem sizes_new {sizes : Sizes} {units roots entries : ℕ}
    (new : Universal.Merkle.Sizes.new units roots entries = some sizes) :
    sizes.units = units ∧ sizes.frees = units + roots + 1 ∧ sizes.sinks = entries + 1 := by
  by_cases bound : units < 2147483648 ∧ roots ≤ 2147483648
  · simp only [Universal.Merkle.Sizes.new, Nat.reducePow, bound, and_self, guard_true, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at new
    rw [← new]
    exact ⟨rfl, rfl, rfl⟩
  · simp [Universal.Merkle.Sizes.new, bound] at new

/-- The units of labelled paths and the claims of the openings balance. The extra gives are the free claims of the
honest pool, the dead takes and the roots, and the extra takes are the other claims of the openings and the tops of
the paths, the root of the labelling `top t` of each tree. -/
private theorem labelled_balance {s : Builder} {p : Universal.Merkle.Pool} {trees : List Tree}
    {node : ℕ → ℕ → ℕ → Digest256} {extra : List (Claim K K)} {dead : List (K × Digest256)}
    (opened : Opened (s.values[·]!) p trees extra dead)
    (units : (p.nodes.toList.map nodeModel).Perm (trees.flatMap fun t ↦ treeNodes t (node t.number)))
    (heights : ∀ t ∈ trees, t.height ≤ 64 ∧ ∀ q ∈ t.positions, q < 2 ^ t.height)
    (nonempty : ∀ t ∈ trees, t.positions ≠ [])
    (leaves : ∀ t ∈ trees, ∀ q ∈ t.positions,
      node t.number 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes))
    (parents : ∀ t ∈ trees, ∀ k < t.height, ∀ q ∈ t.positions,
      node t.number (k + 1) (q / 2 ^ (k + 1)) =
        keccak256 (digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)))) ++
          digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)) + 1))))
    (top : Tree → Digest256)
    (tops : ∀ t ∈ trees, ∀ q ∈ t.positions, node t.number t.height (q / 2 ^ t.height) = top t) :
    ((hintsAt s p.gives).map hintClaim ++ (unitGives p.nodes.toList).map hintClaim ++
        (honestFrees trees node ++ dead.map (fun d ↦ (⟨Encoding.field.dead, d.1, d.2⟩ : Claim K K)) ++
          trees.map (Tree.rootClaim .field))).Perm
      ((hintsAt s p.takes).map hintClaim ++ (unitTakes p.nodes.toList).map hintClaim ++
        (extra ++ trees.map fun t ↦ Tree.rootClaim .field ({ t with root := top t } : Tree))) := by
  have all := perm_flatMap_append fun t ht ↦ tree_balanced (t := ({ t with root := top t } : Tree)) Encoding.field_exact
    (heights t ht).1 (heights t ht).2 (nonempty t ht) (leaves t ht) (parents t ht) (tops t ht)
  rw [← List.map_flatMap, ← List.flatMap_assoc, ← List.map_eq_flatMap] at all
  have gives : (hintsAt s p.gives).map hintClaim = claimsAt (s.values[·]!) p.gives := by
    simp [hintsAt, claimsAt]
  have takes : (hintsAt s p.takes).map hintClaim = claimsAt (s.values[·]!) p.takes := by
    simp [hintsAt, claimsAt]
  rw [gives, takes, unitGives_claims, unitTakes_claims]
  set honest := trees.flatMap fun t ↦ treeNodes t (node t.number)
  have all' : (honest.map Node.gives ++ honestFrees trees node ++ trees.flatMap (Tree.leaves .field)).Perm
      (honest.flatMap (Node.takes .field) ++
        trees.map fun t ↦ Tree.rootClaim .field ({ t with root := top t } : Tree)) := all
  refine List.perm_iff_count.mpr fun c ↦ ?_
  have h1 := opened.gives.count_eq c
  have h2 := opened.takes.count_eq c
  have h3 := (units.map Node.gives).count_eq c
  have h4 := (units.flatMap_right (Node.takes .field)).count_eq c
  have h5 := all'.count_eq c
  simp only [List.count_append] at h1 h2 h5 ⊢
  omega

private theorem units_length {p : Universal.Merkle.Pool} {trees : List Tree} {node : ℕ → ℕ → ℕ → Digest256}
    (units : (p.nodes.toList.map nodeModel).Perm (trees.flatMap fun t ↦ treeNodes t (node t.number))) :
    p.nodes.toList.length = (trees.map fun t ↦ (pathNodes t.height t.positions).length).sum := by
  have := units.length_eq
  simp only [List.length_map, List.length_flatMap] at this
  rw [this]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ by simp [treeNodes, pathNodes, List.length_flatMap])

private theorem map_claims (l : List (Claim K K)) : (l.map claimHint).map hintClaim = l := by
  rw [List.map_map]
  exact (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id l)

/-- At the honest witness of stock openings the pool fits its sizes. The openings give the leaves of the trees and
dead claims, and they take the roots of the trees and dead claims. The units are the honest units of the trees, the
units of the sizes hold them, and the sizes have one free claim for each unit and root and one sink for each entry,
and one more of each. -/
theorem fits_of_labelled {s : Builder} {p : Universal.Merkle.Pool} {sizes : Sizes} {trees : List Tree}
    {node : ℕ → ℕ → ℕ → Digest256} {extra : List (Claim K K)} {dead : List (K × Digest256)}
    (opened : Opened (s.values[·]!) p trees extra dead) (deadExtra : ∀ c ∈ extra, c.level = Encoding.field.dead)
    (units : (p.nodes.toList.map nodeModel).Perm (trees.flatMap fun t ↦ treeNodes t (node t.number)))
    (heights : ∀ t ∈ trees, t.height ≤ 64 ∧ ∀ q ∈ t.positions, q < 2 ^ t.height)
    (nonempty : ∀ t ∈ trees, t.positions ≠ [])
    (leaves : ∀ t ∈ trees, ∀ q ∈ t.positions,
      node t.number 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes))
    (parents : ∀ t ∈ trees, ∀ k < t.height, ∀ q ∈ t.positions,
      node t.number (k + 1) (q / 2 ^ (k + 1)) =
        keccak256 (digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)))) ++
          digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)) + 1))))
    (roots : ∀ t ∈ trees, ∀ q ∈ t.positions, node t.number t.height (q / 2 ^ t.height) = t.root)
    (size : (trees.map fun t ↦ (pathNodes t.height t.positions).length).sum ≤ sizes.units)
    (new : Universal.Merkle.Sizes.new sizes.units p.takes.size p.gives.size = some sizes) :
    PlanFits sizes p.nodes.toList (hintsAt s p.gives) (hintsAt s p.takes) := by
  have counts := sizes_new new
  have entries := opened.gives.length_eq
  simp only [claimsAt, List.length_map, Array.length_toList, List.length_append] at entries
  have balance := labelled_balance opened units heights nonempty leaves parents Tree.root roots
  have same : (trees.map fun t ↦ Tree.rootClaim .field ({ t with root := t.root } : Tree)) =
      trees.map (Tree.rootClaim .field) := rfl
  rw [same] at balance
  refine ⟨units_length units ▸ size, by simp [hintsAt]; omega,
    (honestFrees trees node ++ dead.map fun d ↦ (⟨Encoding.field.dead, d.1, d.2⟩ : Claim K K)).map claimHint,
    extra.map claimHint, by simp; omega, fun h hh ↦ ?_, perm_of_claims ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hh
    simp [claimHint, deadExtra c hc, Encoding.field]
  simp only [List.map_append, map_claims]
  refine List.perm_iff_count.mpr fun c ↦ ?_
  have := balance.count_eq c
  simp only [List.count_append] at this ⊢
  omega

/-- At the values of a recording on any proof bytes the pool has a plan. The paths of each tree have a labelling whose
top can differ from the root of the tree, and the claims of the openings are those of `Opened`. -/
theorem planned_of_labelled {s : Builder} {p : Universal.Merkle.Pool} {sizes : Sizes} {trees : List Tree}
    {node : ℕ → ℕ → ℕ → Digest256} {extra : List (Claim K K)} {dead : List (K × Digest256)}
    (opened : Opened (s.values[·]!) p trees extra dead)
    (units : (p.nodes.toList.map nodeModel).Perm (trees.flatMap fun t ↦ treeNodes t (node t.number)))
    (heights : ∀ t ∈ trees, t.height ≤ 64 ∧ ∀ q ∈ t.positions, q < 2 ^ t.height)
    (nonempty : ∀ t ∈ trees, t.positions ≠ [])
    (leaves : ∀ t ∈ trees, ∀ q ∈ t.positions,
      node t.number 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes))
    (parents : ∀ t ∈ trees, ∀ k < t.height, ∀ q ∈ t.positions,
      node t.number (k + 1) (q / 2 ^ (k + 1)) =
        keccak256 (digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)))) ++
          digestBytes (node t.number k (2 * (q / 2 ^ (k + 1)) + 1))))
    (size : (trees.map fun t ↦ (pathNodes t.height t.positions).length).sum ≤ sizes.units)
    (new : Universal.Merkle.Sizes.new sizes.units p.takes.size p.gives.size = some sizes) :
    (plan sizes p.nodes.toList (hintsAt s p.gives) (hintsAt s p.takes)).isSome := by
  have counts := sizes_new new
  have entries := opened.gives.length_eq
  simp only [claimsAt, List.length_map, Array.length_toList, List.length_append] at entries
  have few : trees.length ≤ (trees.flatMap (Tree.leaves .field)).length := by
    have one : ∀ t ∈ trees, 1 ≤ (Tree.leaves .field t).length := fun t ht ↦ by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (nonempty t ht)
      simp only [Tree.leaves, List.length_map]
      exact List.length_pos_of_mem (mem_distinctPositions.mpr hq)
    rw [List.length_flatMap]
    simpa using List.length_le_sum_of_one_le (trees.map fun t ↦ (Tree.leaves .field t).length) fun i hi ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact one t ht
  have balance := labelled_balance opened units heights nonempty leaves parents (fun t ↦ node t.number t.height 0)
    fun t ht q hq ↦ by rw [Nat.div_eq_of_lt ((heights t ht).2 q hq)]
  refine plan_isSome (units_length units ▸ size) (by simp [hintsAt]; omega)
    ⟨(honestFrees trees node ++ dead.map (fun d ↦ (⟨Encoding.field.dead, d.1, d.2⟩ : Claim K K)) ++
      trees.map (Tree.rootClaim .field)).map claimHint,
    (extra ++ trees.map fun t ↦
      Tree.rootClaim .field ({ t with root := node t.number t.height 0 } : Tree)).map claimHint,
    by simp; omega, perm_of_claims ?_⟩
  simpa only [List.map_append, map_claims] using balance

end VerifierCircuit.Proof.HashPool
