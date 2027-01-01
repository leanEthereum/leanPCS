/-
  LeanPcs.Protocol.OpenPruned

  The pieces of a pruned opening read back that do not depend on the tree's digests.
-/

module

public import LeanPcs.Protocol.OpenWithHash
public import LeanPCS.Spec.Prover.Run
import LeanPcs.Protocol.KeccakHash
import LeanPcs.Field
import LeanPcs.Facts.Lanes
import LeanPcs.Semantics.Lemmas
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reading back a pruned opening

The pieces of a pruned opening that do not depend on the tree's digests (leanPCS's tree:
`LeanPcs.OpenPruned`):

* the bytes read back: `takeWord_toBytes_append`, `takeScalar_toBytes_append`,
  `takeWords_toBytes_append` from the front, `takeBytesBack_append`, `takeRowBack_toBytes` from the
  back;
* a level's parents (`parentsOf`, `mem_parentsOf`), a node's sibling (`sibling_even`,
  `sibling_odd`);
* `readLeaves_pruned`: the rows of the opened leaves (`leafRows`) are read back.
-/

open LeanPCS

@[expose] public section

open Spec.Verifier.Compile

namespace LeanPcs.Protocol.Compile

open _root_.LeanPCS.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Facts LeanPcs.Field
open LeanPCS.Spec.Prover (sibling)

/-! ## Bytes read back -/

theorem takeWord_toBytes_append (w : K) (rest : Bytes) :
    takeWord (K.toBytes w ++ rest) = some (w, rest) := by
  have h := takeBytes_append (pre := K.toBytes w) rest
  rw [show (K.toBytes w).length = 8 from wordBytes_length _] at h
  rw [takeWord, h, Option.map_some]
  have hl := littleEndianLane_wordBytes_append w.lane []
  rw [List.append_nil] at hl
  simp only [K.toBytes, hl]

theorem takeScalar_toBytes_append (x : E) (rest : Bytes) :
    takeScalar (x.toBytes ++ rest) = some (x, rest) := by
  simp only [takeScalar, E.toBytes, List.append_assoc, takeWord_toBytes_append, bind,
    Option.bind_some, pure, ofLimbs_limb]

theorem takeWords_toBytes_append : ∀ (ws : List K) (rest : Bytes),
    takeWords ws.length (ws.flatMap K.toBytes ++ rest) = some (ws, rest)
  | [], rest => rfl
  | w :: ws, rest => by
    simp only [List.length_cons, takeWords, List.flatMap_cons, List.append_assoc,
      takeWord_toBytes_append, takeWords_toBytes_append ws rest, bind, Option.bind_some, pure]

theorem takeBytesBack_append {pre : Bytes} {n : ℕ} (rest : Bytes) (h : pre.length = n) :
    takeBytesBack n (rest ++ pre) = some (pre, rest) := by
  subst h
  simp [takeBytesBack]

theorem length_flatMap_toBytes (ws : List K) : (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, show (K.toBytes w).length = 8 from
      wordBytes_length _, List.length_cons]
    ring

theorem takeRowBack_toBytes (ws : List K) (rest : Bytes) :
    takeRowBack ws.length (rest ++ ws.flatMap K.toBytes) = some (ws, rest) := by
  have h := takeWords_toBytes_append ws []
  rw [List.append_nil] at h
  simp only [takeRowBack, takeBytesBack_append rest (length_flatMap_toBytes ws), bind,
    Option.bind_some, h, pure]

/-! ## The pruned opening -/

/-- The positions of a level's parents. -/
def parentsOf (is : List ℕ) : List ℕ := (is.map (· / 2)).eraseDups

/-- The rows of the leaves at `qs`: the last `row` words of each. -/
def leafRows (leafAt : ℕ → List K) (row : ℕ) (qs : List ℕ) : List Bytes :=
  qs.map fun q ↦ ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes

/-! ## One level -/

/-- The sibling of an even index is the index above it. -/
theorem sibling_even {i : ℕ} (h : i % 2 = 0) : sibling i = i + 1 := by simp [sibling, h]

/-- The sibling of an odd index is the index below it. -/
theorem sibling_odd {i : ℕ} (h : ¬ i % 2 = 0) : sibling i = i - 1 := by simp [sibling, h]

theorem mem_parentsOf {is : List ℕ} {p : ℕ} : p ∈ parentsOf is ↔ ∃ q ∈ is, q / 2 = p := by
  simp [parentsOf, List.mem_eraseDups]

/-! ## The leaves -/

/-- The rows of the leaves of a labelled tree are read back. -/
theorem readLeaves_pruned {width row : ℕ} (leafAt : ℕ → List K) : ∀ (qs : List ℕ)
    (acc : List (ℕ × List K)) (rest : Bytes),
    (∀ q ∈ qs, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words) →
    readLeaves width row qs acc (rest ++ (leafRows leafAt row qs).reverse.flatten) =
      some (acc ++ qs.map fun q ↦ (q, leafAt q), rest)
  | [], acc, rest, _ => by simp [readLeaves, leafRows]
  | q :: qs, acc, rest, hleaf => by
    obtain ⟨words, hw, he⟩ := hleaf q List.mem_cons_self
    have hd : (leafAt q).drop ((leafAt q).length - row) = words := by
      rw [he, List.length_append, List.length_replicate, hw, Nat.add_sub_cancel,
        List.drop_left' (List.length_replicate ..)]
    have ht := takeRowBack_toBytes words (rest ++ (leafRows leafAt row qs).reverse.flatten)
    rw [hw] at ht
    have ih := readLeaves_pruned leafAt qs (acc ++ [(q, leafAt q)]) rest
      fun q' hq' ↦ hleaf q' (List.mem_cons_of_mem _ hq')
    unfold readLeaves at ih ⊢
    have hr : leafRows leafAt row (q :: qs) =
        ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes :: leafRows leafAt row qs :=
      rfl
    rw [hr, hd, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, ← List.append_assoc, List.foldlM_cons]
    dsimp only
    rw [ht]
    simp only [Option.map_some, bind, Option.bind_some]
    rw [← he, ih, List.append_assoc]
    rfl

end LeanPcs.Protocol.Compile

end
