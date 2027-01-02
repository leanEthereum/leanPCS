/-
  LeanPcs.Protocol.OpenWithHash

  The pieces of an opening read off the proof's bytes that upstream keeps private: a lane of words'
  bytes, a list hashed element by element, and the count of a climb; and the Keccak-256 hash kit.
-/

module

public import Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanPcs.Protocol.HashKit
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.OpenWithHash
public import LeanVM.Protocol.OpenPruned
import LeanVM.Facts.Lanes
import Mathlib.Tactic.NormNum
import Common.MonadMorphism
import Mathlib.Tactic.Ring

/-!
# The pieces of an opening read off the bytes

An opening (`openWithHashC`, `LeanPcs.Protocol.OpenWithHashC`) reads the leaves at the distinct
positions, pairs each level's nodes with the siblings it reads, hashes each pair once and compares
the top with the root. The facts of a level and of the climb are upstream's
(`OpenWithHash`), in the tree of digests of any width. This file adds the facts
that upstream keeps private, and the Keccak-256 hash kit (`HashKit.keccak`).

* `lane_flatMap_wordBytes`: a lane of words' bytes is the word;
* `mapM_tagged`, `mapM_induction`: a list hashed element by element;
* `climbLevelsWithHash_induction`: a property of computations that `pure` and `bind` keep, with a
  count that adds up, holds of a climb once it holds of each hash.
-/

@[expose] public section

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol (Digest256)

/-! ## Bytes read back, and the Keccak-256 hash kit -/

/-- A lane of words' bytes is the word. -/
theorem lane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k + 1, hk => by
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8 * (k + 1) = (wordBytes w).length + 8 * k by rw [wordBytes_length]; ring,
      ← List.drop_drop, List.drop_left, ← littleEndianLane_eq_drop,
      lane_flatMap_wordBytes ws rest k (by simpa using hk)]
    rfl

/-- **The Keccak-256 hash kit**: whose messages carry no suffix in the oracle; a root is its
32 bytes in the proof and its two halves in the sponge. -/
def HashKit.keccak : HashKit 4 where
  tag := []
  takeRoot := takeDigest
  rootBytes := digestBytes
  rootLength := 32
  scalars := digestHalves
  ofScalars := digestFromHalves
  ofScalars_scalars := digestOfScalars_digestScalars
  takeRoot_eq_some h := takeDigest_eq_some h
  takeRoot_rootBytes := takeDigest_digestBytes_append
  length_rootBytes := digestBytes_length
  rootLength_pos := by norm_num
  width_le := by norm_num

@[simp] theorem HashKit.keccak_tag : HashKit.keccak.tag = [] := rfl

@[simp] theorem HashKit.keccak_takeRoot : HashKit.keccak.takeRoot = takeDigest := rfl

@[simp] theorem HashKit.keccak_scalars : HashKit.keccak.scalars = digestHalves := rfl

@[simp] theorem HashKit.keccak_ofScalars : HashKit.keccak.ofScalars = digestFromHalves := rfl

@[simp] theorem HashKit.keccak_rootBytes : HashKit.keccak.rootBytes = digestBytes := rfl

/-! ## The climb -/

section Counting

variable {w : ℕ} {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m (Digest w))
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

/-- A list hashed with each element's position is the positions zipped with the hashes. -/
theorem mapM_tagged {α β : Type} (idx : α → ℕ) (g : α → m β) : ∀ l : List α,
    (l.mapM fun a ↦ do pure (idx a, ← g a)) = (fun ds ↦ (l.map idx).zip ds) <$> l.mapM g
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_tagged idx g l, bind_assoc, pure_bind, map_bind, map_pure,
      bind_map_left, List.map_cons, List.zip_cons_cons]

include hpure hbind hmono

/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
list hashed element by element at its length, once it holds of each hash at `1`. -/
theorem mapM_induction {α β : Type} (g : α → m β) : ∀ l : List α,
    (∀ a ∈ l, P (g a) 1) → P (l.mapM g) l.length
  | [], _ => by simpa using hpure ([] : List β)
  | a :: l, hg => by
    rw [List.mapM_cons]
    refine hmono _ _ _ (by simp only [List.length_cons]; omega)
      (hbind _ _ 1 (l.length + 0) (hg a List.mem_cons_self) fun b ↦
        hbind _ _ _ _ (mapM_induction g l fun a h ↦ hg a (List.mem_cons_of_mem _ h)) fun bs ↦
          hpure _)


/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
climb of `height` levels from at most `N` nodes at `height * N`, once it holds of each node's hash
at `1`. -/
theorem climbLevelsWithHash_induction
    (hnode : ∀ l r : Digest w, P (H (Merkle.digestBytes l ++ Merkle.digestBytes r)) 1) (N : ℕ) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest w)) (bytes : Bytes), nodes.length ≤ N →
      P (climbLevelsWithHash H height nodes bytes) (height * N)
  | 0, nodes, bytes, _ => by
    simpa [climbLevelsWithHash] using
      hpure (some (([] : List (List (ℕ × Digest w × Digest w))), nodes, bytes))
  | height + 1, nodes, bytes, hN => by
    rw [climbLevelsWithHash]
    rcases hpu : Merkle.pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact hmono _ _ _ (Nat.zero_le _) (hpure _)
    · have hlen := (Merkle.pairUp_prefix nodes bytes hpu).1
      simp only
      rw [show (pairs.mapM fun (x : ℕ × Digest w × Digest w) ↦ match x with
            | (i, l, r) => do pure (i, ← H (Merkle.digestBytes l ++ Merkle.digestBytes r))) =
          (fun ds ↦ (pairs.map (·.1)).zip ds) <$>
            pairs.mapM fun p ↦ H (Merkle.digestBytes p.2.1 ++ Merkle.digestBytes p.2.2) from
        mapM_tagged (·.1) _ pairs, bind_map_left]
      have hpN : pairs.length ≤ N := hlen.trans hN
      refine hmono _ _ _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (hbind _ _ pairs.length (height * N + 0)
          (mapM_induction P hpure hbind hmono _ pairs fun p _ ↦ hnode _ _) fun ds ↦
          hbind _ _ _ _ (climbLevelsWithHash_induction hnode N height _ b0
            (by simp only [List.length_zip, List.length_map]; omega)) fun r ↦ ?_)
      split <;> exact hpure _

end Counting

end LeanPcs.Protocol.Compile

end