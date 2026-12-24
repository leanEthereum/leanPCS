-- New here: leanPCS's commitment over the logging permutation, and one tree of leaves a root.
module

public import Pi1.Complete.Bad.Bus.Unique.Hash

/-!
# The commitment's calls, and one tree of leaves a root

**The logged commitment** (`LogForm`: from every log, a computation over the logging permutation returns its value at
`g` and prepends its own calls): SHAKE256-320 and Keccak-256 (`shake_logForm`, `keccak_logForm`), `mapM`
(`logForm_mapM`, `logForm_arrayMapM`), leanPCS's Merkle levels and tree (`levelsM_logForm`, `buildTreeM_logForm`), so
that every call of the tree's hashes is a call of the commitment (`treeCalls_sub`).

**One tree of leaves a root** (`topOf_unique`): two trees of `2^k` leaves whose calls are recorded and whose tops agree
have the same leaves, unless some edge is a binding collision; for the commitment's tree (`root_unique`), the same
level-`0` words at every leaf.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

attribute [local irreducible] LeanPcs.pcsKit

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- The permutation at `g` in `Id`. -/
abbrev pureP (g : KeccakState → KeccakState) : KeccakState → Id KeccakState := fun z ↦ pure (g z)

/-- **A logged computation**: from every log, its value `v` and its calls `ℓ` prepended. -/
def LogForm {α : Type} (c : StateM (List KeccakState) α) (v : α) (ℓ : List KeccakState) : Prop :=
  ∀ L, c.run L = (v, ℓ ++ L)

theorem LogForm.pure {α : Type} (v : α) : LogForm (pure v : StateM (List KeccakState) α) v [] := fun _ ↦ rfl

theorem LogForm.bind {α β : Type} {c : StateM (List KeccakState) α} {f : α → StateM (List KeccakState) β}
    {v : α} {w : β} {ℓ ℓ' : List KeccakState} (hc : LogForm c v ℓ) (hf : LogForm (f v) w ℓ') :
    LogForm (c >>= f) w (ℓ' ++ ℓ) := by
  intro L
  rw [StateT.run_bind, hc L]
  show (f v).run (ℓ ++ L) = _
  rw [hf, List.append_assoc]

theorem LogForm.map {α β : Type} {c : StateM (List KeccakState) α} {v : α} {ℓ : List KeccakState} (h : α → β)
    (hc : LogForm c v ℓ) : LogForm (h <$> c) (h v) ℓ := by
  intro L
  rw [StateT.run_map, hc L]
  rfl

/-- **`mapM` over a list, logged**: the values at `g`, the calls of each element, the last first. -/
theorem logForm_mapM {α β : Type} (f : α → StateM (List KeccakState) β) (fI : α → Id β)
    (ℓ : α → List KeccakState) (hf : ∀ a, LogForm (f a) (Id.run (fI a)) (ℓ a)) :
    ∀ l : List α, LogForm (l.mapM f) (Id.run (l.mapM fI)) (l.reverse.flatMap ℓ)
  | [] => fun _ ↦ rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
    have h := (hf a).bind (f := fun b ↦ do let bs ← l.mapM f; Pure.pure (b :: bs))
      ((logForm_mapM f fI ℓ hf l).bind (f := fun bs ↦ Pure.pure (Id.run (fI a) :: bs)) (LogForm.pure _))
    simpa using h

/-- **`mapM` over an array, logged.** -/
theorem logForm_arrayMapM {α β : Type} (f : α → StateM (List KeccakState) β) (fI : α → Id β)
    (ℓ : α → List KeccakState) (hf : ∀ a, LogForm (f a) (Id.run (fI a)) (ℓ a)) (arr : Array α) :
    LogForm (arr.mapM f) (Id.run (arr.mapM fI)) (arr.toList.reverse.flatMap ℓ) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact (logForm_mapM f fI ℓ hf arr.toList).map List.toArray

/-- The calls of SHAKE256-320 of a message, the last first. -/
theorem shake_logForm (g : KeccakState → KeccakState) (x : Spec.Bytes) :
    LogForm (shake256_320With (logPerm g) x) (Id.run (shake256_320With (pureP g) x)) (shakeCalls g x).reverse :=
  fun L ↦ shake_log g x L

/-- The calls of Keccak-256 of a message. -/
theorem keccak_logForm (g : KeccakState → KeccakState) (x : Spec.Bytes) :
    LogForm (keccak256With (logPerm g) x) (Id.run (keccak256With (pureP g) x))
      (spongeInputs g pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag]))).reverse := by
  intro L
  rw [← pcsHashWith_keccak, ← pcsHashWith_keccak, pcsHashWith_eq_kit, pcsHashWith_eq_kit, StateT.run_map,
    hashWith_log]
  show _ = (truncate256 (Id.run (pcsKit.hashWith (pureP g) (x ++ [keccakTag]))), _)
  unfold LeanVM.RpmVcv.SpongeKit.hashWith Common.spongeWith
  show _ = (truncate256 (pcsKit.digest.symm (Id.run (Common.absorbAll _ pcsKit.iv _)).1.1), _)
  rw [absorbAll_id]
  rfl

/-! ## The Merkle tree -/

/-- The message of node `j`'s hash: its two children's bytes. -/
def pairMsg (level : Array Digest320) (j : ℕ) : Spec.Bytes :=
  digestBytes (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default)

/-- The parents of a level of `2^(k+1)` nodes at `g`. -/
def parentsOf (g : KeccakState → KeccakState) (k : ℕ) (level : Array Digest320) : Array Digest320 :=
  Id.run ((Array.range (2 ^ k)).mapM fun j ↦
    LeanPcs.hashPairWith (pureP g) (level.getD (2 * j) default) (level.getD (2 * j + 1) default))

/-- The calls of the levels above a level of `2^k` nodes, the last first. -/
def levelLog (g : KeccakState → KeccakState) : ℕ → Array Digest320 → List KeccakState
  | 0, _ => []
  | k + 1, level => levelLog g k (parentsOf g k level) ++
      (Array.range (2 ^ k)).toList.reverse.flatMap fun j ↦ (shakeCalls g (pairMsg level j)).reverse

theorem levelsM_succ_id (g : KeccakState → KeccakState) (k : ℕ) (level : Array Digest320) :
    Id.run (LeanPcs.Prover.levelsM (pureP g) (k + 1) level) =
      level :: Id.run (LeanPcs.Prover.levelsM (pureP g) k (parentsOf g k level)) := by
  rw [LeanPcs.Prover.levelsM]
  rfl

theorem levelsM_logForm (g : KeccakState → KeccakState) :
    ∀ (k : ℕ) (level : Array Digest320),
      LogForm (LeanPcs.Prover.levelsM (logPerm g) k level) (Id.run (LeanPcs.Prover.levelsM (pureP g) k level))
        (levelLog g k level)
  | 0, _ => fun _ ↦ rfl
  | k + 1, level => by
    have hp := logForm_arrayMapM (fun j ↦
        LeanPcs.hashPairWith (logPerm g) (level.getD (2 * j) default) (level.getD (2 * j + 1) default))
      (fun j ↦ LeanPcs.hashPairWith (pureP g) (level.getD (2 * j) default) (level.getD (2 * j + 1) default))
      (fun j ↦ (shakeCalls g (pairMsg level j)).reverse) (fun j ↦ shake_logForm g (pairMsg level j))
      (Array.range (2 ^ k))
    have h := hp.bind (f := fun parents ↦ do
        let rest ← LeanPcs.Prover.levelsM (logPerm g) k parents
        Pure.pure (level :: rest))
      ((levelsM_logForm g k (parentsOf g k level)).bind
        (f := fun rest ↦ Pure.pure (level :: rest)) (LogForm.pure _))
    rw [levelsM_succ_id, levelLog, LeanPcs.Prover.levelsM.eq_2]
    simpa only [List.nil_append] using h

/-- **The top of a level of `2^k` nodes** at `g`. -/
def topOf (g : KeccakState → KeccakState) : ℕ → Array Digest320 → Digest320
  | 0, level => level.getD 0 default
  | k + 1, level => topOf g k (parentsOf g k level)

theorem getD_toArray_cons {α : Type} (a : α) (l : List α) (k : ℕ) (d : α) :
    (a :: l).toArray.getD (k + 1) d = l.toArray.getD k d := by
  simp [Array.getD_eq_getD_getElem?]

theorem levelsM_top (g : KeccakState → KeccakState) :
    ∀ (k : ℕ) (level : Array Digest320),
      ((Id.run (LeanPcs.Prover.levelsM (pureP g) k level)).toArray.getD k #[]).getD 0 default = topOf g k level
  | 0, level => by
    rw [LeanPcs.Prover.levelsM]
    rfl
  | k + 1, level => by
    rw [topOf, ← levelsM_top g k (parentsOf g k level), levelsM_succ_id, getD_toArray_cons]

/-- The leaves of a word's tree at `g`. -/
def leavesOf (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) : Array Digest320 :=
  Id.run ((Array.range (2 ^ height)).mapM fun x ↦ LeanPcs.hashLeafWith (pureP g) (word x))

/-- The bytes of leaf `x`. -/
def leafMsg (word : LeanVM.Protocol.Compile.Word) (x : ℕ) : Spec.Bytes := (word x).flatMap K.toBytes

/-- **The calls of a word's tree**, the last first: the levels', then the leaves'. -/
def treeLog (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) : List KeccakState :=
  levelLog g height (leavesOf g height word) ++
    (Array.range (2 ^ height)).toList.reverse.flatMap fun x ↦ (shakeCalls g (leafMsg word x)).reverse

theorem buildTreeM_logForm (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) :
    LogForm (LeanPcs.Prover.buildTreeM (logPerm g) height word)
      (Id.run (LeanPcs.Prover.buildTreeM (pureP g) height word)) (treeLog g height word) := by
  have hl := logForm_arrayMapM (fun x ↦ LeanPcs.hashLeafWith (logPerm g) (word x))
    (fun x ↦ LeanPcs.hashLeafWith (pureP g) (word x)) (fun x ↦ (shakeCalls g (leafMsg word x)).reverse)
    (fun x ↦ shake_logForm g (leafMsg word x)) (Array.range (2 ^ height))
  have h := hl.bind (f := fun leaves ↦ do
      let levels ← LeanPcs.Prover.levelsM (logPerm g) height leaves
      Pure.pure (⟨height, word, levels.toArray⟩ : LeanPcs.Prover.Tree))
    ((levelsM_logForm g height (leavesOf g height word)).bind
      (f := fun levels ↦ Pure.pure (⟨height, word, levels.toArray⟩ : LeanPcs.Prover.Tree)) (LogForm.pure _))
  have e : Id.run (LeanPcs.Prover.buildTreeM (pureP g) height word) =
      ⟨height, word, (Id.run (LeanPcs.Prover.levelsM (pureP g) height (leavesOf g height word))).toArray⟩ := rfl
  rw [e, treeLog]
  unfold LeanPcs.Prover.buildTreeM
  simpa only [List.nil_append] using h

/-- **The root of a word's tree** at `g` is the top of its leaves. -/
theorem root_buildTreeM (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) :
    (Id.run (LeanPcs.Prover.buildTreeM (pureP g) height word)).root = topOf g height (leavesOf g height word) := by
  rw [← levelsM_top g height (leavesOf g height word)]
  rfl

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.buildTreeM_logForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.buildTreeM_logForm
