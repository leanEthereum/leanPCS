module

public import LeanPcs.Zk.Step.MerkleCoupled

/-!
# A script that follows a program, and the trees of the real run

What the walk of the prover's run beside the Merkle-lazy run of its moves (`Coupled.walk`,
`LeanPcs.Zk.Masked.Step.MerkleWalk`) reads that is not of the layout.

* `WeakFollows`: the script follows the program until the program returns or fails.
* `treeLevels`, `buildTreeH_eq`: the tree of a matrix is its levels, with the matrix.
* `TreesOK`: the planted tree of the real run is in the real cache and in the log. `eraseTrees`: the trees of
  the Merkle-lazy run, the matrix of the planted tree unknown; `openingBytes_congr`: the opening of a tree
  reads its matrix at the opened rows only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural findNonceBelow_natural)

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol
  Common LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open LeanVM.Prover (Script)
open LeanVM.Prover (findNonceBelow)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α β γ δ : Type}

/-! ## A script that follows a program until the program ends -/

/-- **The script follows the program until the program ends**, from the committed matrices `cs`,
each with its height: while the program neither returns nor fails, the script's next move is the
program's next step, an opening at the rows of the committed matrix. -/
def WeakFollows {A B : Type} : Script B → VerifierProgram A → List (ℕ × Word) → Prop
  | _, .ret _, _ => True
  | _, .fail, _ => True
  | .send x k, .read k', cs => WeakFollows k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, WeakFollows (k c) (k' c) cs
  | .grind k, .grind _ k', cs => WeakFollows k k' cs
  | .commit W k, .commit height _ k', cs => WeakFollows k k' (cs ++ [(height, W)])
  | .query k, .query i ps k', cs => ∀ C, cs[i]? = some C →
    WeakFollows (k (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) (k' (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) cs
  | _, _, _ => False

/-! ## Computations of `ZSpec` of the run -/

/-- The levels of the tree of a matrix. -/
def treeLevels {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (height : ℕ) (word : Word) :
    M (Array (Array Digest320)) := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafH H (word x)
  let levels ← Prover.levelsH H height leaves
  pure levels.toArray

/-- The tree of a matrix is its levels, with the matrix. -/
theorem buildTreeH_eq {M : Type → Type} [Monad M] [LawfulMonad M] (H : Bytes → M Digest320)
    (height : ℕ) (word : Word) :
    Prover.buildTreeH H height word =
      (fun levels ↦ (⟨height, word, levels⟩ : Spec.LeanPcs.Prover.Tree)) <$> treeLevels H height word := by
  simp [Prover.buildTreeH, treeLevels, map_eq_bind_pure_comp]

/-! ## The trees of the real run -/

/-- **The planted tree of the real run is in the real cache and in the log**: the real cache holds
the leaf digests of the tree, and the log records its leaves. -/
def TreesOK (c : RomCache) (log : List LazyEvent) (t : Tree) : Prop :=
  LeavesIn c t.height t.word t.levels ∧ LazyEvent.planted (leafContents t.height t.word) ∈ log

/-- The planted tree stays in the real cache and in the log as these grow. -/
theorem TreesOK.mono {t : Tree} (c c' : RomCache) (l l' : List LazyEvent)
    (hc : c ≤ c') (hl : l <+: l') (h : TreesOK c l t) : TreesOK c' l' t :=
  ⟨h.1.mono hc, hl.subset h.2⟩

/-- The trees of the Merkle-lazy run: those of the real run, the matrix of the planted tree
unknown. -/
def eraseTrees (t : Tree) (rest : List Tree) : List Tree :=
  ⟨t.height, fun _ ↦ [], t.levels⟩ :: rest

/-- A list zipped with its image is looked up at an entry: the entry's image. -/
theorem lookup_zip_map {β : Type} (f : ℕ → β) : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs →
    (xs.zip (xs.map f)).lookup x = some (f x)
  | y :: ys, x, hx => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (x == y) = false := by simpa using hxy
      rw [this]
      exact lookup_zip_map f ys x (by simpa [hxy] using hx)

/-- The opening of a tree reads its matrix at the opened rows only. -/
theorem openingBytes_congr (height : ℕ) (levels : Array (Array Digest320)) (word word' : Word)
    (ps : List ℕ) (hw : ∀ q ∈ ps, word (q % 2 ^ height) = word' (q % 2 ^ height)) :
    Spec.LeanPcs.Prover.Tree.openingBytes ⟨height, word, levels⟩ ps =
      Spec.LeanPcs.Prover.Tree.openingBytes ⟨height, word', levels⟩ ps := by
  simp only [Spec.LeanPcs.Prover.Tree.openingBytes]
  congr 3
  refine List.map_congr_left fun q hq ↦ ?_
  have hq' : q ∈ ps := by
    simpa [List.mem_mergeSort, List.mem_eraseDups] using hq
  rw [hw q hq']

end LeanPcs.Zk

end
