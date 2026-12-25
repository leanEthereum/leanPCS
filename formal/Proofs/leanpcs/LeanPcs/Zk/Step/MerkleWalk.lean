module

public import LeanPcs.Zk.Step.MerkleCoupled

/-!
# The prover's run beside the Merkle-lazy run of its moves

`Coupled.walk`: the real run of a script against the verifier's program (`runFromH`) and the
Merkle-lazy run of the script's moves (`driveLazy`) give the same proof, the caches staying
related, until the log turns bad. By induction on the script, a move at a time: a commitment
builds its tree in both runs, and an opening of the planted tree programs `H` at the opened
leaves (`Coupled.programLeaves`), whose digests the real cache holds (`TreesOK`).

The real run goes on with the verifier's program when the script stops following it, and the
Merkle-lazy run stops: the two agree when the script follows the program until the program
returns or fails (`WeakFollows`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural findNonceBelow_natural)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script findNonceBelow)
open LeanPcs.Prover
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
  | .commit W k, .commit height _ _ k', cs => WeakFollows k k' (cs ++ [(height, W)])
  | .query k, .query i ps k', cs => ∀ C, cs[i]? = some C →
    WeakFollows (k (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) (k' (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) cs
  | _, _, _ => False

/-! ## More coupling rules -/

namespace Coupled

variable {e e₁ e₂ : List Bytes} {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
  {pre : RomCache → RomCache × List LazyEvent → Prop}
  {post : α → β → RomCache → RomCache × List LazyEvent → Prop}

end Coupled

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
      (fun levels ↦ (⟨height, word, levels⟩ : LeanPcs.Prover.Tree)) <$> treeLevels H height word := by
  simp [Prover.buildTreeH, treeLevels, map_eq_bind_pure_comp]

/-! ## The Merkle-lazy environment, a move at a time -/

section Lazy

variable {A : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

end Lazy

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
def eraseTrees (t : Tree × ℕ) (rest : List (Tree × ℕ)) : List (Tree × ℕ) :=
  (⟨t.1.height, fun _ ↦ [], t.1.levels⟩, t.2) :: rest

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
    (row : ℕ) (ps : List ℕ) (hw : ∀ q ∈ ps, word (q % 2 ^ height) = word' (q % 2 ^ height)) :
    Tree.openingBytes ⟨height, word, levels⟩ row ps =
      Tree.openingBytes ⟨height, word', levels⟩ row ps := by
  simp only [Tree.openingBytes]
  congr 3
  refine List.map_congr_left fun q hq ↦ ?_
  have hq' : q ∈ ps := by
    simpa [List.mem_mergeSort, List.mem_eraseDups] using hq
  rw [hw q hq']

/-! ## The walk -/

section Walk

variable {A B : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

end Walk

end LeanPcs.Zk

end
