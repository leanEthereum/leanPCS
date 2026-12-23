-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`). The commutation lemmas (one a function, pushed through the binds; the run by
-- induction on the program) are `formal/EndToEnd/ZK/PcsIdeal.lean`'s and `ZK/ProverBridgeParam.lean`'s, restated
-- here for v5z (`reduceWith5`, `proveWithPcs5`) without importing the previous protocol's ZK library. The functions
-- are leanerVM's (branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0) and `formal/Statement`'s, `Statement5`'s.
import ZK5End.Defs

/-!
# v5z's prover is parametric in its monad

A monad morphism `φ : m → n` (`MH`: `pure` and `bind` preserved) carries every prover function over a permutation
`F` to the same function over `φ ∘ F`: Keccak-256, the transcript chain, the WHIR commitment and opening
(`commitmentWith_hom`, `proveClaimWith_hom`), v5z's reduction (`reduceWith5_hom`) and prover (`proveWithPcs5_hom`,
the PCS read through `φ`). `simHom impl` (running an oracle computation with `impl`) is one.
-/

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5

set_option autoImplicit false

namespace V5z.StepWT

/-- **A monad morphism**: a map of computations preserving `pure` and `bind`. -/
structure MH (m n : Type → Type) [Monad m] [Monad n] where
  app : {α : Type} → m α → n α
  app_pure : ∀ {α : Type} (a : α), app (pure a) = pure a
  app_bind : ∀ {α β : Type} (x : m α) (f : α → m β), app (x >>= f) = app x >>= fun a ↦ app (f a)

/-- **Running an oracle computation with an implementation** is a monad morphism. -/
def simHom {ι : Type} {spec : OracleSpec.{0, 0} ι} {r : Type → Type} [Monad r] [LawfulMonad r]
    (impl : QueryImpl spec r) : MH (OracleComp spec) r where
  app x := simulateQ impl x
  app_pure a := simulateQ_pure impl a
  app_bind x f := simulateQ_bind impl x f

/-- **PCS operations read through a monad morphism.** -/
def mapPcs {m n : Type → Type} [Monad m] [Monad n] {Hd : Type} (pcs : PcsOps m Hd) (φ : MH m n) : PcsOps n Hd where
  commit μ table := φ.app (pcs.commit μ table)
  openClaim h c claim := φ.app (pcs.openClaim h c claim)

section Hom

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MH m n)

theorem app_map {α β : Type} (f : α → β) (x : m α) : φ.app (f <$> x) = f <$> φ.app x := by
  rw [map_eq_bind_pure_comp, φ.app_bind, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, φ.app_pure]
  rfl

theorem app_mapM_list {α β : Type} (f : α → m β) :
    ∀ l : List α, φ.app (l.mapM f) = l.mapM fun a ↦ φ.app (f a)
  | [] => by simp only [List.mapM_nil, φ.app_pure]
  | a :: l => by
    simp only [List.mapM_cons, φ.app_bind, φ.app_pure]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [app_mapM_list f l]

theorem app_mapM_array {α β : Type} (f : α → m β) (a : Array α) :
    φ.app (a.mapM f) = a.mapM fun x ↦ φ.app (f x) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, app_map, app_mapM_list]

end Hom

section Programs

variable {m n : Type → Type} [Monad m] [Monad n] (φ : MH m n) (F : KeccakState → m KeccakState)

theorem absorbBlockWith_hom (state : KeccakState) (block : List UInt8) :
    φ.app (absorbBlockWith F state block) = absorbBlockWith (fun x ↦ φ.app (F x)) state block :=
  rfl

theorem absorbWith_hom : ∀ (blocks : ℕ) (state : KeccakState) (data : List UInt8),
    φ.app (absorbWith F blocks state data) = absorbWith (fun x ↦ φ.app (F x)) blocks state data
  | 0, state, data => by simp only [absorbWith, absorbBlockWith_hom]
  | blocks + 1, state, data => by
    simp only [absorbWith, φ.app_bind, absorbBlockWith_hom, absorbWith_hom blocks]

theorem keccak256With_hom (data : List UInt8) :
    φ.app (keccak256With F data) = keccak256With (fun x ↦ φ.app (F x)) data := by
  simp only [keccak256With, φ.app_bind, φ.app_pure, absorbWith_hom]

theorem duplex_hom (sp : Sponge) : φ.app (duplex F sp) = duplex (fun x ↦ φ.app (F x)) sp := by
  simp only [duplex, φ.app_bind, φ.app_pure]

theorem absorb_hom (sp : Sponge) (x : E) (tag : ℕ) :
    φ.app (Compile.absorb F sp x tag) = Compile.absorb (fun y ↦ φ.app (F y)) sp x tag := by
  simp only [Compile.absorb]
  split <;> simp only [φ.app_bind, φ.app_pure, duplex_hom]

theorem squeeze_hom (sp : Sponge) : φ.app (squeeze F sp) = squeeze (fun x ↦ φ.app (F x)) sp := by
  simp only [squeeze, φ.app_bind, φ.app_pure, duplex_hom]

theorem startWith_hom (lbl : List UInt8) :
    φ.app (Chain.startWith F lbl) = Chain.startWith (fun x ↦ φ.app (F x)) lbl := by
  simp only [Chain.startWith, φ.app_bind, φ.app_pure, keccak256With_hom]

theorem squeezeWith_hom (c : Chain) :
    φ.app (c.squeezeWith F) = c.squeezeWith (fun x ↦ φ.app (F x)) := by
  simp only [Chain.squeezeWith, φ.app_bind, φ.app_pure, keccak256With_hom]

theorem pcsSpongeWith_hom (c : Commitment) (claim : Claim) :
    φ.app (pcsSpongeWith F c claim) = pcsSpongeWith (fun x ↦ φ.app (F x)) c claim := by
  simp only [pcsSpongeWith, φ.app_bind, φ.app_pure, keccak256With_hom]

theorem powStepM_hom (sp : Sponge) (x : E) :
    φ.app (powStepM F sp x) = powStepM (fun y ↦ φ.app (F y)) sp x := by
  simp only [powStepM, φ.app_bind, absorb_hom, squeeze_hom]

theorem searchM_hom (bits : ℕ) (sp : Sponge) : ∀ (start count : ℕ),
    φ.app (searchM F bits sp start count) = searchM (fun x ↦ φ.app (F x)) bits sp start count
  | _, 0 => by simp only [searchM, φ.app_pure]
  | start, count + 1 => by
    simp only [searchM, φ.app_bind, powStepM_hom]
    congr 1; funext r
    split
    · simp only [φ.app_pure]
    · exact searchM_hom bits sp (start + 1) count

theorem findNonceM_hom (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    φ.app (findNonceM F bits sp fuel) = findNonceM (fun x ↦ φ.app (F x)) bits sp fuel := by
  unfold findNonceM
  split
  · simp only [φ.app_pure]
  · exact searchM_hom φ F bits sp 0 fuel

theorem reduceWith5_hom (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    φ.app (reduceWith5 F logRows index stmt p) = reduceWith5 (fun x ↦ φ.app (F x)) logRows index stmt p := by
  unfold reduceWith5
  by_cases hs : Supported logRows
  · simp only [hs, not_true_eq_false, ite_false, φ.app_bind, startWith_hom]
    congr 1; funext c
    rcases hw : readCommitment c p.witness with _ | ⟨w, c₁⟩
    · simp [φ.app_pure]
    simp only [φ.app_bind, squeezeWith_hom]
    congr 1; funext x₁
    rcases hh : readCommitment x₁.2 p.table with _ | ⟨h, c₂⟩
    · simp [φ.app_pure]
    simp only [φ.app_bind, φ.app_pure, squeezeWith_hom]
  · simp [hs, φ.app_pure]

end Programs

section Lawful

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : MH m n) (F : KeccakState → m KeccakState)

theorem oodPointWith_hom (k : ℕ) (root : Digest) :
    φ.app (oodPointWith F k root) = oodPointWith (fun x ↦ φ.app (F x)) k root := by
  simp only [oodPointWith, app_mapM_list φ, φ.app_bind, φ.app_pure, keccak256With_hom]

theorem leafDigestsM_hom (height : ℕ) (word : Word) :
    φ.app (leafDigestsM F height word) = leafDigestsM (fun x ↦ φ.app (F x)) height word := by
  simp only [leafDigestsM, app_mapM_array φ, keccak256With_hom]

theorem parentsM_hom (level : Array Digest) (count : ℕ) :
    φ.app (parentsM F level count) = parentsM (fun x ↦ φ.app (F x)) level count := by
  simp only [parentsM, app_mapM_array φ, keccak256With_hom]

theorem levelsM_hom : ∀ (k : ℕ) (level : Array Digest),
    φ.app (levelsM F k level) = levelsM (fun x ↦ φ.app (F x)) k level
  | 0, level => by simp only [levelsM, φ.app_pure]
  | k + 1, level => by
    simp only [levelsM, φ.app_bind, φ.app_pure, parentsM_hom, levelsM_hom k]

theorem buildTreeM_hom (height : ℕ) (word : Word) :
    φ.app (buildTreeM F height word) = buildTreeM (fun x ↦ φ.app (F x)) height word := by
  simp only [buildTreeM, φ.app_bind, φ.app_pure, leafDigestsM_hom, levelsM_hom]

theorem commitmentWith_hom (μ : ℕ) (table : Array K) :
    φ.app (commitmentWith F μ table) = commitmentWith (fun x ↦ φ.app (F x)) μ table := by
  simp only [commitmentWith, commitWith, φ.app_bind, φ.app_pure, buildTreeM_hom, oodPointWith_hom]

/-- **The run** (mumbai's `runFrom`), by induction on the program. -/
theorem runFrom_hom (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List LeanVM.Prover.Tree),
      φ.app (runFrom F fuel P S sp cs) = runFrom (fun x ↦ φ.app (F x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; simp only [runFrom, φ.app_pure]
  | fail => intro S sp cs; simp only [runFrom, φ.app_pure]
  | read k ih =>
    intro S sp cs
    simp only [runFrom, φ.app_bind, φ.app_pure, absorb_hom, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFrom, φ.app_bind, squeeze_hom, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFrom, φ.app_bind, findNonceM_hom]
    congr 1; funext o
    cases o with
    | none => simp only [φ.app_pure]
    | some x => simp only [φ.app_bind, φ.app_pure, powStepM_hom, ih]
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFrom, φ.app_bind, φ.app_pure, buildTreeM_hom, absorb_hom, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFrom]
    split
    · simp only [φ.app_pure]
    · simp only [φ.app_bind, φ.app_pure, ih]

theorem proveClaimWith_hom (fuel : ℕ) (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment)
    (claim : Claim) :
    φ.app (proveClaimWith F fuel tree table c claim) =
      proveClaimWith (fun x ↦ φ.app (F x)) fuel tree table c claim := by
  simp only [proveClaimWith, φ.app_bind, φ.app_pure, pcsSpongeWith_hom, absorb_hom, oodPointWith_hom,
    runFrom_hom]

end Lawful

end V5z.StepWT
