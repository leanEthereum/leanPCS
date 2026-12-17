-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). Level 0's Merkle tree as leanerVM `mumbai`'s (6175f1a0, MIT OR
-- Apache-2.0) `buildTreeM` makes it (`Statement/Prover/Run.lean`: `leafDigestsM`, then `levelsM`), and the leaves
-- as `stackWordFast` / `stackWord` (`LeanVM/Prover/Ntt.lean`: `stackWordFast_eq`) write them.
import WhirView.ViewBridge
import WhirView.Queries
import LeanVM.Prover.Ntt

/-!
# Level 0's tree, for the Merkle hybrid (WP-H)

The commitment (`commitWith`) builds level 0's tree in two steps (`buildTreeM`): the leaf digests
(`leafDigestsM`: Keccak-256 of each leaf's 512 bytes, the only calls that see the table) and the levels above them
(`levelsM`). `treeOfLeaves F ht word leaves` is the second step on any leaf digests: the honest tree is
`treeOfLeaves` of the honest digests (`commitWith_eq`), WP-H's hybrid is `treeOfLeaves` of fresh ones. Its root and
Merkle paths depend on the digests alone, its opened leaves on the word at the opened positions alone
(`root_treeOfLeaves`, `opening_treeOfLeaves`).

**The interface WP-H and WP-I use** (`proveClaimWith_hybrid`): two tables of `n` variables, one array of leaf
digests `L`, the trees `treeOfLeaves F (n − 5) (stackWordFast n 1 tᵢ) L`. If the views of the tables agree at coins
`co` that are the path's (its out-of-domain point, `λ`, the six lane challenges, and the positions `openQ` it opens
the table at, mod `2^(n−5)`) in (V2), (V3) and `f₁`, the two openings are the same proof with the same path. So, in
the hybrid where the digests are independent of the table, one opening is a function of the commitment, the claim,
the digests and the view at the path's coins.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient V5zCore
open LeanVM.Protocol.Whir.Complete (stackWord)

set_option autoImplicit false

variable (F : KeccakState → KeccakState)

/-- **A tree from its leaf digests**: `buildTreeM`'s levels above the leaves (`levelsM`, `F` a function). -/
def treeOfLeaves (ht : ℕ) (word : Word) (leaves : Array Digest) : Tree :=
  ⟨ht, word, (levelsM (m := Id) F ht leaves).toArray⟩

/-- **The honest tree** is `treeOfLeaves` of the honest leaf digests. -/
theorem buildTreeM_eq (ht : ℕ) (word : Word) :
    buildTreeM (m := Id) F ht word = treeOfLeaves F ht word (leafDigestsM (m := Id) F ht word) := rfl

/-- **The commitment's tree** (`commitWith`): `2^(n − 5)` leaves, leaf `p` the stack word's (`stackWordFast`). -/
theorem commitWith_eq (n : ℕ) (table : Array K) :
    commitWith (m := Id) F n table =
      treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 table)
        (leafDigestsM (m := Id) F (n - 6 + 1) (stackWordFast n 1 table)) := rfl

/-- The root depends on the leaf digests alone. -/
theorem root_treeOfLeaves (ht : ℕ) (w₁ w₂ : Word) (L : Array Digest) :
    (treeOfLeaves F ht w₁ L).root = (treeOfLeaves F ht w₂ L).root := rfl

/-- An opening (its leaf and its Merkle path) depends on the leaf digests and on the word at the opened leaf. -/
theorem opening_treeOfLeaves (ht : ℕ) (w₁ w₂ : Word) (L : Array Digest) (q : ℕ)
    (h : w₁ (q % 2 ^ ht) = w₂ (q % 2 ^ ht)) :
    (treeOfLeaves F ht w₁ L).opening q = (treeOfLeaves F ht w₂ L).opening q := by
  simp only [Tree.opening, treeOfLeaves, h]

/-- The executable stack word of a table is `V5zCore`'s leaves (`stackWord`), any rate. -/
theorem stackWordFast_table {n : ℕ} (hn : n ≤ 64) (R : ℕ) (t : Table n) :
    stackWordFast n R t.toArray = stackWord n t.toColumn :=
  Enc.stackWordFast_eq hn R t.toColumn

/-- Equal leaves (`V5zCore.leaf`, as functions) are equal rows of the stack word. -/
theorem stackWord_eq_of_leaf {n : ℕ} (t₁ t₂ : Table n) (π : ℕ) (h : leaf t₁ π = leaf t₂ π) :
    stackWord n t₁.toColumn π = stackWord n t₂.toColumn π := by
  have hl : ∀ t : Table n, (stackWord n t.toColumn π).length = 64 := fun t ↦
    Whir.Complete.wellShaped_stackWord n t.toColumn π
  refine List.ext_getElem (by rw [hl, hl]) fun j h₁ h₂ ↦ ?_
  have := congrFun h ⟨j, by rw [hl] at h₁; exact h₁⟩
  simpa only [leaf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some] using this

/-- **One opening in the Merkle hybrid is a function of the view at the path's coins.** Two tables `t₁`, `t₂` of
`n` variables (`n` admissible), one array of leaf digests `L`, the trees `treeOfLeaves F (n − 5) (stackWordFast n 1
tᵢ) L`, the same commitment and claim (point `P`). Let `co` be coins with the path's out-of-domain point, `λ` and lane
challenges, whose query positions cover the positions the path opens the table at (mod `2^(n − 5)`). If the views of
`t₁` and `t₂` at `co` agree in (V2) `rounds`, (V3) `rows` and `f₁`, the two openings are the same proof with the same
path. -/
theorem proveClaimWith_hybrid (fuel : ℕ) {n nq : ℕ} (t₁ t₂ : Table n) (L : Array Digest) (c : Commitment)
    (claim : Claim) (hn : claim.point.length = n) (hadm : Whir.Admissible n logInvRate) (co : OpenCoins n 1 nq)
    (P : Fin n → E) (hP : List.ofFn P = claim.point) (hz : List.ofFn (co.z 0) = oodPoint F claim.point.length c)
    (hlam : co.lam = openLam (openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L)
      t₁.toArray c claim))
    (hα : List.ofFn co.α = (openAlpha (openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L)
      t₁.toArray c claim)).take 6)
    (hQ : ∀ q ∈ openQ (openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L)
      t₁.toArray c claim), ∃ j, (co.Q j).val = q % 2 ^ (n - 6 + 1))
    (hrounds : (view co P t₁).rounds = (view co P t₂).rounds) (hrows : (view co P t₁).rows = (view co P t₂).rows)
    (hf₁ : (view co P t₁).f₁ = (view co P t₂).f₁) :
    proveClaimWith (m := Id) F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L) t₁.toArray c claim =
        proveClaimWith (m := Id) F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₂.toArray) L)
          t₂.toArray c claim ∧
      openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₁.toArray) L) t₁.toArray c claim =
        openTrace F fuel (treeOfLeaves F (n - 6 + 1) (stackWordFast n 1 t₂.toArray) L) t₂.toArray c claim := by
  have h64 : n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  refine proveClaimWith_congr_view F fuel _ _ t₁ t₂ c claim hn hadm (root_treeOfLeaves F _ _ _ L) co P hP hz hlam hα
    hrounds hf₁ ?_
  intro ps hps
  rw [queriesAt_openTrace F fuel _ _ c claim ps hps]
  refine List.map_congr_left fun q hq ↦ opening_treeOfLeaves F _ _ _ L q ?_
  obtain ⟨j, hj⟩ := hQ q hq
  rw [stackWordFast_table h64, stackWordFast_table h64, ← hj]
  exact stackWord_eq_of_leaf t₁ t₂ _ (congrFun hrows j)

end WhirView
