-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0; `docs/ZK_PLAIN_WHIR.md` §1). The view is written with leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) honest WHIR prover's own functions (`LeanVM/Protocol/Whir/Complete/Opening.lean`:
-- `stackTable`, `stackWord`, `basisTable`, `foldAll`, `roundC0`, `roundC2`).
import LeanVM.Protocol.Whir.Complete.Opening
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.TransferInstance
import V5zCore.Field

/-!
# What a plain WHIR opening shows of level 0: `OpenCoins`, `View`, `view`

`ZK_PLAIN_WHIR.md` §1 in mumbai's terms. A **table** of `n` variables is `2^n` words of `K` (`Table n`), word `i` at
the cube point of `i`'s bits, bit `0` coordinate `0` (`Table.eval`: `Σ_i eq(p, bits i) t_i`, the EIP's `f(p)`,
WhirBridge's `colEval`, `pcs_claim::evaluate`). With `d = n − 6`, index `i = x + 2^d s`: `x` the in-lane index, `s`
the lane; WHIR's stack table (`stackTable`) puts the six lane bits first, so the fold challenge `α 0` folds lane
bit `0` (table coordinate `d`), `α 5` lane bit `5`.

The honest opening of one claim `f(P) = v` with the out-of-domain points `z_0 … z_{m−1}` (`pcs_claim`: `m = 1`;
the EIP draft: `m = 2`), after its batching challenge `λ` (`honestOpening`: the stack claims
`f(z_0), …, f(z_{m−1}), f(P)` batched by `powers λ (m + 1)`; at `m = 1` this is `pcsStackClaims`' weight
`eq(z, ·) + λ eq(P, ·)`), shows at level `0`:

* **(V1)** the answers `f(z_k)` and the value `f(P)` (`answers`, `value`);
* **(V2)** the round polynomials `P₀ … P₅`, each the two scalars `(roundC0, roundC2)` of the running weight table
  and stack table after `i` folds (`hRound W₀ f₀`, then `hFoldRounds`' first five; `rounds`);
* **(V3)** the opened rows: leaf `π` of the level-0 word `stackWord`, `64` words of `K` in **reverse lane order**
  (word `j` is lane `63 − j`; the verifier reads `row.reverse.map ofK`), at the query positions `Q` (`rows`);
* **(V4)**'s input `f₁ = foldAll f₀ α` (`f₁`), the stack table folded at the six lane challenges: `P₆`
  (`hFoldRounds`' sixth round), level 1's commitment and everything after are functions of `f₁`, the weight
  tables and the coins (`hLevels`);
* **(V5)** level 0's Merkle data, outside the view: `MerkleHide` (WP-H) works on the leaves (`firstBlock`).

The **coins** (`OpenCoins n m nq`) are the out-of-domain points, `λ`, the six lane challenges and the `nq` level-0
query positions (leaf indices `< 2^(n − 5)`, rate `1/2`; `nq` is the ladder's first `queries`, with repeats as
`hSampleQueriesAux` draws them). The claim point `P` is an argument of `view`, not a coin. Both are finite types
(`Fintype (OpenCoins …)`), so the bad sets of WP-E are counted over them; how the real opening draws them
(Fiat–Shamir, `Q` after the root) is WP-E's and WP-O's.

`View n m nq` is a `K`-module (componentwise), so `view c P t = 0` and linearity (WP-B: `view c P` is `K`-linear)
are stated on it.
-/

namespace V5zCore

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete

noncomputable section

/-! ## Tables -/

/-- **A table of `n` variables**: `2^n` words of `K`, word `i` at the cube point of `i`'s bits (bit `0` first). A
`K`-module. -/
abbrev Table (n : ℕ) : Type := Fin (2 ^ n) → K

/-- The table as mumbai's column. -/
def Table.toColumn {n : ℕ} (t : Table n) : Column n := ⟨CompPoly.CMlPolynomialEval.mk n (Vector.ofFn t)⟩

/-- The table as the array `commitmentWith` and `proveClaimWith` take. -/
def Table.toArray {n : ℕ} (t : Table n) : Array K := Array.ofFn t

/-- **The table's polynomial at a point** (`f(p) = Σ_i eq(p, bits i) · t_i`, WhirBridge's `colEval`). -/
def Table.eval {n : ℕ} (t : Table n) (p : Fin n → E) : E :=
  ∑ x : Fin (2 ^ n), eqEval (List.ofFn p) (boolPoint n x) * ofK (t x)

/-! ## The coins -/

/-- **The coins of one opening that the view depends on**: the out-of-domain points (`m` of them), the batching
challenge `λ`, the six lane challenges (`α 0` folds lane bit `0`), and the `nq` level-0 query positions (leaf
indices `< 2^(n − 5)`). -/
structure OpenCoins (n m nq : ℕ) where
  z : Fin m → Fin n → E
  lam : E
  α : Fin 6 → E
  Q : Fin nq → Fin (2 ^ (n - 5))

/-- The coins as a product. -/
def OpenCoins.equivProd (n m nq : ℕ) :
    OpenCoins n m nq ≃ (Fin m → Fin n → E) × E × (Fin 6 → E) × (Fin nq → Fin (2 ^ (n - 5))) where
  toFun c := (c.z, c.lam, c.α, c.Q)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n m nq : ℕ) : Fintype (OpenCoins n m nq) := Fintype.ofEquiv _ (OpenCoins.equivProd n m nq).symm

/-! ## The view -/

/-- **The level-0 view** (`ZK_PLAIN_WHIR.md` §1): (V1) the answers and the value, (V2) the round polynomials
`P₀ … P₅` as `(roundC0, roundC2)`, (V3) the opened leaves' `64` words (reverse lane order), (V4)'s input `f₁`. -/
structure View (n m nq : ℕ) where
  answers : Fin m → E
  value : E
  rounds : Fin 6 → E × E
  rows : Fin nq → Fin 64 → K
  f₁ : Fin (2 ^ (n - 6)) → E

/-- The view as a product. -/
def View.equivProd (n m nq : ℕ) :
    View n m nq ≃
      (Fin m → E) × E × (Fin 6 → E × E) × (Fin nq → Fin 64 → K) × (Fin (2 ^ (n - 6)) → E) where
  toFun v := (v.answers, v.value, v.rounds, v.rows, v.f₁)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n m nq : ℕ) : AddCommGroup (View n m nq) := (View.equivProd n m nq).addCommGroup

instance (n m nq : ℕ) : Module K (View n m nq) := AddEquiv.module K (View.equivProd n m nq).addEquiv

/-- The opening's stack claims: `f(z_0) … f(z_{m−1})`, then `f(P)`, each weight `eq(·, x)` (`pcsStackClaims`; the
values do not enter the weight table and are left `0`). -/
def stackClaims {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) : List StackClaim :=
  (List.ofFn fun k ↦ ((fun x ↦ eqEval (List.ofFn (c.z k)) x), (0 : E))) ++
    [((fun x ↦ eqEval (List.ofFn P) x), (0 : E))]

/-- **The starting weight table** `W₀` in WHIR's variable order (`honestOpening`'s `basisTable` with the scales
`powers λ (m + 1)`). -/
def weight₀ {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) : List E :=
  basisTable n (powers c.lam (m + 1)) (stackClaims c P)

/-- **The stack table** `f₀` in WHIR's variable order (`stackTable`). -/
def stack₀ {n : ℕ} (t : Table n) : List E := stackTable n t.toColumn

/-- The first `i` lane challenges. -/
def foldsUpTo {n m nq : ℕ} (c : OpenCoins n m nq) (i : ℕ) : List E := (List.ofFn c.α).take i

/-- **Round polynomial `P_i`** (`i < 6`): `(roundC0 W g, roundC2 W g)` of the weight and stack tables folded at the
first `i` lane challenges (`hRound`). -/
def roundAt {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (t : Table n) (i : Fin 6) : E × E :=
  let W := foldAll (weight₀ c P) (foldsUpTo c i)
  let g := foldAll (stack₀ t) (foldsUpTo c i)
  (roundC0 W g, roundC2 W g)

/-- **`f₁`**: the stack table folded at the six lane challenges (`foldAll f₀ α`), a table of `2^(n − 6)` entries
of `E`. -/
def fold₁ {n m nq : ℕ} (c : OpenCoins n m nq) (t : Table n) : Fin (2 ^ (n - 6)) → E :=
  fun j ↦ (foldAll (stack₀ t) (List.ofFn c.α)).getD j 0

/-- **Leaf `π` of the level-0 word** (`stackWord n t π`): `64` words of `K`, word `j` lane `63 − j`'s codeword entry
at the leaf's point. -/
def leaf {n : ℕ} (t : Table n) (π : ℕ) : Fin 64 → K := fun j ↦ (stackWord n t.toColumn π).getD j 0

/-- **The first absorbed block of leaf `π`**: its first `17` words (`136` bytes, Keccak-256's rate), what (V5)
needs unpredictable (`ZK_PLAIN_WHIR.md` §3, "(V5)"). -/
def firstBlock {n : ℕ} (t : Table n) (π : ℕ) : Fin 17 → K := fun j ↦ leaf t π (Fin.castLE (by omega) j)

/-- **The view** of table `t` at the coins `c` and claim point `P`. -/
def view {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (t : Table n) : View n m nq where
  answers k := t.eval (c.z k)
  value := t.eval P
  rounds := roundAt c P t
  rows j := leaf t (c.Q j)
  f₁ := fold₁ c t

end

end V5zCore
