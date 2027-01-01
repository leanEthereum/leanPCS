module

public import Pi1.Proof.Parts.Keccak
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The phases of the packed χ argument

The statements that `KeccakSound` is built from, in the order of the transcript. π1 joins its other parts (the gate
table, the copy argument) to the same transcript. Their terms join the sum of `rowSum` in the same sumcheck, and their
weights join the slot weights before the slot rounds. So π1's proof reuses each statement below as it is.

1. `PackedSound` says that the packed equations of a pack, any `K` words, are sixteen Keccak-f[1600].
2. `TransitionSound` says that a wrong call leaves at most `(P − 1 + 39999) |E|` pairs `(u, v)` with a zero
   weighted sum.
3. `FrobeniusForm` says that the weighted sum is `C_ι + Σ_(k<64) ψ^k(t_k)`, `t_k` the `bundle`'s twist `k`.
4. `FoldSound` says that from a false claim, at most one `λ` makes the claim of a fold true.
5. `FoldsEnd` says that after the six folds the bundle's twist is `rowSum` at the factors, a sum over the rows.
6. `CubicRoundSound`, `CoverSound` and `SlotRoundSound` are for the rounds of the joint sumcheck.
7. `TerminalEq` says that the verifier's `terminal` is the multilinear extension of each dense weight at the row
   point.

The dense weights (`linearWeight`, `productWeight`, `rawWeight`) give each word of the trace the weights of the
equations that read it, in the Frobenius form.
-/

@[expose] public section

namespace Pi1.Statement

open Spec.Pi1.Keccak

/-- A logical page paired with the trace that supplies its five columns. -/
abbrev View := Table × Trace

end Pi1.Statement

namespace Spec.Pi1.Keccak

open Pi1.Statement

def Table.column (t : Table) (x : ℕ) : ℕ := t.start + x * 2 ^ t.rowVars

def Table.placed (t : Table) (p j y z : ℕ) : ℕ :=
  t.address p (z + 64 * plane j y)

/-- Read a nested page through its physical column addresses. -/
def Table.pull (t : Table) (c : Trace) : Trace := fun i ↦
  let n := 2 ^ t.nestedTable.rowVars
  let x := (i - t.start) / n
  let row := (i - t.start) % n
  c (t.column x + t.nestedWord (row % t.nestedPacks) (row / t.nestedPacks))

def Table.views (t : Table) (c : Trace) : List View :=
  if 0 < t.nestedPacks then [(t, c), (t.nestedTable, t.pull c)] else [(t, c)]

def Packs.views (s : Packs) (c : Trace) : List View := s.tables.flatMap (·.views c)

end Spec.Pi1.Keccak

namespace Pi1.Proof

open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset

variable (packs : Packs) (t : Table) (c1 : Trace)

/-- The inputs of the sixteen calls of pack `p`. -/
def packInputs (p i : ℕ) : KeccakState := input packs c1 (16 * p + i)

/-- The outputs of the sixteen calls of pack `p`. -/
def packOutputs (p i : ℕ) : KeccakState := output packs c1 (16 * p + i)

/-- `Σ_(row<n) T(row) w(row)`, a weight `w` read against a table `T`. -/
def pair (n : ℕ) (T w : ℕ → E) : E := ∑ row ∈ range n, T row * w row

/-- The word of column `σ` of table `t` at `row`. -/
def slotWord (σ row : ℕ) : E := ofK (c1 (t.start + σ * 2 ^ t.rowVars + row))

/-- The raw lanes' word at `row`. -/
def rawWord (row : ℕ) : E := ofK (c1 (packs.bWords + row))

/-- The unit factors of twist `k`. -/
def unitFactors (k : ℕ) : List E := (List.range 64).map fun i ↦ if i = k then 1 else 0

end Pi1.Proof

namespace Pi1.Statement

open Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
variable (packs : Packs)

/-! ## The weighted sum -/

/-- Read the round word from the trace of this view. Only the round words use the pullback. -/
def packWord (t : Table) (c1 : Trace) (p j l z : ℕ) : K :=
  c1 (t.column (l % 5) + t.row p j (l / 5) z)

/-- **The weight of equation `(j, l, z)` of pack `p`** is `u^p v^(l + 25 z + 1600 j)`. -/
def wt (u v : E) (p j l z : ℕ) : E := u ^ p * v ^ (l + 25 * z + 1600 * j)

/-- The residual of equation `(j, l, z)` of a pack past the tables: its raw lanes' terms, `θ` of its input at `j = 0`
and its output at `j = 24`. -/
def rawResidual (inputs outputs : ℕ → KeccakState) (j l z : ℕ) : K :=
  if j = 0 then thetaWord (laneWord inputs) l z else if j = 24 then laneWord outputs l z else 0

def holds (p : ℕ) (a : View) : Bool := decide (a.1.first ≤ p ∧ p < a.1.first + a.1.count)

/-- Read the raw lanes from the trace and the round words from the view containing pack `p`. -/
def residualAt (s : Packs) (c : Trace) (p j l z : ℕ) : K :=
  let inputs := packInputs s c p
  let outputs := packOutputs s c p
  match (s.views c).find? (holds p) with
  | some (a, b) => residual inputs outputs (packWord a b (p - a.first)) j l z
  | none => rawResidual inputs outputs j l z

/-- The weighted sum of all residuals, including the raw lanes past the tables. -/
def transition (s : Packs) (c : Trace) (u v : E) : E :=
  ∑ p ∈ range s.count, ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
    wt u v p j l z * ofK (residualAt s c p j l z)

/-- 1. **The packed equations are sixteen Keccak-f[1600]**, whatever the words `B`. -/
def PackedSound : Prop :=
  ∀ (inputs outputs : ℕ → KeccakState) (B : ℕ → ℕ → ℕ → K),
    (∀ j < 25, ∀ l < 25, ∀ z < 64, residual inputs outputs B j l z = 0) →
      ∀ i < 16, outputs i = keccakF1600 (inputs i)

/-- 2. **The weighted sum is sound.** A wrong call of the tables leaves at most `(P − 1 + 39999) |E|` pairs `(u, v)`
with a zero weighted sum. -/
def TransitionSound : Prop :=
  ∀ c1 : Trace, (∃ c < packs.tableCalls, output packs c1 c ≠ keccakF1600 (input packs c1 c)) →
    (univ.filter fun uv : E × E ↦ transition packs c1 uv.1 uv.2 = 0).card ≤
      (packs.count - 1 + 39999) * Fintype.card E

/-! ## The Frobenius form -/

/-- `θᵀ` is the weight of word `(l, z)` in `Σ_(l', z') w(l', z') θ(a)(l', z')`. -/
def thetaT (w : ℕ → ℕ → E) (l z : ℕ) : E :=
  w l z + ∑ y ∈ range 5, w ((l % 5 + 1) % 5 + 5 * y) z + ∑ y ∈ range 5, w ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)

/-- `H_j` is the weight of word `(l, z)` of `A_j = χι(B_j)` of pack `p`, which equation `j + 1` reads through θ
(`j < 23`) and equation `24` reads directly. -/
def chiWeight (u v : E) (p j l z : ℕ) : E :=
  if j < 23 then thetaT (wt u v p (j + 1)) l z else wt u v p 24 l z

/-- The weight of bit `z` of raw lane `l` of pack `p`, through θ in equation `0` for an input lane and in equation
`24` for an output lane. -/
def rawBitWeight (u v : E) (p l z : ℕ) : E :=
  if l < 25 then thetaT (wt u v p 0) l z else wt u v p 24 (l - 25) z

/-- **The linear weight** of table `t`'s `B(x)` at `row`. Equation `j` of its pack `p` (the pack `first + p`) reads
`B_j` through `ρπ`, and `A_j` reads `B_j[x]` and `B_j[x − 2]`. -/
def ownLinearWeight (t : Table) (u v : E) (x row : ℕ) : E :=
  ∑ p ∈ range t.count, ∑ j ∈ range 24,
    ((∑ l ∈ range 25, ∑ z ∈ range 64,
        if keccakPi l % 5 = x ∧ t.row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64) = row then
          wt u v (t.first + p) j l z else 0) +
      ∑ y ∈ range 5, ∑ z ∈ range 64,
        if t.row p j y z = row then
          chiWeight u v (t.first + p) j (x + 5 * y) z + chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z
        else 0)

/-- **The product weight** of table `t`'s `B(x + 1) B(x + 2)` at `row` after the folds' factors `f` is
`Σ_k f_k m_k φ^k(H_j)`. -/
def ownProductWeight (t : Table) (u v : E) (f : List E) (x row : ℕ) : E :=
  ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
    ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
      if t.row p j y z = row then phi (chiWeight u v (t.first + p) j (x + 5 * y) z) k else 0

/-- Place the nested page's weights at their physical addresses. -/
def scatter (t : Table) (w : ℕ → E) (row : ℕ) : E :=
  ∑ i ∈ range (2 ^ t.nestedTable.rowVars),
    if t.nestedWord (i % t.nestedPacks) (i / t.nestedPacks) = row then w i else 0

def dense (t : Table) (w : Table → ℕ → E) : ℕ → E :=
  if 0 < t.nestedPacks then fun row ↦ w t row + scatter t (w t.nestedTable) row else w t

def linearWeight (t : Table) (u v : E) (x : ℕ) := dense t fun a ↦ ownLinearWeight a u v x
def productWeight (t : Table) (u v : E) (f : List E) (x : ℕ) :=
  dense t fun a ↦ ownProductWeight a u v f x

/-- **The raw weight** at `row` of the raw lanes after the folds' factors `f`. Lane `l` of call `16 p + i` gets
`Σ_k f_k φ^k(e_i) Σ_z μ_z φ^k(w_z)`, `w_z` the weight of its bit `z`. -/
def rawWeight (u v : E) (f : List E) (row : ℕ) : E :=
  ∑ k ∈ range f.length, f.getD k 0 *
    ∑ p ∈ range packs.count, ∑ i ∈ range 16, ∑ l ∈ range 50,
      if l * packs.calls + 16 * p + i = row then
        ofK (K.powTwoPow (unit i) k) * ∑ z ∈ range 64, ofK (mu z) * phi (rawBitWeight u v p l z) k
      else 0

end Pi1.Statement

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset

/-- Row sum of a physical table, with the two ends of each product at the same address. -/
def tableSum (t : Table) (c : Trace) (u v : E) (f : List E) : E :=
  f.getD 0 0 * ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c x) (linearWeight t u v x) +
    ∑ x ∈ range 5, pair (2 ^ t.rowVars)
      (fun i ↦ slotWord t c ((x + 1) % 5) i * slotWord t c ((x + 2) % 5) i)
      (productWeight t u v f x)

end Pi1.Proof

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Proof Finset

variable (packs : Packs)

/-- The physical table pairings and the raw lanes' pairing after the folds. -/
def rowSum (s : Packs) (u v : E) (f : List E) (c : Trace) : E :=
  (s.tables.map fun t ↦ tableSum t c u v f).sum +
    pair (64 * s.calls) (rawWord s c) (rawWeight s u v f)

/-- Twist `k` is the rows' sum at the unit factors for `k`. -/
def bundle (s : Packs) (c : Trace) (u v : E) (k : ℕ) := rowSum s u v (unitFactors k) c

/-- **The χ claim's value** on a bundle of `n` twists is `Σ_(k<n) ψ^k(t_k)`. -/
def claimOf (n : ℕ) (t : ℕ → E) : E := ∑ k ∈ range n, psi (t k) k

/-- 3. **The Frobenius form.** The weighted sum is the round constants' term plus the claim of the bundle. -/
def FrobeniusForm : Prop :=
  ∀ (c1 : Trace) (u v : E), transition packs c1 u v = roundConstants packs u v + claimOf 64 (bundle packs c1 u v)

/-! ## The folds -/

/-- **A fold's claim** (`verify`) from the claim `c`, the message and the challenge `λ`. -/
def foldClaim (n : ℕ) (c message lam : E) : E := c + psi message n + lam * message

/-- **A fold's bundle** is `t_k + φ^k(λ) t_(k + n)`. Only `k < n` is read after it. -/
def foldBundle (n : ℕ) (t : ℕ → E) (lam : E) (k : ℕ) : E := t k + phi lam k * t (k + n)

/-- The bundle after the folds of `lams`, in draw order. -/
def foldsOf (t : ℕ → E) (lams : List E) : ℕ → E :=
  (folds.zip lams).foldl (fun t nl ↦ foldBundle nl.1 t nl.2) t

/-- 4. **One fold is sound.** From a false claim, whatever the message, at most one `λ` makes the fold's claim the
claim of the folded bundle. -/
def FoldSound : Prop :=
  ∀ (n : ℕ), 2 * n ≤ 192 → ∀ (t : ℕ → E) (c message : E), c ≠ claimOf (2 * n) t →
    (univ.filter fun lam : E ↦ foldClaim n c message lam = claimOf n (foldBundle n t lam)).card ≤ 1

/-- 5. **The folds end at the rows' sum.** After the six folds the bundle's one twist is the rows' sum at the
verifier's factors. -/
def FoldsEnd : Prop :=
  ∀ (c1 : Trace) (u v : E) (lams : List E), lams.length = 6 →
    foldsOf (bundle packs c1 u v) lams 0 = rowSum packs u v (factors lams) c1

/-! ## The joint sumcheck -/

/-- 6. **A cubic round is sound.** From a claim that is not `H(0) + H(1)` of the true round polynomial `H` (degree at
most `3`), at most `3` challenges make the next claim `H(x)`. -/
def CubicRoundSound : Prop :=
  ∀ (claim : E) (message : List E) (H : Polynomial E), H.natDegree ≤ 3 → claim ≠ H.eval 0 + H.eval 1 →
    (univ.filter fun x : E ↦ round claim message 3 x = H.eval x).card ≤ 3

/-- 6. **The cover is sound.** `B̂_0, B̂_2, B̂_4` are sent before `ξ`. A false claim `δ ≠ 0` or a false value `e_i ≠ 0`
leaves `δ + ξ e_0 + ξ² e_1 + ξ³ e_2 = 0` at `3` values of `ξ` at most. -/
def CoverSound : Prop :=
  ∀ (δ : E) (e : Fin 3 → E), (δ ≠ 0 ∨ ∃ i, e i ≠ 0) →
    (univ.filter fun ξ : E ↦ δ + ξ * e 0 + ξ ^ 2 * e 1 + ξ ^ 3 * e 2 = 0).card ≤ 3

/-- 6. **A slot round is sound** as a cubic round, at degree `2`. -/
def SlotRoundSound : Prop :=
  ∀ (claim : E) (message : List E) (H : Polynomial E), H.natDegree ≤ 2 → claim ≠ H.eval 0 + H.eval 1 →
    (univ.filter fun x : E ↦ round claim message 2 x = H.eval x).card ≤ 2

/-- 7. **The factored terminal.** `terminal` is each dense weight of a table's multilinear extension at its row point,
and `rawTerminal` the raw weight's at a point past the raw lanes' variables. -/
def TerminalEq : Prop :=
  ∀ (u v : E) (f r : List E),
    (∀ t ∈ packs.tables, r.length = t.rowVars → ∀ x < 5,
      (terminal t u v f r).linear x = rowValue (linearWeight t u v x) r ∧
        (terminal t u v f r).product x = rowValue (productWeight t u v f x) r) ∧
    (packs.callVars + 6 ≤ r.length → rawTerminal packs u v f r = rowValue (rawWeight packs u v f) r)

end Pi1.Statement

end
