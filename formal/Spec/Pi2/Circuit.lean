module

public import Spec.Pi1.Record

/-!
# π2: the circuit as its PIOP sees it

`crates/leanvm/rec/src/pi2/circuit.rs`. `N = 2^logN` positions on the Cantor subspace `V_m`, rows of `2^logRow`
consecutive positions (`i = row · 2^logRow + role`). Every position pulls `(w(ω_i), ω_i)` and pushes
`(P(ω_i), σ(ω_i))`: `P = w + Σ_p I_p · (E_p + w) + κ`, `I_p` the indicator of pair `p`'s coset, `E_p` its formula on
the row's cells. `σ` is a setup column of tags (`ω_j`, inside `V_m` for `j < N`, outside for `N ≤ j < 2^28`), `κ` the
setup's constants. A pull-less pair's positions (the holes) push to outside tags; the public side gives each outside
tag `τ_J` its value `F_J`, a linear form in the public scalars (`PublicTerm`).

The digest takes `σ` and `κ` by their hashes (`sigmaHash`, `kappaHash`: `pi2::circuit::Circuit::digest` hashes them
so), π2's verifier `κ` by its nonzero entries (`kappa`); `σ` itself (`sigma`, the compiler's `Layout.Circuit.sigma`) is
what the setup commits (`setupWords`).
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters

/-- **The row width**: D8t's rows of 8 (`keccak8`) or S32's rows of 32 (`keccak32`). -/
inductive Rows where
  | eight
  | thirtyTwo
  deriving Inhabited, DecidableEq

/-- The row width's log (`compile::LOG_WIDTH`, `compile::S32_LOG_WIDTH`). -/
def Rows.logWidth : Rows → Nat
  | .eight => 3
  | .thirtyTwo => 5

/-- `Y`, the extension's generator. -/
def yE : E := ⟨0, 1, 0⟩

/-- An element of `K` in `E`. -/
def kE (k : K) : E := ofK k

/-- The `K` word of a `u64`. -/
def kOf (n : Nat) : K := K.ofBits n

/-- A coefficient: an element of `E` times `γ^gamma` (`Coeff`). -/
structure Coeff where
  value : E
  gamma : Nat
  deriving Inhabited, DecidableEq

/-- `1`. -/
def Coeff.one : Coeff := ⟨1, 0⟩

/-- An element of `K`. -/
def Coeff.k (x : K) : Coeff := ⟨kE x, 0⟩

/-- An element of `E`. -/
def Coeff.e (x : E) : Coeff := ⟨x, 0⟩

/-- `γ^g`. -/
def Coeff.gammaPow (g : Nat) : Coeff := ⟨1, g⟩

/-- Its value is one and no power of `γ` (`is_one`). -/
def Coeff.isOne (c : Coeff) : Bool := c == Coeff.one

/-- In `K`, with no power of `γ` (`is_base`). -/
def Coeff.isBase (c : Coeff) : Bool := c.value.c1 == 0 && c.value.c2 == 0 && c.gamma == 0

/-- Its value, `γ`'s powers given (`Coeff::eval`). -/
def Coeff.eval (c : Coeff) (gammas : Nat → E) : E := c.value * gammas c.gamma

/-- `Σ coefficient · cell`, plus a constant (`Lin`). -/
structure Lin where
  terms : List (Coeff × Nat)
  constant : Option Coeff
  deriving Inhabited, DecidableEq

/-- One cell. -/
def Lin.cell (c : Nat) : Lin := ⟨[(Coeff.one, c)], none⟩

/-- The cells it reads. -/
def Lin.cells (l : Lin) : List Nat := l.terms.map (·.2)

/-- Its coefficients are in `K` (`is_base`). -/
def Lin.isBase (l : Lin) : Bool :=
  l.terms.all (·.1.isBase) && (match l.constant with | none => true | some c => c.isBase)

/-- Its value on cells, `γ`'s powers given (`Lin::eval`). -/
def Lin.eval (l : Lin) (cell : Nat → E) (gammas : Nat → E) : E :=
  l.terms.foldl (fun acc (c, i) ↦ acc + c.eval gammas * cell i)
    (match l.constant with | none => 0 | some c => c.eval gammas)

/-- The highest power of `γ` it takes (`max_gamma`'s `lin`). -/
def Lin.maxGamma (l : Lin) : Nat :=
  ((l.terms.map (·.1.gamma)) ++ (l.constant.map (·.gamma)).toList).foldl max 0

/-- A formula of degree at most 2 in a row's cells: a linear form plus products of two linear forms (`Formula`). -/
structure Formula where
  lin : Lin
  products : List (Coeff × Lin × Lin)
  deriving Inhabited, DecidableEq

/-- A linear formula. -/
def Formula.linear (l : Lin) : Formula := ⟨l, []⟩

/-- Every cell it reads, sorted, once each (`Formula::cells`). -/
def Formula.cells (f : Formula) : List Nat :=
  ((f.lin.cells ++ f.products.flatMap fun (_, a, b) ↦ a.cells ++ b.cells).eraseDups).mergeSort (· ≤ ·)

/-- Its coefficients are in `K` (`is_base`). -/
def Formula.isBase (f : Formula) : Bool :=
  f.lin.isBase && f.products.all fun (c, a, b) ↦ c.isBase && a.isBase && b.isBase

/-- Its value on cells (`Formula::eval`). -/
def Formula.eval (f : Formula) (cell : Nat → E) (gammas : Nat → E) : E :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + c.eval gammas * a.eval cell gammas * b.eval cell gammas)
    (f.lin.eval cell gammas)

/-- A (block, role) pair: role `role` of rows `firstRow .. firstRow + 2^logRows` (aligned), pushing
`formulas[formula]`; pull-less if not `pulls` (`Pair`). -/
structure Pair where
  firstRow : Nat
  logRows : Nat
  role : Nat
  formula : Nat
  pulls : Bool
  deriving Inhabited, DecidableEq

/-- How a public scalar is read from the stream (`Read`). -/
inductive Read where
  /-- An integer of this many bytes, big-endian: one scalar. -/
  | integer (bytes : Nat)
  /-- A root's 40 bytes: two scalars. -/
  | root
  /-- A 24-byte element: one scalar. -/
  | scalar
  /-- A narrow element as its low 20 bytes: one scalar. -/
  | narrow
  /-- A 40-byte claim hash: five 8-byte words, five scalars. -/
  | hash
  deriving Inhabited, DecidableEq

/-- The scalars a read gives (`Read::scalars`). -/
def Read.scalars : Read → Nat
  | .root => 2
  | .hash => 5
  | _ => 1

/-- The bytes a read takes (`Read::bytes`). -/
def Read.bytes : Read → Nat
  | .integer b => b
  | .root => 40
  | .scalar => 24
  | .narrow => 20
  | .hash => 40

/-- One term of the public side: `F / (α + ω_tag)`, `F = value` on the public scalars (`PublicTerm`). -/
structure PublicTerm where
  tag : Nat
  value : Lin
  deriving Inhabited, DecidableEq

/-- **The circuit** (`pi2::circuit::Circuit`): the shape, the formulas and pairs, the reads and the public side; the
setup's `κ` by its nonzero entries (increasing positions), its `σ` and `κ` columns by their Keccak-256 hashes (of
`σ`'s little-endian `u32`s, of `κ`'s `N` little-endian `u64`s), as the digest takes them, and `σ` itself: position
`i`'s tag index (the tag is `ω_(σ(i))`), which the setup commits. A circuit only a verifier reads may leave `σ`
empty: the verifier reads it by its hash. -/
structure Circuit where
  logN : Nat
  logRow : Nat
  formulas : Array Formula
  pairs : Array Pair
  reads : List Read
  publicTerms : List PublicTerm
  kappa : List (Nat × K)
  sigmaHash : Bytes
  kappaHash : Bytes
  sigma : Array Nat := #[]
  deriving Inhabited, DecidableEq

/-- The public scalars: the public input's four words, then the reads' (`public_scalars`). -/
def Circuit.publicScalars (c : Circuit) : Nat := 4 + (c.reads.map Read.scalars).sum

/-- The highest power of `γ` a coefficient takes (`max_gamma`). -/
def Circuit.maxGamma (c : Circuit) : Nat :=
  let formulas := c.formulas.toList.map fun f ↦
    ((f.products.map fun (k, a, b) ↦ k.gamma + a.maxGamma + b.maxGamma) ++ [f.lin.maxGamma]).foldl max 0
  (formulas ++ c.publicTerms.map (·.value.maxGamma)).foldl max 0

/-! ## The digest -/

/-- Eight little-endian bytes (`to_le_bytes`). -/
def le64 (n : Nat) : Bytes := (List.range 8).map fun i ↦ (n / 256 ^ i % 256).toUInt8

/-- A coefficient's encoding: its three limbs, then its power of `γ`. -/
def Coeff.encode (c : Coeff) : Bytes :=
  le64 c.value.c0.lane.toNat ++ le64 c.value.c1.lane.toNat ++ le64 c.value.c2.lane.toNat ++ le64 c.gamma

/-- A linear form's encoding. -/
def Lin.encode (l : Lin) : Bytes :=
  le64 l.terms.length ++ l.terms.flatMap (fun (c, i) ↦ c.encode ++ le64 i) ++
    (match l.constant with | none => le64 0 | some c => le64 1 ++ c.encode)

/-- A read's encoding: its kind and bytes. -/
def Read.encode : Read → Bytes
  | .integer b => le64 0 ++ le64 b
  | .root => le64 1 ++ le64 40
  | .scalar => le64 2 ++ le64 24
  | .narrow => le64 3 ++ le64 20
  | .hash => le64 4 ++ le64 40

/-- The circuit's encoding, its `σ` and `κ` by their hashes (`Circuit::digest`'s `bytes`). -/
def Circuit.encode (c : Circuit) : Bytes :=
  le64 c.logN ++ le64 c.logRow ++ le64 c.formulas.size ++
    c.formulas.toList.flatMap (fun f ↦ f.lin.encode ++ le64 f.products.length ++
      f.products.flatMap fun (k, a, b) ↦ k.encode ++ a.encode ++ b.encode) ++
    le64 c.pairs.size ++
    c.pairs.toList.flatMap (fun p ↦ le64 p.firstRow ++ le64 p.logRows ++ le64 p.role ++ le64 p.formula ++
      le64 (if p.pulls then 1 else 0)) ++
    le64 c.reads.length ++ c.reads.flatMap Read.encode ++
    le64 c.publicTerms.length ++ c.publicTerms.flatMap (fun t ↦ le64 t.tag ++ t.value.encode) ++
    c.sigmaHash ++ c.kappaHash

/-- **The circuit's digest**, what the IV binds: Keccak-256 of its encoding (`Circuit::digest`). -/
def Circuit.digest (c : Circuit) : Bytes := keccak256 c.encode

/-- `σ`'s hash: Keccak-256 of its little-endian `u32`s. -/
def sigmaHashOf (sigma : Array Nat) : Bytes :=
  keccak256 (sigma.toList.flatMap fun s ↦ (le64 s).take 4)

/-- `κ`'s hash: Keccak-256 of its `N` little-endian `u64`s, zero but at its nonzero entries. -/
def kappaHashOf (n : Nat) (kappa : List (Nat × K)) : Bytes :=
  let dense := kappa.foldl (fun (a : Array K) (i, k) ↦ a.set! i k) (Array.replicate n 0)
  keccak256 (dense.toList.flatMap fun k ↦ le64 k.lane.toNat)

end Spec.Pi2

end
