-- Transcribed from `crates/leanvm/packed_chi/src/prover/{weights,fold}.rs` and `raw_weights` of `fold.rs`.
module

public import Spec.Pi1.Prover.Tables

/-!
# π1's prover, the weights of the packed χ argument

`crates/leanvm/packed_chi/src/prover/weights.rs` and `fold.rs` at the level of their values. Equation `j` of pack `p`
weighs bit `z` of lane `l` by `wt_j(l, z) = u^p v^(l + 25 z + 1600 j)`. On a row of `B(x)` the linear weight `L_x`
collects the weights of the words that the equations read through `ρπ` and of `B(x)`'s χ terms, the product weight
`H'_x = Σ_k f_k m_k φ^k(H)` the weights of the χ terms `B(x + 1) B(x + 2)`, and the raw weight the weights of the
calls' lanes through `Σ_z μ_z φ^k(w_z)`.

`terms` are the 64 twists `t_k` of the weighted sum, the rows' sum at the unit factors `k`, whose six folds give the
fold messages (`upper`, `halve`). A weight of pack `p` is `u^p` times the weight at `u = 1`, so its conjugate `φ^k` is
`φ^k(u^p)` times the conjugate of that weight. Each table of `B` has its own linear and product tables on its rows; the
raw lanes weigh every pack.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- `x^0, …, x^(n−1)`. -/
def powersOf (x : E) (n : Nat) : Array E :=
  ((List.range n).foldl (fun (acc, y) _ ↦ (acc.push y, y * x)) ((#[] : Array E), (1 : E))).1

/-- `φ^0(a), …, φ^(n−1)(a)`, each the square of the one before. -/
def conjugates (a : E) (n : Nat) : Array E :=
  ((List.range n).foldl (fun (acc, y) _ ↦ (acc.push y, y * y)) ((#[] : Array E), a)).1

/-- The transposed θ, `(θᵀ w)(l, z) = w(l, z) + Σ_y w(x + 1, y, z) + Σ_y w(x − 1, y, z + 1)` (`theta_transpose`). -/
def thetaT (w : Nat → Nat → E) (l z : Nat) : E :=
  w l z + sum 5 (fun y ↦ w ((l % 5 + 1) % 5 + 5 * y) z) + sum 5 fun y ↦ w ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)

/-- The weights at `u = 1` of a pack (`Weights::new`): `wt_j` read through θ, those of χ's words, those of the raw
lanes. -/
structure Weights where
  /-- `v^e` for `e < 1600 · 25`. -/
  power : Array E
  /-- The weight `H_j(l, z)` of word `(l, z)` of round `j`'s χ input, at `(25 j + l) 64 + z`. -/
  chi : Array E
  /-- The weight of bit `z` of raw lane `l`, at `64 l + z`. -/
  raw : Array E

/-- `wt_j(l, z)` at `u = 1`. -/
def Weights.wt (w : Weights) (j l z : Nat) : E := w.power.getD (l + 25 * z + 1600 * j) 0

/-- **The weights** at `u = 1` (`Weights::new`). Round `j`'s χ output enters equation `j + 1` through θ, the last
one the output equation directly. -/
def Weights.new (v : E) : Weights :=
  let w : Weights := ⟨powersOf v (1600 * 25), #[], #[]⟩
  { w with
    chi := Array.ofFn (n := 24 * 25 * 64) fun i ↦
      let (j, l, z) := (i.val / 64 / 25, i.val / 64 % 25, i.val % 64)
      if j < 23 then thetaT (w.wt (j + 1)) l z else w.wt 24 l z
    raw := Array.ofFn (n := 50 * 64) fun i ↦
      let (l, z) := (i.val / 64, i.val % 64)
      if l < 25 then thetaT (w.wt 0) l z else w.wt 24 (l - 25) z }

/-- `H_j(l, z)` at `u = 1`. -/
def Weights.chiAt (w : Weights) (j l z : Nat) : E := w.chi.getD ((25 * j + l) * 64 + z) 0

/-- The raw lanes' forms `W_(l, k) = Σ_z μ_z φ^k(w_l[z])` at `u = 1` (`frobenius_form`). -/
def Weights.rawForms (w : Weights) : Array (Array E) :=
  Array.ofFn (n := 50) fun l ↦
    (List.range 64).foldl (fun form z ↦
      let c := conjugates (w.raw.getD (64 * l.val + z) 0) 64
      Array.ofFn (n := 64) fun k ↦ form.getD k 0 + ofK (mu z) * c.getD k 0) (Array.replicate 64 0)

section Tables

variable (packs : Packs) (u : E) (w : Weights)

/-- **The linear weights** `L_x` of table `t` on each row of its `B(x)`, for `x < 5`, over its packs and its nested
packs. Equation `j` reads `B_j` through `ρπ`, and `A_j` reads `B_j[x]` and `B_j[x − 2]`. -/
def linearTables (t : Table) : Array (Array E) :=
  let up := powersOf u packs.count
  let add (table : Array (Array E)) (x row : Nat) (a : E) := table.modify x (·.modify row (· + a))
  let row (p j y z : Nat) : Nat := t.address p (z + 64 * plane j y)
  (List.range t.capacity).foldl (fun table p ↦ (List.range 24).foldl (fun table j ↦
    let table := (List.range 25).foldl (fun table l ↦ (List.range 64).foldl (fun table z ↦
      add table (keccakPi l % 5) (row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64))
        (up.getD (t.first + p) 0 * w.wt j l z)) table) table
    (List.range 5).foldl (fun table y ↦ (List.range 64).foldl (fun table z ↦ (List.range 5).foldl (fun table x ↦
      add table x (row p j y z)
        (up.getD (t.first + p) 0 * (w.chiAt j (x + 5 * y) z + w.chiAt j ((x + 3) % 5 + 5 * y) z)))
      table) table) table) table) (Array.replicate 5 (Array.replicate (2 ^ t.rowVars) 0))

/-- **The product weights** `H'_x = Σ_k f_k m_k φ^k(u^p H)` of table `t` on each row of its `B(x)`, for `x < 5`,
after the folds' factors `f`, over its packs and its nested packs. -/
def productTables (t : Table) (f : List E) : Array (Array E) :=
  let up := powersOf u packs.count
  let coefficient := Array.ofFn (n := packs.count) fun p ↦
    let c := conjugates (up.getD p 0) f.length
    Array.ofFn (n := f.length) fun k ↦ f.getD k 0 * ofK (dualDecode k) * c.getD k 0
  (List.range 24).foldl (fun table j ↦ (List.range 25).foldl (fun table l ↦ (List.range 64).foldl (fun table z ↦
    let c := conjugates (w.chiAt j l z) f.length
    (List.range t.capacity).foldl (fun table p ↦
      let a := (List.range f.length).foldl (fun acc k ↦
        acc + (coefficient.getD (t.first + p) #[]).getD k 0 * c.getD k 0) 0
      table.modify (l % 5) (·.modify (t.address p (z + 64 * plane j (l / 5))) (· + a))) table) table) table)
    (Array.replicate 5 (Array.replicate (2 ^ t.rowVars) 0))

/-- **The raw weights** `Σ_k f_k φ^k(u^p) W_(l, k) φ^k(e_i)` at raw row `l · calls + 16 p + i` of all packs, in a
table of `2^vars` rows (`raw_weights`). -/
def rawTable (f : List E) (vars : Nat) : Array E :=
  let up := powersOf u packs.count
  let forms := w.rawForms
  let units := Array.ofFn (n := 16) fun i ↦ Array.ofFn (n := 64) fun k ↦ K.powTwoPow (unit i) k
  ((List.range 50).flatMap fun l ↦ (List.range packs.count).flatMap fun p ↦ (List.range 16).map fun i ↦ (l, p, i)).foldl
    (fun t (l, p, i) ↦
      let c := conjugates (up.getD p 0) f.length
      let a := (List.range f.length).foldl (fun acc k ↦
        acc + f.getD k 0 * ofK ((units.getD i #[]).getD k 0) * (c.getD k 0 * (forms.getD l #[]).getD k 0)) 0
      t.set! (l * packs.calls + 16 * p + i) a)
    (Array.replicate (2 ^ vars) 0)

/-- **The 64 twists** `t_k` of the weighted sum (`raw_terms`, `BitSums::terms`), the rows' sum of `C1`'s words `W1`
at the unit factors `k`: the raw lanes' terms of all packs, and of each table its linear terms (`linear`, at `k = 0`)
and its products' terms. -/
def terms (W1 : Array K) (linear : List (Array (Array E))) : Array E :=
  let up := powersOf u packs.count
  let uc := Array.ofFn (n := packs.count) fun p ↦ conjugates (up.getD p 0) 64
  let forms := w.rawForms
  let units := Array.ofFn (n := 16) fun i ↦ Array.ofFn (n := 64) fun k ↦ K.powTwoPow (unit i) k
  let raw := Array.ofFn (n := 64) fun k ↦
    (List.range 50).foldl (fun acc l ↦ (List.range packs.count).foldl (fun acc p ↦ (List.range 16).foldl
      (fun acc i ↦ acc + scale ((units.getD i #[]).getD k 0 *
          W1.getD (packs.bWords + l * packs.calls + 16 * p + i) 0)
        ((uc.getD p #[]).getD k 0 * (forms.getD l #[]).getD k 0)) acc) acc) 0
  let table (t : Table) (linear : Array (Array E)) : Array E :=
    let word (σ row : Nat) : K := W1.getD (t.start + σ * 2 ^ t.rowVars + row) 0
    let lin := (List.range 5).foldl (fun acc x ↦ (List.range (2 ^ t.rowVars)).foldl (fun acc row ↦
      acc + scale (word x row) ((linear.getD x #[]).getD row 0)) acc) 0
    let product := (List.range 24).foldl (fun acc j ↦ (List.range 25).foldl (fun acc l ↦ (List.range 64).foldl
      (fun acc z ↦
        let c := conjugates (w.chiAt j l z) 64
        let pairs := (List.range t.capacity).map fun p ↦
          let row := t.address p (z + 64 * plane j (l / 5))
          word ((l % 5 + 1) % 5) row * word ((l % 5 + 2) % 5) row
        Array.ofFn (n := 64) fun k ↦ acc.getD k 0 + c.getD k 0 *
          (pairs.zipIdx.foldl (fun q (b, p) ↦ q + scale b ((uc.getD (t.first + p) #[]).getD k 0)) 0)) acc) acc)
      (Array.replicate 64 0)
    Array.ofFn (n := 64) fun k ↦ (if k.val = 0 then lin else 0) + ofK (dualDecode k) * product.getD k 0
  (packs.tables.zip linear).foldl (fun t (table', lin) ↦
    let x := table table' lin
    Array.ofFn (n := 64) fun k ↦ t.getD k 0 + x.getD k 0) raw

end Tables

/-- The fold message of `2n` twists, `Σ_(k < n) ψ^k(t_(k + n))` (`upper`). -/
def upper (t : Array E) : E :=
  let n := t.size / 2
  sum n fun k ↦ psi (t.getD (k + n) 0) k

/-- The lower half after `t_k += φ^k(λ) t_(k + n)`, the upper half dropped (`halve`). -/
def halve (t : Array E) (lambda : E) : Array E :=
  let n := t.size / 2
  Array.ofFn (n := n) fun k ↦ t.getD k 0 + phi lambda k * t.getD (k + n) 0

end Spec.Pi1.Prover

end
