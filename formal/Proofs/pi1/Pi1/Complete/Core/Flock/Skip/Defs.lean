-- New here: the zerocheck's coset values with their tables named (elaborated as the prover is, without Mathlib).
module

public import Spec.Pi1.Prover.Flock

/-!
# The coset values, named

`Spec.Pi1.FlockProver.cosetValues` with its tables as arguments (`cvLoop`): the weights at the coset's nodes in `K`
(`lwOf`), the bytes' values there (`tableOf`), the products of two bytes' values (`productsOf`), the eq weights of
the first three coordinates in `K` (`lowOf`) and of the others (`restOf`). The module imports no Mathlib, so the
terms elaborate as the prover's and `cosetValues_eq` is `rfl`.
-/

@[expose] public section

namespace Pi1.Complete.Core.Flock.Skip

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver

/-- The Lagrange weights at the coset's nodes `φ(8 + i)`, in `K`. -/
def lwOf : Array (Array K) := Array.ofFn (n := 8) fun i ↦ (lagrange 8 (phi (8 + i.val))).map (·.c0)

/-- A byte's value at the coset's nodes. -/
def tableOf : Array (Array K) :=
  Array.ofFn (n := 256) fun byte ↦ Array.ofFn (n := 8) fun i ↦ byteValue lwOf[i.val]! byte.val

/-- The products of two bytes' values at the coset's nodes. -/
def productsOf : Array K := Array.ofFn (n := 8 * 65536) fun idx ↦
  let (i, ab) := (idx.val / 65536, idx.val % 65536)
  tableOf[ab / 256]![i]! * tableOf[ab % 256]![i]!

/-- The eq weights of the eq point's first three coordinates, in `K`. -/
def lowOf (r : List E) : Array K := (eqTable (r.take 3)).map (·.c0)

/-- The eq weights of the eq point's other coordinates. -/
def restOf (r : List E) : Array E := eqTable (r.drop 3)

/-- **`cosetValues`' loop**, its tables given. -/
def cvLoop (N : Nat) (a b c : Array UInt64) (table : Array (Array K)) (products : Array K) (low : Array K)
    (rest : Array E) : List E := Id.run do
  let mut acc : Array E := Array.replicate 8 0
  for w in List.range N do
    let (aw, bw, cw) := (a[w]!, b[w]!, c[w]!)
    if aw ||| bw ||| cw ≠ 0 then
      let mut u : Array K := Array.replicate 8 0
      for j in List.range 8 do
        let (ab, bb, cb) := (byteOf aw j, byteOf bw j, byteOf cw j)
        if ab + bb + cb ≠ 0 then
          let weight := low[j]!
          for i in List.range 8 do
            u := u.set! i (u[i]! + weight * (products[65536 * i + 256 * ab + bb]! + table[cb]![i]!))
      let e := rest[w]!
      for i in List.range 8 do
        acc := acc.set! i (acc[i]! + scaleK e u[i]!)
  pure acc.toList

/-- **`cosetValues` is its loop on its tables.** -/
theorem cosetValues_eq (n : Nat) (r : List E) (a b c : Array UInt64) :
    cosetValues n r a b c = cvLoop (2 ^ (n - 3)) a b c tableOf productsOf (lowOf r) (restOf r) := rfl

end Pi1.Complete.Core.Flock.Skip

end
