module

public import Spec.Scalar

/-!
# The ring switch in tower order

`crates/leanvm/statement/src/ring_tower.rs`: the ring switch's map `Φ = Φ_5 ∘ … ∘ Φ_0`,
`Φ_j(a) = a + f_j a^(2^(2^j))`; its target `Σ_i x^i Φ(s_i)` through the subfields `F_j = GF(2^(2^j))` of `K`
(`target`: 64 leaves, each a sum of slices, then six levels), and its weight `Φ(eq(p, ·))` at a point
(`ringWeightE`: 64 twisted eq products, then the stages from the inside).

The leaves are added by the Rust's `XOR` network (`xor_network`, Paar's greedy common subexpressions), which fixes
the order of the recorded additions; it is computed here as there.

The repository's Rust files that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace Spec.Tower

open LeanVM.Parameters
open LeanVM.Protocol.Verifier (gen)

/-- `K_BITS`. -/
def kBits : Nat := 64

/-- `STAGES`: stage `j` has shift `2^j`. -/
def stages : Nat := 6

/-- `x` squared `k` times, in `E`. -/
def frob (x : E) : Nat → E
  | 0 => x
  | k + 1 => frob (x * x) k

/-- `conjugate(c, j) = c^(|F_j|)`. -/
def conjugate (c : E) (j : Nat) : E := frob c (2 ^ j)

/-- `into_subfield(e, j) = e^((2^64 − 1) / (2^(2^(j+1)) − 1))`, `e` itself at `j = 5`. -/
def intoSubfield (e : E) (j : Nat) : E :=
  if j = stages - 1 then e else e ^ ((2 ^ 64 - 1) / (2 ^ (2 ^ (j + 1)) - 1))

/-- `Tower::theta`: `θ_j = x^((2^64 − 1) / (2^(2^(j+1)) − 1))`, a generator of `F_(j+1)^*`. -/
def theta : Array E := (Array.range stages).map (intoSubfield Spec.Scalar.gen)

/-- One level of `leaves_of`: each part `c = c' + θ_j c''` split into `c'' = (c + c^(|F_j|)) / (θ_j + θ_j^(|F_j|))`
and `c' = c + θ_j c''`. -/
def splitLevel (parts : Array E) (j : Nat) : Array E :=
  let t := theta.getD j 0
  let scale := (t + conjugate t j)⁻¹
  parts.foldl (fun next c ↦
    let second := (c + conjugate c j) * scale
    (next.push (c + t * second)).push second) #[]

/-- `Tower::leaves`: leaf `w`'s mask over `i < 64`, the `GF(2)` coordinates of `x^i` in the tower basis. -/
def leaves : Array Nat :=
  (List.range kBits).foldl (fun leaves i ↦
    let parts := (List.range stages).reverse.foldl splitLevel #[Spec.Scalar.gen ^ i]
    (List.range parts.size).foldl (fun leaves w ↦
      if parts.getD w 0 == 1 then leaves.modify w (· ||| 2 ^ i) else leaves) leaves)
    (Array.replicate kBits 0)

/-- The most frequent pair of variables in the rows (`xor_network`'s count): its count and `(a, b)`, ties to the
least index `a · vars + b`. -/
def mostFrequent (rows : Array (List Nat)) (vars : Nat) : Nat × Nat × Nat :=
  let count := rows.foldl (fun count row ↦
    let pairs := row.zipIdx.flatMap fun (a, x) ↦ (row.drop (x + 1)).map fun b ↦ a * vars + b
    pairs.foldl (fun count at_ ↦ count.modify at_ (· + 1)) count) (Array.replicate (vars * vars) 0)
  let (best, most) := (List.range count.size).foldl (fun (best, most) at_ ↦
    if count.getD at_ 0 > most then (at_, count.getD at_ 0) else (best, most)) (0, 0)
  (most, best / vars, best % vars)

/-- `xor_network(leaves)`: while some pair of variables occurs in two rows or more, the most frequent pair becomes a
new variable (`64 + m`), replacing the pair in every row holding both. The network, and each leaf's variables. -/
def xorNetwork : Array (Nat × Nat) × Array (List Nat) :=
  let rows : Array (List Nat) := leaves.map fun mask ↦ (List.range kBits).filter mask.testBit
  -- Each round adds a variable and removes at least two entries from the rows: `64²` rounds suffice.
  let rec go : Nat → Array (Nat × Nat) → Array (List Nat) → Array (Nat × Nat) × Array (List Nat)
    | 0, xors, rows => (xors, rows)
    | fuel + 1, xors, rows =>
      let vars := kBits + xors.size
      let (most, a, b) := mostFrequent rows vars
      if most < 2 then (xors, rows)
      else
        let rows := rows.map fun row ↦
          if row.contains a && row.contains b then (row.filter fun v ↦ v != a && v != b) ++ [vars] else row
        go fuel (xors.push (a, b)) rows
  go (kBits * kBits) #[] rows

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Spec.Scalar.Channel

/-- One level of `target`: each pair `(a, b) ↦ (a + θ_j b) + f_j (a^(|F_j|) + θ_j b^(|F_j|))`. -/
def targetLevel (nodes : List S) (j : Nat) (f : S) : M (List S) := do
  let t ← const (theta.getD j 0)
  let rec pairs : List S → M (List S)
    | a :: b :: rest => do
      let first ← add a (← mul t b)
      let second ← mul f (← add (← squareN a (2 ^ j)) (← mul t (← squareN b (2 ^ j))))
      pure ((← add first second) :: (← pairs rest))
    | _ => pure []
  pairs nodes

/-- **`target(slices, map)`**: the 64 leaves by the `XOR` network, then six levels; the root. -/
def target (slices map : List S) : M S := do
  let (xors, sums) := xorNetwork
  let vars ← xors.foldlM (fun (vars : Array S) (a, b) ↦ do
    pure (vars.push (← add (vars[a]!) (vars[b]!)))) slices.toArray
  let nodes ← sums.toList.mapM fun sum ↦ do sum.foldlM (fun acc v ↦ add acc (vars[v]!)) (← zero)
  let nodes ← (map.zip (List.range map.length)).foldlM (fun nodes (f, j) ↦ targetLevel nodes j f) nodes
  match nodes with
  | root :: _ => pure root
  | [] => zero

end Generic

/-- **`weight_at(point, one_plus_r, map)`** on `E`: the twisted products `G_k = Π_n (a_n + p_n^(2^k))`, then the
stages from the inside, `G_k ← G_k + f_j^(2^k) G_(k + 2^j)` for `k ≡ 0 mod 2^(j+1)`; `G_0`. -/
def ringWeightE (point onePlusR map : List E) : E :=
  let (_, g) := (List.range kBits).foldl (fun (chain, g) k ↦
    let chain := if k > 0 then chain.map fun c ↦ c * c else chain
    (chain, g.push ((chain.zip onePlusR).foldl (fun acc (c, a) ↦ acc * (a + c)) 1))) (point, (#[] : Array E))
  let g := (List.range stages).foldl (fun g j ↦
    let step := 2 ^ j
    let (_, g) := (List.range (kBits / (2 * step))).foldl (fun (power, g) kk ↦
      let k := kk * (2 * step)
      let power := if k > 0 then frob power (2 * step) else power
      (power, g.set! k (g.getD k 0 + power * g.getD (k + step) 0))) (map.getD j 0, g)
    g) g
  g.getD 0 0

end Spec.Tower

end
