module

public import Spec.Pi1.Prover.Writer
public import Spec.Pi1.Prover.Weight

/-!
# π1-rec4's prover: the batching sumcheck

`crates/leanvm/univariate/src/prover/batch.rs` (`prove_pairs`) and `prove.rs` step 9, as `Spec.Pi1.batch` and
`sumcheckPairs` read them: `Σ_k λ^k Σ_u W_k(u) C_k(u) = Σ_k λ^k v_k` over the longest stack (`vars` variables),
each weight table (`weightTable`) and stack zero-extended to it, two variables a round, low first:

* a pair's polynomial `G(X) = G̃(y_0(X), y_1(X))`, `G̃(u_0, u_1)` the sum with the pair's two variables free (degree
  two in each), `(y_0, y_1) = (X + β_1 y_1, X + X²)` (`pair_point`, `cantor_beta1`): its coefficients `c_0 … c_8` but
  `c_3` written (the claim gives it), the challenge `z` drawn, the claim `G(z)`, both tables bound at
  `y_0(z)`, then `y_1(z)`;
* with `vars` odd, the last variable an ordinary round: `c_0` and `c_2` written, its challenge drawn;
* then each stack's value at its part of the point (`C_k` bound at its own variables), written.

`G̃` is computed here from the tables' groups of four words directly (`a + b u_0 + c u_1 + d u_0 u_1` each), where the
Rust interpolates it from four plain rounds: the same polynomial, so the same coefficients.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

/-- A table bound at its low variable: `t[2i] + r (t[2i] + t[2i + 1])`; one word is its own pair with zero. -/
def foldLow (t : Array E) (r : E) : Array E :=
  if t.size = 1 then #[t.getD 0 0 * (1 + r)]
  else Array.ofFn (n := t.size / 2) fun i ↦
    let a := t.getD (2 * i.val) 0
    a + r * (a + t.getD (2 * i.val + 1) 0)

/-- The coefficients `g[i][j]` of `u_0^i u_1^j` (`i, j ≤ 2`), `3 i + j`, of `Σ_rest W(u_0, u_1, rest) C(u_0, u_1, rest)`
for one stack's tables (the pair's variables the low two). -/
def pairCoefficients (w c : Array E) : Array E :=
  Nat.fold (w.size / 4) (fun q _ g ↦
    let at_ := fun (t : Array E) (k : Nat) ↦ t.getD (4 * q + k) 0
    let (w0, w1, w2, w3) := (at_ w 0, at_ w 1, at_ w 2, at_ w 3)
    let (c0, c1, c2, c3) := (at_ c 0, at_ c 1, at_ c 2, at_ c 3)
    -- `W(u_0, u_1) = a + b u_0 + c u_1 + d u_0 u_1`.
    let (a, b, cc, d) := (w0, w0 + w1, w0 + w2, w0 + w1 + w2 + w3)
    let (a', b', cc', d') := (c0, c0 + c1, c0 + c2, c0 + c1 + c2 + c3)
    let g00 := a * a'
    let g20 := b * b'
    let g02 := cc * cc'
    let g22 := d * d'
    let g10 := (a + b) * (a' + b') + g00 + g20
    let g01 := (a + cc) * (a' + cc') + g00 + g02
    let g21 := (b + d) * (b' + d') + g20 + g22
    let g12 := (cc + d) * (cc' + d') + g02 + g22
    let g11 := (a + d) * (a' + d') + (b + cc) * (b' + cc') + g00 + g22 + g20 + g02
    #[g.getD 0 0 + g00, g.getD 1 0 + g01, g.getD 2 0 + g02, g.getD 3 0 + g10, g.getD 4 0 + g11, g.getD 5 0 + g12,
      g.getD 6 0 + g20, g.getD 7 0 + g21, g.getD 8 0 + g22]) (Array.replicate 9 0)

/-- The product of two polynomials (coefficients, low first). -/
def polyMulE (a b : List E) : List E :=
  (List.range (a.length + b.length - 1)).map fun d ↦
    (List.range (d + 1)).foldl (fun acc i ↦ acc + a.getD i 0 * b.getD (d - i) 0) 0

/-- **A pair's polynomial** `G(X) = Σ g_ij y_0(X)^i y_1(X)^j`, `y_1 = X + X²`, `y_0 = X + β_1 y_1`: nine
coefficients. -/
def pairPolynomial (g : Array E) : List E :=
  let y1 : List E := [0, 1, 1]
  let y0 : List E := [0, 1 + cantorBeta1, cantorBeta1]
  let p0 : List (List E) := [[1], y0, polyMulE y0 y0]
  let p1 : List (List E) := [[1], y1, polyMulE y1 y1]
  (List.range 9).map fun e ↦ (List.range 3).foldl (fun acc i ↦ (List.range 3).foldl (fun acc j ↦
    acc + g.getD (3 * i + j) 0 * ((polyMulE (p0.getD i []) (p1.getD j [])).getD e 0)) acc) 0

/-- A polynomial's value (coefficients, low first). -/
def polyEvalE (coefficients : List E) (x : E) : E := coefficients.foldr (fun c acc ↦ acc * x + c) 0

/-- `pair_point(z)` on `E`. -/
def pairPointE (z : E) : E × E :=
  let y1 := z * z + z
  (z + cantorBeta1 * y1, y1)

/-- The tables of the batch: each claim's weight and stack words, zero-extended to `2^vars`. -/
structure BatchTables where
  weights : Array (Array E)
  stacks : Array (Array E)
  /-- Each stack's variables. -/
  vars : Array Nat
  values : Array E

/-- Bind every table's low variable at `r` (after `round` variables bound), each stack's value taken once its own
variables are bound. -/
def BatchTables.fold (t : BatchTables) (r : E) (round : Nat) : BatchTables :=
  let stacks := t.stacks.map (foldLow · r)
  { t with
    weights := t.weights.map (foldLow · r)
    stacks
    values := Array.ofFn (n := t.values.size) fun k ↦
      if round + 1 = t.vars.getD k.val 0 then (stacks.getD k.val #[]).getD 0 0 else t.values.getD k.val 0 }

/-- **`prove_pairs`**, over `π`: the rounds written, then the stacks' values; the point and the values, or `none` if a
pair's polynomial does not sum to the claim (`G(0) + G(1)`'s part on `V_2`: `c_3 + c_6`). -/
def batchRounds {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (scales : List E) (vars : Nat) :
    Nat → BatchTables × List E × E → WriterM m (Option (BatchTables × List E × E))
  | 0, state => pure (some state)
  | fuel + 1, (t, point, claim) => do
    let round := point.length
    if round + 2 ≤ vars then
      let g := (List.range t.stacks.size).foldl (fun g k ↦
        let gk := pairCoefficients (t.weights.getD k #[]) (t.stacks.getD k #[])
        Array.ofFn (n := 9) fun i ↦ g.getD i.val 0 + scales.getD k 0 * gk.getD i.val 0) (Array.replicate 9 0)
      let c := pairPolynomial g
      if c.getD 3 0 + c.getD 6 0 != claim then return none
      sendAll ((c.take 3) ++ c.drop 4)
      let z ← sampleW π
      let (u0, u1) := pairPointE z
      let t := (t.fold u0 round).fold u1 (round + 1)
      batchRounds π scales vars fuel (t, point ++ [u0, u1], polyEvalE c z)
    else if round < vars then
      let (q0, q2) := (List.range t.stacks.size).foldl (fun (q0, q2) k ↦
        let w := t.weights.getD k #[]
        let s := t.stacks.getD k #[]
        let (a, b) := Nat.fold (w.size / 2) (fun i _ (a, b) ↦
          let (w0, w1, c0, c1) := (w.getD (2 * i) 0, w.getD (2 * i + 1) 0, s.getD (2 * i) 0, s.getD (2 * i + 1) 0)
          (a + w0 * c0, b + (w0 + w1) * (c0 + c1))) ((0 : E), (0 : E))
        (q0 + scales.getD k 0 * a, q2 + scales.getD k 0 * b)) ((0 : E), (0 : E))
      send q0
      send q2
      let r ← sampleW π
      batchRounds π scales vars fuel (t.fold r round, point ++ [r], q0 + (claim + q2) * r + q2 * r * r)
    else pure (some (t, point, claim))

/-- **The batching sumcheck** (`prove_pairs`) over `π` on the combined claims with `λ`, each claim's stack's words
given: its rounds written, then the stacks' values at its point; the point and the values, or `none`. -/
def batchProve {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout)) (ringMap : List E)
    (lambda : E) (stacks : Commitment → Array K) : WriterM m (Option (List E × List E)) := do
  let vars := layouts.foldl (fun m (_, l) ↦ max m l.vars) 0
  let layoutOf := fun (c : Commitment) ↦ ((layouts.find? (·.1 == c)).map (·.2)).getD default
  let extend := fun (t : Array E) ↦ t ++ Array.replicate (2 ^ vars - t.size) (0 : E)
  let tables : BatchTables :=
    ⟨(combined.map fun (c, claim) ↦ extend (weightTable claim (layoutOf c) ringMap)).toArray,
      (combined.map fun (c, _) ↦ extend ((stacks c).map ofK)).toArray,
      (combined.map fun (c, _) ↦ (layoutOf c).vars).toArray, Array.replicate combined.length 0⟩
  let scales := (List.range combined.length).map fun k ↦ lambda ^ k
  let target := (combined.zip scales).foldl (fun acc ((_, claim), s) ↦ acc + s * claim.value) 0
  let some (t, point, _) ← batchRounds π scales vars vars (tables, [], target) | pure none
  sendAll t.values.toList
  pure (some (point, t.values.toList))

end Spec.Pi1.Prover

end
