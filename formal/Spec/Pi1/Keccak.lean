-- Transcribed from `crates/leanvm/packed_chi/src/lib.rs`.
module

public import Spec.Verifier.Keccak
public import Spec.Scalar
public import Spec.Pi1.Domain

/-!
# π1's packed χ argument for Keccak-f[1600]

Sixteen calls are a pack. The embedding `ε` (`embed`) puts one bit of each call of a pack in one word of `K`, and the
decode map `Dec` (`decode`) takes the product of two embeddings to the embedding of the AND of their bits. The trace
commitment holds the five columns `B(x)` of each table, each round's state after θ, ρ and π, and the raw lanes, the
input and the output of each call. Word `Table.row p j y z` of `B(x)` holds bit `z` of lane `(x, y)` in round `j` of
the table's pack `p`. The equation of round `j ≤ 24` at lane `l`, bit `z` and pack `p` gets the weight
`u^p v^(l + 25 z + 1600 j)`.

The weighted sum is `C_ι + Σ_(k<64) ψ^k(t_k)` (`roundConstants`), `φ` the squaring of `E` and `ψ` its inverse. Six
folds leave `Σ_k f_k t_k` (`factors`), a sum over the rows of the trace commitment, and `terminal` gives its weights at
the row point from moments of `u` and `v`.
-/

@[expose] public section

namespace Spec.Pi1.Keccak

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- `Σ_(i<n) f i` (`S::sum`). -/
def sum (n : Nat) (f : Nat → E) : E := (List.range n).foldl (fun acc i ↦ acc + f i) 0

/-! ## The size and the placement -/

/-- Calls a pack. -/
def pack : Nat := 16

/-- The plane of round `j` and lane row `y` is `j mod 8 + 8 (y + 5 ⌊j / 8⌋)`. -/
def plane (j y : Nat) : Nat := j % 8 + 8 * (y + 5 * (j / 8))

/-- The argument groups the calls into `2^log` packs, the rows of the raw lanes. The tables of `B` hold the first
`Packs.tableCalls` of them, the rows past are zero. With `overflow`, a main table holds half the packs in four pages,
and an overflow table one more page, and with `nested` the overflow table holds its nested packs. -/
structure Packs where
  log : Nat
  overflow : Bool
  nested : Bool

/-- A table of `B` holds `2^log` packs from pack `first`, in pages of `2^pageLog` packs. Its column `x` starts at word
`start + x 2^rowVars`, and in it page `g` holds word `p + 2^pageLog (z + 64 plane)` of its pack `p` from
`g 2^(pageLog + 13)` (`Table`). With `nested`, the last group, the planes from 120, of a table of one page holds
`nestedPacks` more packs from pack `first + count`. -/
structure Table where
  first : Nat
  log : Nat
  pageLog : Nat
  start : Nat
  nested : Bool
  deriving Inhabited

namespace Table

/-- The packs of the table. -/
def count (t : Table) : Nat := 2 ^ t.log

/-- Variables of a column of the table, for `2^log` packs of `64 · 128` rows. -/
def rowVars (t : Table) : Nat := t.log + 13

/-- The word in a column of the table's pack `p` on pack row `q`. -/
def word (t : Table) (p q : Nat) : Nat :=
  p % 2 ^ t.pageLog + q * 2 ^ t.pageLog + p / 2 ^ t.pageLog * 2 ^ (t.pageLog + 13)

/-- The word of `B(x)` that holds bit `z` of lane row `y` in round `j` of the table's pack `p`. -/
def row (t : Table) (p j y z : Nat) : Nat := t.word p (z + 64 * plane j y)

/-- One nested pack for each 16 packs of the table (`Table::nested_packs`). -/
def nestedPacks (t : Table) : Nat := if t.nested then t.count / 16 else 0

/-- The word in a column of nested pack `e` on pack row `q = z + 64 plane(j, y)`. Its group `g = y + 5 ⌊j / 8⌋` goes
to the last group of the table's pack `e + g 2^log / 16`, and `z` and `j mod 8` stay (`Table::nested_word`). -/
def nestedWord (t : Table) (e q : Nat) : Nat := t.word (e + q / 512 * t.nestedPacks) (7680 + q % 512)

/-- The packs of the table and its nested packs, from pack `first`. -/
def capacity (t : Table) : Nat := t.count + t.nestedPacks

/-- The word in a column of the table's pack `p < capacity` on pack row `q`, the nested packs past `count`. -/
def address (t : Table) (p q : Nat) : Nat := if p < t.count then t.word p q else t.nestedWord (p - t.count) q

/-- The table of one page of the nested packs, which `terminal` reads at `point`. -/
def nestedTable (t : Table) : Table := ⟨t.first + t.count, t.log - 4, t.log - 4, t.start, false⟩

/-- The row point of `nestedTable` in the row point `r` of a table of one page, the pack coordinates of a nested pack,
the bit and low round coordinates, then the four high pack coordinates, which are the group. -/
def point {α : Type} (t : Table) (r : List α) : List α :=
  let packs := r.take t.log
  packs.take (t.log - 4) ++ (r.drop t.log).take 9 ++ packs.drop (t.log - 4)

end Table

namespace Packs

/-- The packs, `P = 2^log`. -/
def count (s : Packs) : Nat := 2 ^ s.log

/-- The calls, `16 P`, the rows of the raw lanes. -/
def calls (s : Packs) : Nat := pack * 2 ^ s.log

/-- The variables of the call table, `log P + 4` (`Packs::call_vars`). -/
abbrev callVars (s : Packs) : Nat := s.log + 4

/-- The degree of the lanes' term of the gate table, `(h − 2) 2^(h − 1)` with `h` the call table's variables
(`Packs::lane_degree`). -/
def laneDegree (s : Packs) : Nat := (s.callVars - 2) <<< (s.callVars - 1)

/-- The main table, then the overflow table. Their columns follow one another from word 0 (`Packs::tables`). -/
def tables (s : Packs) : List Table :=
  if !s.overflow then [⟨0, s.log, s.log, 0, false⟩]
  else
    let main : Table := ⟨0, s.log - 1, s.log - 3, 0, false⟩
    [main, ⟨main.count, main.pageLog, main.pageLog, 5 * 2 ^ main.rowVars, s.nested⟩]

/-- Variables of a column of the main table, the row variables of the joint sumcheck. -/
def rowVars (s : Packs) : Nat := s.tables.headD default |>.rowVars

/-- The calls that the tables hold (`Packs::table_calls`). -/
def tableCalls (s : Packs) : Nat := pack * (s.tables.map Table.capacity).sum

/-- Words of the columns of all tables. The raw lanes follow them (`Packs::b_words`). -/
def bWords (s : Packs) : Nat := (s.tables.map fun t ↦ 5 * 2 ^ t.rowVars).sum

end Packs

/-- The folds' sizes `n`, where each message is `Σ_(k < n) ψ^k(t_(k + n))` (`FOLDS`). -/
def folds : List Nat := [32, 16, 8, 4, 2, 1]

/-! ## The embedding and the decode map -/

/-- `RMFE_EMBED[i]` is the embedding of unit vector `i`. -/
def unit (i : Nat) : K := K.ofBits (rmfeEmbed.getD i 0)

/-- **`embed`**, `ε`, takes bit `i` of call `i` for `i < 16` and gives the sum of `RMFE_EMBED[i]` over the set bits. -/
def embed (bits : Nat → Bool) : K :=
  (List.range 16).foldl (fun acc i ↦ if bits i then acc + unit i else acc) 0

/-- The parity of a word's set bits (`count_ones() & 1`). -/
def parity (w : UInt64) : Bool :=
  (List.range 64).foldl (fun acc j ↦ acc ^^ w.toNat.testBit j) false

/-- Bit `i` of the projection is the parity of the word's coefficients in mask `RMFE_PROJECT[i]`. -/
def project (q : K) (i : Nat) : Bool :=
  parity (q.lane &&& (rmfeProject.getD i 0).toUInt64)

/-- **`decode`**, `Dec(q) = Σ_i e_i · parity(q AND RMFE_PROJECT[i])`, on all of `K`. -/
def decode (q : K) : K := embed (project q)

/-! ## One Keccak-f[1600] on packed words -/

/-- The lane `k` columns along from lane `l` in its row. -/
def along (l k : Nat) : Nat := (l % 5 + k) % 5 + 5 * (l / 5)

/-- The words of sixteen states, with bit `z` of lane `l` of state `i` at bit `i`. -/
def laneWord (states : Nat → KeccakState) (l z : Nat) : K :=
  embed fun i ↦ (LeanVM.Semantics.Keccak.lane (states i) l).toNat.testBit z

/-- θ's column sum of words, `C[x, z] = Σ_y a[x + 5y, z]`. -/
def columnWord (a : Nat → Nat → K) (x z : Nat) : K :=
  (List.range 5).foldl (fun acc y ↦ acc + a (x + 5 * y) z) 0

/-- θ on words is `a[x, y, z] + C[x − 1, z] + C[x + 1, z − 1]`. -/
def thetaWord (a : Nat → Nat → K) (l z : Nat) : K :=
  a l z + columnWord a ((l % 5 + 4) % 5) z + columnWord a ((l % 5 + 1) % 5) ((z + 63) % 64)

/-- χ and ι on words give `b[x] + b[x + 2] + Dec(b[x + 1] · b[x + 2]) + [x = y = 0] RC[z] ε(1^16)`. -/
def chiWord (b : Nat → Nat → K) (rc : UInt64) (l z : Nat) : K :=
  b l z + b (along l 2) z + decode (b (along l 1) z * b (along l 2) z) +
    if l = 0 ∧ rc.toNat.testBit z then embed (fun _ ↦ true) else 0

/-- **The residual** of equation `(j, l, z)` of one pack, the two sides added. The equations are
`B_0 = ρπθ(A_(−1))`, `B_j = ρπθ(χι(B_(j−1)))` for `0 < j < 24`, each `ρπ` read at `(π(l), z + ρ(l))`, and
`O = χι(B_23)` at `j = 24`.
`B j l z` is round `j`'s word, `inputs` and `outputs` the pack's sixteen calls. -/
def residual (inputs outputs : Nat → KeccakState) (B : Nat → Nat → Nat → K) (j l z : Nat) : K :=
  if j = 0 then
    B 0 (keccakPi l) ((z + keccakRho.getD l 0) % 64) + thetaWord (laneWord inputs) l z
  else if j < 24 then
    B j (keccakPi l) ((z + keccakRho.getD l 0) % 64) +
      thetaWord (chiWord (B (j - 1)) (keccakRC.getD (j - 1) 0)) l z
  else laneWord outputs l z + chiWord (B 23) (keccakRC.getD 23 0) l z

/-! ## The Frobenius form -/

/-- `φ^k(a) = a^(2^k)`, by `k` squarings. -/
def phi (a : E) : Nat → E
  | 0 => a
  | k + 1 => phi (a * a) k

/-- `ψ^k`, the inverse of `φ^k` on `E`, by `192 − k` squarings, `a` itself at `0`. -/
def psi (a : E) (k : Nat) : E := if k = 0 then a else phi a (192 - k)

/-- `μ_63 = 1 / (g^2 + 1)`, `g^2 + 1` the derivative of `K`'s modulus `f` at `g`. -/
def mu63 : K := (K.ofBits 5)⁻¹

/-- `μ_(63 − n)` by the recursion `μ_(i − 1) = g μ_i + [bit i of 0x1b] μ_63`, the coefficients of
`(f(T) + f(g)) / (T + g)` over `f'(g)`. -/
def muDown : Nat → K
  | 0 => mu63
  | n + 1 => g * muDown n + if (0x1b : Nat).testBit (63 - n) then mu63 else 0

/-- **`μ_z`**, the trace-dual basis of `(1, g, …, g^63)`, so bit `z` of `q` is `Tr(μ_z q)`. -/
def mu (z : Nat) : K := muDown (63 - z)

/-- **`m_k = Σ_z μ_z φ^k(Dec(g^z))`**, so that `Dec(q) = Σ_k ψ^k(m_k q)` on `K`. -/
def dualDecode (k : Nat) : K :=
  (List.range 64).foldl (fun m z ↦ m + mu z * K.powTwoPow (decode (K.ofLane ((1 : UInt64) <<< z.toUInt64))) k) 0

/-! ## The verifier's weights -/

/-- **`C_ι`**, the round constants' term of the weighted sum (`round_constants`), is
`ε(1^16) Σ_p Σ_(j < 24) Σ_(z ∈ RC_j) H_j[0, 0, z, p]`, over the packs of the tables. -/
def roundConstants (packs : Packs) (u v : E) : E :=
  let bit := v ^ 25
  let column := sum 5 fun y ↦ (v ^ 5) ^ y
  let here := 1 + v * column
  let next := v ^ 4 * column
  let weight (j z : Nat) : E := if j = 23 then bit ^ z else here * bit ^ z + next * bit ^ ((z + 1) % 64)
  let rounds := sum 24 fun j ↦
    (bit ^ 64) ^ (j + 1) * sum 64 fun z ↦ if (keccakRC.getD j 0).toNat.testBit z then weight j z else 0
  let run (first log : Nat) : E := u ^ first * (List.range log).foldl (fun acc i ↦ acc * (1 + u ^ 2 ^ i)) 1
  let packsSum := (packs.tables.map fun t ↦
    if t.nestedPacks = 0 then run t.first t.log else run t.first t.log + run (t.first + t.count) t.nestedPacks.log2).sum
  rounds * packsSum * ofK (embed fun _ ↦ true)

/-- **`factors`** are the multipliers `f_k` of the `64` twists after the folds, from the challenges in draw order.
`f_0 = 1` and `f_(k + n) = f_k φ^k(λ_n)` for `k < n`. -/
def factors (lams : List E) : List E :=
  lams.reverse.foldl (fun w lam ↦ w ++ (List.range w.length).map fun i ↦ w.getD i 0 * phi lam i) [1]

/-- **`moment`**, `Σ_p eq(r, p) x^p = Π_i (1 + r_i (1 + x^(2^i)))`. -/
def moment (r : List E) (x : E) : E :=
  (r.foldl (fun (acc : E × E) ri ↦ (acc.1 * (1 + ri * (acc.2 + 1)), acc.2 * acc.2)) (1, x)).1

/-- **`raw_moments`** gives `Θ(t) = Σ_z μ_z t^z` and `Θ'(t) = Σ_z μ_z t^((z + 1) mod 64)` in closed form. -/
def rawMoments (t : E) : E × E :=
  let m := ofK mu63
  let d := t + ofK g
  let d3 := d * (d * d)
  let d63 := (List.range 4).foldl (fun p _ ↦ p * p * d) d3
  let t2 := t * t
  let moment := m * (d63 + d3 + t2 + t * ofK g + ofK (K.ofBits 5))
  (moment, moment * ofK g + m * (t + t * t2 + t2 * t2))

/-- Entry `i` of `eq_kernel(r)` is `Π_k (r_k if bit k of i is set, else 1 + r_k)`. -/
def eqAt (r : List E) (i : Nat) : E :=
  (List.range r.length).foldl (fun acc k ↦ acc * if i.testBit k then r.getD k 0 else 1 + r.getD k 0) 1

/-- The weights of a table at its row point (`Terminal`). -/
structure Terminal where
  /-- `L̃_x(r)`, the weight of `B(x)`. -/
  linear : Nat → E
  /-- `H̃'_x(r)`, the weight of the product of `B(x + 1)` and `B(x + 2)`. -/
  product : Nat → E

/-- One conjugate's part of `terminal`, at `u, v` already raised to `2^k`. -/
structure Conjugate where
  /-- The products' weights before the factor `f_k m_k`. -/
  product : Nat → E
  /-- The linear weights (read at `k = 0`). -/
  linear : Nat → E

/-- The loop body of `terminal` at one conjugate. The pack coordinates are the low `pageLog` and the chunk past the
rounds. -/
def conjugate (table : Table) (r : List E) (u v : E) : Conjugate :=
  let pack := r.take table.pageLog ++ r.drop (table.pageLog + 13)
  let bit := (r.drop table.pageLog).take 6
  let lowRound := (r.drop (table.pageLog + 6)).take 3
  let group := (r.drop (table.pageLog + 9)).take 4
  let lanes (i : Nat) : E := v ^ i
  let columnSum := sum 5 fun y ↦ lanes (5 * y)
  let z := lanes 25
  let j := phi z 6
  let low := sum 8 fun i ↦ j ^ i * eqAt lowRound i
  let all (y : Nat) : E := low * sum 3 fun i ↦ eqAt group (5 * i + y) * (j ^ 8) ^ i
  let firstSum := sum 5 fun y ↦ j * all y + eqAt lowRound 7 * eqAt group (10 + y) * (j ^ 8) ^ 3
  let direct := j * sum 5 fun y ↦ lanes (5 * y) * all y
  let packsMoment := u ^ table.first * moment pack u
  let bits := moment bit z
  let bitsShifted := z * bits + eqAt bit 63 * (1 + j)
  let column (x : Nat) : E := lanes (x % 5) * columnSum
  let product (x : Nat) : E := packsMoment *
    (bits * (lanes (x % 5) * direct + column (x + 1) * firstSum) + bitsShifted * column (x + 4) * firstSum)
  -- `Rot_c = Σ_z eq(r, (z + c) mod 64) Z^z`, down from `Rot_64 = Rot_0` with no division.
  let rotated (c : Nat) : E := if c = 0 then bits else
    (List.range (64 - c)).foldl (fun acc i ↦ z * acc + eqAt bit (63 - i) * (1 + j)) bits
  let linear (x : Nat) : E := product x + product ((x + 3) % 5) + sum 25 fun l ↦
    if keccakPi l % 5 = x then packsMoment * lanes l * all (keccakPi l / 5) * rotated (keccakRho.getD l 0) else 0
  { product, linear }

/-- The weights of the own packs of `table` at its row point `r` from the folds' factors `f`. It reads no witness
word and no dense weight. Each weight is a product of the pack moment of `u` and of moments of the lanes, bits and
rounds of `v`, at each conjugate `k`. -/
def ownTerminal (table : Table) (u v : E) (f : List E) (r : List E) : Terminal :=
  let part (k : Nat) := conjugate table r (phi u k) (phi v k)
  { linear := (part 0).linear
    product := fun x ↦
      (List.range f.length).foldl (fun acc k ↦ acc + f.getD k 0 * ofK (dualDecode k) * (part k).product x) 0 }

/-- `eq(group, 15)`, the four high group coordinates of the row point `r` of a table of one page. -/
def selector (t : Table) (r : List E) : E := eqAt ((r.drop t.log).drop 9) 15

/-- **`terminal`** gives the weights of `table` at its row point `r` from the folds' factors `f`. The weights of the
nested packs are those of `nestedTable` at `point`, times `eq(group, 15)`. -/
def terminal (table : Table) (u v : E) (f : List E) (r : List E) : Terminal :=
  let own := ownTerminal table u v f r
  if 0 < table.nestedPacks then
    let inner := ownTerminal table.nestedTable u v f (table.point r)
    let sel := selector table r
    ⟨fun x ↦ own.linear x + sel * inner.linear x, fun x ↦ own.product x + sel * inner.product x⟩
  else own

/-- One conjugate's part of `rawTerminal`, at `u, v` already raised to `2^k` and the embedding `e`. -/
def rawConjugate (packs : Packs) (r : List E) (u v : E) (e : Nat → K) : E :=
  let call := r.take 4
  let rawPack := (r.drop 4).take packs.log
  let lane := (r.drop (4 + packs.log)).take 6
  let outside := (r.drop (10 + packs.log)).foldl (fun a x ↦ a * (1 + x)) 1
  let eqLane (i : Nat) : E := eqAt lane i * outside
  let lanes (i : Nat) : E := v ^ i
  let columnSum := sum 5 fun y ↦ lanes (5 * y)
  let z := lanes 25
  let j := phi z 6
  let column (x : Nat) : E := lanes (x % 5) * columnSum
  let moments := rawMoments z
  let calls := sum 16 fun i ↦ eqAt call i * ofK (e i)
  let rowSum (x : Nat) : E := sum 5 fun y ↦ eqLane (x + 5 * y)
  let input := sum 5 fun x ↦ (sum 5 fun y ↦ eqLane (x + 5 * y) * lanes (x + 5 * y)) + rowSum x * column (x + 1)
  let inputShifted := sum 5 fun x ↦ rowSum x * column (x + 4)
  let output := sum 5 fun x ↦ sum 5 fun y ↦ eqLane (25 + x + 5 * y) * lanes (x + 5 * y)
  moment rawPack u * calls * (moments.1 * (input + (j ^ 8) ^ 3 * output) + moments.2 * inputShifted)

/-- **`rawTerminal`**, `W̃(r)`, the weight of the raw lanes at a point `r` past their variables, with the folds'
factors `f`. Its coordinates are 4 for the call in a pack, `log` for the pack and 6 for the lane, and the others are
zero (`raw_terminal`). -/
def rawTerminal (packs : Packs) (u v : E) (f : List E) (r : List E) : E :=
  (List.range f.length).foldl (fun acc k ↦
    acc + f.getD k 0 * rawConjugate packs r (phi u k) (phi v k) fun i ↦ K.powTwoPow (unit i) k) 0

/-- The cover's two ends of product `x`, `B(x + 1) B(x + 2)`, are the end that is sent (even) and the other. -/
def ends (x : Nat) : Nat × Nat :=
  let a := (x + 1) % 5
  let b := (x + 2) % 5
  if a % 2 = 0 then (a, b) else (b, a)

/-- **`cover`**, with `B̂_0, B̂_2, B̂_4` sent (`even`), each product's other end a weight of its slot, and their check
against the commitment joined with the powers of `ξ`. The slot weights after it, and the check's term of the target. -/
def cover (slots : Nat → E) (product : Nat → E) (even : List E) (xi : E) : (Nat → E) × E :=
  (fun σ ↦ slots σ + sum 5 (fun x ↦ if (ends x).2 = σ then product x * even.getD ((ends x).1 / 2) 0 else 0) +
      if σ % 2 = 0 ∧ σ < 6 then xi ^ (σ / 2 + 1) else 0,
    sum 3 fun i ↦ xi ^ (i + 1) * even.getD i 0)

end Spec.Pi1.Keccak

/-! ## The verifier's weights on a scalar

The functions of `packed_chi` that the verifier calls, on the scalar `S` of `Spec.Scalar.Channel S M`, with the Rust
names. Each operation is an action of `M`, in the order that the Rust runs it, so that the recorded graph is the same.
On `E` each one gives the value of the pure function of the same name above.
-/

namespace Spec.Pi1.Generic

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Scalar.Channel
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Scalar (Channel zero one square squareN pow powers sumList sumMap eqKernel dot)
open Spec.Pi1.Keccak (Packs Table mu63 dualDecode unit embed)

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

/-- `a^(2^n)`, `φ^n(a)` (`phi`). -/
def phi (a : S) (n : Nat) : M S := squareN a n

/-- `ψ^n(a)`, `φ^(192 - n)(a)`, the inverse of `φ^n` on `E` (`psi`). -/
def psi (a : S) (n : Nat) : M S := if n = 0 then pure a else phi a (192 - n)

/-- `u^first Π_(i < log) (1 + u^(2^i))`, the pack powers of an aligned run (`run` of `round_constants`). -/
def run (u : S) (first log : Nat) : M S := do
  let (sum, _) ← (List.range log).foldlM (fun (sum, u) _ ↦ do
    pure (← mul sum (← add (← one) u), ← square u)) (← one, u)
  mul (← pow u first) sum

/-- `C_ι`, the term of the round constants in the weighted sum (`round_constants`). -/
def roundConstants (packs : Packs) (u v : S) : M S := do
  let lane ← powers v 5
  let bit ← powers (← pow v 25) 65
  let round ← powers bit[64]! 25
  let column ← sumList (← powers (← mul lane[4]! v) 5)
  let (here, next) := (← add (← one) (← mul lane[1]! column), ← mul lane[4]! column)
  let sum ← (List.range 24).foldlM (fun sum j ↦ do
    let weight (z : Nat) : M S :=
      if j = 23 then pure bit[z]! else do add (← mul here bit[z]!) (← mul next bit[(z + 1) % 64]!)
    let set := (List.range 64).filter fun z ↦ (keccakRC.getD j 0).toNat.testBit z
    add sum (← mul round[j + 1]! (← sumMap set weight))) (← zero)
  let packsSum ← sumMap packs.tables fun t ↦ do
    let own ← run u t.first t.log
    if t.nestedPacks = 0 then pure own else add own (← run u (t.first + t.count) t.nestedPacks.log2)
  mul (← mul sum packsSum) (← const (ofK (embed fun _ ↦ true)))

/-- The factors `f_k` of the folds (`factors`). `f_0 = 1` and `f_(k + n) = f_k φ^k(λ_n)` for `k < n`, with `λ_n`
drawn for `n = 32, 16, …, 1`. -/
def factors (lambdas : List S) : M (List S) := do
  let factors ← lambdas.reverse.foldlM (fun factors lambda ↦ do
    let (factors, _) ← (List.range factors.size).foldlM (fun (factors, conjugate) k ↦ do
      pure (factors.push (← mul factors[k]! conjugate), ← square conjugate)) (factors, lambda)
    pure factors) #[← one]
  pure factors.toList

/-- `Σ_p eq(r, p) x^p = Π_i (1 + r_i (1 + x^(2^i)))` (`moment`). -/
def moment (r : List S) (x : S) : M S := do
  let (product, _) ← r.foldlM (fun (product, x) r ↦ do
    pure (← mul product (← add (← one) (← mul r (← add x (← one)))), ← square x)) (← one, x)
  pure product

/-- `Θ(t) = Σ_z μ_z t^z` and `Θ'(t) = Σ_z μ_z t^((z + 1) mod 64)`, in closed form (`raw_moments`). -/
def rawMoments (t : S) : M (S × S) := do
  let (mu, g) := (← const (ofK mu63), ← const gen)
  let d ← add t g
  let d3 ← mul d (← square d)
  let d63 ← (List.range 4).foldlM (fun p _ ↦ do mul (← square p) d) d3
  let t2 ← square t
  let moment ← mul mu (← add (← add (← add (← add d63 d3) t2) (← mul t g)) (← const (ofK (K.ofBits 5))))
  pure (moment, ← add (← mul moment g) (← mul mu (← add (← add t (← mul t t2)) (← square t2))))

/-- The weights of a table at its row point `r` (`Terminal`). -/
structure Terminal (S : Type) where
  /-- `L̃_x(r)`, the weight of `B(x)`, five values. -/
  linear : List S
  /-- `H̃'_x(r)`, the weight of the product of `B(x + 1)` and `B(x + 2)`, five values. -/
  product : List S

/-- The powers of a conjugate of `v` that the lanes, the bits and the rounds take (`Steps`). -/
structure Steps (S : Type) where
  lanes : List S
  columnSum : S
  /-- `J^i`, `i < 9`, with `J` the step of a round. -/
  roundPowers : List S
  /-- `J^(8 i)`, `i < 4`. -/
  groups : List S

/-- `Steps::new`. -/
def Steps.new (v : S) : M (Steps S) := do
  let lanes ← powers v 26
  let columnSum ← sumMap (List.range 5) fun y ↦ pure lanes[5 * y]!
  let roundPowers ← powers (← phi lanes[25]! 6) 9
  let groups ← powers roundPowers[8]! 4
  pure ⟨lanes, columnSum, roundPowers, groups⟩

/-- The step of a bit (`Steps::bit`). -/
def Steps.bit (steps : Steps S) : S := steps.lanes[25]!

/-- `Steps::column`. -/
def Steps.column (steps : Steps S) (x : Nat) : M S := mul steps.lanes[x % 5]! steps.columnSum

/-- The weights of the own packs of `table` at its row point `r`, from the factors `f` of the folds (`terminal` of a
table without nested packs). -/
def ownTerminal (table : Table) (u v : S) (factors r : List S) : M (Terminal S) := do
  let (lowPack, rest) := (r.take table.pageLog, r.drop table.pageLog)
  let (bit, rest) := (rest.take 6, rest.drop 6)
  let (lowRound, rest) := (rest.take 3, rest.drop 3)
  let (group, chunk) := (rest.take 4, rest.drop 4)
  let pack := lowPack ++ chunk
  let (eqBit, eqLow, eqGroup) := (← eqKernel bit, ← eqKernel lowRound, ← eqKernel group)
  let out : Terminal S := ⟨List.replicate 5 (← zero), List.replicate 5 (← zero)⟩
  let (out, _) ← factors.zipIdx.foldlM (fun (out, u, v) (factor, k) ↦ do
    let steps ← Steps.new v
    let (lanes, bitStep, roundStep) := (steps.lanes, steps.bit, steps.roundPowers[1]!)
    let row := (List.range 5).map fun y ↦ lanes[5 * y]!
    -- The sum over the rounds of `eq · J^j` on lane row `y`, all 24, and `Σ eq · J^(j + 1)` over the first 23.
    let (roundPowers, groups) := (steps.roundPowers, steps.groups)
    let low ← dot (roundPowers.take 8) eqLow.toList
    let all ← (List.range 5).mapM fun y ↦ do
      mul low (← sumMap (List.range 3) fun i ↦ mul eqGroup[5 * i + y]! groups[i]!)
    let first ← (List.range 5).mapM fun y ↦ do
      add (← mul roundStep all[y]!) (← mul (← mul eqLow[7]! eqGroup[10 + y]!) groups[3]!)
    let firstSum ← sumList first
    let direct ← mul roundStep (← dot row all)
    let packsMoment ← mul (← pow u table.first) (← moment pack u)
    let bits ← moment bit bitStep
    let bitsShifted ← add (← mul bitStep bits) (← mul eqBit[63]! (← add (← one) roundStep))
    let product ← (List.range 5).mapM fun x ↦ do
      add (← mul bits (← add (← mul lanes[x % 5]! direct) (← mul (← steps.column (x + 1)) firstSum)))
        (← mul (← mul bitsShifted (← steps.column (x + 4))) firstSum)
    let weight ← mul (← mul factor (← const (ofK (dualDecode k)))) packsMoment
    let out := { out with product := ← (List.range 5).mapM fun x ↦ do
      add out.product[x]! (← mul weight product[x]!) }
    let out ← if k = 0 then do
        let linear ← (List.range 5).mapM fun x ↦ add product[x]! product[(x + 3) % 5]!
        -- `Rot_c = Σ_z eq(r, (z + c) mod 64) Z^z`, down from `Rot_64 = Rot_0` with no division.
        let rotated := (Array.replicate 64 (← zero)).set! 0 bits
        let rotated ← (List.range 63).foldlM (fun rotated i ↦ do
          let c := 63 - i
          pure (rotated.set! c
            (← add (← mul bitStep rotated[(c + 1) % 64]!) (← mul eqBit[c]! (← add (← one) roundStep)))))
          rotated
        let linear ← (List.range 25).foldlM (fun linear l ↦ do
          let x := keccakPi l % 5
          let term ← mul (← mul lanes[l]! all[keccakPi l / 5]!) rotated[keccakRho.getD l 0]!
          pure (linear.set x (← add linear[x]! term))) linear
        pure { out with linear := ← linear.mapM fun w ↦ mul packsMoment w }
      else pure out
    pure (out, ← square u, ← square v)) (out, u, v)
  pure out

/-- The weights of `table` at its row point `r`, from the factors `f` of the folds (`terminal`). The weights of the
nested packs are those of `nestedTable` at `point`, times `eq(group, 15)`. -/
def terminal (t : Table) (u v : S) (f r : List S) : M (Terminal S) := do
  let own ← ownTerminal t u v f r
  if 0 < t.nestedPacks then
    let inner ← ownTerminal t.nestedTable u v f (t.point r)
    let rest := r.drop t.log
    let sel ← (rest.drop 10).foldlM mul rest[9]!
    let combine (a b : List S) := (List.range 5).mapM fun x ↦ do add a[x]! (← mul sel b[x]!)
    pure ⟨← combine own.linear inner.linear, ← combine own.product inner.product⟩
  else pure own

/-- `eq` of the lane coordinates from `m` on at the aligned run of `2^m` lanes from `a`, times `outside`. -/
def high (lane : List S) (outside : S) (a m : Nat) : M S :=
  ((List.range 6).drop m).foldlM (fun acc i ↦ do
    let b ← if a.testBit i then pure lane[i]! else add (← one) lane[i]!
    mul acc b) outside

/-- `Σ_l eq(r, l) v^(l - base)` over the aligned runs `[a, a + 2^m)`, each a moment of `v`. -/
def runs (lane : List S) (outside v : S) (lanes : List S) (rs : List (Nat × Nat)) (base : Nat) : M S :=
  sumMap rs fun (a, m) ↦ do
    mul (← mul (← high lane outside a m) lanes[a - base]!) (← moment (lane.take m) v)

/-- `W̃(r)`, the weight of the raw lanes at a point `r` past their variables, with the factors `f` of the folds
(`raw_terminal`). Its coordinates are 4 for the call in a pack, `log` for the pack and 6 for the lane, and the others
are zero. -/
def rawTerminal (packs : Packs) (u v : S) (factors r : List S) : M S := do
  let (call, rest) := (r.take 4, r.drop 4)
  let (rawPack, rest) := (rest.take packs.log, rest.drop packs.log)
  let (lane, empty) := (rest.take 6, rest.drop 6)
  let eqCall ← eqKernel call
  let eqLane ← eqKernel lane
  let outside ← extend (← one) empty
  let eqLane ← eqLane.mapM fun x ↦ mul x outside
  let raw ← zero
  let embedding := (List.range 16).map unit
  let (raw, _) ← factors.foldlM (fun (raw, embedding, u, v) factor ↦ do
    let steps ← Steps.new v
    let lanes := steps.lanes
    let (momentZ, momentShifted) ← rawMoments steps.bit
    let calls ← sumMap (List.range 16) fun i ↦ do mul eqCall[i]! (← const (ofK embedding[i]!))
    let input ← runs lane outside v lanes [(0, 4), (16, 3), (24, 0)] 0
    let inputShifted ← zero
    let output ← runs lane outside v lanes [(25, 0), (26, 1), (28, 2), (32, 4), (48, 1)] 25
    let (input, inputShifted) ← (List.range 5).foldlM (fun (input, inputShifted) x ↦ do
      let rowSum ← sumMap (List.range 5) fun y ↦ pure eqLane[x + 5 * y]!
      let input ← add input (← mul rowSum (← steps.column (x + 1)))
      let inputShifted ← add inputShifted (← mul rowSum (← steps.column (x + 4)))
      pure (input, inputShifted)) (input, inputShifted)
    let raw ← add raw (← mul (← mul (← mul factor (← moment rawPack u)) calls)
      (← add (← mul momentZ (← add input (← mul steps.groups[3]! output))) (← mul momentShifted inputShifted)))
    pure (raw, embedding.map (fun e ↦ e * e), ← square u, ← square v)) (raw, embedding, u, v)
  pure raw

/-- The cover of the five products (`cover`). `B̂_0, B̂_2, B̂_4` are sent (`even`), the other end of each product is
a weight of its slot, and their check against the commitment is joined with the powers of `ξ`. It adds the weights of
the products and of the check to the slot weights `slots`, and gives them with the term of the check in the target. -/
def cover (slots product even : List S) (xi : S) : M (List S × S) := do
  let slots ← (List.range 5).foldlM (fun slots x ↦ do
    let (a, b) := ((x + 1) % 5, (x + 2) % 5)
    let (known, other) := if a % 2 = 0 then (a, b) else (b, a)
    pure (slots.set other (← add slots[other]! (← mul product[x]! even[known / 2]!)))) slots
  let xis ← powers xi 4
  let slots ← (List.range 3).foldlM (fun slots i ↦ do pure (slots.set (2 * i) (← add slots[2 * i]! xis[i + 1]!))) slots
  pure (slots, ← dot (xis.drop 1) even)

end Spec.Pi1.Generic

end
