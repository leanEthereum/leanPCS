module

public import Spec.Pi2.Contract
public import Spec.Pi2.Plan
public import Spec.LeanPcs.Prover
public import Spec.Membership.Prover
public import Spec.Pi1.Data.Shapes

/-!
# π2: the honest prover

`crates/leanvm/rec/src/pi2/prover.rs` (`Setup::new`, `prove`, `h_on_v`, `quotient_on_extension`, `claims`, `open`),
`crates/membership/quotient/src/ntt.rs` (`coefficients_cols_of`, `subset_sums`, `values`) and
`crates/leanvm/rec/src/circuit/plan.rs`: the setup's committed words, the honest prover, and where π2's witness holds
π1's stream. For completeness and for the recursion's extractor. Over a permutation `π` (`proveWith`), the deployed
prover at `π = keccakPerm` (`prove`):

1. **`W`**: the witness's novel coefficients on `V_m` (`coefficients m 0`), then their `B` coefficients (`subsetSums`),
   committed; `α, γ`.
2. **`h`** on `V_m`: `h_i = w_i / (α + ω_i) + (P_i + κ_i) / (α + ω_(σ(i)))`, `P_i` position `i`'s push (its pair's
   formula on its row's cells, its own word at a forward), taken as one quotient
   `(w_i (α + σ_i) + p_i (α + x_i)) / ((α + x_i)(α + σ_i))`; its novel coefficients.
3. **`q`** on the coset `D = β_(m+1) + V_(m+1)` (`2N` points): `w`, `h`, `σ`, `κ` there by transforms; the row's cells
   `w(x + ω_c)`; each pair's indicator `Z_V(x) / (Ẑ_s(x) + z_p)` (`Ẑ_s` by its recursion, the pairs' denominators
   inverted at once, `batchInverse`); `P = w + Σ_g S_g (E_g + w) + κ` over the verifier's groups;
   `q = (h (α + x)(α + σ) + w (α + σ) + P (α + x)) / Z_V`; its novel coefficients at the coset (degree below `2N`).
4. **`Q`**: sixteen slots of `N` words, `slot = b₀ + 2 b₁ + 4 code`: the code `0` zero; for each limb `l < 3`, at the
   code `3 − l`, a zero slot `G`, `q`'s `2N`, `H = x h` (`mulX`, coefficient `N` dropped); committed (the whole stack:
   the Rust commits it from its lane 20 on, the same commitment, `Options::first_lane`); `t`.
5. **The fold**: with the fold values (D8t), the row's `2^r` values `a_k` (`W`'s words `(j << r) + k` at `t`'s digits
   `r … m − 1`) and `σ(t)`, then `ρ`; with the block fold (S32), the cubic `P`'s four coefficients, `x`, the half row's
   `2^(r−1)` values at `x`, then `ρ` (`blockStage`).
6. **The claims**: the verifier's reduction of the stream; π2's own claims opened by leanPCS's prover, one opening
   each: `W`, the setup (committed again), `Q`.

The transforms of elements of `E` are taken limb by limb (as the Rust's columns). The Rust's batched inversions (`h`'s
runs, `q`'s chunks) are one inversion a position for `h` and one a point for `q`'s indicators: the same values unless a
denominator vanishes (`α ∈ K`, a degenerate case completeness counts). The Rust's panics (the verifier rejecting its
own stream) are `none`.
-/

@[expose] public section

namespace Spec.Pi2

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.Verifier

/-- **Novel to `B` coefficients** (`ntt::subset_sums` on `2^m` words): `b_k = Σ_(j ⊆ k) a_j`, one variable at a time. -/
def subsetSums (m : Nat) (a : Array K) : Array K :=
  (List.range m).foldl (fun a l ↦ Array.ofFn (n := a.size) fun p ↦
    if p.val.testBit l then a.getD p.val 0 + a.getD (p.val - 2 ^ l) 0 else a.getD p.val 0) a

/-- **The setup's committed words** of a circuit (`Setup::new`): `σ`'s values on `V_m`, the points `ω_(σ(i))`; their
novel-basis coefficients (`ntt::coefficients_cols_of` at offset `0`, `Spec.Membership.coefficients`); their `B`
coefficients (`subsetSums`), `2^m` words, the stack's leading ones (zero past them). -/
def setupWords (c : Circuit) : Vector K (2 ^ c.setupShape.n) :=
  let values : Array K := Array.ofFn (n := 2 ^ c.logN) fun i ↦ point (c.sigma.getD i.val 0)
  let words := subsetSums c.logN (Membership.coefficients c.logN 0 values)
  Vector.ofFn fun i ↦ words.getD i.val 0

/-- **Position `i`'s value of a committed table** of `2^m` words: the words are the coefficients of the witness
polynomial `w` in the novel basis on `V_m` (`prover.rs`), so `w(ω_i) = Σ_k words[k] Π_(l<m) (bit l of k ? S^l(ω_i) :
1 + S^l(ω_i))`, `S^l(ω_i) = ω_(i >> l)` on the Cantor basis (the multilinear extension of the words at `ω_i`'s
digits). -/
def positionValue (m : Nat) (words : List K) (i : Nat) : K :=
  (List.range (2 ^ m)).foldl (fun acc k ↦ acc + words.getD k 0 *
    (List.range m).foldl (fun p l ↦ p * (if k.testBit l then point (i >>> l) else 1 + point (i >>> l))) 1) 0

/-- **The positions' values** `w(ω_0), …, w(ω_(2^m − 1))` of a committed table of `2^m` words. -/
def positionValues (m : Nat) (words : List K) : List K := (List.range (2 ^ m)).map (positionValue m words)

/-- **Where π2's witness holds a byte of π1's stream** (the words `circuit::plan` gives from the stream, read back): a
hashed byte's eight free bits, low bit first, each the position of a word `0` or `1`; a byte of a read never hashed,
the position of its limb (a big-endian 64-bit word) and the byte's index in it; or no position (a zero byte). -/
inductive StreamCell where
  | bits (positions : List Nat)
  | limb (position index : Nat)
  | zero
  deriving Inhabited, DecidableEq

/-- The byte of eight bits, low bit first. -/
def byteOfBits (bit : Nat → Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc j ↦ acc + if bit j then 2 ^ j else 0) 0)

/-- A stream byte from the positions' values (position `i`'s `values[i]`, zero past the end). -/
def StreamCell.byte (words : List K) : StreamCell → UInt8
  | .bits positions => byteOfBits fun j ↦ words.getD (positions.getD j 0) 0 != 0
  | .limb position index => ((words.getD position 0).lane >>> (8 * (7 - index)).toUInt64).toUInt8
  | .zero => 0

/-- **π1's stream as π2's witness holds it**, at the cells of a circuit's plan (`StreamCell`): for the recursion's
extractor, which reads it from the words extracted under `W`'s commitment. -/
def pi1StreamOf (cells : List StreamCell) (words : List K) : Bytes := cells.map (·.byte words)


/-- **A proof**: the transcript (π1's claim hashes, then π2's stream), and each own claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-! ## The prover's arithmetic -/

/-- An array of `E` limb by limb through a `K`-linear map of arrays (the transforms, `Scalable`'s), as long as its
results. -/
def limbwise (f : Array K → Array K) (a : Array E) : Array E :=
  let ls := (List.range 3).map fun l ↦ f (a.map (Membership.limbOf · l))
  Array.ofFn (n := (ls.getD 0 #[]).size) fun i ↦
    ⟨(ls.getD 0 #[]).getD i 0, (ls.getD 1 #[]).getD i 0, (ls.getD 2 #[]).getD i 0⟩

/-- **Inverses at once** (Montgomery's trick): the running products, one inversion of their product, back down. The
elementwise inverses where none is zero. -/
def batchInverse (xs : Array K) : Array K := Id.run do
  let mut pre : Array K := Array.emptyWithCapacity xs.size
  let mut acc : K := 1
  for x in xs do
    pre := pre.push acc
    acc := acc * x
  let mut inv := acc⁻¹
  let mut out : Array K := Array.replicate xs.size 0
  for i in (List.range xs.size).reverse do
    out := out.set! i (inv * pre.getD i 0)
    inv := inv * xs.getD i 0
  return out

/-- `D`'s offset `β_(m+1)` (`extension_offset`): `D = β_(m+1) + V_(m+1)`, `2N` points disjoint from `V_m`. -/
def extensionOffset (m : Nat) : K := beta (m + 1)

/-- A table of `2^m` words as a stack's `2^n` (zeros past it, `commit_leading`). -/
def stackOf (n : Nat) (words : Array K) : Vector K (2 ^ n) := Vector.ofFn fun i ↦ words.getD i.val 0

/-- `Ẑ_0(x) … Ẑ_s(x)` by `Ẑ_(s+1) = Ẑ_s + c_s Ẑ_s²` (`zhats`). -/
def zhats (spec : VerifierSpec) (x : K) : Array K :=
  (List.range spec.maxLogRows).foldl (fun zt s ↦ let z := zt.back!; zt.push (z + spec.c.getD s 0 * (z * z))) #[x]

/-- **Position `i`'s push before `κ`** (`h_on_v`'s `push`): the formula of the pair of `i`'s role covering its row on
the row's cells (`pairAt`: the pair's index plus one, `0` for none), its own word at a forward. -/
def pushAt (c : Circuit) (pairAt : Array Nat) (w : Array K) (gammas : Nat → E) (i : Nat) : E :=
  match pairAt.getD i 0 with
  | 0 => ofK (w.getD i 0)
  | p + 1 =>
    let base := i / 2 ^ c.logRow * 2 ^ c.logRow
    (c.formulas.getD (c.pairs.getD p default).formula default).eval (fun cell ↦ ofK (w.getD (base + cell) 0)) gammas

/-- Each position's covering pair, plus one (`0` for none). -/
def pairCover (c : Circuit) : Array Nat :=
  c.pairs.toList.zipIdx.foldl (fun (a : Array Nat) (p, k) ↦
    (List.range (2 ^ p.logRows)).foldl (fun a row ↦ a.set! ((p.firstRow + row) * 2 ^ c.logRow + p.role) (k + 1)) a)
    (Array.replicate (2 ^ c.logN) 0)

/-- `κ` on `V_m`, dense. -/
def kappaValues (c : Circuit) : Array K :=
  c.kappa.foldl (fun (a : Array K) (i, k) ↦ a.set! i k) (Array.replicate (2 ^ c.logN) 0)

/-- **`h` on `V_m`** (`h_on_v`): `(w_i (α + σ_i) + p_i (α + x_i)) / ((α + x_i)(α + σ_i))`, `x_i = ω_i`,
`σ_i = ω_(σ(i))`, `p_i` the push plus `κ_i`. -/
def hValues (c : Circuit) (w : Array K) (alpha : E) (gammas : Nat → E) : Array E :=
  let pairAt := pairCover c
  let kappa := kappaValues c
  Array.ofFn (n := 2 ^ c.logN) fun i ↦
    let x := kE (point i.val)
    let sigma := kE (point (c.sigma.getD i.val 0))
    let p := pushAt c pairAt w gammas i.val + kE (kappa.getD i.val 0)
    let wi := kE (w.getD i.val 0)
    (wi * (alpha + sigma) + p * (alpha + x)) * ((alpha + x) * (alpha + sigma))⁻¹

/-- **`q` on `D`** (`quotient_on_extension`, before its transform): at `x = β_(m+1) + ω_i`, `i < 2N`, from `w`, `h`,
`σ`, `κ` there (`wD`, `hD`, `sD`, `kD`), the row's cells `w(x + ω_c) = wD[i ⊕ c]`, the pairs' indicators
`Z_V(x) / (Ẑ_s(x) + z_p)` (`Z_V(x) = w_m(β_(m+1)) + ω_(i >> m)`): `(h D + w (α + σ) + P (α + x)) / Z_V`,
`D = (α + x)(α + σ)`, `P = w + Σ_g S_g (E_g + w) + κ`. -/
def qValues (spec : VerifierSpec) (wD sD kD : Array K) (hD : Array E) (alpha : E) (gammas : Nat → E) : Array E :=
  let m := spec.logN
  let offset := extensionOffset m
  let zvOffset := (Membership.chain offset (m + 1)).getD m 0
  Array.ofFn (n := 2 ^ (m + 1)) fun i ↦
    let i := i.val
    let x := offset + point i
    let zv := zvOffset + point (i >>> m)
    let zt := zhats spec x
    let inverses := batchInverse (spec.pairs.map fun p ↦ zt.getD p.logRows 0 + p.z)
    let wx := wD.getD i 0
    let cell := fun (c : Nat) ↦ kE (wD.getD (i ^^^ c) 0)
    let pushes := spec.groups.foldl (fun acc g ↦
      let selector := g.pairs.foldl (fun s p ↦ s + zv * inverses.getD p 0) 0
      acc + kE selector * (g.formula.eval (fun c ↦ cell (c ^^^ g.role)) gammas + kE wx)) 0
    let p := kE wx + pushes + kE (kD.getD i 0)
    let (ax, asg) := (alpha + kE x, alpha + kE (sD.getD i 0))
    (hD.getD i 0 * ax * asg + kE wx * asg + p * ax) * kE zv⁻¹

/-- **`Q`'s words** (`QUOTIENT_SLOTS`, `h_slot`, `q_slot`): limb `l < 3` at the code `c = 3 − l`, slot `4c + 3` limb
`l` of `H = x h` (`mulX` of `h`'s `N` coefficients), slots `4c + 1, 4c + 2` limb `l` of `q`'s `2N` coefficients; every
other slot zero (`G` at `4c`, the code `0`: `EMPTY_SLOTS`). -/
def quotientWords (m : Nat) (hC qC : Array E) : Array K :=
  let n := 2 ^ m
  let hh := Membership.mulX hC
  Array.ofFn (n := 16 * n) fun j ↦
    let (slot, k) := (j.val / n, j.val % n)
    let l := 3 - slot / 4
    if 0 < slot / 4 ∧ slot % 4 = 3 then Membership.limbOf (hh.getD k 0) l
    else if 0 < slot / 4 ∧ (slot % 4 = 1 ∨ slot % 4 = 2) then
      Membership.limbOf (qC.getD ((slot % 4 - 1) * n + k) 0) l
    else 0

/-! ## The prover -/

/-- What the fold's stage reads: `W`'s committed words, the setup's, `t`'s digits `w_0 … w_m`. -/
structure FoldInputs where
  logN : Nat
  logRow : Nat
  witnessWords : Array K
  setupWords : Array K
  digits : Array E

/-- **The fold values** (`Fold::Values`): `a_k = Σ_j eq(w_r … w_(m−1); j) W[(j << r) + k]`, `k < 2^r`, the row's
values at `t` (`folds`). -/
def foldValues (x : FoldInputs) : List E :=
  let high := (x.digits.toList.drop x.logRow).take (x.logN - x.logRow)
  (List.range (2 ^ x.logRow)).map fun k ↦
    multilinearEval ((List.range (2 ^ (x.logN - x.logRow))).map fun j ↦
      ofK (x.witnessWords.getD (j * 2 ^ x.logRow + k) 0)) high

/-- `σ(t)`: the setup's words at `t`'s digits `w_0 … w_(m−1)` (`mle_eval_par`). -/
def sigmaAt (x : FoldInputs) : E :=
  multilinearEval ((List.range (2 ^ x.logN)).map fun j ↦ ofK (x.setupWords.getD j 0)) (x.digits.toList.take x.logN)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Send bytes: the stream grows, the cursor at its end (the channel a writer, `ChainWriter`). -/
def send (bytes : Bytes) : ChanM m Unit :=
  modify fun c ↦ { c with data := c.data ++ bytes, cursor := c.cursor + bytes.length }

/-- A computation of `m` in the channel. -/
def liftChan {α : Type} (x : m α) : ChanM m α := liftM (m := m) (n := ChanM m) x

/-- **The fold values' stage** (`Fold::Values`): `a_0 … a_(2^r − 1)`, `σ(t)`, then `ρ`. -/
def valuesStage (x : FoldInputs) : ChanM m Unit := do
  for a in foldValues x do send (Pi1.scalarBytes a)
  send (Pi1.scalarBytes (sigmaAt x))
  let _ ← sampleWith π

/-- **The public scalars** of a resolved claim and the reads' bytes, as the verifier reads them (`readPublic`): the
public input's four words, then each read's. -/
def publicScalars (spec : VerifierSpec) (claim reads : Bytes) : Array E :=
  ((((readPublic (m := Id) spec.reads (statementWords ((publicInputOf claim).getD []))).run'
    (Chan.init [] reads)).run.map (·.1)).getD []).toArray

/-- What the block fold's stage reads besides: the verifier's view, the public scalars, `α, γ, t`. -/
structure BlockInputs where
  spec : VerifierSpec
  scalars : Array E
  alpha : E
  gamma : E
  t : E

/-- **The block fold's cubic** `P(μ) = X p₀ + Y A(p, u)` at `μ` (`block_fold`'s `p_at`): the half row
`b(μ)_k = a_k + (w_(r−1) + μ)(a_k + a_(k + 2^(r−1)))` of the fold values, its cells (`blockCells`) and atoms
(`blockAtoms`), the pushes weighed (`pushesWeighted`), `X = t C_d B ((α + σ(t)) + (α + t))`, `Y = t C_d w_m (α + t)`
(`theta_coefficients`). -/
def blockHalf (x : FoldInputs) (y : BlockInputs) (mu : E) : Array E :=
  let half := 2 ^ (x.logRow - 1)
  let a := (foldValues x).toArray
  let top := at! (digits y.t y.spec.logN) (x.logRow - 1)
  ((List.range half).map fun k ↦ at! a k + (top + mu) * (at! a k + at! a (k + half))).toArray

/-- `P(μ)` (`p_at`). -/
def blockCubicAt (x : FoldInputs) (y : BlockInputs) (mu : E) : E :=
  let at_ := atT y.spec y.scalars y.alpha y.gamma y.t
  let u := blockCells at_.w (blockHalf x y mu) x.logRow
  let (p, konst) := blockAtoms u mu
  let (num, den) := pushesWeighted y.spec at_ p u konst
  let sigmaT := sigmaAt x
  y.t * at_.cDen * den * ((y.alpha + sigmaT) + (y.alpha + y.t)) * at! p 0 +
    y.t * at_.cDen * at_.w.back! * (y.alpha + y.t) * num

/-- **`P`'s four coefficients** from its values at `0, 1, g, g + 1` (`block_fold`'s Lagrange interpolation). -/
def blockCoefficients (x : FoldInputs) (y : BlockInputs) : List E :=
  let g : E := ⟨K.ofBits 2, 0, 0⟩
  let xs : List E := [0, 1, g, g + 1]
  (List.range 4).foldl (fun (c : List E) i ↦
    let xi := xs.getD i 0
    let others := (List.range 4).filter (· ≠ i) |>.map (xs.getD · 0)
    let scale := blockCubicAt x y xi * (others.foldl (fun acc o ↦ acc * (xi + o)) 1)⁻¹
    let (u, v, w) := (others.getD 0 0, others.getD 1 0, others.getD 2 0)
    [c.getD 0 0 + scale * (u * v * w), c.getD 1 0 + scale * (u * v + u * w + v * w), c.getD 2 0 + scale * (u + v + w),
      c.getD 3 0 + scale]) [0, 0, 0, 0]

/-- **The block fold's stage** (`block_fold`, `Fold::Block`): `P`'s four coefficients, `x`, the half row `b(x)`'s
`2^(r−1)` values, then `ρ` (`σ(t)` is not sent: the verifier solves for it). -/
def blockStage (x : FoldInputs) (y : BlockInputs) : ChanM m Unit := do
  for c in blockCoefficients x y do send (Pi1.scalarBytes c)
  let mu ← sampleWith π
  for v in (blockHalf x y mu).toList do send (Pi1.scalarBytes v)
  let _ ← sampleWith π

/-- **The fold's stage** after `t`: the fold values' (D8t) or the block fold's (S32). -/
def foldStage (y : BlockInputs) : Fold → FoldInputs → ChanM m Unit
  | .values, x => valuesStage π x
  | .block, x => blockStage π x y

/-- **The honest prover's stream on a witness** (`prove`): `claim` the frame's resolved claim, `reads` the public
reads' bytes (`Plan.reads`), `w` the `N` words. The stream (the reads first), and `W`'s and `Q`'s commitments. -/
def streamWith (inst : Instance) (claim reads : Bytes) (w : Array K) :
    m (Option (Bytes × Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩)) := do
  let c := inst.circuit
  let spec := inst.spec
  let mm := c.logN
  let n := 2 ^ mm
  let qv := (stackVars mm).2.1
  let offset := extensionOffset mm
  let seed ← Pi1.seedWith π spec.fold.name inst.iv claim
  let wNovel := Membership.coefficients mm 0 (Membership.padTo w n)
  let wWords := subsetSums mm wNovel
  let sWords := (setupWords c).toArray
  let sigmaNovel := Membership.coefficients mm 0 (Array.ofFn (n := n) fun i ↦ point (c.sigma.getD i.val 0))
  let kappaNovel := Membership.coefficients mm 0 (kappaValues c)
  let onD := fun (novel : Array K) ↦ Membership.values (mm + 1) offset (Membership.padTo novel (2 * n))
  let run : ChanM m (Spec.LeanPcs.Prover.Committed c.witnessShape × Spec.LeanPcs.Prover.Committed ⟨qv,
    Frame.logInvRate⟩) := do
    send reads
    -- 1. `W`.
    let some wCom ← liftChan (Spec.LeanPcs.Prover.commit π c.witnessShape (stackOf c.witnessShape.n wWords)) | failure
    send (Spec.LeanPcs.digestBytes wCom.commitment.root)
    let (alpha, gamma) ← samplePairWith π
    let gammas := at! (powers gamma (spec.maxGamma + 1))
    -- 2. `h` on `V_m`, its coefficients.
    let hC := limbwise (Membership.coefficients mm 0) (hValues c w alpha gammas)
    -- 3. `q` on `D`, its coefficients.
    let qD := qValues spec (onD wNovel) (onD sigmaNovel) (onD kappaNovel) (limbwise onD hC) alpha gammas
    let qC := limbwise (Membership.coefficients (mm + 1) offset) qD
    -- 4. `Q`.
    let some qCom ← liftChan (Spec.LeanPcs.Prover.commit π ⟨qv, Frame.logInvRate⟩ (stackOf qv (quotientWords mm hC qC)))
      | failure
    send (Spec.LeanPcs.digestBytes qCom.commitment.root)
    let t ← sampleWith π
    -- 5. The fold.
    foldStage π ⟨spec, publicScalars spec claim reads, alpha, gamma, t⟩ spec.fold
      ⟨mm, c.logRow, wWords, sWords, digits t mm⟩
    return (wCom, qCom)
  return (← (run.run (Chan.init seed [])).run).map fun ((wCom, qCom), chan) ↦ (chan.data, wCom, qCom)

/-- **The honest prover on a witness** (`prove`, then `open`): the stream (`streamWith`), the verifier's reduction of
it, and π2's own claims (`Instance.claims`, the last ones), each opened by leanPCS's prover: `W`, the setup (committed
again), `Q`. -/
def proveWitnessWith (inst : Instance) (claim reads : Bytes) (w : Array K) : m (Option Proof) := do
  let some (stream, wCom, qCom) ← streamWith π inst claim reads w | return none
  let some reduced ← inst.verifyWith π claim stream | return none
  let some sCom ← Spec.LeanPcs.Prover.commit π inst.circuit.setupShape (setupWords inst.circuit) | return none
  let some pw ← Spec.LeanPcs.Prover.prove π wCom (Membership.toPoint _ reduced.witness.1) | return none
  let some ps ← Spec.LeanPcs.Prover.prove π sCom (Membership.toPoint _ reduced.setup.1) | return none
  let some pq ← Spec.LeanPcs.Prover.prove π qCom (Membership.toPoint _ reduced.quotient.1) | return none
  return some ⟨stream, ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩

/-- **The honest prover** over `π` of an instance whose circuit is the plan's (`compile::pi2` and
`WitnessPlan::witness`, then `prove` and `open`), on the frame's resolved claim (its message π1's public input) and
π1's stream: the witness and the public reads from the plan (`Plan.words`, `Plan.witness`, `Plan.reads`), then
`proveWitnessWith`. None if the claim is not π2's (`publicInputOf`): the seed hashes the whole resolved claim, and π1's
claims' hashes are the circuit's, read off the witness. -/
def proveWith (inst : Instance) (plan : Plan) (claim pi1Stream : Bytes) : m (Option Proof) :=
  match publicInputOf claim with
  | none => pure none
  | some publicInput =>
    let w := plan.witness (plan.words publicInput pi1Stream)
    proveWitnessWith π inst claim (plan.reads w) w

end With

/-- **The plan at π1's shape, program IV and setup commitment**, in the fold's rows (`Spec.Recursion.layoutAt`'s
compilation, `planOf`). -/
def planAt (fold : Fold) (pi1Shape : Pi1.Shape) (programIv : Bytes) (pi1Setup : Spec.LeanPcs.Commitment) : Plan :=
  planOf fold.rows (Pi1.record pi1Shape pi1Setup) (Pi1.contractIv pi1Shape programIv pi1Setup)

/-- **The deployed honest prover** of a fold at the reference deployment (`referenceInstance`, its plan at
`Pi1.Data.setupReference`), at the deployed chain. -/
def prove (fold : Fold) (claim pi1Stream : Bytes) : Option Proof :=
  Id.run (proveWith keccakPerm (referenceInstance fold)
    (planAt fold Pi1.Data.reference Pi1.Data.programIv Pi1.Data.setupReference) claim pi1Stream)

end Spec.Pi2

end
