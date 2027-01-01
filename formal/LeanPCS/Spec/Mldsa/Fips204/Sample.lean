module

public import LeanPCS.Spec.Mldsa.Fips204.Encode
public import LeanPCS.Spec.Mldsa.Fips204.Shake

/-!
# ML-DSA-87: pseudorandom sampling

FIPS 204 §7.3: CoeffFromThreeBytes (Algorithm 14), SampleInBall (29), RejNTTPoly (30), ExpandA (32).
`crates/mldsa/circuit/src/mldsa.rs`: `rej_ntt_poly`, `expand_a`, `sample_in_ball`.

**The XOF's output, bounded.** The standard's loops squeeze the XOF until they are done; here each reads a byte
string, the XOF's first bytes (`…From`), and returns `none` if they run out. The XOF is read to the limits of FIPS 204
Appendix C (Table 3), which a conforming implementation may impose: 894 bytes of `G` for RejNTTPoly (298 calls of
three bytes) and 221 bytes of `H` for SampleInBall (its eight sign bytes included). Each is reached with probability
about `2^-256` or less; a run that reaches it returns an error, here `none`, and verification rejects. The Rust reads
without a limit: the two agree except on such runs. A run that ends within fewer bytes gives the same result on any
longer prefix of the stream (`Mldsa.Fips.sampleInBallFrom_append`).
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- The bytes of `G` RejNTTPoly may read (FIPS 204 Appendix C, Table 3). -/
def rejNttPolyXofBytes : Nat := 894

/-- The bytes of `H` SampleInBall may read, its eight sign bytes included (FIPS 204 Appendix C, Table 3). -/
def sampleInBallXofBytes : Nat := 221

/-- Vector of options to an option of a vector: `some` iff every entry is. -/
def allSome {α : Type} {m : Nat} (v : Vector (Option α) m) : Option (Vector α m) :=
  if h : ∀ i : Fin m, (v[i]).isSome then some (Vector.ofFn fun i ↦ (v[i]).get (h i)) else none

/-- **CoeffFromThreeBytes** (Algorithm 14): `2^16 · (b2 mod 128) + 2^8 · b1 + b0` if below `q`, else `none` (`⊥`). -/
def coeffFromThreeBytes (b0 b1 b2 : UInt8) : Option Int :=
  let b2' := if b2.toNat > 127 then b2.toNat - 128 else b2.toNat
  let z := 2 ^ 16 * b2' + 2 ^ 8 * b1.toNat + b0.toNat
  if z < q then some z else none

/-- RejNTTPoly's loop (steps 4–10) on the XOF's remaining bytes, `a` the coefficients accepted so far: while fewer
than 256, squeeze three bytes and keep their coefficient if not `⊥`; `none` if the bytes run out first. -/
def rejNttLoop : Bytes → Array Int → Option (Array Int)
  | b0 :: b1 :: b2 :: rest, a =>
    if a.size < 256 then
      match coeffFromThreeBytes b0 b1 b2 with
      | some z => rejNttLoop rest (a.push z)
      | none => rejNttLoop rest a
    else some a
  | _, a => if a.size < 256 then none else some a

/-- **RejNTTPoly** (Algorithm 30) on the XOF's output `stream`: the 256 accepted coefficients, or `none` if `stream`
runs out first. -/
def rejNttPolyFrom (stream : Bytes) : Option Poly :=
  (rejNttLoop stream #[]).map fun a ↦ Vector.ofFn fun i ↦ a.getD i 0

/-- **RejNTTPoly** (Algorithm 30): on `G(ρ)`'s first 894 bytes (Appendix C). -/
def rejNttPoly (rho : Bytes) : Option Poly := rejNttPolyFrom (shake128 rho rejNttPolyXofBytes)

/-- The matrix `Â ∈ T_q^(k×ℓ)`, row `r`, column `s` at `[r][s]`. -/
abbrev Matrix := Vector (Vector Poly 7) 8

/-- **ExpandA** (Algorithm 32): `Â[r][s] = RejNTTPoly(ρ ‖ s ‖ r)`, `s` and `r` one byte each. -/
def expandA (rho : Bytes) : Option Matrix :=
  allSome (Vector.ofFn fun r : Fin 8 ↦ allSome (Vector.ofFn fun s : Fin 7 ↦
    rejNttPoly (rho ++ [s.val.toUInt8, r.val.toUInt8])))

/-- SampleInBall's rejection loop (steps 7–10) on the XOF's remaining bytes: the first byte `j ≤ i` and the bytes
after it, or `none` if they run out. -/
def ballIndex (i : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest => if b.toNat > i then ballIndex i rest else some (b.toNat, rest)

/-- SampleInBall's step for `i` (steps 7–12): `j ≤ i` from the stream, `c_i ← c_j`, `c_j ← (−1)^h[i + τ − 256]`. -/
def ballStep (signs : List Bool) (state : Poly × Bytes) (i : Nat) : Option (Poly × Bytes) :=
  (ballIndex i state.2).map fun (j, rest) ↦
    let c := state.1.setIfInBounds i state.1[j]!
    (c.setIfInBounds j (if signs.getD (i + tau - 256) false then -1 else 1), rest)

/-- **SampleInBall** (Algorithm 29) on the XOF's output `stream`: the signs `h` from its first eight bytes, then for
`i` from `256 − τ` to `255` the Fisher–Yates step; `none` if `stream` runs out first. -/
def sampleInBallFrom (stream : Bytes) : Option Poly :=
  let signs := bytesToBits (stream.take 8)
  if stream.length < 8 then none
  else ((List.range tau).foldlM (fun state t ↦ ballStep signs state (256 - tau + t))
    (Poly.zero, stream.drop 8)).map (·.1)

/-- **SampleInBall** (Algorithm 29): on `H(ρ)`'s first 221 bytes (Appendix C). -/
def sampleInBall (rho : Bytes) : Option Poly := sampleInBallFrom (shake256 rho sampleInBallXofBytes)

end LeanPCS.Spec.Mldsa.Fips204

end
