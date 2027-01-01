-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Fips
public import Mldsa.Fips.Lists
public import Mldsa.Fips.Shake
public import Mldsa.Fips.NttZq
public import Spec.Mldsa.Fips204.Sample

/-!
# The circuit's SampleInBall is FIPS 204's

`Mldsa.Ball.sampleInBall s` (Algorithm 29 on a bit stream `s`, its first 136 bytes, `c : ℕ → ℤ`) against FIPS's
`Spec.Mldsa.Fips204.sampleInBallFrom` (on bytes, `c : Poly`):

- the XOF's first `len` bytes are a prefix of its first `len'` bytes, `len ≤ len'` (`xof_prefix`), and SampleInBall's
  loop, ending within a prefix of the stream, returns the same on any extension of it (`sampleInBallFrom_append`), so
  SampleInBall is what its loop returns on the XOF's first `len` bytes, for any `len` up to the limit at which it ends
  (`sampleInBall_of_prefix`);
- `ball_eq_sampleInBallFrom`: on the bits of a 136-byte stream, `Mldsa.Ball`'s and FIPS's agree (`fipsLoop_eq`: the
  loops step for step, `nextJ` the byte scan `ballIndex`, `fipsStep` the two writes of `ballStep`);
- `sampleInBall_congr`: `Mldsa.Ball`'s reads the stream's first 1088 bits only;
- **`sampleInBall_of_ball`**: if `Mldsa.Ball`'s finishes on the bits of `H(c̃)`'s first block (`Mldsa.Ball.ballC_sound`
  on the stream `Mldsa.Run.spec_stream` reads), then FIPS 204's `sampleInBall c̃` (which reads up to 221 bytes of
  `H(c̃)`) is `some` of the same `c`.
-/

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

section Prefix

open Spec LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState keccakF1600)

/-! ## The XOF's stream -/

/-- Keccak-f[1600] applied `m` times. -/
def permIter : Nat → KeccakState → KeccakState
  | 0, s => s
  | m + 1, s => permIter m (keccakF1600 s)

/-- `m + k` blocks of output are `m` blocks, then `k` blocks from the state permuted `m` times. -/
theorem squeezeBlocks_add (rate : Nat) :
    ∀ (m k : Nat) (s : KeccakState),
      squeezeBlocks rate (m + k) s = squeezeBlocks rate m s ++ squeezeBlocks rate k (permIter m s)
  | 0, k, s => by simp only [Nat.zero_add, squeezeBlocks, List.nil_append, permIter]
  | m + 1, k, s => by
    rw [Nat.add_right_comm, squeezeBlocks, squeezeBlocks, squeezeBlocks_add rate m k, List.append_assoc, permIter]

/-- `outputBlock` has `rate` bytes. -/
theorem outputBlock_length (rate : Nat) (s : KeccakState) : (outputBlock rate s).length = rate := by
  simp only [outputBlock, List.length_map, List.length_range]

/-- `m` blocks of output have `m · rate` bytes. -/
theorem squeezeBlocks_length (rate : Nat) : ∀ (m : Nat) (s : KeccakState),
    (squeezeBlocks rate m s).length = m * rate
  | 0, _ => by simp only [squeezeBlocks, List.length_nil, Nat.zero_mul]
  | m + 1, s => by
    rw [squeezeBlocks, List.length_append, outputBlock_length, squeezeBlocks_length rate m, Nat.succ_mul,
      Nat.add_comm]

/-- `⌈len / rate⌉` blocks hold `len` bytes. -/
theorem le_blocks_mul (len rate : Nat) (hr : 0 < rate) : len ≤ (len + rate - 1) / rate * rate := by
  have h1 := Nat.div_add_mod (len + rate - 1) rate
  have h2 := Nat.mod_lt (len + rate - 1) hr
  rw [Nat.mul_comm]
  generalize rate * ((len + rate - 1) / rate) = p at h1 ⊢
  omega

/-- **The XOF's outputs are prefixes of one another**: its first `len` bytes are the first `len` of its first `len'`,
`len ≤ len'`. -/
theorem xof_prefix {rate : Nat} (hr : 0 < rate) (data : Bytes) {len len' : Nat} (h : len ≤ len') :
    xof rate data len = (xof rate data len').take len := by
  have hm : (len + rate - 1) / rate ≤ (len' + rate - 1) / rate := Nat.div_le_div_right (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  simp only [xof, List.take_take, Nat.min_eq_left h]
  rw [hk, squeezeBlocks_add, List.take_append_of_le_length]
  rw [squeezeBlocks_length]
  exact le_blocks_mul len rate hr

/-- SHAKE256's first `len` bytes are a prefix of its first `len'`, `len ≤ len'`. -/
theorem shake256_prefix (data : Bytes) {len len' : Nat} (h : len ≤ len') :
    shake256 data len = (shake256 data len').take len :=
  xof_prefix (by decide) data h

/-- The XOF's first `len` bytes have `len` bytes. -/
theorem xof_length {rate : Nat} (hr : 0 < rate) (data : Bytes) (len : Nat) : (xof rate data len).length = len := by
  simp only [xof, List.length_take, squeezeBlocks_length]
  exact Nat.min_eq_left (le_blocks_mul len rate hr)

/-! ## SampleInBall -/

/-- SampleInBall's rejection loop, ending within `l`, returns the same on `l ++ l'`, its rest extended. -/
theorem ballIndex_append (i : Nat) : ∀ (l l' : Bytes) (j : Nat) (rest : Bytes),
    ballIndex i l = some (j, rest) → ballIndex i (l ++ l') = some (j, rest ++ l')
  | [], _, _, _, h => by simp only [ballIndex, reduceCtorEq] at h
  | b :: l, l', j, rest, h => by
    simp only [List.cons_append, ballIndex] at h ⊢
    by_cases hb : b.toNat > i
    · simp only [hb, ↓reduceIte] at h ⊢
      exact ballIndex_append i l l' j rest h
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨h.1, by rw [h.2]⟩

/-- SampleInBall's step, ending within the stream, returns the same on its extension. -/
theorem ballStep_append (signs : List Bool) (i : Nat) (c c' : Poly) (rest rest' more : Bytes)
    (h : ballStep signs (c, rest) i = some (c', rest')) :
    ballStep signs (c, rest ++ more) i = some (c', rest' ++ more) := by
  unfold ballStep at h ⊢
  cases hb : ballIndex i rest with
  | none => rw [hb] at h; simp only [Option.map_none, reduceCtorEq] at h
  | some jr =>
    obtain ⟨j, r⟩ := jr
    rw [ballIndex_append i rest more j r hb]
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩

/-- SampleInBall's steps, ending within the stream, return the same on its extension. -/
theorem ballSteps_append (signs : List Bool) (more : Bytes) :
    ∀ (is : List Nat) (c c' : Poly) (rest rest' : Bytes),
      is.foldlM (fun state t ↦ ballStep signs state (256 - tau + t)) (c, rest) = some (c', rest') →
      is.foldlM (fun state t ↦ ballStep signs state (256 - tau + t)) (c, rest ++ more) = some (c', rest' ++ more)
  | [], c, c', rest, rest', h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | t :: ts, c, c', rest, rest', h => by
    simp only [List.foldlM_cons] at h ⊢
    cases hs : ballStep signs (c, rest) (256 - tau + t) with
    | none => rw [hs] at h; simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some st =>
      obtain ⟨c1, r1⟩ := st
      rw [ballStep_append signs _ c c1 rest r1 more hs]
      rw [hs] at h
      exact ballSteps_append signs more ts c1 c' r1 rest' h

/-- **SampleInBall on a stream's prefix**: ending within `stream`, it returns the same on `stream ++ more`. -/
theorem sampleInBallFrom_append {stream : Bytes} {c : Poly} (more : Bytes) (h : sampleInBallFrom stream = some c) :
    sampleInBallFrom (stream ++ more) = some c := by
  unfold sampleInBallFrom at h ⊢
  by_cases hs : stream.length < 8
  · simp only [hs, ↓reduceIte, reduceCtorEq] at h
  · have hs' : ¬ (stream ++ more).length < 8 := by simp only [List.length_append]; omega
    simp only [hs, hs', ↓reduceIte] at h ⊢
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    cases hf : (List.range tau).foldlM (fun state t ↦ ballStep (bytesToBits (stream.take 8)) state (256 - tau + t))
        (Poly.zero, stream.drop 8) with
    | none => rw [hf] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some st =>
      obtain ⟨c1, r1⟩ := st
      rw [ballSteps_append _ more _ _ c1 _ r1 hf]
      rw [hf] at h
      exact h

/-- **SampleInBall is its loop on `H`'s first `len` bytes**, for any `len ≤ 221` at which it ends: a circuit that
runs SampleInBall on the first block of `H(c̃)` (136 bytes) computes FIPS 204's `c` whenever it ends there. -/
theorem sampleInBall_of_prefix {rho : Bytes} {len : Nat} {c : Poly} (hlen : len ≤ sampleInBallXofBytes)
    (h : sampleInBallFrom (shake256 rho len) = some c) : sampleInBall rho = some c := by
  unfold sampleInBall
  rw [← List.take_append_drop len (shake256 rho sampleInBallXofBytes), ← shake256_prefix rho hlen]
  exact sampleInBallFrom_append _ h

end Prefix

/-- `bitsFrom` reads its window only. -/
theorem bitsFrom_congr {f g : Nat → Bool} : ∀ (n k : Nat), (∀ t, k ≤ t → t < k + n → f t = g t) →
    Mldsa.Ball.bitsFrom f k n = Mldsa.Ball.bitsFrom g k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [Mldsa.Ball.bitsFrom, Mldsa.Ball.bitsFrom, h k (Nat.le_refl k) (by omega),
      bitsFrom_congr n (k + 1) fun t h1 h2 ↦ h t (by omega) (by omega)]

/-- A byte of a stream's bits is the byte. -/
theorem byteVal_bitOf (b : Spec.Bytes) (p : Nat) :
    Mldsa.Ball.byteVal (fun k ↦ Spec.bitOf b k) p = (b.getD p 0).toNat := by
  have hb : (b.getD p 0).toNat < 256 := UInt8.toNat_lt_size _
  unfold Mldsa.Ball.byteVal
  rw [bitsFrom_congr (g := fun k ↦ (b.getD p 0).toNat.testBit k) 8 0 (fun t _ ht ↦ ?_),
    Mldsa.Ball.bitsFrom_testBit' _ (by omega), Nat.mod_eq_of_lt hb]
  unfold Spec.bitOf
  dsimp only
  rw [show (8 * p + t) / 8 = p by omega, show (8 * p + t) % 8 = t by omega]

/-- The bytes `Mldsa.Ball`'s loop scans are the stream's bytes `8 … 135`. -/
theorem streamBytes_bitOf {stream : Spec.Bytes} (h : stream.length = 136) :
    Mldsa.Ball.streamBytes (fun k ↦ Spec.bitOf stream k) = (stream.drop 8).map UInt8.toNat := by
  apply List.ext_getElem
  · rw [Mldsa.Ball.streamBytes, List.length_map, List.length_range, List.length_map, List.length_drop, h]
  · intro i h1 h2
    have hi : i < 128 := by
      rw [Mldsa.Ball.streamBytes, List.length_map, List.length_range] at h1
      exact h1
    simp only [Mldsa.Ball.streamBytes, List.getElem_map, List.getElem_range, List.getElem_drop, byteVal_bitOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- `Mldsa.Ball`'s scan `nextJ` is FIPS's `ballIndex`, on the bytes as numbers. -/
theorem nextJ_map (i : Nat) : ∀ l : Spec.Bytes,
    Mldsa.Ball.nextJ i (l.map UInt8.toNat) = (ballIndex i l).map fun p ↦ (p.1, p.2.map UInt8.toNat)
  | [] => rfl
  | b :: rest => by
    rw [List.map_cons, Mldsa.Ball.nextJ, ballIndex]
    by_cases hb : b.toNat ≤ i
    · rw [ite_eq_left hb, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right hb, ite_eq_left (by omega), nextJ_map i rest]

/-- The byte `ballIndex` picks is at most `i`. -/
theorem ballIndex_le (i : Nat) : ∀ (l : Spec.Bytes) (j : Nat) (rest : Spec.Bytes),
    ballIndex i l = some (j, rest) → j ≤ i
  | [], _, _, h => by simp [ballIndex] at h
  | b :: l, j, rest, h => by
    unfold ballIndex at h
    split at h
    · exact ballIndex_le i l j rest h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

/-- FIPS's SampleInBall steps `i, …, i + n − 1`: its fold, from `i`. -/
def ballSteps (signs : List Bool) (n i : Nat) (st : Poly × Spec.Bytes) : Option (Poly × Spec.Bytes) :=
  (List.range n).foldlM (fun st t ↦ ballStep signs st (i + t)) st

/-- One step, then the rest. -/
theorem ballSteps_succ (signs : List Bool) (n i : Nat) (st : Poly × Spec.Bytes) :
    ballSteps signs (n + 1) i st = ballStep signs st i >>= ballSteps signs n (i + 1) := by
  unfold ballSteps
  rw [List.range_succ_eq_map, List.foldlM_cons, Nat.add_zero]
  refine congrArg (ballStep signs st i >>= ·) (funext fun st' ↦ ?_)
  rw [List.foldlM_map]
  refine congrArg (fun g ↦ List.foldlM g st' (List.range n)) (funext fun st ↦ funext fun t ↦ ?_)
  show ballStep signs st (i + (t + 1)) = ballStep signs st (i + 1 + t)
  rw [show i + (t + 1) = i + 1 + t by omega]

/-- **The two loops agree, step for step**: from `i ≥ 196` to `256`, FIPS's steps on `(P, l)` (read as functions)
are `Mldsa.Ball`'s loop on `P`'s coefficients and `l`'s bytes, the signs being the stream's first bits. -/
theorem fipsLoop_eq (stream : Spec.Bytes) (signs : List Bool)
    (hs : ∀ t < 60, signs.getD t false = Spec.bitOf stream t) :
    ∀ (n i : Nat) (P : Poly) (l : Spec.Bytes), i + n = 256 → 196 ≤ i →
      (ballSteps signs n i (P, l)).map (fun st k ↦ st.1[k]!) =
        Mldsa.Ball.fipsLoop (fun k ↦ Spec.bitOf stream k) n i (fun k ↦ P[k]!) (l.map UInt8.toNat)
  | 0, _, _, _, _, _ => rfl
  | n + 1, i, P, l, hn, hi => by
    rw [ballSteps_succ, Mldsa.Ball.fipsLoop, nextJ_map]
    unfold ballStep
    cases hb : ballIndex i l with
    | none => rfl
    | some p =>
      obtain ⟨j, rest⟩ := p
      have hj := ballIndex_le i l j rest hb
      have hstep : (fun k ↦ ((P.setIfInBounds i P[j]!).setIfInBounds j
            (if signs.getD (i + tau - 256) false then -1 else 1))[k]!) =
          Mldsa.Ball.fipsStep (fun k ↦ Spec.bitOf stream k) i (fun k ↦ P[k]!) j := by
        funext k
        rw [getElem!_set _ _ _ _ (by omega), getElem!_set _ _ _ _ (by omega),
          Mldsa.Ball.fipsStep, Function.update_apply, Function.update_apply,
          show tau = 60 from rfl, hs (i + 60 - 256) (by omega)]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [← hstep]
      exact fipsLoop_eq stream signs hs n (i + 1) _ rest (by omega) (by omega)

/-- **`Mldsa.Ball`'s SampleInBall is FIPS's on the bits of a 136-byte stream**, `c` read as a function. -/
theorem ball_eq_sampleInBallFrom {stream : Spec.Bytes} (h : stream.length = 136) :
    Mldsa.Ball.sampleInBall (fun k ↦ Spec.bitOf stream k) = (sampleInBallFrom stream).map fun P k ↦ P[k]! := by
  have hsigns : ∀ t < 60, (bytesToBits (stream.take 8)).getD t false = Spec.bitOf stream t := by
    intro t ht
    rw [getD_bytesToBits]
    unfold Spec.bitOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD]
  have hzero : (fun _ : Nat ↦ (0 : Int)) = fun k ↦ Poly.zero[k]! := by
    funext k
    by_cases hk : k < 256
    · rw [getElem!_pos Poly.zero k hk, Poly.zero, Vector.getElem_replicate]
    · rw [getElem!_neg Poly.zero k hk]
      rfl
  unfold Mldsa.Ball.sampleInBall sampleInBallFrom
  rw [ite_eq_right (by omega), Option.map_map, streamBytes_bitOf h, hzero,
    ← fipsLoop_eq stream _ hsigns 60 196 Poly.zero (stream.drop 8) rfl (Nat.le_refl _)]
  rfl

/-- `Mldsa.Ball`'s loop reads the stream's first `1088` bits only (its signs below `60`). -/
theorem fipsLoop_congr {s s' : Nat → Bool} (hs : ∀ k < 1088, s k = s' k) :
    ∀ (n i : Nat) (c : Nat → Int) (bs : List Nat), i + n ≤ 256 →
      Mldsa.Ball.fipsLoop s n i c bs = Mldsa.Ball.fipsLoop s' n i c bs
  | 0, _, _, _, _ => rfl
  | n + 1, i, c, bs, hn => by
    rw [Mldsa.Ball.fipsLoop, Mldsa.Ball.fipsLoop]
    cases Mldsa.Ball.nextJ i bs with
    | none => rfl
    | some p =>
      obtain ⟨j, bs'⟩ := p
      dsimp only
      rw [fipsLoop_congr hs n (i + 1) _ bs' (by omega), Mldsa.Ball.fipsStep, Mldsa.Ball.fipsStep,
        hs (i + 60 - 256) (by omega)]

/-- **`Mldsa.Ball`'s SampleInBall reads the stream's first `1088` bits only.** -/
theorem sampleInBall_congr {s s' : Nat → Bool} (hs : ∀ k < 1088, s k = s' k) :
    Mldsa.Ball.sampleInBall s = Mldsa.Ball.sampleInBall s' := by
  have hb : Mldsa.Ball.streamBytes s = Mldsa.Ball.streamBytes s' := by
    unfold Mldsa.Ball.streamBytes
    refine List.map_congr_left fun q hq ↦ ?_
    rw [List.mem_range] at hq
    exact bitsFrom_congr 8 0 fun t _ ht ↦ hs _ (by omega)
  unfold Mldsa.Ball.sampleInBall
  rw [hb, fipsLoop_congr hs 60 196 _ _ (by omega)]

/-- **SampleInBall in the circuit is FIPS 204's**: if `Mldsa.Ball`'s SampleInBall finishes with `c` on a stream `s`
whose first `1088` bits are those of `H(c̃)`'s first block (`Mldsa.Shake.shake256 c̃ 136`), then FIPS 204's
`sampleInBall c̃` is `c`'s polynomial. -/
theorem sampleInBall_of_ball {ct : Spec.Bytes} {s : Nat → Bool} {c : Nat → Int}
    (hs : ∀ k < 1088, s k = Spec.bitOf (Mldsa.Shake.shake256 ct 136) k) (hc : Mldsa.Ball.sampleInBall s = some c) :
    sampleInBall ct = some (Vector.ofFn fun k : Fin 256 ↦ c k) := by
  have hl : (shake256 ct 136).length = 136 := xof_length (by decide) ct 136
  rw [sampleInBall_congr hs, shake256_eq_fips ct (Nat.le_refl _), ball_eq_sampleInBallFrom hl] at hc
  obtain ⟨P, hP, hPc⟩ := Option.map_eq_some_iff.mp hc
  refine sampleInBall_of_prefix (len := 136) (by decide) ?_
  rw [hP]
  refine congrArg some (Vector.ext fun k hk ↦ ?_)
  rw [Vector.getElem_ofFn, ← hPc]
  exact (getElem!_pos P k hk).symm

end Mldsa.Fips

end
