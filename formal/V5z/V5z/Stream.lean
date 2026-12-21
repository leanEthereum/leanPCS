-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the deployed prover's coins (`RunCoins.ofKey`: ChaCha12 keyed by a Keccak-256 KDF, transcribed from
-- `crates/membership/quotient/src/v5z/{prover,layout}.rs` in `formal/Statement5/PcsQuotient5/Random.lean`) read from
-- an ideal stream are the theorems' uniform coins, and zero knowledge of the deployed prover with an ideal stream.
import V5z.Coins

/-!
# The deployed coins: a stream of words read at distinct positions

The Rust prover draws its coins (`Randomness::derive`) from ChaCha12 keyed by `Keccak-256(membership-v5z-kdf-key ‖
seed ‖ label ‖ cells' digest)`: the padding rows from stream `STREAM_PADDING`, `W`'s masks from the streams
`STREAM_W + lane`, `T`'s from `STREAM_T + (lane << 24) + chunk` (`RunCoins.ofKey`). The theorems take the coins
uniform (`RunCoins.ofCoins5` of uniform `V5zCore.Coins5`). Here, the link:

* **The keystream as a function of positions** (`chachaWord kw st i`: the little-endian 64-bit word `i mod 8` of
  ChaCha12's block `⌊i/8⌋` of stream `st`). `keystreamWords`, which the prover computes once per stream and reads
  word by word, has word `i` equal to `chachaWord … i` for every `i` it covers (`wordLE_keystreamWords`), so
  **`RunCoins.ofKey key 24 rows = RunCoins.ofStream (chachaStream key) 24 rows`** (`ofKey_eq_ofStream`): the deployed
  coins are those read from the stream function `chachaStream key` at the positions `ofStream` names.
* **The positions read** (`enc j`, `j < coinWords5`): coin word `j` (completeness's order, `coins5Of`) is read at
  stream position `enc j`, and **distinct coins are read at distinct positions** (`enc_injective`).
* **The coins read from any stream are the coins of its read words** (`stream_agree`): if `σ (enc j) = ws[j]` for
  every `j`, the prover's coins `RunCoins.ofStream σ 24 padRows` and `RunCoins.ofCoins5 (coins5Of ws)` agree wherever
  the prover reads them, so **the prover's proof is the same** (`prove_ofStream`). For the deployed key the read
  words are `readWords (chachaStream key)`.
* **The ideal stream** (`idealStream ws`: the words `ws` at the read positions, zero elsewhere): `σ` with uniform words
  at the positions read, which `enc_injective` makes a uniform function on them. With it, the deployed prover's
  experiment (`streamExperiment5`) is zero knowledge's real experiment in law (`streamExperiment5_eqd`, by
  `V5z.Coins.sampler_swap`), so **the deployed prover with an ideal stream is zero knowledge over plain WHIR**
  (`zeroKnowledge_plainWhir_stream`, the bound of `V5z.End.zeroKnowledge_plainWhir`), for any stream whose read words
  are uniform, the unread ones anything.

**The computational step left**: the deployed stream is `chachaStream (kdfKey seed label cells)`, not an ideal one.
That it may be replaced by one is ChaCha12's pseudorandomness (a PRF in its key, the positions read distinct and
fixed in advance) with a key indistinguishable from uniform (the KDF's Keccak-256 of a fresh secret seed): an
assumption on ChaCha12 and the KDF, not a statement of this model, so deployed zero knowledge is computational.
-/

set_option linter.concreteInstances false

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Protocol

/-! ## The keystream as a function of positions -/

/-- **ChaCha12's 64-bit word `i` of stream `st`** under the key words `kw`: the little-endian word `i mod 8` of
block `⌊i/8⌋`'s 64 bytes (`fill_bytes` then `random_fill`'s reading). -/
def chachaWord (kw : Array UInt32) (st : UInt64) (i : ℕ) : UInt64 :=
  wordLE (pushBlock ByteArray.empty (chachaBlockState kw (i / 8).toUInt64 st)) (i % 8)

/-- **The deployed keystream of a key**, as a function of (stream, word index). -/
def chachaStream (key : List UInt8) : UInt64 → ℕ → UInt64 := chachaWord (keyWords key)

/-- **The coins read from a stream function** `σ` (stream, word index ↦ word) as `RunCoins.ofKey` reads its
keystreams, for a circuit of `2^m` cells with `rows` padding rows: padding row `k`'s words `3k, 3k + 1, 3k + 2` of
`STREAM_PADDING`; `W`'s position `i` word `i mod 2^d` of `STREAM_W + lane`; `T`'s `μ` at `(g, x)` word `x mod chunk`
of `STREAM_T + (2g << 24) + x / chunk`, its `a = 1` slot `f` word `f · masked + x mod chunk` of
`STREAM_T + ((2g + 1) << 24) + x / chunk`. -/
def RunCoins.ofStream (σ : UInt64 → ℕ → UInt64) (m rows : ℕ) : RunCoins :=
  let d := m + 2 - laneFold
  let run := 2 ^ (m - 4)
  let chunk := min chunkMax run
  { pad := fun k ↦
      if k < rows then
        (K.ofLane (σ streamPadding (3 * k)), K.ofLane (σ streamPadding (3 * k + 1)),
          K.ofLane (σ streamPadding (3 * k + 2)))
      else (0, 0, 0)
    maskW := fun i ↦
      let lane := i >>> d
      let w := i % 2 ^ d
      if lane < 64 ∧ (lane % 2 = 1 ∨ w < 2 ^ (d - 1)) then K.ofLane (σ (streamW + lane.toUInt64) w) else 0
    muT := fun g x ↦
      if g < 32 ∧ x < run then
        let c := x / chunk
        let i := x % chunk
        if i < tMasked g c chunk run then K.ofLane (σ (streamT + ((2 * g).toUInt64 <<< 24) + c.toUInt64) i)
        else 0
      else 0
    freeT := fun g f x ↦
      if g < 32 ∧ f < 4 ∧ x < run then
        let c := x / chunk
        let i := x % chunk
        let masked := tMasked g c chunk run
        if i < masked then
          K.ofLane (σ (streamT + ((2 * g + 1).toUInt64 <<< 24) + c.toUInt64) (f * masked + i))
        else 0
      else 0 }

/-! ### The keystream's bytes -/

/-- A block's 64 bytes. -/
def blockBytes (s : ChaState) : Array UInt8 := (pushBlock ByteArray.empty s).data

theorem get!_eq_data (b : ByteArray) (j : ℕ) : b.get! j = b.data[j]! := by
  cases b
  rfl

theorem pushWord32_data (out : ByteArray) (w : UInt32) :
    (pushWord32 out w).data = out.data ++ #[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  cases out
  simp only [pushWord32, ByteArray.push, Array.push_eq_append, Array.append_assoc]
  rfl

theorem pushBlock_data (out : ByteArray) (s : ChaState) : (pushBlock out s).data = out.data ++ blockBytes s := by
  simp only [blockBytes, pushBlock, pushWord32_data, Array.append_assoc, ByteArray.data_empty, Array.empty_append]

theorem blockBytes_size (s : ChaState) : (blockBytes s).size = 64 := by
  simp only [blockBytes, pushBlock, pushWord32_data, Array.append_assoc, ByteArray.data_empty, Array.empty_append,
    Array.size_append, List.size_toArray, List.length_cons, List.length_nil]

/-- The first `B` blocks' bytes. -/
def ksData (kw : Array UInt32) (st : UInt64) : ℕ → Array UInt8
  | 0 => #[]
  | B + 1 => ksData kw st B ++ blockBytes (chachaBlockState kw B.toUInt64 st)

theorem ksData_size (kw : Array UInt32) (st : UInt64) : ∀ B, (ksData kw st B).size = 64 * B
  | 0 => rfl
  | B + 1 => by rw [ksData, Array.size_append, ksData_size kw st B, blockBytes_size]; ring

theorem ksData_get (kw : Array UInt32) (st : UInt64) :
    ∀ B q r, q < B → r < 64 →
      (ksData kw st B)[64 * q + r]? = (blockBytes (chachaBlockState kw q.toUInt64 st))[r]?
  | 0, q, r, hq, _ => absurd hq (Nat.not_lt_zero _)
  | B + 1, q, r, hq, hr => by
    have hs := ksData_size kw st B
    simp only [ksData]
    by_cases hqB : q < B
    · rw [Array.getElem?_append_left (by rw [hs]; omega)]
      exact ksData_get kw st B q r hqB hr
    · have hqe : q = B := by omega
      subst hqe
      rw [Array.getElem?_append_right (by rw [hs]; omega), hs, show 64 * q + r - 64 * q = r by omega]

theorem fold_data (kw : Array UInt32) (st : UInt64) (init : ByteArray) : ∀ B,
    ((List.range B).foldl (fun out b ↦ pushBlock out (chachaBlockState kw b.toUInt64 st)) init).data =
      init.data ++ ksData kw st B
  | 0 => by simp [ksData]
  | B + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pushBlock_data, fold_data kw st init B,
      ksData, Array.append_assoc]

theorem keystreamWords_data (kw : Array UInt32) (st : UInt64) (count : ℕ) :
    (keystreamWords kw st count).data = ksData kw st ((count + 7) / 8) := by
  have e : keystreamWords kw st count = (List.range ((count + 7) / 8)).foldl
      (fun out b ↦ pushBlock out (chachaBlockState kw b.toUInt64 st))
      (ByteArray.emptyWithCapacity (64 * ((count + 7) / 8))) := by
    simp only [keystreamWords, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.size]
    simp [List.range'_eq_map_range]
    rfl
  rw [e, fold_data]
  show #[] ++ _ = _
  rw [Array.empty_append]

/-- **Byte `8i + k` of the keystream is byte `8 (i mod 8) + k` of block `⌊i/8⌋`.** -/
theorem keystream_get (kw : Array UInt32) (st : UInt64) (count i k : ℕ) (hi : i < count) (hk : k < 8) :
    (keystreamWords kw st count).get! (8 * i + k) =
      (pushBlock ByteArray.empty (chachaBlockState kw (i / 8).toUInt64 st)).get! (8 * (i % 8) + k) := by
  rw [get!_eq_data, get!_eq_data, keystreamWords_data, pushBlock_data, ByteArray.data_empty, Array.empty_append,
    show 8 * i + k = 64 * (i / 8) + (8 * (i % 8) + k) by omega, getElem!_def, getElem!_def,
    ksData_get kw st _ _ _ (by omega) (by omega)]

theorem wordLE_congr {a b : ByteArray} {i i' : ℕ} (h : ∀ k < 8, a.get! (8 * i + k) = b.get! (8 * i' + k)) :
    wordLE a i = wordLE b i' := by
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  unfold wordLE
  simp only [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega),
    h 7 (by omega)]

/-- **The prover's keystream word `i` is `chachaWord … i`**, for every `i` the keystream covers. -/
theorem wordLE_keystreamWords (kw : Array UInt32) (st : UInt64) (count i : ℕ) (hi : i < count) :
    wordLE (keystreamWords kw st count) i = chachaWord kw st i :=
  wordLE_congr fun k hk ↦ keystream_get kw st count i k hi hk

/-! ### The deployed coins are read from `chachaStream key` -/

theorem padWords_getD (key : List UInt8) (rows k : ℕ) :
    (padWords key rows).getD k (0, 0, 0) =
      if k < rows then
        (K.ofLane (chachaStream key streamPadding (3 * k)), K.ofLane (chachaStream key streamPadding (3 * k + 1)),
          K.ofLane (chachaStream key streamPadding (3 * k + 2)))
      else (0, 0, 0) := by
  by_cases hk : k < rows
  · simp only [padWords, randomFill, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte,
      Option.getD_some, ↓reduceIte]
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
    simp only [Array.getElem_ofFn, chachaStream]
    rw [wordLE_keystreamWords _ _ _ _ (by omega), wordLE_keystreamWords _ _ _ _ (by omega),
      wordLE_keystreamWords _ _ _ _ (by omega)]
  · simp [padWords, Array.getD_eq_getD_getElem?, hk]

theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- **The deployed coins are the coins read from the keystream function** `chachaStream key` (at the deployed
size, `2^24` cells, any padding rows). -/
theorem ofKey_eq_ofStream (key : List UInt8) (rows : ℕ) :
    RunCoins.ofKey key 24 rows = RunCoins.ofStream (chachaStream key) 24 rows := by
  unfold RunCoins.ofKey RunCoins.ofStream coinsOfStreams
  simp only [RunCoins.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    exact padWords_getD key rows k
  · funext i
    simp only [laneFold, Nat.reduceAdd, Nat.reduceSub, Nat.shiftRight_eq_div_pow]
    split_ifs with h
    · simp only [wLaneStreams]
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range, thunk_get_mk]
      exact congrArg K.ofLane (wordLE_keystreamWords _ _ _ _ (by split_ifs <;> omega))
    · rfl
  · funext g x
    have hm : min 16384 1048576 = 16384 := by norm_num
    simp only [chunkMax, Nat.reduceSub, Nat.reducePow, hm, Nat.reduceDiv]
    split_ifs with h1 h2
    · simp only [tTaskStreams]
      have e1 : (2 * g * 64 + x / 16384) / 64 = 2 * g := by omega
      have e2 : (2 * g * 64 + x / 16384) % 64 = x / 16384 := by omega
      have e3 : 2 * g / 2 = g := by omega
      have e4 : 2 * g % 2 = 0 := by omega
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range, thunk_get_mk]
      simp only [e1, e2, e3, e4]
      exact congrArg K.ofLane (wordLE_keystreamWords _ _ _ _ (by split_ifs <;> omega))
    · rfl
    · rfl
  · funext g f x
    have hm : min 16384 1048576 = 16384 := by norm_num
    simp only [chunkMax, Nat.reduceSub, Nat.reducePow, hm, Nat.reduceDiv]
    split_ifs with h1 h2
    · simp only [tTaskStreams]
      have e1 : ((2 * g + 1) * 64 + x / 16384) / 64 = 2 * g + 1 := by omega
      have e2 : ((2 * g + 1) * 64 + x / 16384) % 64 = x / 16384 := by omega
      have e3 : (2 * g + 1) / 2 = g := by omega
      have e4 : (2 * g + 1) % 2 = 1 := by omega
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range, thunk_get_mk]
      simp only [e1, e2, e3, e4]
      have hf := Nat.mul_le_mul_right (tMasked g (x / 16384) 16384 1048576) (show f ≤ 3 by omega)
      exact congrArg K.ofLane (wordLE_keystreamWords _ _ _ _ (by split_ifs <;> omega))
    · rfl
    · rfl

end PcsQuotient5

namespace V5z.Stream

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

set_option linter.unusedSimpArgs false

-- The coins' number is a closed term of about `2^26`: never evaluate `List.range coinWords5`.
attribute [local irreducible] PcsQuotient5.coinWords5

theorem coinWords5_eq : coinWords5 = 3 * padRows + wLayout.maskDim + tLayout.maskDim := by
  unfold coinWords5; rfl

theorem tLayout_maskDim : tLayout.maskDim = 5 * kerSupportCard := rfl

/-! ## The positions read -/

/-- `T`'s supported `(g, x)` of a place: `kerPlace`'s inverse. -/
def placeInv (p : ℕ) : ℕ × ℕ :=
  if p < 4 * 2 ^ 20 then (p / 2 ^ 20, p % 2 ^ 20) else (4 + (p - 4 * 2 ^ 20) / 2 ^ 11, (p - 4 * 2 ^ 20) % 2 ^ 11)

/-- The positions `T`'s sparse groups mask in a task: `2^14` in the dense groups, `2^11` elsewhere. -/
def maskedOf (g : ℕ) : ℕ := if g < 4 then 2 ^ 14 else 2 ^ 11

/-- **The stream position of `W`'s mask coordinate `q`** (`haLayout 26`'s order: class `(h, a)`, then the place):
lane `2u + a`, word `x' + 2^19 h`. -/
def encW (q : ℕ) : UInt64 × ℕ :=
  let cls := q / 2 ^ 24
  let place := q % 2 ^ 24
  let lane := 2 * (place / 2 ^ 19) + (if cls = 0 then 0 else 1)
  (streamW + lane.toUInt64, place % 2 ^ 19 + (if cls = 2 then 2 ^ 19 else 0))

/-- **The stream position of `T`'s mask coordinate `q`** (`kerLayout`'s order: `5 · place + t`): `t = 0` the `μ` at
lane `2g`, task `x / 2^14`, word `x mod 2^14`; `t = 1 + f` slot `f` at lane `2g + 1`, word
`f · masked + x mod 2^14`. -/
def encT (q : ℕ) : UInt64 × ℕ :=
  let t := q % 5
  let g := (placeInv (q / 5)).1
  let x := (placeInv (q / 5)).2
  if t = 0 then (streamT + ((2 * g).toUInt64 <<< 24) + (x / 2 ^ 14).toUInt64, x % 2 ^ 14)
  else (streamT + ((2 * g + 1).toUInt64 <<< 24) + (x / 2 ^ 14).toUInt64, (t - 1) * maskedOf g + x % 2 ^ 14)

/-- **The stream position of coin word `j`** (completeness's order, `coins5Of`): the padding rows' words `j` of
`STREAM_PADDING`, then `W`'s masks (`encW`), then `T`'s (`encT`). -/
def enc (j : ℕ) : UInt64 × ℕ :=
  if j < 3 * padRows then (streamPadding, j)
  else if j < 3 * padRows + wLayout.maskDim then encW (j - 3 * padRows)
  else encT (j - 3 * padRows - wLayout.maskDim)

/-- The coin word read at a stream position (`enc`'s left inverse, `dec_enc`). -/
def dec (p : UInt64 × ℕ) : ℕ :=
  let s := p.1.toNat
  let i := p.2
  if s = 3 * 2 ^ 56 then i
  else if s < 2 ^ 57 then
    let lane := s - 2 ^ 56
    let cls := if lane % 2 = 0 then 0 else if i < 2 ^ 19 then 1 else 2
    3 * padRows + (i % 2 ^ 19 + 2 ^ 19 * (lane / 2) + 2 ^ 24 * cls)
  else
    let lane := (s - 2 ^ 57) / 2 ^ 24
    let c := (s - 2 ^ 57) % 2 ^ 24
    let g := lane / 2
    let x := c * 2 ^ 14 + (if lane % 2 = 0 then i else i % maskedOf g)
    let t := if lane % 2 = 0 then 0 else 1 + i / maskedOf g
    3 * padRows + wLayout.maskDim + (5 * kerPlace g x + t)

theorem toNat_streamPadding : streamPadding.toNat = 3 * 2 ^ 56 := by decide

theorem toNat_streamW (l : ℕ) (hl : l < 64) : (streamW + l.toUInt64).toNat = 2 ^ 56 + l := by
  simp only [streamW, Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.reduceToNat,
    Nat.reduceMod, Nat.reduceShiftLeft, Nat.reducePow, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mod_succ_eq_iff_lt,
    Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

theorem toNat_streamT (a c : ℕ) (ha : a < 64) (hc : c < 2 ^ 24) :
    (streamT + (a.toUInt64 <<< 24) + c.toUInt64).toNat = 2 ^ 57 + a * 2 ^ 24 + c := by
  simp only [streamT, Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMul, UInt64.toNat_ofNat', Nat.mod_mul_mod,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

theorem placeInv_spec (p : ℕ) (hp : p < 4 * 2 ^ 20 + 28 * 2 ^ 11) :
    (placeInv p).1 < 32 ∧ (placeInv p).2 < 2 ^ 20 ∧ ((placeInv p).1 < 4 ∨ (placeInv p).2 < 2 ^ 11) ∧
      kerPlace (placeInv p).1 (placeInv p).2 = p := by
  simp only [placeInv, kerPlace, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hp ⊢
  split_ifs <;> simp only at * <;> omega

theorem placeInv_kerPlace (g x : ℕ) (h : g < 4 ∧ x < 2 ^ 20 ∨ 4 ≤ g ∧ g < 32 ∧ x < 2 ^ 11) :
    placeInv (kerPlace g x) = (g, x) := by
  simp only [placeInv, kerPlace, Nat.reducePow, Nat.reduceMul]
  split_ifs <;> (ext <;> simp only <;> omega)

/-- **Distinct coins are read at distinct positions**: `dec` inverts `enc` on the coins. -/
theorem dec_enc (j : ℕ) (hj : j < coinWords5) : dec (enc j) = j := by
  rw [coinWords5_eq, wLayout_maskDim, tLayout_maskDim] at hj
  unfold enc
  by_cases h1 : j < 3 * padRows
  · simp only [h1, ↓reduceIte, dec, toNat_streamPadding]
  by_cases h2 : j < 3 * padRows + wLayout.maskDim
  · simp only [h1, h2, ↓reduceIte]
    rw [wLayout_maskDim] at h2
    set q := j - 3 * padRows with hq
    have hq' : q < 3 * 2 ^ 24 := by omega
    have hl : 2 * (q % 2 ^ 24 / 2 ^ 19) + (if q / 2 ^ 24 = 0 then 0 else 1) < 64 := by split_ifs <;> omega
    simp only [encW, dec, toNat_streamW _ hl]
    simp only [Nat.reducePow, Nat.reduceMul] at hq' hl ⊢
    split_ifs <;> omega
  · simp only [h1, h2, ↓reduceIte]
    rw [wLayout_maskDim] at h2 ⊢
    generalize hq : j - 3 * padRows - 3 * 2 ^ 24 = q
    have hq' : q / 5 < 4 * 2 ^ 20 + 28 * 2 ^ 11 := by
      rw [kerSupportCard] at hj; simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hj hq ⊢; omega
    obtain ⟨hg1, hg2, hg3, hk⟩ := placeInv_spec (q / 5) hq'
    unfold encT
    generalize (placeInv (q / 5)).1 = g at hg1 hg3 hk ⊢
    generalize (placeInv (q / 5)).2 = x at hg2 hg3 hk ⊢
    have hc : x / 2 ^ 14 < 2 ^ 24 := by simp only [Nat.reducePow] at hg2 ⊢; omega
    have e5 : x / 2 ^ 14 * 2 ^ 14 + x % 2 ^ 14 = x := Nat.div_add_mod' x _
    by_cases ht : q % 5 = 0
    · simp only [ht, ↓reduceIte]
      unfold dec
      rw [toNat_streamT _ _ (by omega) hc, wLayout_maskDim]
      have hs1 : ¬ (2 ^ 57 + 2 * g * 2 ^ 24 + x / 2 ^ 14 = 3 * 2 ^ 56) := by simp only [Nat.reducePow]; omega
      have hs2 : ¬ (2 ^ 57 + 2 * g * 2 ^ 24 + x / 2 ^ 14 < 2 ^ 57) := by simp only [Nat.reducePow]; omega
      have e1 : (2 ^ 57 + 2 * g * 2 ^ 24 + x / 2 ^ 14 - 2 ^ 57) / 2 ^ 24 = 2 * g := by
        simp only [Nat.reducePow]; omega
      have e2 : (2 ^ 57 + 2 * g * 2 ^ 24 + x / 2 ^ 14 - 2 ^ 57) % 2 ^ 24 = x / 2 ^ 14 := by
        simp only [Nat.reducePow]; omega
      simp only [hs1, hs2, ↓reduceIte, e1, e2, show 2 * g % 2 = 0 by omega, show 2 * g / 2 = g by omega, e5, hk]
      simp only [Nat.reducePow, Nat.reduceMul] at hq ⊢
      omega
    · have hm : x % 2 ^ 14 < maskedOf g := by
        simp only [maskedOf, Nat.reducePow] at hg2 hg3 ⊢; split_ifs <;> omega
      have hm0 : 0 < maskedOf g := by simp only [maskedOf]; split_ifs <;> omega
      simp only [ht, ↓reduceIte]
      unfold dec
      rw [toNat_streamT _ _ (by omega) hc, wLayout_maskDim]
      have hs1 : ¬ (2 ^ 57 + (2 * g + 1) * 2 ^ 24 + x / 2 ^ 14 = 3 * 2 ^ 56) := by simp only [Nat.reducePow]; omega
      have hs2 : ¬ (2 ^ 57 + (2 * g + 1) * 2 ^ 24 + x / 2 ^ 14 < 2 ^ 57) := by simp only [Nat.reducePow]; omega
      have e1 : (2 ^ 57 + (2 * g + 1) * 2 ^ 24 + x / 2 ^ 14 - 2 ^ 57) / 2 ^ 24 = 2 * g + 1 := by
        simp only [Nat.reducePow]; omega
      have e2 : (2 ^ 57 + (2 * g + 1) * 2 ^ 24 + x / 2 ^ 14 - 2 ^ 57) % 2 ^ 24 = x / 2 ^ 14 := by
        simp only [Nat.reducePow]; omega
      have e3 : ((q % 5 - 1) * maskedOf g + x % 2 ^ 14) % maskedOf g = x % 2 ^ 14 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      have e4 : ((q % 5 - 1) * maskedOf g + x % 2 ^ 14) / maskedOf g = q % 5 - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt hm, Nat.add_zero]
      simp only [hs1, hs2, ↓reduceIte, e1, e2, show (2 * g + 1) % 2 = 1 by omega, show (2 * g + 1) / 2 = g by omega,
        show ¬ ((1 : ℕ) = 0) by omega, e3, e4, e5, hk]
      simp only [Nat.reducePow, Nat.reduceMul] at hq ⊢
      omega

/-- **`enc` is injective on the coins**: distinct coin words are read at distinct stream positions. -/
theorem enc_injective (j j' : ℕ) (hj : j < coinWords5) (hj' : j' < coinWords5) (h : enc j = enc j') : j = j' := by
  rw [← dec_enc j hj, ← dec_enc j' hj', h]

/-! ## The coins read from a stream -/

/-- **A stream reads `ws` at the prover's positions**: coin word `j` (completeness's order) is the stream's word at
`enc j`. -/
def ReadsAs (σ : UInt64 → ℕ → UInt64) (ws : List UInt64) : Prop :=
  ∀ j < coinWords5, σ (enc j).1 (enc j).2 = ws.getD j 0

variable {σ : UInt64 → ℕ → UInt64} {ws : List UInt64}

theorem read_pad (hσ : ReadsAs σ ws) (n : ℕ) (hn : n < 3 * padRows) : σ streamPadding n = ws.getD n 0 := by
  have h := hσ n (by rw [coinWords5_eq]; omega)
  simp only [enc, hn, ↓reduceIte] at h
  exact h

theorem read_W (hσ : ReadsAs σ ws) (q : ℕ) (hq : q < 3 * 2 ^ 24) :
    σ (encW q).1 (encW q).2 = ws.getD (3 * padRows + q) 0 := by
  have h := hσ (3 * padRows + q) (by rw [coinWords5_eq, wLayout_maskDim]; omega)
  simp only [enc, wLayout_maskDim, show ¬ (3 * padRows + q < 3 * padRows) by omega,
    show 3 * padRows + q < 3 * padRows + 3 * 2 ^ 24 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h
  exact h

theorem read_T (hσ : ReadsAs σ ws) (q : ℕ) (hq : q < 5 * kerSupportCard) :
    σ (encT q).1 (encT q).2 = ws.getD (3 * padRows + wLayout.maskDim + q) 0 := by
  have h := hσ (3 * padRows + wLayout.maskDim + q) (by rw [coinWords5_eq, tLayout_maskDim]; omega)
  simp only [enc, show ¬ (3 * padRows + wLayout.maskDim + q < 3 * padRows) by omega,
    show ¬ (3 * padRows + wLayout.maskDim + q < 3 * padRows + wLayout.maskDim) by omega, ↓reduceIte,
    show 3 * padRows + wLayout.maskDim + q - 3 * padRows - wLayout.maskDim = q by omega] at h
  exact h

theorem pad_agree (hσ : ReadsAs σ ws) :
    (RunCoins.ofStream σ 24 padRows).pad = (RunCoins.ofCoins5 (coins5Of ws)).pad := by
  funext k
  simp only [RunCoins.ofStream, RunCoins.ofCoins5, coins5Of]
  by_cases hk : k < padRows
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    rw [read_pad hσ _ (by omega), read_pad hσ _ (by omega), read_pad hσ _ (by omega)]
  · simp only [hk, ↓reduceIte, ↓reduceDIte]

theorem encW_eq (q a b : ℕ) (h1 : 2 * (q % 2 ^ 24 / 2 ^ 19) + (if q / 2 ^ 24 = 0 then 0 else 1) = a)
    (h2 : q % 2 ^ 24 % 2 ^ 19 + (if q / 2 ^ 24 = 2 then 2 ^ 19 else 0) = b) : encW q = (streamW + a.toUInt64, b) := by
  subst h1 h2; rfl

theorem agree_W (hσ : ReadsAs σ ws) (q a b : ℕ) (hq : q < 3 * 2 ^ 24)
    (h1 : 2 * (q % 2 ^ 24 / 2 ^ 19) + (if q / 2 ^ 24 = 0 then 0 else 1) = a)
    (h2 : q % 2 ^ 24 % 2 ^ 19 + (if q / 2 ^ 24 = 2 then 2 ^ 19 else 0) = b) :
    K.ofLane (σ (streamW + a.toUInt64) b) = K.ofLane (ws.getD (3 * padRows + q) 0) := by
  rw [← read_W hσ q hq, encW_eq q a b h1 h2]

theorem maskW_agree (hσ : ReadsAs σ ws) :
    (RunCoins.ofStream σ 24 padRows).maskW = (RunCoins.ofCoins5 (coins5Of ws)).maskW := by
  funext i
  simp only [RunCoins.ofStream, RunCoins.ofCoins5, haMaskWord, haMaskSel, finOpt, coins5Of, PcsQuotient5.laneFold,
    Nat.reduceAdd, Nat.reduceSub, Nat.shiftRight_eq_div_pow]
  split_ifs <;> (try simp only [Option.elim, Fin.val_mk])
  all_goals first
    | rfl
    | (exfalso; simp only [Nat.reducePow, Nat.reduceMul] at *; omega)
    | (exact agree_W hσ _ _ _ (by simp only [Nat.reducePow, Nat.reduceMul] at *; omega)
        (by simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod] at *; split_ifs <;> omega)
        (by simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod] at *; split_ifs <;> omega))

/-- `T`'s supported positions: every in-lane position of the groups `0–3`, the first `2^11` of the others. -/
def Supp (g x : ℕ) : Prop := g < 32 ∧ x < 2 ^ 20 ∧ (g < 4 ∨ x < 2 ^ 11)

theorem tMasked_eq {g x : ℕ} (hs : Supp g x) : tMasked g (x / 2 ^ 14) (2 ^ 14) (2 ^ 20) = maskedOf g := by
  obtain ⟨_, hx, hs⟩ := hs
  simp only [tMasked, PcsQuotient5.maskGroups, PcsQuotient5.maskRun, maskedOf, Nat.reducePow] at hx hs ⊢
  by_cases h4 : g < 4
  · simp only [h4, ↓reduceIte]
  · have h0 : x / 16384 = 0 := by omega
    simp only [h4, ↓reduceIte, h0, Nat.zero_mul, Nat.sub_zero]
    decide

theorem lt_maskedOf {g x : ℕ} (hs : Supp g x) : x % 2 ^ 14 < maskedOf g := by
  obtain ⟨_, hx, hs⟩ := hs
  simp only [maskedOf, Nat.reducePow] at hx hs ⊢
  split_ifs <;> omega

theorem kerPlace_lt {g x : ℕ} (hs : Supp g x) : kerPlace g x < kerSupportCard := by
  obtain ⟨hg, hx, hs⟩ := hs
  simp only [kerPlace, kerSupportCard, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hx hs ⊢
  split_ifs <;> omega

theorem encT_mu {g x : ℕ} (hs : Supp g x) :
    encT (5 * kerPlace g x) = (streamT + ((2 * g).toUInt64 <<< 24) + (x / 2 ^ 14).toUInt64, x % 2 ^ 14) := by
  have hp := placeInv_kerPlace g x (by obtain ⟨h1, h2, h3⟩ := hs; omega)
  unfold encT
  rw [show 5 * kerPlace g x % 5 = 0 by omega, show 5 * kerPlace g x / 5 = kerPlace g x by omega, hp]
  rfl

theorem encT_free {g x f : ℕ} (hs : Supp g x) (hf : f < 4) :
    encT (5 * kerPlace g x + 1 + f) =
      (streamT + ((2 * g + 1).toUInt64 <<< 24) + (x / 2 ^ 14).toUInt64, f * maskedOf g + x % 2 ^ 14) := by
  have hp := placeInv_kerPlace g x (by obtain ⟨h1, h2, h3⟩ := hs; omega)
  unfold encT
  rw [show (5 * kerPlace g x + 1 + f) % 5 = 1 + f by omega, show (5 * kerPlace g x + 1 + f) / 5 = kerPlace g x by omega,
    hp]
  simp only [show ¬ (1 + f = 0) by omega, ↓reduceIte, show 1 + f - 1 = f by omega]

theorem chunk_eq : min chunkMax (2 ^ 20) = 2 ^ 14 := by simp only [chunkMax]; norm_num

theorem muT_agree (hσ : ReadsAs σ ws) {g x : ℕ} (hs : Supp g x) :
    (RunCoins.ofStream σ 24 padRows).muT g x = (RunCoins.ofCoins5 (coins5Of ws)).muT g x := by
  have hc := hs
  obtain ⟨hg, hx, -⟩ := hc
  have hk := kerPlace_lt hs
  simp only [RunCoins.ofStream, RunCoins.ofCoins5, kerMu, finOpt, coins5Of, chunk_eq,
    Nat.reduceSub, chunk_eq, tMasked_eq hs, lt_maskedOf hs, hg, hx, and_self, ↓reduceIte,
    show 5 * kerPlace g x < 5 * kerSupportCard by omega, ↓reduceDIte, Option.elim, Fin.val_mk]
  rw [← read_T hσ _ (by omega), encT_mu hs]

theorem freeT_agree (hσ : ReadsAs σ ws) {g x : ℕ} (hs : Supp g x) (f : ℕ) (hf : f < 4) :
    (RunCoins.ofStream σ 24 padRows).freeT g f x = (RunCoins.ofCoins5 (coins5Of ws)).freeT g f x := by
  have hc := hs
  obtain ⟨hg, hx, -⟩ := hc
  have hk := kerPlace_lt hs
  simp only [RunCoins.ofStream, RunCoins.ofCoins5, kerFree, finOpt, coins5Of, chunk_eq,
    Nat.reduceSub, chunk_eq, tMasked_eq hs, lt_maskedOf hs, hg, hx, hf, and_self, ↓reduceIte,
    show 5 * kerPlace g x + 1 + f < 5 * kerSupportCard by omega, ↓reduceDIte, Option.elim, Fin.val_mk]
  rw [← read_T hσ _ (by omega), encT_free hs hf]

/-! ## The prover reads its coins only where the layouts mask -/

theorem supp_of_masked {g x : ℕ} (hg : g < 32) (hx : x < 2 ^ 20) (h : MaskKer.masked 24 g x = true) : Supp g x := by
  refine ⟨hg, hx, ?_⟩
  have hm : min (2 ^ 11) (2 ^ 20) = 2 ^ 11 := by norm_num
  simp only [MaskKer.masked, MaskKer.maskGroups, MaskKer.maskRun, MaskKer.kernelBits, Bool.or_eq_true,
    decide_eq_true_eq, Nat.reduceSub, hm] at h
  rcases h with h | h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr h

/-- **`T`'s table reads `μ` and the `a = 1` words only at supported positions** (`MaskKer.embed` at `m = 24`). -/
theorem embed_congr (dt : MaskKer.TData) {r r' : RunCoins}
    (h : ∀ g x, Supp g x → r.muT g x = r'.muT g x ∧ ∀ f < 4, r.freeT g f x = r'.freeT g f x) :
    MaskKer.embed 24 dt r = MaskKer.embed 24 dt r' := by
  unfold MaskKer.embed
  refine congrArg (Array.ofFn (n := 2 ^ (24 + 4))) (funext fun i ↦ ?_)
  have hi := i.isLt
  simp only [MaskKer.kernelBits, Nat.reduceSub, Nat.reduceAdd]
  have hg32 : (i : ℕ) / 2 ^ 22 / 2 < 32 := by simp only [Nat.reducePow, Nat.reduceAdd] at hi ⊢; omega
  have hx20 : (i : ℕ) % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
  have hf4 : (i : ℕ) / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hon : MaskKer.masked 24 ((i : ℕ) / 2 ^ 22 / 2) ((i : ℕ) % 2 ^ 20) = true
  · obtain ⟨h1, h2⟩ := h _ _ (supp_of_masked hg32 hx20 hon)
    rw [h1, h2 _ hf4]
  · rw [Bool.not_eq_true] at hon
    simp only [hon, Bool.false_eq_true, ↓reduceIte]

/-- **The prover reads its coins through three things**: the padding rows' words (`pad`), `W`'s mask words
(`maskW`) and `T`'s table (`MaskKer.embed`). -/
theorem proveWithPcs5_congr {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) {Hd : Type}
    (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) {r r' : RunCoins}
    (hp : r.pad = r'.pad) (hw : r.maskW = r'.maskW)
    (he : ∀ dt, MaskKer.embed c.cellVars dt r = MaskKer.embed c.cellVars dt r') :
    proveWithPcs5 F pcs fuel c stmt cells₀ r = proveWithPcs5 F pcs fuel c stmt cells₀ r' := by
  have h1 : padCells c cells₀ r = padCells c cells₀ r' := by simp only [padCells, hp]
  have h2 : ∀ uC vC, witnessTable5 uC vC r = witnessTable5 uC vC r' := fun _ _ ↦ by simp only [witnessTable5, hw]
  simp only [proveWithPcs5, h1, h2, he]

theorem circuit5_cellVars : circuit5.cellVars = 24 := PcsQuotient5.Accept5.hc5_cellVars

/-- **The proof from a stream is the proof from the words it reads**: if `σ` reads `ws` at the prover's positions,
the deployed prover (any PCS) makes the same proof with the coins `RunCoins.ofStream σ 24 padRows` as with
`RunCoins.ofCoins5 (coins5Of ws)`. -/
theorem prove_ofStream {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) {Hd : Type}
    (pcs : PcsOps m Hd) (fuel : ℕ) (stmt : Statement) (cells₀ : Array K) (hσ : ReadsAs σ ws) :
    proveWithPcs5 F pcs fuel circuit5 stmt cells₀ (RunCoins.ofStream σ 24 padRows) =
      proveWithPcs5 F pcs fuel circuit5 stmt cells₀ (RunCoins.ofCoins5 (coins5Of ws)) :=
  proveWithPcs5_congr F pcs fuel circuit5 stmt cells₀ (pad_agree hσ) (maskW_agree hσ) fun dt ↦ by
    rw [circuit5_cellVars]
    exact embed_congr dt fun g x hs ↦ ⟨muT_agree hσ hs, fun f hf ↦ freeT_agree hσ hs f hf⟩

/-! ## The deployed coins -/

theorem circuit5_padRows : circuit5.padRows = padRows := by
  rw [HalfCircuit.padRows, show circuit5.logRows = 22 from PcsQuotient5.Accept5.hc5_logRows,
    V5z.Values.circuit5_usedRows, Kc5Circuit.usedR_eq_count]
  rfl

/-- **The deployed prover's coins are read from the keystream function of its key** (`RunCoins.ofKey`, as the
differential test runs it at `circuit5.cellVars`, `circuit5.padRows`). -/
theorem deployed_coins (key : List UInt8) :
    RunCoins.ofKey key circuit5.cellVars circuit5.padRows = RunCoins.ofStream (chachaStream key) 24 padRows := by
  rw [circuit5_cellVars, circuit5_padRows, ofKey_eq_ofStream]

/-- **The words the prover reads from a stream**, in completeness's order. -/
def readWords (σ : UInt64 → ℕ → UInt64) : List UInt64 :=
  List.ofFn (n := coinWords5) fun j ↦ σ (enc j.val).1 (enc j.val).2

theorem readsAs_readWords (σ : UInt64 → ℕ → UInt64) : ReadsAs σ (readWords σ) := fun j hj ↦ by
  rw [readWords, V5z.Coins.getD_ofFn_eq _ ⟨j, hj⟩ j rfl]

/-- **The deployed proof is the theorems' proof of the words its keystream gives at the read positions**: with the
key `key`, the deployed prover (`RunCoins.ofKey`) makes the proof the theorems' prover (`RunCoins.ofCoins5`) makes
of the coins `coins5Of (readWords (chachaStream key))`, for any PCS. -/
theorem deployed_prove {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) {Hd : Type}
    (pcs : PcsOps m Hd) (fuel : ℕ) (stmt : Statement) (cells₀ : Array K) (key : List UInt8) :
    proveWithPcs5 F pcs fuel circuit5 stmt cells₀ (RunCoins.ofKey key circuit5.cellVars circuit5.padRows) =
      proveWithPcs5 F pcs fuel circuit5 stmt cells₀
        (RunCoins.ofCoins5 (coins5Of (readWords (chachaStream key)))) := by
  rw [deployed_coins, prove_ofStream F pcs fuel stmt cells₀ (readsAs_readWords _)]

/-! ## An ideal stream -/

/-- **The ideal stream of words `ws`**: `ws`'s word `j` at the position `enc j` where the prover reads coin `j`, zero
at every other position. For uniform `ws` it is a uniform function on the positions read (distinct:
`enc_injective`). -/
def idealStream (ws : List UInt64) (st : UInt64) (i : ℕ) : UInt64 :=
  if dec (st, i) < coinWords5 ∧ enc (dec (st, i)) = (st, i) then ws.getD (dec (st, i)) 0 else 0

theorem idealStream_reads (ws : List UInt64) : ReadsAs (idealStream ws) ws := fun j hj ↦ by
  simp only [idealStream, Prod.mk.eta, dec_enc j hj, hj, true_and, ↓reduceIte]

/-- **The deployed prover's experiment with a stream** `S ws` of the model's uniform words `ws` (`rawCoins5`, the
words the prover reads): the prover's coins are `RunCoins.ofStream (S ws)`, as the deployed prover reads its
keystream (`deployed_coins`), then the distinguisher, against the lazily sampled permutation. -/
noncomputable def streamExperiment5 (S : List UInt64 → UInt64 → ℕ → UInt64) (stmt : Statement) (w : Secret)
    (D : Distinguisher5) : ProbComp Bool :=
  runWithRandomPermutation do
    let ws ← rawCoins5
    D (← proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel circuit5 stmt (cells5 w)
      (RunCoins.ofStream (S ws) 24 padRows))

/-- **With a stream that reads uniform words at the prover's positions, the deployed prover's experiment is zero
knowledge's real experiment in law.** -/
theorem streamExperiment5_eqd (S : List UInt64 → UInt64 → ℕ → UInt64) (hS : ∀ ws, ReadsAs (S ws) ws)
    (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    streamExperiment5 S stmt w D =ᵈ realExperiment5 stmt w D := by
  have hp := fun ws ↦ prove_ofStream queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel stmt
    (cells5 w) (hS ws)
  have e : streamExperiment5 S stmt w D = runWithRandomPermutation (PcsQuotient5.sampleCoins5 >>= fun coins ↦
      proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel circuit5 stmt (cells5 w)
        (RunCoins.ofCoins5 coins) >>= D) := by
    simp only [streamExperiment5, PcsQuotient5.sampleCoins5, bind_map_left, hp]
  rw [e, V5z.Coins.realExperiment5_eq]
  refine (V5z.Coins.sampler_swap₀ _).trans ?_
  simp only [V5z.Coins.realProof5, bind_assoc]
  exact EvalDistEq.refl _

/-- **Statistical zero knowledge of the deployed prover with a stream** `S` (`ZeroKnowledgeWith5` with
`streamExperiment5 S` in place of the real experiment). -/
def ZeroKnowledgeStream5 (S : List UInt64 → UInt64 → ℕ → UInt64) {St : Type} (s₀ : St)
    (sim : Statement → StateT St ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT St ProbComp)) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w →
  ∀ (D : Distinguisher5) (Q : ℕ), (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    Pr{let b ← streamExperiment5 S stmt w D}[b = true] ≤
        Pr{let b ← idealExperiment5 s₀ sim simOracle stmt D}[b = true] + ζ Q ∧
      Pr{let b ← idealExperiment5 s₀ sim simOracle stmt D}[b = true] ≤
        Pr{let b ← streamExperiment5 S stmt w D}[b = true] + ζ Q

/-- **Zero knowledge transfers to every stream reading uniform words at the prover's positions.** -/
theorem zeroKnowledgeStream_of {S : List UInt64 → UInt64 → ℕ → UInt64} (hS : ∀ ws, ReadsAs (S ws) ws)
    {St : Type} {s₀ : St} {sim : Statement → StateT St ProbComp (Option Proof5)}
    {simOracle : QueryImpl RandomPermutationOracles (StateT St ProbComp)} {ζ : ℕ → ℝ≥0∞}
    (h : ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) s₀ sim simOracle ζ) :
    ZeroKnowledgeStream5 S s₀ sim simOracle ζ := by
  intro stmt w hrel D Q hQ
  rw [(streamExperiment5_eqd S hS stmt w D).prEvent_eq fun b ↦ b = true]
  exact h stmt w hrel D Q hQ

end V5z.Stream

/-- info: 'V5z.Stream.zeroKnowledgeStream_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.Stream.zeroKnowledgeStream_of

/-- info: 'V5z.Stream.deployed_prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.Stream.deployed_prove

/-- info: 'V5z.Stream.idealStream_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.Stream.idealStream_reads
