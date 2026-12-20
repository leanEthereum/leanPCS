-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). Keccak-256, the lazily sampled permutation and the lanes' bytes are
-- leanerVM's (`mumbai`, 6175f1a0, MIT OR Apache-2.0: `Statement/Keccak.lean`, `Statement/RandomPermutation.lean`,
-- `common/Common/Lanes.lean`); a level-0 leaf is hashed as `Statement/Prover/Run.lean`'s `leafDigestsM` hashes it.
import MerkleHide.Defs
import Common.Lanes
import Statement.Field

/-!
# Keccak-256 of a level-0 leaf as a chain

A level-0 leaf is a row of `64` words of `K` (`512` bytes, `r.flatMap kBytes`), hashed by Keccak-256 over the
permutation (`keccak256With F`, `leafDigestsM`): `⌊512 / 136⌋ = 3` whole blocks, then the padded last block of the
remaining `104` bytes, four calls of `π`. As a `Chain KeccakState (List K) Digest 3` (`keccakChain`):

* `start r`: the zero state with the first block (the first `136` bytes, the first `17` words) XORed into its rate;
* `next k y r`: the output `y` with block `k + 1` XORed into its rate (blocks `1`, `2` whole, block `3` the
  `padBlock` of the last `104` bytes);
* `out y`: the digest, the first four lanes.

What the hiding bound uses:

* **`keccak256With_row`**: `keccak256With F` of a `64`-word row is the chain's four calls of `F`, in any lawful
  monad; **`keccak256With_fwd`**: over the game's forward call, `keccakChain.out <$> chainHash keccakChain r`.
* **`next_injective`**: `next k · r` is injective (XORing a block is an involution, `absorbIn_absorbIn`).
* **`card_keccakState`** (`2 ^ 1600`), **`card_out_fibre`** (every digest's fibre has `2 ^ 1344` states),
  **`card_digest`** (`2 ^ 256`), for any `Fintype` instance.
* **`start_eq_firstState`**: `start r` is `firstState` of the row's first `17` words (`V5zCore.firstBlock` for a
  committed table's leaf), and `firstState` is injective (`firstState_injective`); so
  **`start_eq_start_iff`**: `start r = start r' ↔ r.take 17 = r'.take 17`.
* **`run_liftComp_worldImpl`**: a computation of the model's oracles (`RandomPermutationOracles`), lifted into the
  game's (`GSpec KeccakState DQ DA`), run against `worldImpl D ω (fun _ ↦ [])` from `(E, ds)`, is its run against
  `lazyRandomPermutationOracles` from `E`, the data oracle's state left at `ds`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

set_option linter.concreteInstances false

namespace MerkleHide

namespace KeccakLeaf

/-! ## The chain -/

/-- **The bytes of a row**, as `leafDigestsM` hashes them. -/
def bytes (r : List K) : List UInt8 := r.flatMap kBytes

/-- **A block XORed into the rate** of a state: the input `absorbBlockWith` passes to `π`. -/
def absorbIn (s : KeccakState) (b : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then Keccak.lane s i ^^^ leLane b i else Keccak.lane s i

/-- The zero state, Keccak-256's start. -/
def zeroState : KeccakState := Vector.replicate 25 0

/-- **Block `k + 1`** of a `512`-byte string: blocks `1` and `2` whole, block `3` the padded last `104` bytes (as
`absorbWith` cuts them). -/
def block : Fin 3 → List UInt8 → List UInt8
  | ⟨0, _⟩, d => (d.drop rate).take rate
  | ⟨1, _⟩, d => ((d.drop rate).drop rate).take rate
  | ⟨2, _⟩, d => padBlock (((d.drop rate).drop rate).drop rate)
  | ⟨_ + 3, h⟩, _ => absurd h (by omega)

/-- **Keccak-256 of a level-0 leaf as a chain** of four calls of `π`. -/
def keccakChain : Chain KeccakState (List K) Digest 3 where
  start r := absorbIn zeroState ((bytes r).take rate)
  next k y r := absorbIn y (block k (bytes r))
  out y := #v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3]

theorem absorbBlockWith_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (s : KeccakState)
    (b : List UInt8) : absorbBlockWith π s b = π (absorbIn s b) := rfl

/-! ## Keccak-256 of a row is the chain -/

theorem bytes_eq_lanesBytes (r : List K) : bytes r = LeanVM.Rpm.lanesBytes (r.map K.lane) := by
  simp only [bytes, LeanVM.Rpm.lanesBytes, List.flatMap_map]
  rfl

theorem length_bytes (r : List K) : (bytes r).length = 8 * r.length := by
  rw [bytes_eq_lanesBytes, LeanVM.Rpm.length_lanesBytes, List.length_map]

theorem absorbWith_succ {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (n : ℕ)
    (s : KeccakState) (d : List UInt8) :
    absorbWith π (n + 1) s d = (do
      let s ← absorbBlockWith π s (d.take rate)
      absorbWith π n s (d.drop rate)) := rfl

theorem absorbWith_zero {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (s : KeccakState) (d : List UInt8) :
    absorbWith π 0 s d = absorbBlockWith π s (padBlock d) := rfl

/-- **Keccak-256 of a `64`-word row over any `F`, in any lawful monad, is the chain's four calls.** -/
theorem keccak256With_row {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    (r : List K) (hr : r.length = 64) :
    KeccakHash.keccak256With F (r.flatMap kBytes) = (do
      let y ← F (keccakChain.start r)
      let y ← F (keccakChain.next 0 y r)
      let y ← F (keccakChain.next 1 y r)
      let y ← F (keccakChain.next 2 y r)
      pure (keccakChain.out y)) := by
  show KeccakHash.keccak256With F (bytes r) = _
  have h : (bytes r).length / rate = 2 + 1 := by rw [length_bytes, hr]; rfl
  simp only [KeccakHash.keccak256With, h, absorbWith_succ, absorbWith_zero, absorbBlockWith_eq, bind_assoc]
  rfl

/-- `List.finRange 3`, listed. -/
theorem finRange_three : List.finRange 3 = [0, 1, 2] := by decide

/-- **The game's chain hash of a `64`-word row is Keccak-256 over the game's forward call**, mapped by `out`. -/
theorem keccak256With_fwd {DQ DA : Type} (r : List K) (hr : r.length = 64) :
    KeccakHash.keccak256With (fwd (DQ := DQ) (DA := DA)) (r.flatMap kBytes) = keccakChain.out <$> chainHash keccakChain r := by
  rw [keccak256With_row _ r hr, chainHash, finRange_three]
  simp only [List.foldlM_cons, List.foldlM_nil, map_bind, bind_pure, bind_pure_comp]

/-! ## Injectivity of the next inputs -/

theorem lane_eq (s : KeccakState) (i : ℕ) (hi : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, Array.getD, hi]

theorem absorbIn_getElem (s : KeccakState) (b : List UInt8) (i : ℕ) (hi : i < 25) :
    (absorbIn s b)[i] = if i < 17 then s[i] ^^^ leLane b i else s[i] := by
  simp [absorbIn, lane_eq _ _ hi]

/-- XORing a block twice is the identity. -/
theorem absorbIn_absorbIn (s : KeccakState) (b : List UInt8) : absorbIn (absorbIn s b) b = s := by
  ext i hi
  rw [absorbIn_getElem _ _ _ hi, absorbIn_getElem _ _ _ hi]
  split_ifs <;> simp [UInt64.xor_assoc]

theorem absorbIn_injective (b : List UInt8) : Function.Injective fun s ↦ absorbIn s b := fun s s' h ↦ by
  have := congrArg (fun s ↦ absorbIn s b) h
  simpa only [absorbIn_absorbIn] using this

/-- **`next k · r` is injective.** -/
theorem next_injective (k : Fin 3) (r : List K) : Function.Injective fun y ↦ keccakChain.next k y r :=
  absorbIn_injective _

/-! ## Cardinalities -/

/-- A vector of `n` words as `n` residues. -/
def vecEquiv (n : ℕ) : Vector UInt64 n ≃ (Fin n → Fin (2 ^ 64)) where
  toFun v i := v[i].toFin
  invFun f := Vector.ofFn fun i ↦ UInt64.ofFin (f i)
  left_inv v := by ext i hi; simp
  right_inv f := by funext i; simp

theorem card_vec (n : ℕ) [Fintype (Vector UInt64 n)] : Fintype.card (Vector UInt64 n) = 2 ^ (64 * n) := by
  rw [Fintype.card_congr (vecEquiv n), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- **`|KeccakState| = 2 ^ 1600`**, for any instance. -/
theorem card_keccakState [Fintype KeccakState] : Fintype.card KeccakState = 2 ^ 1600 := by
  rw [card_vec 25, show 64 * 25 = 1600 by norm_num]

/-- **`|Digest| = 2 ^ 256`**, for any instance. -/
theorem card_digest [Fintype Digest] : Fintype.card Digest = 2 ^ 256 := by
  rw [card_vec 4, show 64 * 4 = 256 by norm_num]

theorem out_getElem (y : KeccakState) (i : ℕ) (hi : i < 4) : (keccakChain.out y)[i] = y[i] := by
  rw [← lane_eq _ _ (by omega)]
  obtain _ | _ | _ | _ | i := i
  all_goals first | rfl | omega

/-- A digest's fibre of `out` as the other `21` lanes. -/
def fibreEquiv (d : Digest) : {y : KeccakState // keccakChain.out y = d} ≃ (Fin 21 → Fin (2 ^ 64)) where
  toFun y j := (y.1[j.val + 4]).toFin
  invFun f := ⟨Vector.ofFn fun i ↦ if h : i.val < 4 then d[i.val] else UInt64.ofFin (f ⟨i.val - 4, by omega⟩), by
    ext i hi
    rw [out_getElem _ _ hi]
    simp [hi]⟩
  left_inv y := by
    obtain ⟨y, rfl⟩ := y
    apply Subtype.ext
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    split_ifs with h
    · exact out_getElem _ _ h
    · simp [show i - 4 + 4 = i by omega]
  right_inv f := by
    funext j
    simp

/-- **Every digest's fibre of `out` has `2 ^ 1344` states**, for any instance. -/
theorem card_out_fibre [Fintype KeccakState] (d : Digest) :
    (Finset.univ.filter fun y : KeccakState ↦ keccakChain.out y = d).card = 2 ^ 1344 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fibreEquiv d), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, show 64 * 21 = 1344 by norm_num]

/-! ## The first block -/

/-- **The state of a first block of `17` words**: the words' lanes in the rate's `17` lanes, zeros after. -/
def firstState (b : Fin 17 → K) : KeccakState :=
  Vector.ofFn fun i ↦ if h : i.val < 17 then (b ⟨i.val, h⟩).lane else 0

theorem lane_injective : Function.Injective K.lane := fun _ _ h ↦
  BF64.toBitVec_injective (congrArg UInt64.toBitVec h)

/-- **`firstState` is injective.** -/
theorem firstState_injective : Function.Injective firstState := fun b b' h ↦ by
  funext j
  have := congrArg (fun s : KeccakState ↦ s[j.val]) h
  simp [firstState] at this
  exact lane_injective this

theorem take_lanesBytes (l : List UInt64) (n : ℕ) :
    (LeanVM.Rpm.lanesBytes l).take (8 * n) = LeanVM.Rpm.lanesBytes (l.take n) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [LeanVM.Rpm.lanesBytes_cons, show 8 * (n + 1) = 8 + 8 * n by ring, List.take_append,
        List.take_of_length_le (by rw [LeanVM.Rpm.wordBytes_len]; omega), LeanVM.Rpm.wordBytes_len,
        show 8 + 8 * n - 8 = 8 * n by omega, ih, List.take_succ_cons, LeanVM.Rpm.lanesBytes_cons]

/-- **`start r` is the state of the row's first `17` words**: for a committed table's leaf `π`, the state of
`V5zCore.firstBlock t π`. -/
theorem start_eq_firstState (r : List K) (hr : 17 ≤ r.length) :
    keccakChain.start r = firstState fun j ↦ r.getD j 0 := by
  ext i hi
  simp only [keccakChain]
  rw [absorbIn_getElem _ _ _ hi]
  simp only [firstState, Vector.getElem_ofFn, zeroState, Vector.getElem_replicate]
  split_ifs with h
  · rw [UInt64.zero_xor, bytes_eq_lanesBytes, show rate = 8 * 17 from rfl, take_lanesBytes,
      LeanVM.Rpm.leLane_lanesBytes _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, show i < r.length by omega]
  · rfl

/-- **The first block determines the first `17` words and nothing else.** -/
theorem start_eq_start_iff (r r' : List K) (hr : 17 ≤ r.length) (hr' : 17 ≤ r'.length) :
    keccakChain.start r = keccakChain.start r' ↔ r.take 17 = r'.take 17 := by
  rw [start_eq_firstState r hr, start_eq_firstState r' hr', firstState_injective.eq_iff]
  constructor
  · intro h
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    have hi : i < 17 := by simp at h1; omega
    have := congrFun h ⟨i, hi⟩
    simpa [List.getD_eq_getElem?_getD, show i < r.length by omega, show i < r'.length by omega] using this
  · intro h
    funext j
    have := congrArg (fun l : List K ↦ l.getD j 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, j.isLt] using this

/-! ## The model's oracles in the game -/

section Bridge

variable {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω)

theorem permWith_nil : permWith (S := KeccakState) [] = lazyRandomPermutation := by
  funext q
  cases q <;> simp only [permWith, lazyRandomPermutation, List.append_nil] <;> congr 1

theorem worldImpl_inl_run (t : RandomPermutationOracles.Domain) (E : PermutationEdges KeccakState) (ds : DS) :
    (worldImpl D ω (fun _ ↦ []) (Sum.inl t)).run (E, ds) =
      (fun p ↦ (p.1, (p.2, ds))) <$> (lazyRandomPermutationOracles t).run E := by
  rcases t with n | q
  · simp [worldImpl, lazyRandomPermutationOracles]
  · simp [worldImpl, lazyRandomPermutationOracles, permWith_nil]

/-- **The model's oracles inside the game**: a computation of `RandomPermutationOracles`, lifted into the game's
oracles and run against `worldImpl D ω (fun _ ↦ [])` from `(E, ds)`, is its run against
`lazyRandomPermutationOracles` from `E`, the data oracle's state left at `ds`. -/
theorem run_liftComp_worldImpl {α : Type} (oa : OracleComp RandomPermutationOracles α)
    (E : PermutationEdges KeccakState) (ds : DS) :
    (simulateQ (worldImpl D ω fun _ ↦ []) (liftComp oa (GSpec KeccakState DQ DA))).run (E, ds) =
      (fun p ↦ (p.1, (p.2, ds))) <$> (simulateQ lazyRandomPermutationOracles oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure x => simp
  | query_bind t k ih =>
    have hq : liftComp (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _)
        (GSpec KeccakState DQ DA) =
        (liftM ((GSpec KeccakState DQ DA).query (Sum.inl t)) : OracleComp (GSpec KeccakState DQ DA) _) := by
      rw [liftComp_liftM_query]
      rcases t with n | q <;> rfl
    rw [liftComp_bind, simulateQ_bind, hq, simulateQ_spec_query, StateT.run_bind, worldImpl_inl_run,
      bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2

end Bridge

/-! ## Axioms: no `sorryAx`, no axiom of its own -/

/-- info: 'MerkleHide.KeccakLeaf.keccak256With_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keccak256With_row

/-- info: 'MerkleHide.KeccakLeaf.keccak256With_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keccak256With_fwd

/-- info: 'MerkleHide.KeccakLeaf.next_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms next_injective

/-- info: 'MerkleHide.KeccakLeaf.card_keccakState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_keccakState

/-- info: 'MerkleHide.KeccakLeaf.card_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_digest

/-- info: 'MerkleHide.KeccakLeaf.card_out_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_out_fibre

/-- info: 'MerkleHide.KeccakLeaf.firstState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstState_injective

/-- info: 'MerkleHide.KeccakLeaf.start_eq_firstState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms start_eq_firstState

/-- info: 'MerkleHide.KeccakLeaf.start_eq_start_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms start_eq_start_iff

/-- info: 'MerkleHide.KeccakLeaf.run_liftComp_worldImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_liftComp_worldImpl

end KeccakLeaf

end MerkleHide
