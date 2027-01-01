module

public import LeanPcs.Sound.AnyProgram
public import LeanPcs.Sound.Extractor
public import LeanPcs.Sound.Verifier
public import LeanPcs.Protocol.Compile.Rom.SoundG
import LeanPcs.Protocol.Compile.Rom.Encoding

/-!
# The seedings of leanPCS's openings

The random-oracle engine (`romSound_logGen_lintegral`, `LeanPcs.Protocol.Compile.Rom.SoundG`) reads
the verifier's start as a family of seedings at a hash kit (`SeedsGen kit`), one per statement.
For leanPCS at a rate exponent, at leanPCS's kit (`LeanPcs.kit`):

* `pcsRefs`: leanPCS's reading of the hash oracle's inputs (`HashRefs`). An input of 81 bytes
  holds earlier answers at `0` and `40` (a Merkle node and its suffix byte), any other at `2` (the
  root in the claim's bytes). With no extra offset its failure term is `N (N + 1) / 2^319`
  (`failBound_pcsRefs`).
* `PcsStatement`: what an opening states, `n`, the commitment and the claim.
* `pcsSeed`: the seeding of `claimSeedWithHash`, one hash step on the claim's bytes, then the
  permutation of the seed input of its answer (`pcsSeed_run`). The claim's bytes name the
  statement (`claimBytes_inj`).
* `pcsAnyRoot`: the root history of a statement: the scalar of its `n` (`nScalar`), then the root
  history (`rootHistory`) of the word under the commitment's root and the claim.
* `pcsSeeds R`: the family. The statement gives the commitment's root, a tree of `rootHeight`
  levels with leaves and rows of `2^6` words, at a valid shape, and no root otherwise.
-/

open LeanPCS

@[expose] public section

open scoped ENNReal

namespace LeanPcs

open Spec.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.EndToEnd
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Prover LeanPcs.Protocol.Compile.Rom

/-! ## Lengths -/

/-- The bytes of `l` words are `8` a word. -/
theorem length_flatMap_toBytes (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, kBytes_length, List.length_cons]
    omega

/-- A Merkle node's input in the hash oracle has `81` bytes. -/
theorem length_nodeInput (a b : Digest320) : (nodeBytes a b ++ kit.tag).length = 81 := by
  rw [List.length_append, List.length_append, Merkle.digestBytes_length,
    Merkle.digestBytes_length]
  rfl

/-! ## The reading of the hash inputs -/

/-- **leanPCS's reading of the hash oracle's inputs**: the offsets at which an input holds earlier
answers (`0` and `40` at 81 bytes, `2` elsewhere), and no extra offset. -/
def pcsRefs : HashRefs kit where
  offsOf y := if y.length = 81 then [0, 40] else [2]
  extra := 0
  offsOf_le y := by split_ifs <;> simp
  node a b := by
    show 0 ∈ (if (nodeBytes a b ++ kit.tag).length = 81 then [0, 40] else _) ∧
      8 * 5 ∈ (if (nodeBytes a b ++ kit.tag).length = 81 then [0, 40] else _)
    rw [ite_eq_left (length_nodeInput a b)]
    decide

/-- **The failure term of `pcsRefs`**: `N (N + 1) / 2^319`. -/
theorem failBound_pcsRefs (N : ℕ) :
    failBound pcsRefs N = ((N * (N + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
  show (((4 + 0) * (N * (N + 1)) : ℕ) : ℝ≥0∞) / 2 ^ (64 * 5 + 1) = _
  rw [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ (64 * 5 + 1) = 4 * 2 ^ 319 by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add],
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-! ## The statement and its bytes -/

/-- **The statement of an opening** at a rate exponent: `n`, the commitment and the claim. -/
structure PcsStatement where
  n : ℕ
  commitment : Commitment
  claim : PcsClaim n

/-- The 24 bytes of an element name it. -/
theorem elementBytes_injective : Function.Injective elementBytes := by
  rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
  have h' : K.toBytes a0 ++ K.toBytes a1 ++ K.toBytes a2 =
      K.toBytes b0 ++ K.toBytes b1 ++ K.toBytes b2 := List.reverse_injective h
  obtain ⟨h01, h2⟩ := List.append_inj h' (by simp only [List.length_append, kBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp only [kBytes_length])
  rw [kBytes_injective h0, kBytes_injective h1, kBytes_injective h2]

/-- **The claim's bytes name the statement**, at a rate exponent. -/
theorem claimBytes_inj (R : ℕ) {x x' : PcsStatement}
    (h : claimBytes ⟨x.n, R⟩ x.commitment x.claim =
      claimBytes ⟨x'.n, R⟩ x'.commitment x'.claim) : x = x' := by
  obtain ⟨n, ⟨root⟩, ⟨point, value⟩⟩ := x
  obtain ⟨n', ⟨root'⟩, ⟨point', value'⟩⟩ := x'
  have hn : n = n' := by
    have := congrArg List.length h
    rw [length_claimBytes, length_claimBytes] at this
    dsimp only at this
    omega
  subst hn
  simp only [claimBytes, Commitment.bytes] at h
  obtain ⟨h, hvalue⟩ := List.append_inj' h (by simp only [length_elementBytes])
  obtain ⟨h, hpoint⟩ := List.append_inj' h (by
    simp only [length_flatMap_elementBytes, Vector.length_toList])
  have hroot := List.append_cancel_left h
  have hp : point = point' := Vector.toList_inj.mp (flatMap_inj_of_length length_elementBytes
    elementBytes_injective (by simp only [Vector.length_toList]) hpoint)
  rw [digestBytes_injective hroot, hp, elementBytes_injective hvalue]

/-- The claim's bytes, with the suffix byte, hold the commitment's root at offset `2`. -/
theorem chunkAt_claimBytes (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    chunkAt 5 2 (claimBytes shape commitment claim ++ kit.tag) =
      Merkle.digestBytes commitment.root := by
  simp only [chunkAt, claimBytes, Commitment.bytes, List.append_assoc, List.cons_append,
    List.nil_append, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (length_digestBytes _)

/-- The length of the claim's bytes with the suffix byte: `67 + 24 n`. -/
theorem length_claimInput (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim ++ kit.tag).length = 67 + 24 * shape.n := by
  rw [List.length_append, length_claimBytes, show kit.tag.length = 1 from rfl]
  omega

/-- The offsets `pcsRefs` reads the claim's bytes at: `2`. -/
theorem offsOf_claimBytes (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    pcsRefs.offsOf (claimBytes shape commitment claim ++ kit.tag) = [2] := by
  have h := length_claimInput shape commitment claim
  show (if _ = 81 then _ else _) = _
  rw [ite_eq_right (by omega)]

/-! ## The seeding -/

/-- The input of the permutation that seeds the sponge, from the hash of the claim's bytes: its
five words in the first five lanes. -/
def seedOf (digest : Digest320) : KeccakState :=
  seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0]

/-- The first five lanes of the seed's input are the digest. -/
theorem laneDigest_seedOf (digest : Digest320) : laneDigest (seedOf digest) = digest := by
  ext i hi
  simp only [laneDigest, Vector.getElem_ofFn]
  interval_cases i <;> simp [seedOf, seedInput, Rom.lane_ofFn]

/-- **The seeding of an opening**: the hash of the claim's bytes, then the permutation of the seed
input of its answer (`claimSeedWithHash`). -/
def pcsSeed (R : ℕ) (x : PcsStatement) : Seed 5 where
  hs := [fun _ ↦ claimBytes ⟨x.n, R⟩ x.commitment x.claim]
  fin ds := seedOf (ds.getD 0 (Vector.replicate 5 0))

/-- The seeding computes the verifier's seed. -/
theorem pcsSeed_run {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest320)
    (F : KeccakState → m KeccakState) (R : ℕ) (x : PcsStatement) :
    (pcsSeed R x).run H F = claimSeedWithHash H F ⟨x.n, R⟩ x.commitment x.claim := by
  simp only [Seed.run, pcsSeed, Seed.hsRun, List.nil_append, bind_assoc, pure_bind,
    claimSeedWithHash, List.getD_cons_zero, seedOf]

/-! ## The root histories -/

/-- **The root history of a statement's claim** at the rate exponent `R`, for the word `W₀` under
the commitment's root: the claim's point and value. -/
def pcsRootOf (R : ℕ) (x : PcsStatement) (W₀ : Word) : List Ev :=
  rootHistory ⟨x.n, R⟩ W₀ x.claim.point.toList x.claim.value

/-- **The root history of a statement** at the rate exponent `R`: the scalar of its `n`, then the
root history of its claim on the word given for the commitment's root. A statement that gives no
root gets no word, and its root history is the scalar. -/
def pcsAnyRoot (R : ℕ) (x : PcsStatement) : List Word → List Ev
  | W₀ :: _ => Ev.read (nScalar x.n) :: pcsRootOf R x W₀
  | [] => [Ev.read (nScalar x.n)]

/-! ## The family -/

/-- **The seedings of leanPCS's openings** at a rate exponent: `pcsRefs`' reading of the hash
inputs, the seeding `pcsSeed`, the commitment's root given by the statement at a valid shape, a
tree of `rootHeight` levels with leaves and rows of `2^6` words, and the root histories
`pcsAnyRoot`. -/
def pcsSeeds (R : ℕ) : SeedsGen kit PcsStatement where
  toHashRefs := pcsRefs
  seed := pcsSeed R
  pre x := if Shape.Valid ⟨x.n, R⟩ then
    [(x.commitment.root, rootHeight ⟨x.n, R⟩, 2 ^ laneBits, 2 ^ laneBits)] else []
  root := pcsAnyRoot R
  refs x ds hds i hi := by
    have hl : ds.length = 1 := hds
    have hd0 : ds.getD 0 (Vector.replicate 5 0) = ds[0] := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [hl] at hi
    interval_cases i
    left
    show laneDigest (seedOf (ds.getD 0 _)) = ds[0]
    rw [laneDigest_seedOf, hd0]
  preRefs x ds _ r hr := by
    by_cases hv : Shape.Valid ⟨x.n, R⟩
    · rw [ite_eq_left hv, List.mem_singleton] at hr
      subst hr
      exact ⟨0, _, rfl, 2, by rw [offsOf_claimBytes]; exact List.mem_singleton_self 2,
        chunkAt_claimBytes _ _ _⟩
    · rw [ite_eq_right hv] at hr
      exact absurd hr List.not_mem_nil
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 (Vector.replicate 5 0) = ds'.getD 0 (Vector.replicate 5 0) := by
      have := congrArg (laneDigest (w := 5)) he
      simpa [pcsSeed, laneDigest_seedOf] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [pcsSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    exact claimBytes_inj R (hH _ _ _ hH0 hH0')

end LeanPcs

end
