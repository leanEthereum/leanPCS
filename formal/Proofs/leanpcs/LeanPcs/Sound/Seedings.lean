module

public import LeanPcs.Sound.AnyProgram
public import LeanPcs.Sound.Extractor
public import LeanPcs.Sound.Verifier
public import LeanPcs.Protocol.Compile.Rom.SoundG
import LeanPcs.Protocol.Compile.Rom.Encoding
public import LeanVM.Facts.LanesOf

/-!
# The seedings of leanPCS's openings

The random-oracle engine (`romSound_logGen_lintegral`, `LeanPcs.Protocol.Compile.Rom.SoundG`) reads
the verifier's start as a family of seedings at a hash kit (`SeedsGen kit`), one per statement.
For leanPCS, at leanPCS's kit (`LeanPcs.kit`):

* `pcsRefs`: leanPCS's reading of the hash oracle's inputs (`HashRefs`). An input of 81 bytes
  holds earlier answers at `0` and `40` (a Merkle node and its suffix byte), any other at `2` (the
  root in the claim's bytes). With no extra offset its failure term is `N (N + 1) / 2^319`
  (`failBound_pcsRefs`).
* `pcsSeed`: the seeding of `claimSeedWithHash`, one hash step on the claim's bytes, then the
  permutation of the seed input of its answer (`pcsSeed_run`). The claim's bytes name the claim
  (`encode_inj`).
* `pcsAnyRoot`: the root history of a claim: the scalar of its `n` (`nScalar`), then the root
  history (`rootHistory`) of the word under the commitment's root and the claim.
* `pcsSeeds`: the family. The claim gives the commitment's root, a tree of `rootHeight`
  levels with leaves and rows of `2^6` words, at a valid size, and no root otherwise.
-/

@[expose] public section

open scoped ENNReal

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field
open LeanPcs.Protocol.EndToEnd LeanVM.Protocol.EndToEnd
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanPcs.Protocol.Compile.Rom

/-! ## Lengths -/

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

/-! ## The claim and its bytes -/

/-- The 24 bytes of an element name it. -/
theorem elementBytes_injective : Function.Injective elementBytes := by
  rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
  have h' : K.toBytes a0 ++ K.toBytes a1 ++ K.toBytes a2 =
      K.toBytes b0 ++ K.toBytes b1 ++ K.toBytes b2 := List.reverse_injective h
  obtain ⟨h01, h2⟩ := List.append_inj h' (by simp only [List.length_append, kBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp only [kBytes_length])
  rw [Rom.kBytes_injective h0, Rom.kBytes_injective h1, Rom.kBytes_injective h2]

/-- **A claim's bytes name it**. -/
theorem encode_inj {x x' : Claim} (h : x.encode = x'.encode) : x = x' := by
  obtain ⟨⟨root⟩, point, value⟩ := x
  obtain ⟨⟨root'⟩, point', value'⟩ := x'
  have hn : point.length = point'.length := by
    have := congrArg List.length h
    rw [Claim.encode_length _ rfl, Claim.encode_length _ rfl] at this
    dsimp only at this
    omega
  rw [Claim.encode_eq, Claim.encode_eq, List.cons.injEq, List.cons.injEq] at h
  obtain ⟨-, -, h⟩ := h
  dsimp only at h
  obtain ⟨hroot, h⟩ := List.append_inj h (by rw [length_digestBytes, length_digestBytes])
  rw [List.flatMap_append, List.flatMap_append] at h
  obtain ⟨hpoint, hvalue⟩ := List.append_inj h (by simp only [length_flatMap_elementBytes, hn])
  have hp : point = point' :=
    Rom.flatMap_inj_of_length length_elementBytes elementBytes_injective hn hpoint
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hvalue
  rw [digestBytes_injective hroot, hp, elementBytes_injective hvalue]

/-- The claim's bytes, with the suffix byte, hold the commitment's root at offset `2`. -/
theorem chunkAt_encode (claim : Claim) :
    chunkAt 5 2 (claim.encode ++ kit.tag) = Merkle.digestBytes claim.commitment.root := by
  simp only [chunkAt, Claim.encode_eq, List.cons_append, List.append_assoc, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (length_digestBytes _)

/-- The length of the claim's bytes with the suffix byte: `67 + 24 n`. -/
theorem length_claimInput (claim : Claim) :
    (claim.encode ++ kit.tag).length = 67 + 24 * claim.point.length := by
  rw [List.length_append, Claim.encode_length claim rfl, show kit.tag.length = 1 from rfl]
  omega

/-- The offsets `pcsRefs` reads the claim's bytes at: `2`. -/
theorem offsOf_encode (claim : Claim) : pcsRefs.offsOf (claim.encode ++ kit.tag) = [2] := by
  have h := length_claimInput claim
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
def pcsSeed (x : Claim) : Seed 5 where
  hs := [fun _ ↦ x.encode]
  fin ds := seedOf (ds.getD 0 (Vector.replicate 5 0))

/-- The seeding computes the verifier's seed. -/
theorem pcsSeed_run {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest320)
    (F : KeccakState → m KeccakState) (x : Claim) :
    (pcsSeed x).run H F = claimSeedWithHash H F x := by
  simp only [Seed.run, pcsSeed, Seed.hsRun, List.nil_append, bind_assoc, pure_bind,
    claimSeedWithHash, List.getD_cons_zero, seedOf]

/-! ## The root histories -/

/-- **The root history of a claim**, for the word `W₀` under the commitment's root: the claim's
point and value. -/
def pcsRootOf (x : Claim) (W₀ : Word) : List Ev :=
  rootHistory x.point.length W₀ x.point x.value

/-- **The root history of a claim's opening**: the scalar of its `n`, then the root history of the
claim on the word given for the commitment's root. A claim that gives no root gets no word, and its
root history is the scalar. -/
def pcsAnyRoot (x : Claim) : List Word → List Ev
  | W₀ :: _ => Ev.read (nScalar x.point.length) :: pcsRootOf x W₀
  | [] => [Ev.read (nScalar x.point.length)]

/-! ## The family -/

/-- **The seedings of leanPCS's openings**: `pcsRefs`' reading of the hash
inputs, the seeding `pcsSeed`, the commitment's root given by the claim at a valid size, a
tree of `rootHeight` levels with leaves of `2^6` words, and the root histories
`pcsAnyRoot`. -/
def pcsSeeds : SeedsGen kit Claim where
  toHashRefs := pcsRefs
  seed := pcsSeed
  pre x := if ValidSize x.point.length then
    [(x.commitment.root, rootHeight x.point.length, 2 ^ laneBits)] else []
  root := pcsAnyRoot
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
    by_cases hv : ValidSize x.point.length
    · rw [ite_eq_left hv, List.mem_singleton] at hr
      subst hr
      exact ⟨0, _, rfl, 2, by rw [offsOf_encode]; exact List.mem_singleton_self 2, chunkAt_encode _⟩
    · rw [ite_eq_right hv] at hr
      exact absurd hr List.not_mem_nil
  cap0 x ds := Rom.capOf_seedInput _ _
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
    exact encode_inj (hH _ _ _ hH0 hH0')

end LeanPcs

end
