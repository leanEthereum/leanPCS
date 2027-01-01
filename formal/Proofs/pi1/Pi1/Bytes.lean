module

public import Spec.Pi1.Record
public import LeanPcs.Protocol.Rpm.Lanes
import PcsUse.Frame
public import PcsUse.ChainBytes
import Base.Evm.Words
import Base.Evm.Eval

/-!
# π1's bytes

Big-endian numbers and words read back (`beBytes_beNat`, `wordBe_beWord`), a scalar's and a root's bytes
(`scalarBytes_scalarOfBytes`, `rootBytes_of_bytes`, `length_scalarBytes`), leanPCS's element bytes the transcript's
(`elementBytes_eq_scalarBytes`), the stream's reads at consecutive offsets joined (`bytesAt_add`), a digest's bytes
read back (`Base.Evm.digestBytes_digestOfBytes`), and the chain's state as its rate's first 40 bytes
(`chainStateWith_eq_take`, `challengeOf_take`).
-/

@[expose] public section

namespace Pi1.Bytes

export PcsUse.ChainBytes (beNat_append_singleton beBytes_zero beBytes_succ beBytes_beNat toNat_beStep foldl_mod
  toNat_foldl_beWord toNat_beWord wordBe_eq wordBe_beWord take_drop_eq scalarBytes_scalarOfBytes wordBe_eq_reverse
  elementBytes_eq_scalarBytes)

open LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm
open LeanVM.Semantics (KeccakState)
open LeanPcs hiding rootBytes
open Spec Spec.Pi1 LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol

/-- **A root's 40 bytes read back** from its head (16 bytes) and tail (24). -/
theorem rootBytes_of_bytes {h t : Bytes} (hh : h.length = 16) (ht : t.length = 24) :
    rootBytes (rootHeadOfBytes h) (scalarOfBytes t) = h ++ t := by
  unfold rootBytes rootHeadOfBytes eNew
  dsimp only
  rw [scalarBytes_scalarOfBytes ht, wordBe_beWord (by simp; omega), wordBe_beWord (by simp; omega),
    take_drop_eq (by omega), List.take_append_drop]

/-! ## The stream's bytes -/

/-- **Reads at consecutive offsets join.** -/
theorem bytesAt_add (d : Bytes) (o a b : Nat) : bytesAt d o (a + b) = bytesAt d o a ++ bytesAt d (o + a) b := by
  unfold bytesAt
  rw [List.take_add, List.drop_drop, List.append_assoc, List.append_assoc]
  by_cases h : a ≤ d.length - o
  · have h1 : a - (d.length - o) = 0 := by omega
    rw [h1, List.replicate_zero, List.nil_append, show a + b - (d.length - o) = b - (d.length - (o + a)) by omega]
  · have h2 : (List.drop (o + a) d) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h2, List.take_nil, List.nil_append, List.nil_append, ← List.replicate_add]
    congr 2
    omega

/-- The first `k ≤ l` bytes of `bytesAt d o l` are `bytesAt d o k`. -/
theorem take_bytesAt (d : Bytes) (o : Nat) {k l : Nat} (h : k ≤ l) : (bytesAt d o l).take k = bytesAt d o k := by
  rw [show l = k + (l - k) by omega, bytesAt_add, List.take_left' (Base.Evm.length_bytesAt d o k)]

/-! ## Digests -/

/-- A digest is `40` bytes. -/
theorem length_digestBytes (d : Spec.LeanPcs.Digest320) : (Spec.LeanPcs.digestBytes d).length = 40 := by
  unfold Spec.LeanPcs.digestBytes
  rw [List.length_flatMap]
  simp [LeanVM.RpmVcv.wordBytes_len]

/-- A scalar of `E` is `24` bytes. -/
theorem length_scalarBytes (x : E) : (scalarBytes x).length = 24 := by
  simp [scalarBytes, wordBe]

/-! ## The chain: the state is the rate's first 40 bytes -/

/-- The challenge of the first `40` bytes of `out` is the challenge of `out` at `0`. -/
theorem challengeOf_take (out : Bytes) : challengeOf (out.take stateBytes) = challengeAt out 0 := by
  unfold challengeOf challengeAt
  rw [List.drop_take, List.take_take]
  rfl

/-- The chain's state over any permutation is its rate's first 40 bytes. -/
theorem chainStateWith_eq_take {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (d : Bytes) :
    chainStateWith π d = (fun out ↦ out.take stateBytes) <$> chainRateWith π d := rfl

end Pi1.Bytes

end
