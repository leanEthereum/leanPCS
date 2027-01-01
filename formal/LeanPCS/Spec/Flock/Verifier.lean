module

public import LeanPCS.Spec.Flock.Terminal
public import LeanPCS.Spec.RingTower

/-!
# π1: Flock's verifier

`crates/leanvm/statement/src/flock_min.rs` as π1-rec4 runs it (`KECCAK_REC4`): Flock on the
Keccak-f block (`2^17` slots a block, one block a `SHA3` row), `q_flock` of `2^logN` bits.

* **The zerocheck** with a univariate skip over `k ≤ 6` variables: seven fixed coordinates (`fixedChallenges`),
  then `c, c², c⁴, …` of the caller's `c` (π1-rec4 draws it with the bus's challenges); `2^k` coset values, the
  skip's challenge `z`, the claim the interpolation at `z` of `2^k` zeros and them; `logN − k` rounds of degree 2
  with eq factors; `v_a`, `v_b`, and `v_c = running + v_a v_b`.
* **The lincheck**: `α`, the claim `v_a + α v_b + α² v_c + α³`, 11 rounds, the 64 slices; the terminal
  `structuredTerminal` plus the rounds' last claim required zero.

What it leaves: the slices' point (`q_flock`'s word coordinates: the lincheck's column bits, then the instance bits)
and the slices. The ring switch's map is drawn later in π1-rec4 (with `t`, then with `ρ`); its target is
`Tower.target`.

The repository's Rust files that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi1

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- **The zerocheck** (`zerocheck` with `eq_first = Some c`): the skip's point (none without a skip), the rounds'
challenges, and the claims `v_a`, `v_b`, `v_c` on `Az`, `Bz`, `Cz`. -/
def zerocheck (logN k : Nat) (eqFirst : S) : M (Option S × List S × S × S × S) := do
  let fixed ← fixedChallenges.mapM const
  let sampled := logN - k - nFixedChallenges
  let drawn ← squares eqFirst sampled
  let r := (fixed ++ drawn).map some
  let (zSkip, claim) ← if k > 0 then do
      let coset ← nextScalars (2 ^ k)
      let z ← sample
      let z0 ← zero
      pure (some z, ← lagrangeInterpolate (2 ^ (k + 1)) (List.replicate (2 ^ k) z0 ++ coset) z)
    else pure (none, ← zero)
  let (chi, running) ← sumcheck claim 3 r
  let vA ← nextScalar
  let vB ← nextScalar
  pure (zSkip, chi, vA, vB, ← add running (← mul vA vB))

/-- `log2` of the block's slots after the packing bits: the lincheck's rounds. -/
def lincheckRounds : Nat := Keccak.logSize - packing

/-- **`verify_walked::<S, Keccak>(log_n, variant, Some(c))`**: the zerocheck, the lincheck's rounds, the slices, and
the terminal (`structuredTerminal`) plus the rounds' last claim required zero. Returns the slices' point and the
slices. -/
def verifyWalked (logN k : Nat) (eqFirst : S) : M (List S × List S) := do
  let (zSkip, chi, vA, vB, vC) ← zerocheck logN k eqFirst
  -- The row point: the skip, the packing bits left to rounds, the slot bits, the instance bits.
  let rowLow := chi.take (packing - k)
  let rest := chi.drop (packing - k)
  let chiIn := rest.take lincheckRounds
  let chiRest := rest.drop lincheckRounds
  let alpha ← sample
  let claim ← add (← add (← add vA (← mul alpha vB)) (← mul (← pow alpha 2) vC)) (← pow alpha 3)
  let (roundChallenges, rLc) ← sumcheck claim 3 (List.replicate lincheckRounds none)
  let chiInPrime := roundChallenges.reverse
  let slices ← nextScalars kBits
  let terminal ← structuredTerminal zSkip rowLow chiIn chiInPrime slices alpha
  requireZero (← add terminal rLc)
  pure (chiInPrime ++ chiRest, slices)

end Generic

end LeanPCS.Spec.Pi1

end
