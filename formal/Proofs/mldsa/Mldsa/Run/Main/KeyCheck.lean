-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Circuit.Key

/-!
# The deployed key's checks are sound

For the key definitions of `Spec.Mldsa.Circuit.Key`:

- `fipsKey_aHat`, `fipsKey_tHat`: the entries of `fipsKey key`;
- `tBound_of_check`: `keyBoundCheck key` gives every `t̂[i][s] ≤ q`;
- `expandKey_of_check`, `pkLength_of_check`: `pkKeyCheck ()` gives `expandKey (pkDecode (opensslPk ())) =
  some (fipsKey key)` and `pkBytes` bytes of `opensslPk ()`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Mldsa.Circuit

/-- `Â` of `fipsKey`. -/
theorem fipsKey_aHat (key : ExpandedKey) (r : Fin 8) (j : Fin 7) (n : Fin 256) :
    (fipsKey key).aHat[r][j][n] = (key.a r j n : Int) := by
  simp [fipsKey]

/-- `t̂` of `fipsKey`. -/
theorem fipsKey_tHat (key : ExpandedKey) (r : Fin 8) (n : Fin 256) :
    (fipsKey key).tHat[r][n] = (key.t r n : Int) := by
  simp [fipsKey]

/-- **The bound check is sound.** -/
theorem tBound_of_check {key : ExpandedKey} (h : keyBoundCheck key = true) :
    ∀ i < kRows, ∀ s < nCoeffs, key.t i s ≤ qMod := by
  intro i hi s hs
  simp only [keyBoundCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi s hs

/-- **The match is sound**: `expandKey (pkDecode pk) = some (fipsKey key)`. -/
theorem expandKey_of_keyMatch {pk : Spec.Bytes} {key : ExpandedKey} (h : keyMatch pk key = true) :
    Spec.Mldsa.Fips204.expandKey (Spec.Mldsa.Fips204.pkDecode pk) = some (fipsKey key) := by
  unfold keyMatch at h
  split at h
  · next k hk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hk]
    cases k
    simp only at h
    rw [h.1, h.2]
  · exact absurd h Bool.false_ne_true

/-- **The key check is sound**: `expandKey (pkDecode (opensslPk ())) = some (fipsKey key)`. -/
theorem expandKey_of_check (h : pkKeyCheck () = true) :
    Spec.Mldsa.Fips204.expandKey (Spec.Mldsa.Fips204.pkDecode (opensslPk ())) = some (fipsKey key) := by
  unfold pkKeyCheck at h
  rw [Bool.and_eq_true] at h
  exact expandKey_of_keyMatch h.2

/-- **The key check gives the public key's length**: `opensslPk ()` has `pkBytes` bytes. -/
theorem pkLength_of_check (h : pkKeyCheck () = true) : (opensslPk ()).length = Spec.Mldsa.Fips204.pkBytes := by
  unfold pkKeyCheck at h
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.1 h.1

end Mldsa.Run

end
