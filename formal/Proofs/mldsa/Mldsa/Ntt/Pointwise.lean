-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ntt.Lazy
public import Mldsa.Ntt.Inverse
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The pointwise check: the witness's `w` is FIPS 204's `w'_approx`

`circuit.rs`'s pointwise section checks, for each row `i` and slot `s`,
`Σ_j Â_ij[s] · ẑ_j[s] + ((q − t̂_i[s]) mod q) · ĉ[s] + q M = x_i[s] + q k'` over the integers (`assert_congruent`:
`M = ⌊hi_x / q⌋ + 1`, `k' ≥ 0` from bits), `ẑ, ĉ, x` the lazy NTTs of `z + q`, `c` and `w + q` (`PointwiseCheck`).

* `PointwiseCheck.mod`: the check is `x ≡ Σ_j Â_ij ẑ_j − t̂_i ĉ (mod q)`.
* `ntt_w_eq`: with the three lazy NTTs (`Mldsa.Ntt.Lazy`), `NTT(w_i) = Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i` in `ZMod q`.
* `w_eq_wApprox`: hence (Algorithm 42 inverts Algorithm 41, `Mldsa.Ntt.Inverse`) `w_i mod q` is FIPS 204's
  `w'_approx = NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ t̂)`, row `i`, coefficient by coefficient (`wApprox`).
-/

@[expose] public section

namespace Mldsa.Ntt

open Finset

/-- **The pointwise check** at one slot, over `ℤ`: `Σ_j A_j ẑ_j + ((q − t̂) mod q) ĉ + q M = x + q k'` for some `k'`. -/
def PointwiseCheck {ι : Type*} [Fintype ι] (A : ι → ℤ) (tHat : ℤ) (zh : ι → ℤ) (ch x M : ℤ) : Prop :=
  ∃ k : ℤ, ∑ j, A j * zh j + (q - tHat) % q * ch + q * M = x + q * k

/-- The pointwise check holds modulo `q`: `x ≡ Σ_j A_j ẑ_j − t̂ ĉ`. -/
theorem PointwiseCheck.mod {ι : Type*} [Fintype ι] {A : ι → ℤ} {tHat : ℤ} {zh : ι → ℤ} {ch x M : ℤ}
    (h : PointwiseCheck A tHat zh ch x M) :
    (x : ZMod q) = ∑ j, (A j : ZMod q) * zh j - (tHat : ZMod q) * ch := by
  obtain ⟨k, hk⟩ := h
  have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
  have e := congrArg (fun z : ℤ => (z : ZMod q)) hk
  push_cast at e
  linear_combination -e + ((ch : ZMod q) + M - k) * hq

/-- FIPS 204's `w'_approx`, row `i`: `NTT⁻¹(Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i)` (`verify_mu`; `Â`, `t̂` the key's). -/
def wApprox {ι : Type*} [Fintype ι] (A : ι → Fin 256 → ZMod q) (tHat : Fin 256 → ZMod q) (z : ι → Fin 256 → ZMod q)
    (c : Fin 256 → ZMod q) : Fin 256 → ZMod q :=
  intt fun s => ∑ j, A j s * ntt (z j) s - ntt c s * tHat s

/-- **The check gives `NTT(w)`**: if `ẑ_j`, `ĉ`, `x_i = ŵ_i` are lazy NTTs of `Z j 0`, `C 0`, `W i 0` (any quotient
widths) and the pointwise check holds at every slot, then `NTT(w_i) = Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i` in
`ZMod q`. -/
theorem ntt_w_eq {ι κ : Type*} [Fintype ι] {kz : ι → ℕ → ℕ → ℕ} {kc : ℕ → ℕ → ℕ} {kw : κ → ℕ → ℕ → ℕ}
    {Z : ι → ℕ → Fin 256 → ℤ} {C : ℕ → Fin 256 → ℤ} {W : κ → ℕ → Fin 256 → ℤ} {A : κ → ι → Fin 256 → ℤ}
    {T : κ → Fin 256 → ℤ} {M : κ → Fin 256 → ℤ} (hZ : ∀ j, LazyNtt (kz j) (Z j)) (hC : LazyNtt kc C)
    (hW : ∀ i, LazyNtt (kw i) (W i))
    (hP : ∀ i s, PointwiseCheck (fun j => A i j s) (T i s) (fun j => Z j 8 s) (C 8 s) (W i 8 s) (M i s)) (i : κ) :
    ntt (toZMod (W i 0)) =
      fun s => ∑ j, (A i j s : ZMod q) * ntt (toZMod (Z j 0)) s - ntt (toZMod (C 0)) s * (T i s : ZMod q) := by
  funext s
  rw [← (hW i).ntt_eq, ← hC.ntt_eq]
  simp only [← fun j => (hZ j).ntt_eq, toZMod]
  rw [(hP i s).mod, mul_comm (C 8 s : ZMod q)]

/-- **The witness's `w` is FIPS 204's `w'_approx`**: under `ntt_w_eq`'s hypotheses, `w_i mod q` is
`NTT⁻¹(Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i)`, coefficient by coefficient. -/
theorem w_eq_wApprox {ι κ : Type*} [Fintype ι] {kz : ι → ℕ → ℕ → ℕ} {kc : ℕ → ℕ → ℕ} {kw : κ → ℕ → ℕ → ℕ}
    {Z : ι → ℕ → Fin 256 → ℤ} {C : ℕ → Fin 256 → ℤ} {W : κ → ℕ → Fin 256 → ℤ} {A : κ → ι → Fin 256 → ℤ}
    {T : κ → Fin 256 → ℤ} {M : κ → Fin 256 → ℤ} (hZ : ∀ j, LazyNtt (kz j) (Z j)) (hC : LazyNtt kc C)
    (hW : ∀ i, LazyNtt (kw i) (W i))
    (hP : ∀ i s, PointwiseCheck (fun j => A i j s) (T i s) (fun j => Z j 8 s) (C 8 s) (W i 8 s) (M i s)) (i : κ) :
    toZMod (W i 0) =
      wApprox (fun j s => (A i j s : ZMod q)) (fun s => (T i s : ZMod q)) (fun j => toZMod (Z j 0)) (toZMod (C 0)) := by
  rw [wApprox, ← ntt_w_eq hZ hC hW hP i, intt_ntt]

end Mldsa.Ntt

end
