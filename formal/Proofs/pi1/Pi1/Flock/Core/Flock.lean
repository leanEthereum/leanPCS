-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Core.RingSwitch

@[expose] public section

/-!
# Flock's soundness, generic: its checks and claims give the R1CS, but for bad challenges

Flock's verifier (`flock_min::verify` with the slices sent) at any sizes: `k` skipped packing bits,
`l` other packing bits, `m` slot bits (the lincheck's rounds), `κ` batch bits, `f₀` fixed
coordinates of the zerocheck point and `ns` sampled ones, the ring map's shifts `sh` in any order.

**The constants** (`Setup`): the R1CS (`A`, `B`, the constant position), the skip's nodes, the
fixed coordinates, the ring map's shifts and the packing weights `w(cy) = x^cy`. They must satisfy
(`Setup.Valid`) injective nodes, `F_2`-independent fixed weights, and ring-switching injectivity on
twists the shifts cover: the facts `Fields.lean` proves for leanVM's constants.

**The run** (`Front`): every value the verifier reads or draws up to the slices and the ring map,
in the transcript's order: `τ` (sampled), the skip's coset values, `z`, the zerocheck's rounds and
challenges, `v_a`, `v_b`, `α`, the lincheck's rounds and challenges, the slices, the ring map's
challenges. What the verifier derives from it (`Front.c₀`, `vc`, `rlc`, `χ'`, `p`, `target`,
`known`, `matClaim`) is as `flock_min` computes it, in characteristic two.

**The bad challenges** (`Front.Bad`), each a function of the run before it: a sampled coordinate
of `τ` (`1` value each), `z` (`2^(k+1) - 1`), a zerocheck round's (`2`), `α` (`3`), a lincheck
round's (`2`), a ring-map stage's (`1`).

* **`flock_front`**: if the R1CS fails (`R1CSHolds`), the zerocheck and lincheck rounds are
  consistent and the ring claim holds of the committed column, then a challenge is bad or the
  matrices' product-sum claim `matClaim` is false. Where the product sum is then proved is
  separate:
* **`flock_sound_v1`** (milestone 1, `reduce_terminal` with the slices): its own `k + (k + l)`
  rounds, the terminal check, true `a`, `b`: the R1CS holds or a challenge is bad;
* iteration 2 (lever 4a) proves it as one component of the batching sumcheck
  (`Matrices.batched_sound`), its claim `matClaim`, its terminal `(a + αb) L̂(ρ) ŝ(σ) eq(r_rest, 0)`.
-/

namespace FlockSound

open Polynomial Finset

/-- **Flock's constants.** -/
structure Setup (F : Type*) [Field F] (k l m κ f₀ ns : ℕ) where
  A : Pos k l m → Pos k l m → Bool
  B : Pos k l m → Pos k l m → Bool
  cpos : Pos k l m
  node : Bool × Cube k → F
  fixed : Fin f₀ → F
  hsize : l + m + κ = f₀ + ns
  sh : List ℕ
  w : Cube (k + l) → F
  twists : Finset ℕ

/-- **The constants' facts** Flock's soundness needs. -/
structure Setup.Valid {F : Type*} [Field F] {k l m κ f₀ ns : ℕ} (C : Setup F k l m κ f₀ ns) : Prop where
  node_injective : Function.Injective C.node
  fixed : HFixed C.fixed
  ring_injective : ∀ δ : Cube (k + l) → F, (∀ j ∈ C.twists, frobPair univ C.w δ j = 0) → δ = 0
  twists_covered : C.twists ⊆ rel C.sh

/-- **Flock's run up to the slices and the ring map**, in the transcript's order. -/
structure Front (F : Type*) [Field F] (k l m κ ns S : ℕ) where
  τs : Fin ns → F
  cv : Cube k → F
  z : F
  zq : Fin (l + m + κ) → F[X]
  zχ : Fin (l + m + κ) → F
  va : F
  vb : F
  α : F
  lq : Fin m → F[X]
  lχ : Fin m → F
  s : Cube (k + l) → F
  f : Fin S → F

namespace Front

variable {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {k l m κ f₀ ns : ℕ}
  (C : Setup F k l m κ f₀ ns) (R : Front F k l m κ ns C.sh.length)

/-- The zerocheck point: the fixed coordinates, then the sampled. -/
def τ : Fin (l + m + κ) → F := fullPoint C.hsize C.fixed R.τs

/-- The zerocheck's starting claim: the interpolant of zeros and the coset values at `z`. -/
noncomputable def c₀ : F := (interp C.node R.cv).eval R.z

/-- The zerocheck's last claim. -/
noncomputable def running : F := claimAt (c₀ C R) R.zq R.zχ (Fin.last _)

/-- `v_c = running + v_a v_b`. -/
noncomputable def vc : F := running C R + R.va * R.vb

/-- The row point's low packing bits, slot bits, and the batch point. -/
def rl : Fin l → F := lowPart (lowPart R.zχ)
def rh : Fin m → F := highPart (lowPart R.zχ)
def rt : Fin κ → F := highPart R.zχ

/-- The lincheck's starting claim `v_a + α v_b + α² v_c + α³`. -/
noncomputable def linC₀ : F := R.va + R.α * R.vb + R.α ^ 2 * vc C R + R.α ^ 3

/-- The lincheck's terminal `r_lc`. -/
noncomputable def rlc : F := claimAt (linC₀ C R) R.lq R.lχ (Fin.last m)

/-- The lincheck's point, its challenges reversed (`chi_in_prime`). -/
def χ' : Fin m → F := fun j ↦ R.lχ (Fin.rev j)

/-- The point of the words: `(χ', χ_rest)`. -/
def p : Fin (m + κ) → F := Fin.append (χ' C R) (rt C R)

/-- The ring switch's target `Σ_cy x^cy Φ(s_cy)`. -/
def target : F := ∑ cy, C.w cy * stagedMap C.sh R.f (R.s cy)

/-- The terminal's two known terms (`reduce_terminal`'s `known`). -/
noncomputable def known (x : Cube (k + l) → F) : F :=
  R.α ^ 2 * eqEval (rh C R) (χ' C R) * ∑ cy, lowW C.node R.z (rl C R) cy * x cy +
    R.α ^ 3 * eqP (χ' C R) C.cpos.2 * x C.cpos.1

/-- **The matrices' product-sum claim**: `r_lc + known`. -/
noncomputable def matClaim : F := rlc C R + known C R R.s

section Witness

variable (Z : Cube (k + l) → Cube m → Cube κ → F)

/-- The zerocheck's tables of the witness. -/
def zA : Cube k → Cube (l + m + κ) → F := zcTab (rowProd C.A Z)
def zB : Cube k → Cube (l + m + κ) → F := zcTab (rowProd C.B Z)
def zZ : Cube k → Cube (l + m + κ) → F := zcTab fun r t ↦ Z r.1 r.2 t
def zRes : Cube k → Cube (l + m + κ) → F := fun i x ↦ zA C Z i x * zB C Z i x + zZ Z i x

end Witness

end Front

variable {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {k l m κ f₀ ns : ℕ}

omit [CharP F 2] [Fintype F] [DecidableEq F] in
/-- The pin table's extension at `x` is `zhat` at `x`'s high part, minus `1`. -/
theorem mle_pinTab (Z : Cube (k + l) → Cube m → Cube κ → F) (cpos : Pos k l m)
    (x : Fin (l + m + κ) → F) : mle (pinTab Z cpos) x = zhat Z (highPart x) cpos - 1 := by
  have e : pinTab Z cpos = fun c ↦ (fun t ↦ Z cpos.1 cpos.2 t) (highPart c) - 1 := rfl
  rw [e, mle_sub, mle_const, mle_split]
  congr 1
  rw [zhat]
  simp only [highPart_append, mle_const]

omit [CharP F 2] [Fintype F] [DecidableEq F] in
/-- The `colW` sum splits into the matrix part, the low weights and the pin. -/
theorem sum_colW (A B : Pos k l m → Pos k l m → Bool) (cpos : Pos k l m) (node : Bool × Cube k → F)
    (z : F) (rl : Fin l → F) (rh : Fin m → F) (χ' : Fin m → F) (α : F) (x : Cube (k + l) → F) :
    ∑ cy, colW A B cpos node z rl rh χ' α cy * x cy =
      ∑ cy, matPart A B node z rl rh χ' α cy * x cy +
        (α ^ 2 * eqEval rh χ' * ∑ cy, lowW node z rl cy * x cy + α ^ 3 * eqP χ' cpos.2 * x cpos.1) := by
  simp only [colW_eq, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hpin : ∑ cy : Cube (k + l), α ^ 3 * (if cy = cpos.1 then eqP χ' cpos.2 else 0) * x cy =
      α ^ 3 * eqP χ' cpos.2 * x cpos.1 := by
    rw [Finset.sum_eq_single cpos.1]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hpin, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun cy _ ↦ by ring

omit [Fintype F] [DecidableEq F] in
/-- In characteristic two, `a ≠ b + c` gives `a + c ≠ b`. -/
theorem add_ne_of_ne {a b c : F} (h : a ≠ b + c) : a + c ≠ b := by
  intro h'
  apply h
  rw [← h', add_assoc, CharTwo.add_self_eq_zero, add_zero]

end FlockSound

end
