-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Keccak-f[1600] is leanerVM's
-- (https://github.com/Verified-zkEVM/leanerVM, commit 6175f1a0), read bit by bit through `formal/Circuit`'s `KeccakBits`.
import RecCircuit.KeccakMath
import RecCircuit.PolySem
import RecCircuit.Templates

/-!
# D8t's Keccak-f[1600]: the rows' constraints hold iff the outputs are Keccak-f of the inputs

The night's π2 gadget D8t (`crates/leanvm/rec/src/circuit/keccak8.rs`, `docs/night/rd8t.md` §3): rows of 8 positions,
two row arrays a round. This file transcribes its **formulas** (cells `c 0 .. c 7` of a row, words of `K = F64`) and the
**wiring** the copy argument gives (every pull is the push `σ` sends to it), and proves:

* `d8_keccakF` (soundness): any assignment of the cells satisfying them, on bit inputs, has outputs `keccakF` of the
  inputs (bits, by `ofBool`), on the lanes of the last round's planes made;
* `d8_complete` (completeness): the honest assignment from a bit state satisfies them, outputs `keccakF`;
* `d8t_correct`: for bit inputs `s`, outputs `o` are carried by some satisfying assignment iff `o = keccakF s`;
* `d8_positions`: `24 · 640 · 8 = 122,880` positions a permutation, and a digest's `121,344`.

**Model.** Round `j < 24`. Θ row `(x, z)` (`T j x z`, cells `r < 8`): roles 0–4 pull `A_j[x + 5y, z]` (the state: the
permutation's input for `j = 0`, round `j − 1`'s χ outputs after) and push `b = c_y + c_7`; roles 5 and 6 push the
column sum `Σ_(y<5) c_y`; role 7 pulls `D_j[x][z]`. Χ row `(y', z')` (`X j y' z'`): roles 0–4 pull the `b` that `ρπ`
sends and push `χ_x = c_x + c_(x+2) + c_(x+1)·c_(x+2)`, plus `κ` (ι: `RC_j[z']` at plane 0, role 0); the D slot
(`S j x z`: roles 5 and 6 of a Χ row, or two cells of a `d` unit; the same formula `c_5 + c_6` at either place, so
which row holds it is not modelled) pulls the column sums of Θ rows `(x − 1, z)` (role 5) and `(x + 1, z − 1)` (role
6) and pushes `D`. Roles 5, 6 of a Θ row and role 7 of a Χ row (free ends, junk, forwards) constrain nothing and are
not in the structure. The last round's Χ rows are those of planes `y' < L` only (`L = 5`: a whole permutation).
The placement (which row, which cell: `Builder`, `σ`) is the Rust's; it is checked there (`d8_rows_a_permutation`,
the audit), not here.
-/

namespace RecCircuit

open Primitives PcsCircuit PcsCircuit.Builder LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ### The formulas of D8t's rows (`keccak8.rs`) -/

/-- Θ roles 0–4: `b_y = c_y + c_7`. -/
def thB (c : ℕ → F64) (y : ℕ) : F64 := c y + c 7

/-- Θ roles 5 and 6: the column sum `C = Σ_(y<5) c_y`. -/
def thC (c : ℕ → F64) : F64 := c 0 + c 1 + c 2 + c 3 + c 4

/-- The D slot (Χ role 5, or a `d` unit's even role): `D = c_5 + c_6`; its two cells `e : ℕ → F64`. -/
def dSlot (e : ℕ → F64) : F64 := e 0 + e 1

/-- Χ roles 0–4 (without ι): `χ_x = c_x + c_(x+2) + c_(x+1)·c_(x+2)` (`chiOut`, on the row's cells). -/
def chiRow (c : ℕ → F64) (x : ℕ) : F64 := c x + c ((x + 2) % 5) + c ((x + 1) % 5) * c ((x + 2) % 5)

/-! ### The regions' polynomials, as `keccak8.rs` builds them, and what they evaluate to -/

namespace D8

/-- Θ roles 0–4: `PolyBuilder::new().linear(y, 1).linear(7, 1)`. -/
def thetaB (y : ℕ) : Poly := ((PolyBuilder.mk []).linear y 1 |>.linear 7 1).build

/-- Θ roles 5, 6 (`column`): `Σ_(y<5) c_y`. -/
def thetaC : Poly := (((((PolyBuilder.mk []).addLinear 0 1).addLinear 1 1).addLinear 2 1).addLinear 3 1
  |>.addLinear 4 1).build

/-- Χ roles `x < 5` (`chi`): `linear(x, 1).linear(x + 2, 1).quadratic(x + 1, x + 2, 1)` (indices mod 5; ι's `κ` is the
layout's constant, `set_kappa`, not the formula). -/
def chiX (x : ℕ) : Poly :=
  ((PolyBuilder.mk []).linear x 1 |>.linear ((x + 2) % 5) 1 |>.quadratic ((x + 1) % 5) ((x + 2) % 5) 1).build

/-- A D unit's slot at `s` (`d_unit`): `c_s + c_(s+1)`. -/
def dUnit (s : ℕ) : Poly := ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build

/-- The Θ region's roles (`keccak8/theta`). -/
def thetaRoles : Array Formula :=
  #[.expr (thetaB 0), .expr (thetaB 1), .expr (thetaB 2), .expr (thetaB 3), .expr (thetaB 4), .expr thetaC,
    .expr thetaC, Builder.spare]

/-- The Χ region's roles (`keccak8/chi`). -/
def chiRoles : Array Formula :=
  #[.expr (chiX 0), .expr (chiX 1), .expr (chiX 2), .expr (chiX 3), .expr (chiX 4), .expr (dUnit 5), Builder.spare,
    .forward]

/-- The `d` region's roles (`keccak8/d`): four D units, each followed by a spare slot. -/
def dRoles : Array Formula :=
  #[.expr (dUnit 0), Builder.spare, .expr (dUnit 2), Builder.spare, .expr (dUnit 4), Builder.spare, .expr (dUnit 6),
    Builder.spare]

theorem eval_thetaB (y : ℕ) (f : ℕ → K) : (thetaB y).eval f = f y + f 7 := by
  rw [thetaB, build_eval, sem_linear, sem_linear, sem_nil, ofU64_one]; ring

theorem eval_thetaC (f : ℕ → K) : thetaC.eval f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [thetaC, build_eval, sem_addLinear, sem_addLinear, sem_addLinear, sem_addLinear, sem_addLinear, sem_nil,
    ofU64_one]; ring

theorem eval_chiX (x : ℕ) (f : ℕ → K) :
    (chiX x).eval f = f x + f ((x + 2) % 5) + f ((x + 1) % 5) * f ((x + 2) % 5) := by
  have h1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h2 : (x + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [chiX, build_eval]
  simp only [PolyBuilder.quadratic]
  rw [sem_addQuadratic _ _ _ _ _ (by rw [LINEAR_eq]; omega), sem_linear, sem_linear, sem_nil, ofU64_one]
  ring

theorem eval_dUnit (s : ℕ) (f : ℕ → K) : (dUnit s).eval f = f s + f (s + 1) := by
  rw [dUnit, build_eval, sem_linear, sem_linear, sem_nil, ofU64_one]; ring

end D8

/-- **The constraints of D8t's Keccak-f on rows.** `A j l z`: the state's cell `l`, bit `z` before round `j` (`A 0` the
input, `A 24` the output on the planes made); `T j x z r`: Θ row `(x, z)`'s cell `r`; `X j y' z' r`: Χ row `(y', z')`'s
cell `r`; `S j x z s`: the D slot of `(x, z)`'s cell `s ∈ {0, 1}`. -/
structure D8Rel (L : ℕ) (A : ℕ → ℕ → ℕ → F64) (T X : ℕ → ℕ → ℕ → ℕ → F64) (S : ℕ → ℕ → ℕ → ℕ → F64) : Prop where
  /-- Θ roles 0–4 pull the state. -/
  pull : ∀ j < 24, ∀ x < 5, ∀ y < 5, ∀ z < 64, T j x z y = A j (x + 5 * y) z
  /-- The D slot's cells pull the two column sums (roles 5 and 6 of Θ rows `(x − 1, z)` and `(x + 1, z − 1)`). -/
  slot0 : ∀ j < 24, ∀ x < 5, ∀ z < 64, S j x z 0 = thC (T j ((x + 4) % 5) z)
  slot1 : ∀ j < 24, ∀ x < 5, ∀ z < 64, S j x z 1 = thC (T j ((x + 1) % 5) ((z + 63) % 64))
  /-- Θ role 7 pulls the D slot's push. -/
  role7 : ∀ j < 24, ∀ x < 5, ∀ z < 64, T j x z 7 = dSlot (S j x z)
  /-- Χ roles 0–4 pull Θ's `b` at the lane `ρπ` sends there: cell `x'` of row `(y', z')` is `b_y` of Θ row
  `(l mod 5, z₀)` for `l = π⁻¹(x' + 5y')`, `y = l / 5`, `z₀ = z' − ρ_l`. -/
  bIn : ∀ j < 24, ∀ y' < 5, (j < 23 ∨ y' < L) → ∀ x' < 5, ∀ z' < 64,
    X j y' z' x' = thB (T j (piInv (x' + 5 * y') % 5) ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64))
      (piInv (x' + 5 * y') / 5)
  /-- Χ roles 0–4 push the next state (ι by `κ` at plane 0, role 0). -/
  chi : ∀ j < 24, ∀ y < 5, (j < 23 ∨ y < L) → ∀ x < 5, ∀ z < 64,
    A (j + 1) (x + 5 * y) z = chiRow (X j y z) x + (if x = 0 ∧ y = 0 then rcBit j z else 0)

/-- Row-level plumbing: `thC` of a Θ row pulling the state's column is `colSum`. -/
theorem thC_pull {A : ℕ → ℕ → F64} {c : ℕ → F64} {x z : ℕ} (h : ∀ y < 5, c y = A (x + 5 * y) z) :
    thC c = colSum A x z := by
  simp only [thC, colSum, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  simp

/-- `l = l % 5 + 5 * (l / 5)`. -/
theorem lane_eq (l : ℕ) : l % 5 + 5 * (l / 5) = l := by omega

/-! ### Soundness: the rows' constraints are `D16Rel`'s relations -/

/-- A satisfied D8t instance satisfies the value-level relations of `KeccakMath` (`C` the columns' sums of the
state, `D` the slots' pushes). -/
theorem d8_toD16 {L : ℕ} {A : ℕ → ℕ → ℕ → F64} {T X S : ℕ → ℕ → ℕ → ℕ → F64} (h : D8Rel L A T X S) :
    D16Rel L A (fun j x z => colSum (A j) x z) (fun j x z => dSlot (S j x z)) where
  c0 := fun _ _ _ _ => rfl
  cNext := fun _ _ _ _ _ _ => rfl
  d := by
    intro j hj x hx z hz
    have e0 := h.slot0 j hj x hx z hz
    have e1 := h.slot1 j hj x hx z hz
    rw [thC_pull (fun y hy => h.pull j hj _ (Nat.mod_lt _ (by decide)) y hy z hz)] at e0
    rw [thC_pull (fun y hy => h.pull j hj _ (Nat.mod_lt _ (by decide)) y hy _ (Nat.mod_lt _ (by decide)))] at e1
    simp only [dSlot, e0, e1]
  chi := by
    intro j hj x hx y hy hL z hz
    have hX : ∀ x' < 5, X j y z x' = chiIn (A j) (fun x z => dSlot (S j x z)) x' y z := by
      intro x' hx'
      have hl : piInv (x' + 5 * y) < 25 := piInv_lt _ (by omega)
      rw [h.bIn j hj y hy hL x' hx' z hz, thB, chiIn,
        h.pull j hj _ (Nat.mod_lt _ (by decide)) _ (by omega) _ (Nat.mod_lt _ (by decide)),
        h.role7 j hj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), lane_eq]
    rw [h.chi j hj y hy hL x hx z hz]
    simp only [chiRow, chiOut]
    rw [hX x hx, hX ((x + 2) % 5) (Nat.mod_lt _ (by decide)), hX ((x + 1) % 5) (Nat.mod_lt _ (by decide))]

/-- **D8t's Keccak-f is Keccak-f[1600]** (soundness): on bit inputs, a satisfied instance's outputs are `keccakF` of
them, on the lanes of the last round's planes made (every lane of a whole permutation, `L = 5`). Bits stay bits: the
outputs are `ofBool`s. -/
theorem d8_keccakF {L : ℕ} {A : ℕ → ℕ → ℕ → F64} {T X S : ℕ → ℕ → ℕ → ℕ → F64} (h : D8Rel L A T X S) (s : Bits)
    (hs : ∀ l < 25, ∀ z < 64, A 0 l z = ofBool (s l z)) :
    ∀ l < 25, l / 5 < L → ∀ z < 64, A 24 l z = ofBool (KeccakBits.keccakF s l z) :=
  d16_keccakF (d8_toD16 h) s hs

/-! ### Completeness: the honest assignment -/

/-- The honest value-level relations of a bit state (the converse of `d16_state`). -/
theorem d16_honest (s : Bits) :
    D16Rel 5 (fun j l z => ofBool (stAfter s j l z)) (fun j x z => ofBool (KeccakBits.thetaC (stAfter s j) x z))
      (fun j x z => ofBool (KeccakBits.thetaD (stAfter s j) x z)) where
  c0 := by intro x hx z hz; simp only [colSum, thetaC_eq, ofBool_xor]
  cNext := by intro j hj x hx z hz; simp only [colSum, thetaC_eq, ofBool_xor]
  d := by intro j hj x hx z hz; simp only [KeccakBits.thetaD, ofBool_xor]
  chi := by
    intro j hj x hx y hy _ z hz
    have hT : ∀ x' < 5, chiIn (fun l z => ofBool (stAfter s j l z))
        (fun x z => ofBool (KeccakBits.thetaD (stAfter s j) x z)) x' y z
        = ofBool (KeccakBits.rhoPi (KeccakBits.theta (stAfter s j)) (x' + 5 * y) z) := by
      intro x' _
      simp only [chiIn, KeccakBits.rhoPi, KeccakBits.theta, ofBool_xor]
    rw [stAfter_succ s j hj, round_apply _ _ x y z hx]
    simp only [chiOut]
    rw [hT x hx, hT ((x + 2) % 5) (Nat.mod_lt _ (by decide)), hT ((x + 1) % 5) (Nat.mod_lt _ (by decide)),
      ofBool_xor, ofBool_chi]
    congr 1
    by_cases hxy : x = 0 ∧ y = 0
    · have e : x + 5 * y = 0 := by omega
      rw [ite_eq_left hxy, decide_eq_true e, Bool.true_and, rcBit, testBit_toNat64]
    · have e : ¬ x + 5 * y = 0 := by omega
      rw [ite_eq_right hxy, decide_eq_false e, Bool.false_and]
      rfl

/-- The canonical D8t assignment of value-level relations `A, C, D`: Θ cells `A` and `D`, the D slot's cells the two
column sums, Χ cells the `b`s. -/
def d8Cells (A C D : ℕ → ℕ → ℕ → F64) :
    (ℕ → ℕ → ℕ → ℕ → F64) × (ℕ → ℕ → ℕ → ℕ → F64) × (ℕ → ℕ → ℕ → ℕ → F64) :=
  (fun j x z r => if r < 5 then A j (x + 5 * r) z else if r = 7 then D j x z else 0,
   fun j y z x' => chiIn (A j) (D j) x' y z,
   fun j x z s => if s = 0 then C j ((x + 4) % 5) z else C j ((x + 1) % 5) ((z + 63) % 64))

/-- A value-level `D16Rel` is a satisfied D8t instance (on its canonical cells). -/
theorem d16_toD8 {L : ℕ} {A C D : ℕ → ℕ → ℕ → F64} (h : D16Rel L A C D) :
    D8Rel L A (d8Cells A C D).1 (d8Cells A C D).2.1 (d8Cells A C D).2.2 where
  pull := by intro j hj x hx y hy z hz; simp [d8Cells, hy]
  slot0 := by
    intro j hj x hx z hz
    have : C j ((x + 4) % 5) z = colSum (A j) ((x + 4) % 5) z := by
      rcases j with _ | j
      · exact h.c0 _ (Nat.mod_lt _ (by decide)) z hz
      · exact h.cNext j (by omega) _ (Nat.mod_lt _ (by decide)) z hz
    rw [thC_pull (A := A j) (x := (x + 4) % 5) (z := z) (fun y hy => by simp [d8Cells, hy])]
    simpa [d8Cells] using this
  slot1 := by
    intro j hj x hx z hz
    have : C j ((x + 1) % 5) ((z + 63) % 64) = colSum (A j) ((x + 1) % 5) ((z + 63) % 64) := by
      rcases j with _ | j
      · exact h.c0 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
      · exact h.cNext j (by omega) _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
    rw [thC_pull (A := A j) (x := (x + 1) % 5) (z := (z + 63) % 64) (fun y hy => by simp [d8Cells, hy])]
    simpa [d8Cells] using this
  role7 := by
    intro j hj x hx z hz
    have := h.d j hj x hx z hz
    simp [d8Cells, dSlot, this]
  bIn := by
    intro j hj y' hy' _ x' hx' z' hz'
    have hl : piInv (x' + 5 * y') < 25 := piInv_lt _ (by omega)
    simp only [d8Cells, thB, chiIn]
    rw [ite_eq_left (by omega : piInv (x' + 5 * y') / 5 < 5)]
    simp [lane_eq]
  chi := by
    intro j hj y hy hL x hx z hz
    rw [h.chi j hj x hx y hy hL z hz]
    simp only [chiRow, chiOut, d8Cells]

/-- **Completeness**: on a bit state, the honest cells satisfy D8t's rows' constraints and the outputs are
`keccakF` (`L = 5`: the whole permutation). -/
theorem d8_complete (s : Bits) :
    ∃ (A : ℕ → ℕ → ℕ → F64) (T X S : ℕ → ℕ → ℕ → ℕ → F64), D8Rel 5 A T X S ∧
      (∀ l < 25, ∀ z < 64, A 0 l z = ofBool (s l z)) ∧
      (∀ l < 25, ∀ z < 64, A 24 l z = ofBool (KeccakBits.keccakF s l z)) := by
  refine ⟨_, _, _, _, d16_toD8 (d16_honest s), ?_, ?_⟩
  · intro l hl z hz; rfl
  · intro l hl z hz
    show ofBool (stAfter s 24 l z) = _
    rw [stAfter_24]

/-- **D8t's Keccak-f, exactly**: for bit inputs `s`, outputs `o` (bits) are those of a satisfying assignment iff
`o = keccakF s`. -/
theorem d8t_correct (s o : Bits) :
    (∃ (A : ℕ → ℕ → ℕ → F64) (T X S : ℕ → ℕ → ℕ → ℕ → F64), D8Rel 5 A T X S ∧
      (∀ l < 25, ∀ z < 64, A 0 l z = ofBool (s l z)) ∧ (∀ l < 25, ∀ z < 64, A 24 l z = ofBool (o l z))) ↔
    ∀ l < 25, ∀ z < 64, o l z = KeccakBits.keccakF s l z := by
  constructor
  · rintro ⟨A, T, X, S, h, h0, h24⟩ l hl z hz
    have h1 := d8_keccakF h s h0 l hl (by omega) z hz
    rw [h24 l hl z hz] at h1
    cases e1 : o l z <;> cases e2 : KeccakBits.keccakF s l z <;> simp_all [ofBool]
  · intro ho
    obtain ⟨A, T, X, S, h, h0, h24⟩ := d8_complete s
    refine ⟨A, T, X, S, h, h0, fun l hl z hz => ?_⟩
    rw [h24 l hl z hz, ho l hl z hz]

/-! ### Positions -/

/-- Rows a permutation: round `j`'s 320 Θ rows and `64 · planes` Χ rows, planes made `5` but in the last round's
`⌈lanes/5⌉`, plus the `d` rows (four D units each) holding the last round's D values no Χ row holds. -/
def d8Positions (lanes : ℕ) : ℕ :=
  8 * (23 * (320 + 320) + 320 + 64 * ((lanes + 4) / 5) + (320 - 64 * ((lanes + 4) / 5) + 3) / 4)

/-- A whole permutation: `24 · 640 · 8 = 122,880` positions. -/
theorem d8_positions_full : d8Positions 25 = 122880 := by decide

/-- A permutation read to its first lane (a digest's): `121,344` positions. -/
theorem d8_positions_digest : d8Positions 4 = 121344 := by decide

/-- Fewer lanes, fewer positions (never more than a whole permutation). -/
theorem d8_positions_le : ∀ lanes, 1 ≤ lanes → lanes ≤ 25 → d8Positions lanes ≤ 122880 := by decide

/-! ### ρπ is wiring: the Rust's scatter is the gather of `D8Rel.bIn` -/

theorem rho_lt : ∀ l < 25, rho l < 64 := by decide

/-- `keccak8.rs` sends Θ row `(l mod 5, z)`'s push `y = l / 5` to Χ row `(π(l) / 5, (z + ρ_l) mod 64)`, cell
`π(l) mod 5` (`b.place(chi_rows[64 · yp + (z + RHO[l]) % 64], xp, v)`, skipped for planes not made): the same wiring as
`D8Rel.bIn`'s, read from the Χ cell's side (π a bijection of the lanes, `piInv_keccakPi`, `keccakPi_piInv`). -/
theorem bIn_of_scatter {L j : ℕ} {T X : ℕ → ℕ → ℕ → ℕ → F64}
    (h : ∀ l < 25, ∀ z < 64, (j < 23 ∨ Builder.PI l / 5 < L) →
      X j (Builder.PI l / 5) ((z + rho l) % 64) (Builder.PI l % 5) = thB (T j (l % 5) z) (l / 5)) :
    ∀ y' < 5, (j < 23 ∨ y' < L) → ∀ x' < 5, ∀ z' < 64,
      X j y' z' x' = thB (T j (piInv (x' + 5 * y') % 5) ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64))
        (piInv (x' + 5 * y') / 5) := by
  intro y' hy' hL x' hx' z' hz'
  have hl : piInv (x' + 5 * y') < 25 := piInv_lt _ (by omega)
  have hpi : Builder.PI (piInv (x' + 5 * y')) = x' + 5 * y' := keccakPi_piInv _ (by omega)
  have hr := rho_lt _ hl
  have hz : (z' + 64 - rho (piInv (x' + 5 * y'))) % 64 < 64 := Nat.mod_lt _ (by decide)
  have hzz : ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64 + rho (piInv (x' + 5 * y'))) % 64 = z' := by omega
  have := h _ hl _ hz (by rw [hpi]; rcases hL with hL | hL; exact Or.inl hL; right; omega)
  rw [hpi, hzz] at this
  have e1 : (x' + 5 * y') % 5 = x' := by omega
  have e2 : (x' + 5 * y') / 5 = y' := by omega
  rw [e1, e2] at this
  exact this

/-! ### Region shapes -/

theorem d8_roles_width : D8.thetaRoles.size = 8 ∧ D8.chiRoles.size = 8 ∧ D8.dRoles.size = 8 := by decide

end RecCircuit

/-- info: 'RecCircuit.d8_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.d8_keccakF

/-- info: 'RecCircuit.d8_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.d8_complete

/-- info: 'RecCircuit.d8t_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.d8t_correct

/-- info: 'RecCircuit.bIn_of_scatter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.bIn_of_scatter

/-- info: 'RecCircuit.d8_positions_digest' does not depend on any axioms -/
#guard_msgs in
#print axioms RecCircuit.d8_positions_digest
