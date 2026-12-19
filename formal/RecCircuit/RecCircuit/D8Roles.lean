-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Transcribed from `crates/leanvm/rec/src/circuit/keccak8.rs`.
import RecCircuit.Templates

/-!
# D8t's regions' formulas (`keccak8.rs`)

The polynomials and role arrays of D8t's three regions, as `keccak8.rs` builds them (`D8Build.lean` registers them,
`D8t.lean` evaluates them).
-/

namespace RecCircuit

open Primitives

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

/-- Χ role 0 (`chi_roles[0]`, π2v8): `χ_0 + c_7`, ι with cell 7 holding `RC_j[z']` at plane 0, else 0. -/
def chiIota : Poly :=
  ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1).build

/-- A D unit's slot at `s` (`d_unit`): `c_s + c_(s+1)`. -/
def dUnit (s : ℕ) : Poly := ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build

/-- The Θ region's roles (`keccak8/theta`). -/
def thetaRoles : Array Formula :=
  #[.expr (thetaB 0), .expr (thetaB 1), .expr (thetaB 2), .expr (thetaB 3), .expr (thetaB 4), .expr thetaC,
    .expr thetaC, Builder.spare]

/-- The Χ region's roles (`keccak8/chi`). -/
def chiRoles : Array Formula :=
  #[.expr chiIota, .expr (chiX 1), .expr (chiX 2), .expr (chiX 3), .expr (chiX 4), .expr (dUnit 5), Builder.spare,
    .forward]

/-- The `d` region's roles (`keccak8/d`): four D units, each followed by a spare slot. -/
def dRoles : Array Formula :=
  #[.expr (dUnit 0), Builder.spare, .expr (dUnit 2), Builder.spare, .expr (dUnit 4), Builder.spare, .expr (dUnit 6),
    Builder.spare]

end D8

end RecCircuit
