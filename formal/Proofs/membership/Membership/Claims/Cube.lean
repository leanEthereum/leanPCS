-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Basis
public import Base.Ntt.Basis

/-!
# A cube point as a number

`cubeIdx b = Σ_{b k} 2^k`, the number whose bits are `b`, and its inverse `Base.Ntt.bitsOf`.
-/

@[expose] public section

open Finset

namespace Membership.Claims

open Base.Ntt

open Base.Ntt (bitsOf)

end Membership.Claims

end
