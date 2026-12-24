-- Ported from b928045d:formal/legacy/Completeness/Completeness/{Tables,Honest,Read}.lean (`idx`, `idx_cons`, `idx_lt`,
-- `idx_bitsOf`, `testBit_idx`, `bitsOf_idx`), with `Base.Ntt.bitsOf`.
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
