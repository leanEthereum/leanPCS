-- Ported from b928045d:formal/legacy/Heap/Heap/Deployed.lean: leanVM module style, imports renamed. Only `restrict` is
-- kept: the legacy file's deployed basis (`basisK`, `basis`, their lemmas) was the legacy statement's
-- (`Bridge.statementConsts`, `Compose.basisK`), which this tree does not have; π1's basis is `Spec.Pi1.beta`.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.Heap.Cantor

@[expose] public section

/-!
# A Cantor basis cut to its first vectors

`restrict B n h`: the first `n ≤ m` vectors of a Cantor basis of `m` vectors, a Cantor basis.
-/

namespace Heap.Deployed

open QuotientSecurity

/-- A Cantor basis of `m` vectors, cut to its first `n ≤ m`. -/
def restrict {F : Type*} [Field F] {m : ℕ} (B : CantorBasis F m) (n : ℕ) (h : n ≤ m) :
    CantorBasis F n :=
  ⟨B.β, B.zero, fun k hk ↦ B.succ k (by omega)⟩

end Heap.Deployed

end
