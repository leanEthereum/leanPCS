module

public import Pi1.Proof.Parts.Front
public import Pi1.Proof.Parts.Decode

/-!
# The copy argument with the shuffle on π1's tables

The positions are the rows of the copy blocks and the ports. Row `i` of block `X` is the position `o_X + i`, its value
is `V_X(ω_i)` and its `σ` is `σ_X(ω_i)`, a tag. Port `j` is the position `public + j`, its value the public value `P_j`
and its `σ` the tag `σ_j` of the layout. The record table has `2^(m+1)` rows, row `r` has the fields `lev, f_0, f_1`
at `ω_r`. Its first half pulls at the shuffle tags `ω_(o_sh + i)`, its second half pushes at `ord(ω_i)`.

* **`CopySound`** says that if `σ` is a permutation of the positions whose tags `F` holds, and the copy constraints or
  the shuffle fail, then at most `(3 + 2 N − 1) |E|` pairs `(α, ζ)` let some `C2` meet `I_X = 0` and `I_T = 0` at
  every `t` and `I_glob = 0`. `N` counts the positions and the record table's rows.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1 Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable (layout : Layout) (S : ℕ → ℕ → E)

/-- Field `k` of record row `r`, `lev` then the two fields, at `ω_r`. -/
def recordField (r : ℕ) (k : Fin 3) : E :=
  if k = 0 then polyAt S layout.records.lev (ofK (tag r))
  else limbsAt S (layout.records.fields.getD (k - 1) []) (ofK (tag r))

/-- **The copy constraints and the shuffle hold.** Each position has the value of its `σ`, and `ord` matches the
second half of the record table to the first half with equal fields. -/
def CopyHolds (ports : List E) (σ : ℕ → ℕ) : Prop :=
  (∀ p ∈ positions layout, positionValue layout S ports p = positionValue layout S ports (σ p)) ∧
    ∃ π : ℕ → ℕ, Set.InjOn π (range (2 ^ layout.records.vars)) ∧ ∀ y < 2 ^ layout.records.vars,
      π y < 2 ^ layout.records.vars ∧
      polyAt S layout.records.ord (ofK (tag y)) = ofK (tag (layout.records.offset + π y)) ∧
      recordField layout S (2 ^ layout.records.vars + y) = recordField layout S (π y)

open Classical in
/-- **The copy argument with the shuffle is sound.** If the copy constraints or the shuffle fail, at most
`(3 + 2 N − 1) |E|` pairs `(α, ζ)` let some words of `C2` make `I_X` and `I_T` zero at every `t` and `I_glob` zero. -/
def CopySound : Prop :=
  ∀ (layout : Layout) (S : ℕ → ℕ → E) (ports : List E) (σ : ℕ → ℕ), CopyLayout layout S σ →
    ¬ CopyHolds layout S ports σ →
      (univ.filter fun αζ : E × E ↦ ∃ words : ℕ → E,
        let S' (g : ℕ) := if g = c2 then words else S g
        let draws (t : E) : Draws E := ⟨αζ.1, αζ.2, 0, t, 0⟩
        (∀ t, ∀ block ∈ layout.blocks, blockIdentity S' (draws t) block = 0) ∧
          (∀ t, shuffleIdentity S' layout (draws t) = 0) ∧ globalIdentity S' layout (draws 0) ports = 0).card ≤
        (3 + 2 * ((positions layout).card + 2 ^ (layout.records.vars + 1)) - 1) * Fintype.card E

end Pi1.Statement

end
