-- New here: Keccak-256's sponge as a chain of forward calls, its capacity kept between them.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Bad.Bind.Chain

/-!
# Keccak-256's sponge as a chain of calls

Keccak-256's state over the permutation is `LeanPcs.Common`'s sponge over the kit's states (`keccakStateWith_eq_kit`):
each block is XORed into the rate (`LeanPcs.Common.absorb`, the capacity kept) and the permutation called. As forward
calls
(`fwdF`, `kitF`) at a function `g`, absorbing blocks has the sponge's end as its value and the sponge's inputs as its
forward inputs (`fwdLog`): **`absorbAll_kitF`** (`spongeEnd`, `spongeInputs`). These inputs are the chain
`x_0 … x_n`: `x_0` absorbs the first block into the zero state, `x_(i+1)` the next block into `y_i = g x_i`, so `x_0`
has the zero state's capacity (`capZero_eq`) and `x_(i+1)` has `y_i`'s (`capOf_symm`); the chain at the first call is
`Pi1.Complete.Bad.Y.Sponge`'s `keccakStateWith_chain_hd`. It has one call more than the whole blocks of the message
(`padding320_pad_length`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate
open PcsUse.Honest (FComp evalAt fwdF evalAt_bind evalAt_fwdF)

/-- The kit's padding is `LeanPcs.Common.padding320`. -/
theorem pcsKit_pad : pcsKit.pad = Common.padding320 := rfl

attribute [local irreducible] pcsKit

/-- The kit's sponge step as forward calls. -/
def kitF (y : PcsUse.SpSt) : FComp PcsUse.SpSt := pcsKit.state <$> fwdF (pcsKit.state.symm y)

/-- The kit's sponge step at a function. -/
def kitAt (g : KeccakState → KeccakState) (y : PcsUse.SpSt) : PcsUse.SpSt := pcsKit.state (g (pcsKit.state.symm y))

/-- The sponge's states at `g` from `s` over the blocks: the last. -/
def spongeEnd (g : KeccakState → KeccakState) : PcsUse.SpSt → List (Common.DigestBytes320 × Common.KRest320) →
    PcsUse.SpSt
  | s, [] => s
  | s, B :: bs => spongeEnd g (kitAt g (Common.absorb s B)) bs

/-- The sponge's inputs at `g` from `s` over the blocks. -/
def spongeInputs (g : KeccakState → KeccakState) : PcsUse.SpSt →
    List (Common.DigestBytes320 × Common.KRest320) → List KeccakState
  | _, [] => []
  | s, B :: bs => pcsKit.state.symm (Common.absorb s B) :: spongeInputs g (kitAt g (Common.absorb s B)) bs

/-- Absorbing keeps the capacity. -/
theorem absorb_snd (s : PcsUse.SpSt) (B : Common.DigestBytes320 × Common.KRest320) :
    (Common.absorb s B).2 = s.2 := rfl

/-- One sponge step as forward calls at `g`. -/
theorem evalAt_kitF (g : KeccakState → KeccakState) (y : PcsUse.SpSt) (t : List ℕ) :
    (evalAt g (kitF y)).run t = (kitAt g y, t) := by
  unfold kitF kitAt
  rw [map_eq_bind_pure_comp, evalAt_bind, evalAt_fwdF]
  rfl

theorem fwdLog_kitF (g : KeccakState → KeccakState) (y : PcsUse.SpSt) (t : List ℕ) :
    fwdLog g (kitF y) t = [pcsKit.state.symm y] := by
  unfold kitF
  rw [fwdLog_map]
  rfl

/-- `absorbAll` on `B :: bs` absorbs `B`, permutes, then absorbs `bs`. -/
theorem absorbAll_cons {m : Type → Type} [Monad m] (π : PcsUse.SpSt → m PcsUse.SpSt) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    Common.absorbAll π s (B :: bs) = π (Common.absorb s B) >>= fun y ↦ Common.absorbAll π y bs := rfl

/-- `spongeEnd` on `B :: bs` steps once on `B`, then runs on `bs`. -/
theorem spongeEnd_cons (g : KeccakState → KeccakState) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    spongeEnd g s (B :: bs) = spongeEnd g (kitAt g (Common.absorb s B)) bs := by
  rw [spongeEnd]

/-- `spongeEnd` over no blocks is the start state. -/
theorem spongeEnd_nil (g : KeccakState → KeccakState) (s : PcsUse.SpSt) : spongeEnd g s [] = s := by
  rw [spongeEnd]

/-- The inputs on `B :: bs` are the state absorbing `B`, then the inputs on `bs`. -/
theorem spongeInputs_cons (g : KeccakState → KeccakState) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    spongeInputs g s (B :: bs) =
      pcsKit.state.symm (Common.absorb s B) :: spongeInputs g (kitAt g (Common.absorb s B)) bs  := by
  rw [spongeInputs]

/-- `kitAt g y` is the kit state of `g`'s output at `y`. -/
theorem kitAt_eq (g : KeccakState → KeccakState) (y : PcsUse.SpSt) :
    kitAt g y = pcsKit.state (g (pcsKit.state.symm y)) := rfl

attribute [local irreducible] Common.absorb kitAt

/-- **The sponge as forward calls at `g`**: its value the sponge's end, the tape kept, its forward inputs the
sponge's inputs. -/
theorem absorbAll_kitF (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (Common.DigestBytes320 × Common.KRest320)) (t : List ℕ),
      (evalAt g (Common.absorbAll kitF s bs)).run t = (spongeEnd g s bs, t) ∧
        fwdLog g (Common.absorbAll kitF s bs) t = spongeInputs g s bs
  | s, [], t => ⟨rfl, rfl⟩
  | s, B :: bs, t => by
    obtain ⟨h1, h2⟩ := absorbAll_kitF g (kitAt g (Common.absorb s B)) bs t
    refine ⟨?_, ?_⟩
    · rw [absorbAll_cons, evalAt_bind, StateT.run_bind, evalAt_kitF, spongeEnd_cons]
      exact h1
    · rw [absorbAll_cons, fwdLog_bind, evalAt_kitF, fwdLog_kitF, spongeInputs_cons]
      exact congrArg (_ :: ·) h2

/-- The kit state's capacity, through the lanes. -/
theorem capOf_symm (u : PcsUse.SpSt) : capOf (pcsKit.state.symm u) = u.2 := by
  unfold capOf
  rw [Equiv.apply_symm_apply]

/-- The zero state's capacity is the sponge's initial one. -/
theorem capZero_eq : capZero = pcsKit.iv.2 := by
  unfold capZero capOf
  rw [pcsKit_laws.state_zero]

end Pi1.Complete.Bad

end
