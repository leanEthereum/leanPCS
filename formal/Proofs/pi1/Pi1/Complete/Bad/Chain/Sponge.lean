-- New here: Keccak-256's sponge as a chain of forward calls, its capacity kept between them.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Bad.Bind.Chain

/-!
# Keccak-256's sponge as a chain of calls

Keccak-256's state over the permutation is `common`'s sponge over the kit's states (`keccakStateWith_eq_kit`): each
block is XORed into the rate (`Common.absorb`, the capacity kept) and the permutation called. As forward calls
(`fwdF`) at a function `g`, its forward inputs (`fwdLog`) are the chain `x_0 … x_n`: `x_0` absorbs the first block
into the zero state, `x_(i+1)` the next block into `y_i = g x_i`, so **`x_0` has the zero state's capacity and
`x_(i+1)` has `y_i`'s** (`capOf`), and the state at `g` is `y_n` (**`keccakStateWith_chain`**). It has one call more
than the whole blocks of the message (`padding320_pad_length`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate
open Membership.Completeness (FComp evalAt fwdF evalAt_bind evalAt_fwdF)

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

theorem absorbAll_cons {m : Type → Type} [Monad m] (π : PcsUse.SpSt → m PcsUse.SpSt) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    Common.absorbAll π s (B :: bs) = π (Common.absorb s B) >>= fun y ↦ Common.absorbAll π y bs := rfl

theorem spongeEnd_cons (g : KeccakState → KeccakState) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    spongeEnd g s (B :: bs) = spongeEnd g (kitAt g (Common.absorb s B)) bs := spongeEnd.eq_2 g s B bs

theorem spongeEnd_nil (g : KeccakState → KeccakState) (s : PcsUse.SpSt) : spongeEnd g s [] = s :=
  spongeEnd.eq_1 g s

theorem spongeInputs_cons (g : KeccakState → KeccakState) (s : PcsUse.SpSt)
    (B : Common.DigestBytes320 × Common.KRest320) (bs : List (Common.DigestBytes320 × Common.KRest320)) :
    spongeInputs g s (B :: bs) =
      pcsKit.state.symm (Common.absorb s B) :: spongeInputs g (kitAt g (Common.absorb s B)) bs :=
  spongeInputs.eq_2 g s B bs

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

/-- **A sponge over at least one block is a chain of calls**: the calls `x_i → y_i = g x_i`, `i ≤ n`, one a block,
`x_0` of `s`'s capacity, `x_(i+1)` of `y_i`'s, each an input of the sponge, its end `y_n`'s kit state. -/
theorem sponge_chain (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (Common.DigestBytes320 × Common.KRest320)), bs ≠ [] →
      ∃ (n : ℕ) (x : ℕ → KeccakState), n + 1 = bs.length ∧ (∀ i ≤ n, x i ∈ spongeInputs g s bs) ∧
        capOf (x 0) = s.2 ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
        spongeEnd g s bs = pcsKit.state (g (x n))
  | _, [], h => absurd rfl h
  | s, [B], _ => by
    refine ⟨0, fun _ ↦ pcsKit.state.symm (Common.absorb s B), rfl, fun i _ ↦ ?_, ?_, fun i hi ↦ absurd hi
      (Nat.not_lt_zero i), ?_⟩
    · rw [spongeInputs_cons]; exact List.mem_cons_self ..
    · rw [capOf_symm, absorb_snd]
    · rw [spongeEnd_cons, spongeEnd_nil, kitAt_eq]
  | s, B :: B' :: bs, _ => by
    obtain ⟨n, x, hn, hmem, h0, hstep, hend⟩ := sponge_chain g (kitAt g (Common.absorb s B)) (B' :: bs)
      (List.cons_ne_nil _ _)
    let x' : ℕ → KeccakState := fun
      | 0 => pcsKit.state.symm (Common.absorb s B)
      | i + 1 => x i
    refine ⟨n + 1, x', by simp [hn], fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
    · rw [spongeInputs_cons]
      rcases i with _ | i
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hmem i (by omega))
    · show capOf (pcsKit.state.symm (Common.absorb s B)) = s.2
      rw [capOf_symm, absorb_snd]
    · rcases i with _ | i
      · show capOf (x 0) = capOf (g (pcsKit.state.symm (Common.absorb s B)))
        rw [h0]
        unfold capOf
        rw [kitAt_eq]
      · exact hstep i (by omega)
    · rw [spongeEnd_cons]
      exact hend

/-- **Keccak-256's state over a function is the end of its chain of calls**: for a message of at least `136` bytes,
`n ≥ 1` calls `x_i → g x_i`, all forward inputs of the state as forward calls, `x_0` of the zero state's capacity,
`x_(i+1)` of `g x_i`'s, the state `g x_n`. -/
theorem keccakStateWith_chain (g : KeccakState → KeccakState) (data : Spec.Bytes) (hd : 136 ≤ data.length)
    (t : List ℕ) :
    ∃ (n : ℕ) (x : ℕ → KeccakState), 0 < n ∧ (∀ i ≤ n, x i ∈ fwdLog g (Spec.keccakStateWith fwdF data) t) ∧
      capOf (x 0) = capZero ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
      Id.run (Spec.keccakStateWith (fun z ↦ pure (g z)) data) = g (x n) := by
  have hlen : (pcsKit.pad.pad (data ++ [keccakTag])).length = data.length / 136 + 1 := by
    rw [pcsKit_pad, Common.padding320_pad_length, Common.tagSplit_concat (by decide)]
  have hF : Spec.keccakStateWith fwdF data =
      pcsKit.state.symm <$> Common.absorbAll kitF pcsKit.iv (pcsKit.pad.pad (data ++ [keccakTag])) :=
    keccakStateWith_eq_kit fwdF data
  have hI : Spec.keccakStateWith (fun z ↦ (pure (g z) : Id KeccakState)) data =
      pcsKit.state.symm <$> Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _))
        pcsKit.iv (pcsKit.pad.pad (data ++ [keccakTag])) :=
    keccakStateWith_eq_kit _ data
  generalize pcsKit.pad.pad (data ++ [keccakTag]) = bs at hlen hF hI
  have hne : bs ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨n, x, hn, hmem, h0, hstep, hend⟩ := sponge_chain g pcsKit.iv bs hne
  have hId : ∀ (s : PcsUse.SpSt) (cs : List (Common.DigestBytes320 × Common.KRest320)),
      Id.run (Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _)) s cs) =
        spongeEnd g s cs := by
    intro s cs
    induction cs generalizing s with
    | nil => rfl
    | cons B cs ih =>
      rw [absorbAll_cons, spongeEnd_cons, ← ih, kitAt_eq]
      rfl
  obtain ⟨-, hlog⟩ := absorbAll_kitF g pcsKit.iv bs t
  have h2 : 2 ≤ bs.length := by
    rw [hlen]
    have := Nat.div_pos hd (by norm_num : 0 < 136)
    omega
  refine ⟨n, x, by omega, fun i hi ↦ ?_, ?_, hstep, ?_⟩
  · rw [hF, fwdLog_map, hlog]
    exact hmem i hi
  · rw [h0, capZero_eq]
  · rw [hI]
    show pcsKit.state.symm (Id.run (Common.absorbAll _ pcsKit.iv bs)) = _
    rw [hId, hend, Equiv.symm_apply_apply]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.keccakStateWith_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.keccakStateWith_chain
