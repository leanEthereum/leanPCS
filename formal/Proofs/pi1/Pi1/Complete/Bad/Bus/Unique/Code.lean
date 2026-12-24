-- New here: the stack's level-0 word determines the stack.
module

public import Pi1.Complete.Bad.Bus.Unique.Root
public import LeanVM.Prover.Ntt
public import LeanVM.Protocol.Whir.NovelCode
public import LeanVM.Pcs.Complete.Levels

/-!
# The level-0 word determines the stack

The stack's level-`0` word holds, at each leaf `p < 2^(μ-6+R)`, the `64` lanes' codeword entries at `x_p`
(`LeanVM.Prover.Enc.stackWordFast_eq`); the encoder `Enc_{κ,R}` is injective for `κ + R ≤ 64`
(`LeanVM.Protocol.Whir.enc_injective`), so two stacks with the same word at every leaf of the domain are equal
(**`stackWordFast_inj`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
  LeanVM.Protocol.EndToEnd LeanVM.Prover LeanVM.Prover.Enc LeanPcs.Complete

/-- A lane's encoder entries on the domain determine the lane. -/
theorem encKAt_inj {κ R : ℕ} (h : κ + R ≤ 64) {a b : (Fin κ → Bool) → K}
    (hab : ∀ p < 2 ^ (κ + R), encKAt κ a p = encKAt κ b p) : a = b := by
  have he : encK κ R a = encK κ R b := funext fun v ↦ hab v.val v.isLt
  have h2 : enc κ R (fun u ↦ ofK (a u)) = enc κ R (fun u ↦ ofK (b u)) := by
    rw [enc_ofK, enc_ofK, he]
  have h3 := enc_injective h h2
  funext u
  exact ofK_injective (congrFun h3 u)

/-- **Two stacks with the same level-`0` word on the domain are equal.** -/
theorem stackWordFast_inj {μ R : ℕ} (h6 : laneBits ≤ μ) (h64 : μ - laneBits + R ≤ 64) (hμ : μ ≤ 64)
    (a b : Vector K (2 ^ μ))
    (h : ∀ p < 2 ^ (μ - laneBits + R), stackWordFast μ R a.toArray p = stackWordFast μ R b.toArray p) :
    a = b := by
  have hw : ∀ p < 2 ^ (μ - laneBits + R), stackWord μ R (columnOf a) p = stackWord μ R (columnOf b) p := by
    intro p hp
    have := h p hp
    rwa [show a.toArray = (columnOf a).values.toArray from rfl, show b.toArray = (columnOf b).values.toArray from rfl,
      stackWordFast_eq hμ, stackWordFast_eq hμ] at this
  -- lane by lane
  have hlane : ∀ u < 2 ^ laneBits, blockK μ (columnOf a) u = blockK μ (columnOf b) u := by
    intro u hu
    refine encKAt_inj h64 fun p hp ↦ ?_
    have hp' := hw p hp
    simp only [stackWord, hp, ↓reduceIte] at hp'
    have hl := List.reverse_injective hp'
    have := congrArg (fun l : List K ↦ l.getD u 0) hl
    simpa [List.getD_eq_getElem?_getD, hu] using this
  refine Vector.ext fun i hi ↦ ?_
  set κ := μ - laneBits
  have hsplit : 2 ^ μ = 2 ^ κ * 2 ^ laneBits := by rw [← pow_add]; congr 1; omega
  have hu : i / 2 ^ κ < 2 ^ laneBits := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [hsplit] at hi; rw [mul_comm]; exact hi
  have hx : i % 2 ^ κ < 2 ^ κ := Nat.mod_lt _ (Nat.two_pow_pos _)
  have := congrFun (hlane (i / 2 ^ κ) hu) (fun k : Fin κ ↦ (i % 2 ^ κ).testBit k)
  simp only [blockK, bitsToNat_testBit hx] at this
  rw [show i % 2 ^ κ + 2 ^ κ * (i / 2 ^ κ) = i from Nat.mod_add_div i (2 ^ κ)] at this
  simpa [columnOf, Vector.getD, hi] using this

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.stackWordFast_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.stackWordFast_inj
