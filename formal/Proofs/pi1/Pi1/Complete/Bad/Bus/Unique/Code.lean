-- New here: the stack's level-0 word determines the stack.
module

public import Pi1.Complete.Bad.Bus.Unique.Root
public import LeanPcs.WhirProver.Ntt
public import LeanVM.Protocol.Whir.NovelCode
public import LeanPcs.Complete.Levels

/-!
# The level-0 word determines the stack

The stack's level-`0` word holds, at each leaf `p < 2^(μ-6+R)`, the `64` lanes' codeword entries at `x_p`
(`Enc.stackWordFast_eq`); the encoder `Enc_{κ,R}` is injective for `κ + R ≤ 64`
(`LeanVM.Protocol.Whir.enc_injective`), so two stacks with the same word at every leaf of the domain are equal
(**`stackWordFast_inj`**).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Whir LeanPcs.Protocol.Whir.Complete LeanPcs.Field
  LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
  LeanPcs.Protocol.EndToEnd LeanPcs.WhirProver LeanVM.Prover LeanPcs.WhirProver.Enc LeanPcs.Complete
  LeanVM.Protocol.EndToEnd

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
    (h : ∀ p < 2 ^ (μ - laneBits + R), stackWordFast μ R 64 a.toArray p = stackWordFast μ R 64 b.toArray p) :
    a = b := by
  have hw : ∀ p < 2 ^ (μ - laneBits + R), stackWord μ R 64 (columnOf a) p = stackWord μ R 64 (columnOf b) p := by
    intro p hp
    have := h p hp
    rwa [show a.toArray = (columnOf a).values.toArray from rfl, show b.toArray = (columnOf b).values.toArray from rfl,
      Enc.stackWordFast_eq hμ, Enc.stackWordFast_eq hμ] at this
  -- lane by lane
  have hlane : ∀ u < 2 ^ laneBits, blockK μ (columnOf a) u = blockK μ (columnOf b) u := by
    intro u hu
    refine encKAt_inj h64 fun p hp ↦ ?_
    have hp' := hw p hp
    simp only [stackWord, hp, ↓reduceIte] at hp'
    have := congrArg (fun l : List K ↦ l.getD u 0) hp'
    have hu64 : u < 64 := by simpa [laneBits] using hu
    simpa [List.getD_eq_getElem?_getD, hu64] using this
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
