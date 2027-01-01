module

public import Pi1.Proof.HonestTail
public import Pi1.Proof.Pi1
public import Pi1.Proof.KnowledgeRounds

/-!
# π1 accepts the honest prover

π1 as an interactive proof (`pi1Accepts`) with the honest tail prover after the first seven challenges
(`honestPi1`). If the first five challenges are good (`Good`, the χ claim true and every identity zero at every
`t`) and the bytecode's value is true, the tail starts true at every `t, η` (`tailOf_busSum`), so π1 accepts at every
draw (**`pi1Accepts_honest`**, from `tailComplete`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable (s : Setup) (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K)

/-- **π1's honest prover**, the honest tail prover of the tail after the first seven challenges. -/
noncomputable def honestPi1 (l : List E) : List E := Tail.honest (tailAt s ports W1 C2 (l.take 7)) (l.drop 7)

/-- **The tail accepts the honest prover** after challenges whose first five are good, if the bytecode's value is
true. -/
theorem tailAt_accepts_honest (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (hf : s.layout.bytecode.stack = f)
    (hbc : Knowledge.BytecodeTrue s ports)
    {z : List E} (hgood : Good s ports W1 C2 (z.take 5)) (draws : List E)
    (hlen : draws.length = tailChallenges s) :
    (tailAt s ports W1 C2 z).accepts (Tail.honest (tailAt s ports W1 C2 z)) draws := by
  set x := z.take 5
  have hzi : ∀ i < 5, z.getD i 0 = x.getD i 0 := fun i hi ↦ by rw [getD_take hi]
  have hT : tailAt s ports W1 C2 z = tailOf s ports (wordsAt s W1 C2 x) z := rfl
  have hS : (fun g y ↦ ofK (wordsAt s W1 C2 x g y)) = stacksAt s W1 C2 x := rfl
  rw [hT]
  refine tailComplete _ (tailOf_valid s ports hfits hp _ _) ?_ ?_ ?_ _ ?_
  · show transition s.layout.packs (traceOf s W1) (z.getD 3 0) (z.getD 4 0) = 0
    rw [hzi 3 (by norm_num), hzi 4 (by norm_num)]
    exact hgood.1
  · rw [tailOf_busSum s ports hfits, hS]
    refine sum_eq_zero fun i hi ↦ ?_
    obtain ⟨h0, hX, hT, hglob⟩ := hgood.2 (z.getD 5 0)
    rw [hzi 0 (by norm_num), hzi 1 (by norm_num), hzi 2 (by norm_num)]
    have hid : idFun (stacksAt s W1 C2 x) s.layout ports (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) i (z.getD 5 0) =
        0 := by
      unfold idFun
      split_ifs with h1 h2 h3
      · exact h0
      · rw [List.getElem?_eq_getElem (by omega)]
        exact hX _ (List.getElem_mem _)
      · exact hT
      · exact hglob
    rw [hid, mul_zero]
  · show ports.getLastD 0 = ∑ i ∈ range (2 ^ s.layout.bytecode.vars),
      eqAt ((ports.drop inputPorts).dropLast) i *
        ofK (wordsAt s W1 C2 x s.layout.bytecode.stack (s.layout.bytecode.offset + i))
    rw [hbc, hf]
    rfl
  · rw [hlen, Tail.challenges, tailChallenges]
    simp only [tailOf]

/-- **π1 accepts the honest prover.** If the first five challenges are good and the bytecode's value is true, π1
accepts at every draw. -/
theorem pi1Accepts_honest (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (hf : s.layout.bytecode.stack = f)
    (hbc : Knowledge.BytecodeTrue s ports)
    (x : List E) (hx : x.length = 5) (hgood : Good s ports W1 C2 x) (y : List E)
    (hy : y.length = 2 + tailChallenges s) :
    pi1Accepts s ports W1 C2 (honestPi1 s ports W1 C2) (x ++ y) := by
  set z := (x ++ y).take 7
  have hz : z.length = 7 := by simp only [z, List.length_take, List.length_append]; omega
  have hz5 : z.take 5 = x := by
    simp only [z, List.take_take, show min 5 7 = 5 from rfl, List.take_left' hx]
  rw [pi1Accepts_iff]
  have hprover : (fun l ↦ honestPi1 s ports W1 C2 (z ++ l)) = Tail.honest (tailAt s ports W1 C2 z) := by
    funext l
    rw [honestPi1, List.take_left' hz, List.drop_left' hz]
  rw [hprover]
  exact tailAt_accepts_honest s ports W1 C2 hfits hp hf hbc (by rw [hz5]; exact hgood) _
    (by rw [List.length_drop, List.length_append, hx, hy]; omega)

end Pi1.Proof

end
