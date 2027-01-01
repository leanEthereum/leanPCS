module

public import Pi1.Proof.HonestFront
public import Pi1.Proof.HonestCore
public import Pi1.Proof.Copy
public import Pi1.Proof.HonestGate
public import Pi1.Proof.HonestGlobal

/-!
# The honest front is good

If the words of `C1` and `F` hold the relations of π1 (the copy constraints with the setup's `σ`, the gate table, the
lanes, Keccak-f on every call) and `α` is not a pole, the honest `C2` makes every identity zero at every `t`:
`I_0` because the gate table's relations are zero on `V_G` and their batch has degree below `2^(G+1)`
(`gateIdentity_honest`), `I_X` and `I_T` by `blockIdentity_honest` and `shuffleIdentity_honest`, and `I_glob` because
each copy cycle carries one value and the shuffle matches its halves (`globalIdentity_honest`). So the first five
challenges are good (**`good_honest`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable (s : Setup) (S : ℕ → ℕ → E) (α ζ γ : E)

/-- **The honest `Q_W` makes `I_0` zero** at every `t`, if `C2` is zero in `S`, the gate table's relations and the
lanes hold on the words of `C1` and `F`, and the gate table's columns are outside `C2` with at most `G` variables, as
`Setup.new` places them. -/
theorem gateIdentity_honest (hfits : SetupFits s) (hshape : SetupShape s.layout)
    (hvars : ∀ c ∈ s.layout.operands.flatten ++ s.layout.masks ++ s.layout.lanes, c.vars ≤ s.layout.gateVars)
    (hL : C2Layout s.layout) (hS : ∀ x, S c2 x = 0) (hgate : GateHolds s.layout S)
    (hlanes : LanesHold s.layout S) (t η : E) :
    gateIdentity (honestStacks s S α ζ γ) s.layout ⟨α, ζ, γ, t, η⟩ = 0 := by
  set L := s.layout
  set Sh := honestStacks s S α ζ γ
  have hl := hfits.shape.2.1
  have hr := hfits.shape.2.2.1
  have hhG : L.packs.log + 4 ≤ L.gateVars := by
    have h := hfits.lanes
    have h1 : 2 ^ (L.packs.log + 3) < 2 ^ L.gateVars := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    omega
  have hG : L.gateVars < 36 := by
    obtain ⟨X, hX, hXv⟩ := hshape.gateBlock
    rw [← hXv]
    exact (hL.vars.1 X hX).2.2
  have hq := hL.vars.2.2.2.2.2
  have hoff : ∀ g, g ≠ c2 → Sh g = S g := fun g hg ↦ honestStacks_off (c := ⟨g, 0, 0⟩) hg
  have hR : relationsP Sh L γ = relationsP S L γ := by
    simp only [relationsP, relationP_congr hshape hoff]
  have hQ0 (z : E) : limbsAt S L.quotient z = 0 := by
    unfold limbsAt
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨⟨c, j⟩, hcj, rfl⟩ := List.mem_map.mp hx
    have hc : c.stack = c2 := hL.stack c (by simp [c2Columns, List.fst_mem_of_mem_zipIdx hcj])
    simp only [polyAt, columnAt, rowValue, hc, hS, mul_zero, sum_const_zero]
  have hQW (i : ℕ) (hi : i < 2 ^ L.gateVars) : limbsAt Sh L.quotient (ofK (tag (2 ^ L.gateVars + i))) =
      gateIdentity S L ⟨α, ζ, γ, ofK (tag (2 ^ L.gateVars + i)), 0⟩ :=
    limbsAt_coset hL hL.limbs.2.2.2.1 hG hq (fun cj hcj ↦ List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem hcj))) hi
  refine eq_zero_of_polyLt (v := L.gateVars + 1) (by omega) ⟨_, natDegree_gateP_lt_succ Sh hshape hr hvars
    hfits.lanes hhG hq γ, fun t ↦ eval_gateP Sh L hshape.masks hshape.operands hl hr hhG α ζ γ t η⟩ (fun i hi ↦ ?_) t
  rw [gateIdentity_eq Sh hshape hl hr hhG, hR]
  rcases lt_or_ge i (2 ^ L.gateVars) with hi' | hi'
  · rw [eval_relationsP_tag S hshape hl hr hhG hG.le hgate hlanes γ hi',
      (digitAt_eq_zero_iff (by omega) _).mpr ⟨i, hi', rfl⟩, zero_mul, add_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi'
    have hi : i < 2 ^ L.gateVars := by rw [pow_succ] at hi; omega
    rw [digitAt_tag_high hG hi, one_mul, hQW i hi]
    rw [gateIdentity_eq S hshape hl hr hhG, hQ0, mul_zero, add_zero]
    exact CharTwo.add_self_eq_zero _

/-- **The honest `C2` makes `I_glob` zero**, if the copy constraints and the shuffle hold with a permutation `σ` whose
tags `F` holds, and `α` is not a pole. -/
theorem globalIdentity_honest (σ : ℕ → ℕ) (hL : C2Layout s.layout) (hcl : CopyLayout s.layout S σ)
    (ports : List E) (hcopy : CopyHolds s.layout S ports σ) (hα : α ∉ poles s.layout) (t η : E) :
    globalIdentity (honestStacks s S α ζ γ) s.layout ⟨α, ζ, γ, t, η⟩ ports = 0 := by
  have hoff : ∀ g, g ≠ c2 → honestStacks s S α ζ γ g = S g := fun g hg ↦ honestStacks_off (c := ⟨g, 0, 0⟩) hg
  have hcopies (t : E) := copyIdentities_honest (ζ := ζ) (γ := γ) hL hcl hcopy hα t 0
  show globalIdentity (honestStacks s S α ζ γ) s.layout ⟨α, ζ, 0, 0, 0⟩ ports = 0
  rw [global_eq_terms hcl hoff (fun t ↦ (hcopies t).1) (fun t ↦ (hcopies t).2) (copyPole_ne hcl hcopy hα),
    sum_copyTerms_eq_zero hcl hcopy, mul_zero]

/-- **The honest front is good.** If the words `W1` of `C1` hold the relations of π1 and `α` is not a pole, the honest
`C2` makes the first five challenges good. -/
theorem good_honest (hfits : SetupFits s) (hshape : SetupShape s.layout)
    (hvars : ∀ c ∈ s.layout.operands.flatten ++ s.layout.masks ++ s.layout.lanes, c.vars ≤ s.layout.gateVars)
    (hL : C2Layout s.layout) (W1 : ℕ → K) (ports : List E) (σ : ℕ → ℕ)
    (hcl : CopyLayout s.layout (baseStacks s W1) σ) (hcopy : CopyHolds s.layout (baseStacks s W1) ports σ)
    (hgate : GateHolds s.layout (baseStacks s W1)) (hlanes : LanesHold s.layout (baseStacks s W1))
    (hchi : ∀ u v, transition s.layout.packs (traceOf s W1) u v = 0) (x : List E)
    (hα : x.getD 0 0 ∉ poles s.layout) :
    Good s ports W1 (fun y ↦ c2Words s (baseStacks s W1) (y.getD 0 0) (y.getD 1 0) (y.getD 2 0)) x := by
  have hS : ∀ y, baseStacks s W1 c2 y = 0 := fun _ ↦ rfl
  refine ⟨hchi _ _, fun t ↦ ?_⟩
  rw [stacksAt_eq]
  have hcopies := copyIdentities_honest (ζ := x.getD 1 0) (γ := x.getD 2 0) hL hcl hcopy hα t 0
  exact ⟨gateIdentity_honest s _ _ _ _ hfits hshape hvars hL hS hgate hlanes t 0, hcopies.1, hcopies.2,
    globalIdentity_honest s _ _ _ _ σ hL hcl ports hcopy hα t 0⟩

end Pi1.Proof.Honest

end
