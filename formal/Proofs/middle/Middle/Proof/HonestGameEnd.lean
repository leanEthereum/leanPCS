module

public import Middle.Proof.HonestGameAccept
public import Middle.Proof.HonestGameCost

/-!
# M's completeness

The completeness experiment is the staged experiment (`Game.honestGame_eq`). Its event is one of the three openings
refused or the rest. Each opening is the game of leanPCS's completeness after at most `Q + 2^33` calls
(`Game.Pr_refused0_le` with the costs `Game.pre0_cost` and `Game.mid0_cost`, and the same for the others). In the rest
the honest `α` is a pole (`Game.residual_le` with `Game.tailAccepts`), and `BadBound` bounds that. So M is complete
(**`completeness_of_core`**).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec Spec.Middle Middle.Statement Security Security.Middle Middle.Proof.Game
open LeanPCS.Spec.VerifierCircuit (Circuit)
open LeanPcs.Zk.Masked.Calls (commitCost)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **M is complete** with its honest prover, from the facts of the honest run, the bound of the poles and the sizes
of the setup. -/
theorem completeness_of_core {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)} (hm : IsMiddle m c bytecode shape)
    (hh : Honest.ProvesWith m c bytecode shape wit) (hw : Honest.WitnessReplays m c wit)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hrec : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      RecordComplete s.layout)
    (hcore : Honest.CoreFacts m.program c bytecode shape) (hbad : BadBound m c bytecode shape wit)
    (hgame : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      GameSizes s) : Completeness m := by
  intro a Q hQ
  have hv := verifierProg_of hm
  obtain ⟨s₀, hs₀, -, hshape₀, -⟩ := hm.setup default
  have hsz₀ := hsizes _ _ hs₀
  have hfv : m.fixedShape.Valid := hshape₀ ▸ hsz₀.valid f (by decide)
  have hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27 :=
    hshape₀ ▸ commit_le (hsz₀.valid f (by decide)) ((hgame _ _ hs₀).stackVars f (by decide))
  unfold probability Security.Middle.completenessBound
  by_cases hQs : Q < 2 ^ 200
  swap
  · refine (PcsUse.Honest.Pr_run_le_one _ _).trans ?_
    have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQs
    have h1 : (1 : ℚ) ≤ 3 * Security.LeanPcs.completenessBound (Q + 2 ^ 33) := by
      unfold Security.LeanPcs.completenessBound
      have h2 : (1 : ℚ) ≤ (((Q + 2 ^ 33 : ℕ) : ℚ) + 2 ^ 52) / 2 ^ 188 := by
        rw [le_div_iff₀ (by positivity)]
        push_cast
        have : (2 : ℚ) ^ 188 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        linarith
      have h3 : (0 : ℚ) ≤ (((Q + 2 ^ 33 : ℕ) : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 := by positivity
      linarith
    exact le_add_of_nonneg_of_le (by positivity) h1
  rw [honestGame_eq hm hh, PcsUse.Pr_run_map]
  set G := expI m c bytecode shape wit a
  have split : ∀ o : IOut, InScope m o.choice ∧ o.verdict = false →
      Refused 0 o ∨ (Refused 1 o ∨ (Refused 2 o ∨ (InScope m o.choice ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o))) := by
    intro o ⟨hin, hr⟩
    by_cases h0 : Refused 0 o
    · exact Or.inl h0
    by_cases h1 : Refused 1 o
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Refused 2 o
    · exact Or.inr (Or.inr (Or.inl h2))
    refine Or.inr (Or.inr (Or.inr ⟨hin, hr, fun k hk ↦ ?_⟩))
    fin_cases k
    exacts [h0 hk, h1 hk, h2 hk]
  refine (PcsUse.Pr_run_mono _ split).trans ?_
  have o0 := (Pr_refused0_le m c bytecode shape wit a (fun x hx ↦ (hsizes _ _ hx.1).valid c1 (by decide))
    (pre0_cost hQ hfix hsz₀.shape)
    (fun x hx ↦ mid0_cost hx (hsizes _ _ hx.1) (hgame _ _ hx.1) (hv _ _ hx.1)) (by omega)).trans
    (PcsUse.completenessBound_mono (b := Q + 2 ^ 33) (by omega))
  have o1 := (Pr_refused1_le m c bytecode shape wit a (fun b hb ↦ (hsizes _ _ hb.1.1).valid c2 (by decide))
    (pre1_cost hQ hfix hsz₀.shape hsizes hgame)
    (fun b hb ↦ mid1_cost hb (hsizes _ _ hb.1.1) (hgame _ _ hb.1.1) (hv _ _ hb.1.1)) (by omega)).trans
    (PcsUse.completenessBound_mono (b := Q + 2 ^ 33) (by omega))
  have o2 := (Pr_refused2_le m c bytecode shape wit a (fun b hb ↦ (hsizes _ _ hb.1).valid f (by decide))
    (pre2_cost hQ hfix hsz₀.shape hsizes hgame)
    (fun b hb ↦ mid2_cost hb (hsizes _ _ hb.1) (hgame _ _ hb.1) (hv _ _ hb.1)) (by omega)).trans
    (PcsUse.completenessBound_mono (b := Q + 2 ^ 33) (by omega))
  have hr := residual_le (tailAccepts hm hw hsizes hrec hcore hv) hbad hfv (hfix.trans (by norm_num)) hv a Q hQ hQs
  have h3 := (PcsUse.Pr_run_or_le G (Refused 2) _).trans (add_le_add o2 hr)
  have h2 := (PcsUse.Pr_run_or_le G (Refused 1) _).trans (add_le_add o1 h3)
  have h1 := (PcsUse.Pr_run_or_le G (Refused 0) _).trans (add_le_add o0 h2)
  refine h1.trans (le_of_eq ?_)
  ring

end Middle.Proof

end
