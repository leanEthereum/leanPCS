-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). Walks leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) executable WHIR
-- prover (`Statement/Prover/Whir.lean`: `foldRoundsA`, `roundA`) against its verifier's `foldRoundsT`
-- (`LeanVM/Protocol/Verifier/WhirTarget.lean`).
import WhirView.Run
import Statement.Prover.Whir
import LeanVM.Protocol.Verifier.WhirTarget

/-!
# The lane rounds: two tables agreeing at the drawn challenges

A WHIR level's fold rounds (`foldRoundsA j`, against the verifier's `foldRoundsT j`) send, after each challenge
`c`, the round polynomial `(roundC0A, roundC2A)` of the weight table and the stack table folded at the challenges
so far (`laneMsg`). Two stack tables `g₁`, `g₂` (one weight table `W`) whose round polynomials agree **at the
challenges the run of `g₁` draws**, and whose folds agree after the last of them, make runs that agree along the
path (`corrRun_lane`), when the level's continuation `G` reads only the folded tables and the trees agree where the
path opens commitment `0`.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover

set_option autoImplicit false

/-- A table folded at the challenges `α`, the first first (`foldPairsW` in turn). -/
def foldsW (α : List E) (t : Array E) : Array E := α.foldl (fun cur r ↦ foldPairsW r cur) t

@[simp] theorem foldsW_nil (t : Array E) : foldsW [] t = t := rfl
@[simp] theorem foldsW_cons (c : E) (α : List E) (t : Array E) :
    foldsW (c :: α) t = foldsW α (foldPairsW c t) := rfl

/-- **The round polynomial after the challenges `α`**: `(roundC0A, roundC2A)` of the weight and stack tables folded
at `α` (`roundA`'s two scalars). -/
def laneMsg (α : List E) (W g : Array E) : E × E :=
  (roundC0A (foldsW α W) (foldsW α g), roundC2A (foldsW α W) (foldsW α g))

@[simp] theorem laneMsg_cons (c : E) (α : List E) (W g : Array E) :
    laneMsg (c :: α) W g = laneMsg α (foldPairsW c W) (foldPairsW c g) := rfl

/-- **The lane condition** for `j` rounds at the challenges `β` (the run's): the round polynomials after the first
`1, …, j` challenges agree, and so do the stack tables folded at the first `j`. -/
def LaneOK (W g₁ g₂ : Array E) (j : ℕ) (β : List E) : Prop :=
  (∀ i < j, laneMsg (β.take (i + 1)) W g₁ = laneMsg (β.take (i + 1)) W g₂) ∧
    foldsW (β.take j) g₁ = foldsW (β.take j) g₂

theorem LaneOK.succ {W g₁ g₂ : Array E} {j : ℕ} {c : E} {β : List E} (h : LaneOK W g₁ g₂ (j + 1) (c :: β)) :
    laneMsg [] (foldPairsW c W) (foldPairsW c g₁) = laneMsg [] (foldPairsW c W) (foldPairsW c g₂) ∧
      LaneOK (foldPairsW c W) (foldPairsW c g₁) (foldPairsW c g₂) j β := by
  obtain ⟨hm, hf⟩ := h
  refine ⟨by simpa using hm 0 (by omega), fun i hi ↦ ?_, by simpa using hf⟩
  simpa using hm (i + 1) (by omega)

theorem roundA_eq (claim : E) (W g : Array E) :
    roundA claim W g = Script.send (roundC0A W g) (Script.send (roundC2A W g)
      (Script.ret [roundC0A W g, claim + sumE [roundC2A W g], roundC2A W g])) := rfl

variable (F : KeccakState → KeccakState) (fuel : ℕ)

/-- **The lane rounds agree along the path.** `j` fold rounds from the verifier state `sT` and the prover state
`s`, the weight table `W`, the stack tables `g₁`, `g₂`, then the verifier's continuation `K` and the prover's `G`
(the same for both tables): if the lane condition holds at the challenges the run of `g₁` draws, and the trees at
commitment `0` agree wherever that run opens it, the runs agree along the path. -/
theorem corrRun_lane {γ β : Type} (K : WhirStateT × List E → Prog γ)
    (G : WhirState × List E × Array E × Array E → Script β) (t₁ t₂ : Tree) (L : List Tree) :
    ∀ (j : ℕ) (sT : WhirStateT) (s : WhirState) (lf : List E) (W g₁ g₂ : Array E) (sp : Sponge),
      LaneOK W g₁ g₂ j (chals (traceRun F fuel ((foldRoundsT j sT lf).bind K)
        (some ((foldRoundsA j s lf W g₁).bind G)) sp (t₁ :: L))) →
      (∀ ps ∈ queriesAt 0 (traceRun F fuel ((foldRoundsT j sT lf).bind K)
        (some ((foldRoundsA j s lf W g₁).bind G)) sp (t₁ :: L)), ps.map t₁.opening = ps.map t₂.opening) →
      CorrRun F fuel ((foldRoundsT j sT lf).bind K) (some ((foldRoundsA j s lf W g₁).bind G))
        (some ((foldRoundsA j s lf W g₂).bind G)) sp (t₁ :: L) (t₂ :: L)
  | 0, sT, s, lf, W, g₁, g₂, sp, hl, ht => by
    have hg : g₁ = g₂ := by simpa [LaneOK] using hl.2
    subst hg
    exact corrRun_trees F fuel _ _ _ _ _ _ ht
  | j + 1, sT, s, lf, W, g₁, g₂, sp, hl, ht => by
    simp only [foldRoundsT, foldRoundsA, roundA_eq, Prog.bind_eq, Prog.bind_assoc, Prog.sampleChallenge,
      sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.bind, Script.bind_eq,
      Script.sampleE, Script.bind] at hl ht ⊢
    simp only [traceRun, chals_chal, queriesAt_chal, Script.afterSample, Script.msgOf, Script.afterSend,
      CorrRun] at hl ht ⊢
    obtain ⟨hm, hl⟩ := hl.succ
    simp only [laneMsg, foldsW_nil, Prod.mk.injEq] at hm
    rw [← hm.1, ← hm.2]
    exact ⟨rfl, rfl, corrRun_lane K G t₁ t₂ L j _ _ _ _ _ _ _ hl ht⟩

end WhirView
