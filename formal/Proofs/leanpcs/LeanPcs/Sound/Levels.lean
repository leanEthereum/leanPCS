module

public import LeanPcs.Sound.FoldGrind

/-!
# The opening of leanPCS, specified

leanPCS's opening (`Spec.LeanPcs.verifyWhir`) is the WHIR opening of the claim, with a proof of
work before each fold challenge. Its round-by-round specification
is WHIR's (`LeanPcs.Protocol.Whir.Sound.Spec`, Annex B's `thm:rbr`), the fold rounds replaced by
`foldRoundsSpecG`:

* `pcsLevelsG`, `verifyWhirG`: the levels and the opening, returning their trace (WHIR's
  `WhirTrace`): the verifier's own programs return the fold challenges, which the trace holds
  (`whirLevels_eq`, `verifyWhir_eq`);
* `PRounds`: the fold rounds' bounds of each level, at its own grind;
* `levelsSpecP`: the levels from the doom of the first (`LevelPre`), each group of challenges
  within `εmax` after its grind, an accepting return with a good trace (`traceGood`);
* `openingSpec`: **the opening**, from "every bad candidate of the committed word violates the
  claim" (`OpeningPre`), the levels' specification from level 0's doom.
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol
  LeanVM.Protocol.Compile LeanVM.Prover LeanPcs.Protocol.Whir.Sound
  LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open Finset

/-! ## The programs, returning their trace -/

/-- **The levels, returning their trace**: `Spec.LeanPcs.whirLevels` with the same events. -/
def pcsLevelsG (logN laneFolds : ℕ) (eb : List E → E) :
    ℕ → List Level → WhirState → VerifierProgram WhirTrace
  | _, [], _ => VerifierProgram.fail
  | index, [level], s =>
    foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
      LeanPcs.Protocol.Whir.Sound.finalTailG logN laneFolds eb index level.whir (roundsSt s r) r.1 >>= fun folded ↦
        VerifierProgram.ret (.final r.1 folded)
  | index, level :: next :: rest, s =>
    foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
      LeanPcs.Protocol.Whir.Sound.midTailC logN index level.whir next.whir (fun s' ↦
        pcsLevelsG logN laneFolds eb (index + 1) (next :: rest) s' >>= fun tr ↦
          VerifierProgram.ret (.mid r.1 tr)) (roundsSt s r) r.1

/-- The fold challenges of a trace, those of the first level first. -/
def traceAlphas : WhirTrace → List E
  | .final alphas _ => alphas
  | .mid alphas rest => alphas ++ traceAlphas rest

/-- The last level of leanPCS's opening, by its fold rounds and WHIR's final level. -/
theorem whirLevels_final (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Level)
    (s : WhirState) :
    Spec.LeanPcs.whirLevels logN laneFolds eb index [level] s =
      foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
        LeanPcs.Protocol.Whir.Sound.finalTailG logN laneFolds eb index level.whir (roundsSt s r) r.1 >>= fun _ ↦
          VerifierProgram.ret (s.alphas ++ r.1) := by
  obtain ⟨level, bits⟩ := level
  rw [Spec.LeanPcs.whirLevels]
  refine bind_congr_returns (returns_foldRounds _ _ _) fun ⟨alphas, claim⟩ hr ↦ ?_
  simp only at hr
  simp only [LeanPcs.Protocol.Whir.Sound.finalTailG, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
    hr]
  rfl

/-- A level of leanPCS's opening before the last, by its fold rounds and WHIR's level. -/
theorem whirLevels_mid (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (level next : Level) (rest : List Level) (s : WhirState) :
    Spec.LeanPcs.whirLevels logN laneFolds eb index (level :: next :: rest) s =
      foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
        LeanPcs.Protocol.Whir.Sound.midTailC logN index level.whir next.whir
          (fun s' ↦ Spec.LeanPcs.whirLevels logN laneFolds eb (index + 1) (next :: rest) s')
          (roundsSt s r) r.1 := by
  obtain ⟨level, bits⟩ := level
  obtain ⟨next, bits'⟩ := next
  rw [Spec.LeanPcs.whirLevels]
  refine bind_congr_returns (returns_foldRounds _ _ _) fun ⟨alphas, claim⟩ hr ↦ ?_
  simp only at hr
  simp only [LeanPcs.Protocol.Whir.Sound.midTailC, LeanPcs.Protocol.Whir.Sound.batchedOf, bind_eq, hr]
  rfl

/-- **The levels return the fold challenges of their trace**, after those of the state. -/
theorem whirLevels_eq (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Level) (s : WhirState),
      Spec.LeanPcs.whirLevels logN laneFolds eb index levels s =
        (pcsLevelsG logN laneFolds eb index levels s).bind fun tr ↦
          VerifierProgram.ret (s.alphas ++ traceAlphas tr)
  | index, [], s => by simp [pcsLevelsG, Spec.LeanPcs.whirLevels, VerifierProgram.bind]
  | index, [level], s => by
    rw [whirLevels_final]
    simp only [pcsLevelsG, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
      traceAlphas]
  | index, level :: next :: rest, s => by
    rw [whirLevels_mid]
    simp only [pcsLevelsG, LeanPcs.Protocol.Whir.Sound.midTailC, bind_eq, VerifierProgram.bind_assoc]
    refine congrArg (VerifierProgram.bind _) (funext fun r ↦ ?_)
    iterate 7 refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
    rw [whirLevels_eq logN laneFolds eb (index + 1) (next :: rest)]
    simp only [VerifierProgram.ret_bind, traceAlphas, glueLevel, roundsSt, List.append_assoc]

/-! ## The levels -/

/-- **The fold rounds' bounds of the levels** from level `i`, each at its own grind. -/
def PRounds (codes : ℕ → LevelCode) (εmax : ENNReal) : ℕ → List Level → Type
  | _, [] => PUnit
  | i, level :: rest =>
    RoundBoundsI (codes i) level.foldGrindingBits εmax × PRounds codes εmax (i + 1) rest

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-- **The levels' specification**: from level `i`'s doom with a stable predicate `B`, every
group escapes within `εmax` after its grind, and an accepting return has a good trace. -/
noncomputable def levelsSpecP (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) :
    (levels : List Level) → (i pre : ℕ) → PRounds codes εmax i levels →
      LeanPcs.Protocol.Whir.Sound.LadderOK codes εmax i (levels.map (·.whir)) →
      (B : List (ℕ × ℕ × Word) → TPred) → PredStable i B → (s : WhirState) →
      Compile.Spec (pcsLevelsG μ ℓ₀ w i levels s)
        (fun h ↦ LeanPcs.Protocol.Whir.Sound.LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
        (fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood codes i B tr (commits h)) εmax 0 0
  | [], i, pre, _, _, B, _, s =>
    (Spec.fail (Pre := fun h ↦ LeanPcs.Protocol.Whir.Sound.LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
      (Post := fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood codes i B tr (commits h))).mono (fun _ h ↦ h) (fun _ _
        h ↦ h)
      le_rfl le_rfl le_rfl
  | [level], i, pre, RB, hA, B, hB, s =>
    have hA : LeanPcs.Protocol.Whir.Sound.LadderOK codes εmax i [level.whir] := hA
    ((foldRoundsSpecG μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ LeanPcs.Protocol.Whir.Sound.ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ RB.1 level.whir.fold
          s []
        (by simp [hA.1])).bind' fun r ↦
      ((LeanPcs.Protocol.Whir.Sound.finalTailSpec μ ℓ₀ w i (codes i) pre B level.whir hw hℓ₀ ⟨hA.1, hA.2.1⟩ hA.2.2 hB
          (roundsSt s r) r.1).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, by rw [hp.2, hA.1]⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun folded ↦
      Spec.ret (Post := fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood codes i B tr (commits h)) (.final r.1
        folded)).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | level :: next :: rest, i, pre, RB, hA, B, hB, s =>
    have hA : LeanPcs.Protocol.Whir.Sound.LadderOK codes εmax i (level.whir :: next.whir :: rest.map (·.whir)) := hA
    ((foldRoundsSpecG μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ LeanPcs.Protocol.Whir.Sound.ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ RB.1 level.whir.fold
          s []
        (by simp [hA.1])).bind' fun r ↦
      if hr : r.1.length = (codes i).ℓ then
      (LeanPcs.Protocol.Whir.Sound.midTailSpec μ ℓ₀ w i (codes i) (codes (i + 1)) pre B μ level.whir next.whir rfl
        ⟨hA.1, hA.2.1⟩ hA.2.2.2.head hA.2.2.1 hB (roundsSt s r) r.1 _
        (fun s' ↦
          ((levelsSpecP hw hℓ₀ (next :: rest) (i + 1) (pre + (codes i).ℓ) RB.2 hA.2.2.2
            (LeanPcs.Protocol.Whir.Sound.nextPred i (codes i) (codes (i + 1)) hA.2.2.1.hκ B r.1)
            (LeanPcs.Protocol.Whir.Sound.predStable_nextPred hB r.1) s').bind' fun tr ↦
          (Spec.ret (Post := fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood codes i B tr (commits h))
            (.mid r.1 tr)).mono (fun _ h ↦ ⟨hA.2.2.1.hκ, hr, h⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl))).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, hr⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hr (by rw [hp.2, hA.1])) (fun _ _ h ↦ h) le_rfl zero_le
        le_rfl).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The opening -/

/-- **The opening, returning its trace**: `Spec.LeanPcs.verifyWhir` with the same events. -/
def verifyWhirG (levels : List Level) (n : ℕ) (point : List E) (value : E) :
    VerifierProgram WhirTrace :=
  pcsLevelsG n ((levels.head?.map (·.whir.fold)).getD 0) (fun x ↦ eqEval point x) 0 levels
    ⟨value, [], []⟩

/-- **The opening returns the fold challenges of its trace.** -/
theorem verifyWhir_eq (levels : List Level) (n : ℕ) (point : List E) (value : E) :
    Spec.LeanPcs.verifyWhir levels n point value =
      (verifyWhirG levels n point value).bind fun tr ↦ VerifierProgram.ret (traceAlphas tr) := by
  unfold Spec.LeanPcs.verifyWhir verifyWhirG
  rw [whirLevels_eq]
  rfl

/-- **The specification of leanPCS's opening.** From `OpeningPre` of the claim (every bad
candidate of the committed word at level 0's threshold violates it), every group of challenges is
within `εmax` after its grind, and an accepting return has a good trace from level 0's
predicate. -/
noncomputable def openingSpec {n R : ℕ} {level : Level} {rest : List Level}
    (point : List E) (value : E) (hpoint : point.length = n) (hℓ : level.whir.fold = laneBits)
    (hμ : laneBits ≤ n) (hκ₀ : (codes 0).κ = n - laneBits) (hR₀ : (codes 0).R = R)
    (hthr : (codes 0).deg < (codes 0).A) (RB : PRounds codes εmax 0 (level :: rest))
    (hA : LeanPcs.Protocol.Whir.Sound.LadderOK codes εmax 0 ((level :: rest).map (·.whir))) (Bad : Column n → Prop) :
    Compile.Spec (verifyWhirG (level :: rest) n point value)
      (fun h ↦ OpeningPre n R ((codes 0).A) (eqEval point, value) Bad (commits h))
      (fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood codes 0 (lvl0Pred n Bad) tr (commits h)) εmax 0 0 :=
  have hA' : LeanPcs.Protocol.Whir.Sound.LadderOK codes εmax 0 (level.whir :: rest.map (·.whir)) := hA
  have hℓ₀ : (codes 0).ℓ = laneBits := by rw [← hA'.head.1, hℓ]
  Spec.congr (by simp [verifyWhirG, hℓ])
    ((levelsSpecP (ℓ₀ := laneBits) (by simpa [hpoint] using isMultiaffine_eqEval point) hμ
      (level :: rest) 0 0 RB hA (lvl0Pred n Bad) (predStable_lvl0Pred n Bad)
      ⟨value, [], []⟩).mono
    (fun h hp ↦ LeanPcs.Protocol.Whir.Sound.levelPre_zero (codes 0) hκ₀ hR₀ hℓ₀ hμ hthr (fun x ↦ eqEval point x) value
      Bad
      (commits h) (LeanPcs.Protocol.Whir.Sound.shapeOK_of_shapeOK₀ hκ₀ hR₀ hℓ₀ hp.1) hp.1.1 hp.2)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

end LeanPcs
