-- New here: `PcsUse.honestOpening_accepted` and membership's `openingGame_le` with the shape chosen by the run.
module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.Honest
import Base.Facts

/-!
# An honest opening whose shape the run chooses

`PcsUse.honestOpening_accepted` and membership's `openingGame_le` open a commitment of one shape. π1's commitments
have shapes that the run fixes (the trace's shape for `C1`, `C2`'s data for `C2`), and its honest run makes every
opening, whatever the earlier ones gave, before it stops. So here:

* **`honestOpeningGameD`**: `PcsUse.honestOpeningGame` with the shape a function of `pre`'s value; rejected, or none
  made, with probability at most leanPCS's `completenessBound (Qpre + Qmid)` (**`honestOpeningD_accepted`**: leanPCS's
  completeness adversary chooses the shape);
* **`openingGameD`**: a staged game with one honest opening (membership's `openingGame`) whose shape `pre`'s value
  fixes, and whose continuation `rest` takes the opening or its absence (`Option`); an event of no stop but the
  refused opening's has probability at most `completenessBound (Qpre + Qmid)` (**`openingGameD_le`**).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Pi1.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Always queryCostWithin_bind_pure queryCostAtMost_mono)
open LeanPcs.Complete (lazy_bind_le lazy_evalK ext_of_support Ext gOf gOf_agrees evalK
  evalK_commit evalK_proveLog evalK_verifyWith qc_simulate fwdOnly_simulate)
open PcsUse.Honest (AlwaysE mergeE someOr run_someOr_bind always_and Pr_runFrom_bind_mono_always
  Pr_runFrom_eq_zero_of_always)

/-! ## The honest opening -/

section Opening

variable {β γ δ ε : Type} (shape : β → LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : ∀ b, Vector K (2 ^ (shape b).n))
  (mid : ∀ b, LeanPcs.Commitment → Rpm.Comp (γ × Vector E (shape b).n))
  (post : β → γ → Option (List UInt8) → Rpm.Comp δ)
  (after : β → γ → δ → Bool → Rpm.Comp ε)

/-- **An honest opening in a protocol's run, its shape `pre`'s choice** (`PcsUse.honestOpeningGame`). -/
def honestOpeningGameD : Rpm.Comp (Option (γ × δ × Bool × ε)) :=
  pre >>= fun b ↦ LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b) >>= fun cm ↦
    match cm with
    | none => pure none
    | some c =>
      mid b c.commitment >>= fun p ↦ LeanPcs.Prover.prove Rpm.queryPermutation c p.2 >>= fun pf ↦
        post b p.1 pf >>= fun d ↦ PcsUse.honestVerdict (shape b) c p.2 pf >>= fun v ↦
          after b p.1 d v >>= fun e ↦ pure (some (p.1, d, v, e))

/-- **The completeness adversary of the opening**: `pre`, then the shape, the words and, from the commitment,
`mid`'s point. -/
def completenessAdversaryD : LeanPcs.CompletenessAdversary :=
  pre >>= fun b ↦ pure ⟨shape b, words b, fun c ↦ Prod.snd <$> mid b c⟩

theorem completenessExperiment_adversaryD :
    LeanPcs.completenessExperiment (completenessAdversaryD shape pre words mid) =
      pre >>= fun b ↦ LeanPcs.honestOpening (shape b) (words b) (fun c ↦ Prod.snd <$> mid b c) >>=
        fun o ↦ match o with
          | none => pure (decide (shape b).Valid, false)
          | some (commitment, claim, proof) =>
            LeanPcs.verifyWith Rpm.queryPermutation (shape b) commitment claim proof >>= fun acc ↦
              pure (decide (shape b).Valid, acc) := by
  simp only [LeanPcs.completenessExperiment, completenessAdversaryD, bind_assoc, pure_bind]
  refine bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_, _, _⟩ <;> rfl

/-- **The honest proof verifies**: under a permutation `g` that committed `words` and made the opening at `pt`,
`verifyWith`'s folds succeed. -/
theorem verifyFolds_honest (g : KeccakState → KeccakState) {sh : LeanPcs.Shape} (hs : sh.Valid)
    (words : Vector K (2 ^ sh.n)) {c : LeanPcs.Prover.Committed sh}
    (hc : LeanPcs.Prover.commit (M := Id) g sh words = some c) (pt : Vector E sh.n) {pf}
    (hp : (LeanPcs.Complete.proveLog (M := Id) g c pt LeanVM.Prover.grindTries).1 = some pf) :
    (LeanPcs.verifyFoldsWith (M := Id) g sh c.commitment (c.claimAt pt) pf).isSome = true := by
  have hprove : LeanPcs.Prover.prove (M := Id) g c pt = some pf := by
    rw [← LeanPcs.Complete.fst_proveLog]
    exact hp
  obtain ⟨folds, hfolds⟩ := LeanPcs.Complete.verifyFoldsWith_prove g hs words hc pt hprove
  rw [hfolds]
  rfl

/-- **An honest opening is rejected at most as often as in leanPCS's completeness experiment.** -/
theorem honestOpeningD_le (hv : Always pre fun b ↦ (shape b).Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGameD shape pre words mid post after)) PcsUse.OpeningRejected ≤
      Rpm.Pr (Rpm.run (LeanPcs.completenessExperiment (completenessAdversaryD shape pre words mid)))
        (fun o ↦ o.1 = true ∧ o.2 = false) := by
  rw [PcsUse.Pr_run_le_Pr_run_iff, completenessExperiment_adversaryD]
  unfold honestOpeningGameD Common.runWithRandomPermutation
  simp only [Rpm.toOracleComp_bind]
  refine lazy_bind_le _ _ _ _ _ [] fun r1 hr1 ↦ ?_
  obtain ⟨-, hl1⟩ := ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 hpre) []
    (by simp; omega) r1 hr1
  have hs : r1.1 ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp pre)).run' []) := by
    rw [StateT.run'_eq, support_map]; exact ⟨r1, hr1, rfl⟩
  have hvb : (shape r1.1).Valid := PcsUse.mem_support_of_always hv r1.1 (support_simulateQ_run'_subset _ _ _ hs)
  simp only [LeanPcs.honestOpening, Rpm.toOracleComp_bind, bind_assoc,
    LeanPcs.Complete.toOracleComp_commit]
  refine lazy_bind_le _ _ _ _ _ _ fun r2 hr2 ↦ ?_
  simp only [List.length_nil, Nat.zero_add] at hl1
  obtain ⟨hx2, hl2⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_commit (shape r1.1) (words r1.1)))
    _ (by omega) r2 hr2
  rcases r2 with ⟨_ | c, E2⟩
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hvb, LeanPcs.Complete.toOracleComp_free_pure]
  dsimp only at hx2 hl2 ⊢
  simp only [Rpm.toOracleComp_bind, bind_map_left, bind_assoc]
  refine lazy_bind_le _ _ _ _ _ _ fun r3 hr3 ↦ ?_
  obtain ⟨hx3, hl3⟩ := ext_of_support
    ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hmid r1.1 c.commitment)) _ (by omega)
    r3 hr3
  rw [← LeanPcs.Complete.fst_proveLog, Rpm.toOracleComp_map, LeanPcs.Complete.toOracleComp_proveLog]
  simp only [bind_map_left]
  refine lazy_bind_le _ _ _ _ _ _ fun r4 hr4 ↦ ?_
  obtain ⟨hx4, hl4⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_proveLog c r3.1.2
    (by norm_num [LeanVM.Prover.grindTries]))) _ (by omega) r4 hr4
  rcases hpf : r4.1.1 with _ | pf
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hvb, LeanPcs.Complete.toOracleComp_free_pure]
  refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦ ?_) zero_le
  simp only [StateT.run'_eq, support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨r5, hr5, r6, hr6, r7, -, hz⟩ := hz
  simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  have hz' : z.1 = some (r3.1.1, r5.1, r6.1, r7.1) := by rw [hz]
  rw [hz']
  show ¬ r6.1 = false
  have hr6' : r6 ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation (LeanPcs.verifyWith callKeccakF1600 (shape r1.1)
        c.commitment (c.claimAt r3.1.2) pf))).run r5.2) := by
    simpa only [PcsUse.honestVerdict, LeanPcs.Complete.toOracleComp_verifyWith] using hr6
  have hx5 := (ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (hpost _ _ _)) _ (by omega) r5 hr5).1
  have hx6 := LeanPcs.Complete.fwdOnly_ext (fwdOnly_simulate _) _ r6 hr6'
  have hg2 : ∀ x y, Common.forwardLookup E2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y (hx4 x y (hx3 x y h))))
  have hg4 : ∀ x y, Common.forwardLookup r4.2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y h))
  have hc := lazy_evalK _ (gOf r6.2) r1.2 (some c, E2) hr2 hg2
  rw [evalK_commit] at hc
  have hp := lazy_evalK _ (gOf r6.2) r3.2 r4 hr4 hg4
  rw [evalK_proveLog] at hp
  have hv6 := lazy_evalK _ (gOf r6.2) r5.2 r6 hr6' (gOf_agrees _)
  rw [evalK_verifyWith] at hv6
  rw [← hv6]
  change ¬ (LeanPcs.verifyFoldsWith (M := Id) (gOf r6.2) (shape r1.1) c.commitment (c.claimAt r3.1.2)
    pf).isSome = false
  rw [verifyFolds_honest (gOf r6.2) hvb (words r1.1) hc r3.1.2 (by rw [hp]; exact hpf)]
  simp

/-- The completeness adversary makes `pre`'s calls, then `mid`'s. -/
theorem completenessAdversaryD_callsAtMost {Qpre Qmid : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid) :
    (completenessAdversaryD shape pre words mid).CallsAtMost (Qpre + Qmid) :=
  queryCostWithin_bind_pure _ _ (fun b _ hr c ↦
    queryCostAtMost_mono _ ((LeanPcs.queryCostAtMost_map _ _ _ _).2 (hmid b c)) hr) hpre

/-- **An honest opening whose shape the run chooses is accepted**, however late the verifier reads it: rejected, or
none made, with probability at most `completenessBound (Qpre + Qmid)`. -/
theorem honestOpeningD_accepted (hv : Always pre fun b ↦ (shape b).Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGameD shape pre words mid post after)) PcsUse.OpeningRejected ≤
      LeanPcs.completenessBound (Qpre + Qmid) :=
  (honestOpeningD_le shape pre words mid post after hv hpre hmid hpost hQ).trans
    (LeanPcs.Complete.completeness_holds _ _
      (completenessAdversaryD_callsAtMost shape pre words mid hpre hmid))

end Opening

/-! ## The staged game -/

section Game

variable {B Γ Out : Type} (shape : B → LeanPcs.Shape) (pre : ExceptT Out Rpm.Comp B)
  (words : ∀ b, Vector K (2 ^ (shape b).n))
  (mid : ∀ b, LeanPcs.Commitment → ExceptT Out Rpm.Comp (Γ × Vector E (shape b).n)) (z2 : B → Out)
  (rest : ∀ b, LeanPcs.Prover.Committed (shape b) → Γ × Vector E (shape b).n → Option Spec.Bytes →
    ExceptT Out Rpm.Comp Out)

/-- **A staged game with one honest opening, its shape `pre`'s choice**: `pre`; the honest commitment to `words b`,
or the stop `z2 b`; `mid`, from the commitment, gives a value and the point; the honest opening there, made or not;
`rest`. -/
def openingGameD : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← (LeanPcs.Prover.prove Rpm.queryPermutation c p.2 : Rpm.Comp _)
  rest b c p o

variable (d : LeanPcs.Shape)

/-- `honestOpeningGameD`'s shape (`d` after a stop). -/
def shapeH (b : Except Out B) : LeanPcs.Shape :=
  match b with
  | .ok b => shape b
  | .error _ => d

/-- `honestOpeningGameD`'s words. -/
def wordsH : ∀ b : Except Out B, Vector K (2 ^ (shapeH shape d b).n)
  | .ok b => words b
  | .error _ => Vector.replicate _ 0

open Classical in
/-- `honestOpeningGameD`'s `mid`: `mid` at the values `pre` can return (`P`). -/
noncomputable def midH (P : B → Prop) :
    ∀ b : Except Out B, LeanPcs.Commitment → Rpm.Comp (Unit × Vector E (shapeH shape d b).n)
  | .ok b, c => if P b then (fun r ↦ match r with
      | .ok p => ((), p.2)
      | .error _ => ((), Vector.replicate _ 0)) <$> (mid b c).run else pure ((), Vector.replicate _ 0)
  | .error _, _ => pure ((), Vector.replicate _ 0)

/-- **The opening of a staged game is rejected no more often than in `honestOpeningGameD`.** -/
theorem openingGameD_le_honest (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      Rpm.Pr (Rpm.run (honestOpeningGameD (shapeH shape d) pre.run (wordsH shape words d) (midH shape mid d P)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        PcsUse.OpeningRejected := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGameD honestOpeningGameD
  rw [ExceptT.run_bind, map_bind]
  have hboth : Always pre.run fun r ↦ (∀ e, r = .error e → ¬ E e) ∧ ∀ b, r = .ok b → P b :=
    always_and hpre hP
  refine Pr_runFrom_bind_mono_always _ _ _ hboth _ _ (fun r hr E₁ ↦ ?_) []
  rcases r with z | b
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₁ (hr.1 z rfl)) zero_le
  have hPb := hr.2 b rfl
  dsimp only
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₂ ↦ ?_) E₁
  rcases o with _ | c
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₂ (hz2 b)) zero_le
  dsimp only [midH]
  simp only [hPb, ↓reduceIte]
  rw [ExceptT.run_bind, map_bind, bind_map_left]
  refine Pr_runFrom_bind_mono_always _ _ _ (hmid b c.commitment) _ _ (fun x hx E₃ ↦ ?_) E₂
  rcases x with z | p
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₃ (hx z rfl)) zero_le
  dsimp only
  rw [Base.run_lift_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₄ ↦ ?_) E₃
  rcases o with _ | a
  · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
    simp only [PcsUse.honestVerdict, pure_bind]
    exact PcsUse.Pr_runFrom_pure_of E₄ rfl
  · rw [PcsUse.Pr_runFrom_map]
    exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (hrest b c p a) _ (fun _ h ↦ h) E₄) zero_le

/-- **A staged game's honest opening, its shape `pre`'s choice, is refused with probability at most leanPCS's
completeness bound** of the calls before the commitment and between it and the point: an event that no stop of `pre`
or `mid`, no missing commitment and no outcome of `rest` after an opening made has. -/
theorem openingGameD_le (E : Out → Prop) (P : B → Prop) (hd : d.Valid) (hvP : ∀ b, P b → (shape b).Valid)
    (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      LeanPcs.completenessBound (Qpre + Qmid) := by
  refine (openingGameD_le_honest shape pre words mid z2 rest d E P hpre hP hz2 hmid hrest).trans ?_
  refine honestOpeningD_accepted (shapeH shape d) pre.run (wordsH shape words d) (midH shape mid d P) _ _
    (hP.mono fun r hr ↦ by rcases r with z | b; exacts [hd, hvP b (hr b rfl)])
    (Qpost := 0) cpre (fun r c ↦ ?_) (fun _ _ _ ↦ trivial) (by omega)
  rcases r with z | b
  · exact trivial
  · dsimp only [midH]
    split_ifs with hb
    · exact PcsUse.Chain.cost_map _ (cmid b hb c)
    · exact trivial

end Game

end Pi1.Complete

/-- info: 'Pi1.Complete.honestOpeningD_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.honestOpeningD_accepted

end

/-- info: 'Pi1.Complete.openingGameD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.openingGameD_le
