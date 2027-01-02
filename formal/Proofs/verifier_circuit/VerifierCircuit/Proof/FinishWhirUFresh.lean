module

public import VerifierCircuit.Proof.FinishWhirUWeight
public import VerifierCircuit.Proof.FinishWhirUUnitsLevel
public import VerifierCircuit.Proof.WhirLevelUKeptSteps
import VerifierCircuit.Proof.FinishWhirUFinalRound
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirLevelURecords

/-! # The challenges of WHIR are fresh

A sample from `UnitsCalm` has new cells and no offset, and the selection `sel * r` of a switched round keeps this. So
each challenge of a switched sumcheck is fresh at the size where the sumcheck starts (`switchedSumcheck_fresh`), and a
level appends fresh challenges to the folds (`levelU_folds`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings Ladder)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

private theorem mux_fresh {n : Nat} {sel on off v : Val} {s t : Builder} (le : n ≤ s.values.size)
    (hon : Fresh n on) (hoff : Fresh n off) (run : (mux sel on off).run s = some (v, t)) : Fresh n v := by
  unfold mux at run
  split at run
  · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    rw [← run.1]; exact hon
  split at run
  · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    rw [← run.1]; exact hoff
  rw [StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨-, z₁, h₁⟩ := (freshAdd le hon hoff).run trivial add
  obtain ⟨-, z₂, h₂⟩ := (freshMul (le.trans z₁) h₁).run trivial mul
  exact ((freshAdd (le.trans (z₁.trans z₂)) h₂ hoff).run trivial last).2.2

private theorem roundStep_fresh {m : Nat} {claim : Val} {s b : Builder} {t u : Transcript} {r next : Val}
    (h : UnitsCalm W m s t)
    (run : ((do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r) : Walk (Val × Val)).run t).run s = some (((r, next), u), b)) :
    Fresh s.values.size r := by
  obtain ⟨cs, t1, s1, h1, rest⟩ := seq_run run
  obtain ⟨r', t2, s2, h2, rest⟩ := seq_run rest
  obtain ⟨v, t3, s3, h3, rest⟩ := seq_run rest
  cases rest
  obtain ⟨g1, -⟩ := roundPoly_head h1
  obtain ⟨-, -, off, -, new⟩ := sample_covers ((roundPoly_calm m 3 claim none).run h h1) h2
  exact fresh_iff.mpr ⟨off, fun X e => g1.1.size.trans (new X e)⟩

/-- A switched sumcheck round from `UnitsCalm` gives a challenge that is fresh at the size where it starts. -/
theorem switchedRound_fresh {m : Nat} {sel claim : Val} {s b : Builder} {t u : Transcript} {p : Val × Val}
    (h : UnitsCalm W m s t)
    (run : ((Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r))).run t).run s = some ((p, u), b)) :
    s.values.size ≤ b.values.size ∧ Fresh s.values.size p.1 := by
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ⟨le_rfl, fresh_zero⟩
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run
    exact ⟨(roundStep_covers h run).1.1.size, roundStep_fresh h run⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, units, -, -⟩ := readIf_units hr
  obtain ⟨y1, y2⟩ := y
  have calm := UnitsCalm.congr h sponge units
  have gc := (roundStep_covers calm r).1
  have gd : UnitsGrowth c d := KeepsPorts.eq (inv := unitsInvariant) (Mux.sponge_ports _ _ _) hs
  change ((do return (← Mux.mux y1 sel (Val.constant 0), ← Mux.mux y2 sel claim)) : Build _).run d = _ at ho
  obtain ⟨⟨a, d₁⟩, ha, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨e, d₂⟩, he, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have g₁ : UnitsGrowth d d₁ := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) ha
  have g₂ : UnitsGrowth d₁ b := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) he
  change (mux sel y1 (Val.constant 0)).run d = some (a, d₁) at ha
  exact ⟨(gc.trans (gd.trans (g₁.trans g₂))).1.size,
    mux_fresh (gc.trans gd).1.size (roundStep_fresh calm r) fresh_zero ha⟩

/-- Each challenge of a switched sumcheck from `UnitsCalm` is fresh at the size where the sumcheck starts. -/
theorem switchedSumcheck_fresh {m : Nat} {claim : Val} {sels : List Val} {s b : Builder} {t u : Transcript}
    {tail : List Val} {v : Val} (h : UnitsCalm W m s t)
    (run : ((switchedSumcheck claim 3 (sels.map fun x => (x, none))).run t).run s = some (((tail, v), u), b)) :
    ∀ x ∈ tail, Fresh s.values.size x := by
  unfold switchedSumcheck at run
  obtain ⟨⟨c, p⟩, t1, s1, loop, k⟩ := seq_run run
  cases k
  clear run
  have start : ∀ x ∈ (#[] : Array Val).toList, Fresh s.values.size x := by simp
  generalize (#[] : Array Val) = point at loop start
  generalize hn : s.values.size = n at start ⊢
  have le : n ≤ s.values.size := hn ▸ le_rfl
  clear hn
  induction sels generalizing claim point t s with
  | nil =>
    simp only [List.map_nil, List.forIn_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
      at loop
    obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := loop
    exact start
  | cons y ys ih =>
    rw [List.map_cons, List.forIn_cons] at loop
    obtain ⟨step, t2, s2, h2, k2⟩ := seq_run loop
    obtain ⟨⟨ch, nx⟩, t3, s3, h3, k3⟩ := seq_run h2
    cases k3
    dsimp only at k2
    obtain ⟨z, f⟩ := switchedRound_fresh h h3
    refine ih (h := (round_units m 3 y claim none).run h h3) (loop := k2) (le := le.trans z) (start := fun x m => ?_)
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (start x) fun e => e ▸ f.mono le

private theorem liftM_none {α β : Type} {g : α → Walk β} {s : Builder} {t : Transcript} :
    ((liftM (none : Option α) >>= g).run t).run s = none := rfl

/-- A level from `UnitsCalm` at a builder of at least the size `n` appends challenges fresh at `n` to the folds. -/
theorem levelU_folds {merkle : Openings} {state : FoldState} {pool : merkle.Pool} {ladder : Ladder} {level m n : Nat}
    {s b : Builder} {t u : Transcript} {x : FoldState × merkle.Pool} (h : UnitsCalm W m s t) (le : n ≤ s.values.size)
    (hf : ∀ v ∈ state.folds, Fresh n v) (run : ((state.level merkle pool ladder level).run t).run s =
      some ((x, u), b)) :
    ∀ v ∈ x.1.folds, Fresh n v := by
  unfold FoldState.level at run
  cases htop : ladder.top with
  | none => simp only [htop] at run; rw [liftM_none] at run; cases run
  | some top =>
  cases hslot : ladder.levels[level]? with
  | none => simp only [htop, hslot, liftM_some, pure_bind] at run; rw [liftM_none] at run; cases run
  | some slot =>
  cases hcount : top.folds[level]? with
  | none => simp only [htop, hslot, hcount, liftM_some, pure_bind] at run; rw [liftM_none] at run; cases run
  | some count =>
  simp only [htop, hslot] at run
  rw [liftM_some, pure_bind, liftM_some, pure_bind, hcount, liftM_some, pure_bind, foldRounds_eq] at run
  obtain ⟨st, t4, s4, h4, run⟩ := seq_run run
  obtain ⟨r, t5, s5, h5, k5⟩ := seq_run h4
  cases k5
  rw [show List.replicate count (slot.active, none) = (List.replicate count slot.active).map fun x => (x, none) by
    simp [List.map_replicate]] at h5
  have fresh := switchedSumcheck_fresh h h5
  have same : x.1.folds = state.folds ++ r.1 :=
    (show WalkReturns _ (fun x : FoldState × merkle.Pool => x.1.folds = state.folds ++ r.1) by
      repeat first
        | with_reducible refine WalkReturns.skip _ fun _ => ?_
        | split
        | exact WalkReturns.pure rfl).run run
  rw [same]
  intro v m
  exact (List.mem_append.mp m).elim (hf v) fun m => (fresh v m).mono le

/-- The levels from `UnitsCalm`, a ready builder of at least the size `n` and a bounded fold state with folds fresh at
`n` keep these and append challenges fresh at `n` to the folds. -/
theorem levelsU_fresh {merkle : Openings} {bound : merkle.Pool → Builder → Prop} (units : OpeningsUnits merkle)
    (ready : OpeningsReady merkle bound) {ladder : Ladder}
    (folds : ∀ top, ladder.top = some top → ∀ count ∈ top.folds, 0 < count) {m n : Nat} :
    ∀ (levels : List Nat) (x : FoldState × merkle.Pool) {s b : Builder} {t u : Transcript}
      {y : FoldState × merkle.Pool}, UnitsCalm W m s t → FinishReady s → SpongeBound t.sponge s →
      FoldBoundU x.1 s → bound x.2 s → LadderBound ladder s → n ≤ s.values.size → (∀ v ∈ x.1.folds, Fresh n v) →
      ((levels.foldlM (fun ((state, pool) : FoldState × merkle.Pool) level => state.level merkle pool ladder level)
        x).run t).run s = some ((y, u), b) →
      UnitsCalm W m b u ∧ FinishReady b ∧ SpongeBound u.sponge b ∧ FoldBoundU y.1 b ∧ bound y.2 b ∧
        s.values.size ≤ b.values.size ∧ ∀ v ∈ y.1.folds, Fresh n v
  | [], x, s, b, t, u, y, h, r, sp, f, p, _, _, fr, hrun => by
    simp only [List.foldlM_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrun
    exact ⟨h, r, sp, f, p, le_rfl, fr⟩
  | level :: rest, ⟨state, pool⟩, s, b, t, u, y, h, r, sp, f, p, l, le, fr, hrun => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨x', t1, s1, h1, hrun⟩ := seq_run hrun
    have calm := (levelU_units units state pool ladder level
      (fun top htop count hcount => folds top htop count (List.mem_of_getElem? hcount)) m).run h h1
    obtain ⟨r1, z1, sp1, f1, p1⟩ := (levelU_ready ready t state pool ladder level f p l).run r sp h1
    obtain ⟨c, r2, sp2, f2, p2, z2, fr2⟩ :=
      levelsU_fresh units ready folds rest x' calm r1 sp1 f1 p1 (l.grow z1) (le.trans z1) (levelU_folds h le fr h1) hrun
    exact ⟨c, r2, sp2, f2, p2, z1.trans z2, fr2⟩

end VerifierCircuit.Proof
