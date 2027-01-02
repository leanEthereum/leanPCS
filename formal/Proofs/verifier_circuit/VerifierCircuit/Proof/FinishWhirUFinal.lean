module

public import VerifierCircuit.Proof.FinishWhirUFinalReaders
public import VerifierCircuit.Proof.FinishWhirUResidual
public import VerifierCircuit.Proof.FinishWhirUFresh
import VerifierCircuit.Proof.FinishWhirUFinalRound
import VerifierCircuit.Proof.FinishWhirUFinalEval
import VerifierCircuit.Proof.FinishWhirUFinalTerminal
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # The readers of the unit cells reach kept classes after WHIR

The last round of the final sumcheck has a selector that is not the constant 0. After it two gates read each unit cell,
and their first output limbs reach covered words, the first limb of the last challenge or the first limb of the claim
(`switchedSumcheck_read`). The last challenge is the last coordinate of the evaluation of the residual, so its first
limb reaches the first limb of the evaluation (`multilinearEval_lastReaches`). The weight is not the constant 0
(`TerminalWeight`), so the evaluation reaches the terminal value, and the terminal check joins it with the claim, so
both reach kept classes (`terminal_keptValue`). So after the checks of the last level the readers of each unit cell
reach covered words or kept classes (`lastU_read`, `verifyWhirU_read`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- The switched final sumcheck from `UnitsCalm` and a claim of allocated cells, where the selector of the last round is
not the constant 0. After it two gates read each unit cell and each word of `W`, and their first output limbs reach
covered words, the first limb of the last challenge, where the claim is a new gate output, or the first limb of the
claim. The last challenge has cells. -/
theorem switchedSumcheck_read {m : Nat} {claim sel : Val} {init : List Val} {s b : Builder} {t u : Transcript}
    {tail : List Val} {v : Val} (zero : sel ≠ .constant 0) (h : UnitsCalm W m s t) (hc : ValBound claim s)
    (run : ((switchedSumcheck claim 3 ((init ++ [sel]).map fun x => (x, none))).run t).run s =
      some (((tail, v), u), b)) :
    UnitsGrowth s b ∧ tail.length = init.length + 1 ∧ ∃ r, tail.getLast? = some r ∧ r.cells ≠ none ∧
      UnitsRead W (fun i => CoveredWord b i ∨ (ChallengeCell r i ∧ ∃ k, ClaimCell s b v k) ∨ ClaimCell s b v i)
        b u := by
  unfold switchedSumcheck at run
  obtain ⟨⟨c, p⟩, t1, s1, loop, k⟩ := seq_run run
  cases k
  clear run
  rw [Array.length_toList, show init.length + 1 = (#[] : Array Val).size + init.length + 1 by simp]
  generalize (#[] : Array Val) = point at loop ⊢
  induction init generalizing claim point t s with
  | nil =>
    rw [List.nil_append, List.map_cons, List.map_nil, List.forIn_cons] at loop
    obtain ⟨step, t2, s2, h2, k2⟩ := seq_run loop
    obtain ⟨⟨ch, nx⟩, t3, s3, h3, k3⟩ := seq_run h2
    cases k3
    simp only [List.forIn_nil] at k2
    cases k2
    obtain ⟨g, read, cells, -⟩ := finalRound_read zero h (fun e he => hc e he _ (by simp)) h3
    exact ⟨g, by simp, ch, by simp, cells, read⟩
  | cons y ys ih =>
    rw [List.cons_append, List.map_cons, List.forIn_cons] at loop
    obtain ⟨step, t2, s2, h2, k2⟩ := seq_run loop
    obtain ⟨⟨ch, nx⟩, t3, s3, h3, k3⟩ := seq_run h2
    cases k3
    dsimp only at k2
    have calm := (round_units m 3 y claim none).run h h3
    have next : UnitsGrowth s s2 ∧ ValBound nx s2 := by
      by_cases y0 : y = .constant 0
      · subst y0
        rw [switched_zero] at h3
        cases h3
        exact ⟨unitsInvariant.refl s, hc⟩
      · obtain ⟨g, -, -, bound⟩ := finalRound_reach y0 h (fun e he => hc e he _ (by simp)) h3
        exact ⟨g, fun x hx => bound x hx⟩
    obtain ⟨g, size, r, last, cells, read⟩ := ih calm next.2 _ k2
    have older {k : Word} : ClaimCell s2 b c k → ClaimCell s b c k :=
      fun ⟨O, hv, e, lo, hi⟩ => ⟨O, hv, e, next.1.1.size.trans lo, hi⟩
    refine ⟨next.1.trans g, by simp at size ⊢; omega, r, last, cells,
      read.move (fun _ => id) fun i hi => .here (hi.imp_right (Or.imp (And.imp_right ?_) older))⟩
    exact fun ⟨k, c⟩ => ⟨k, older c⟩

/-- A pair step at a coordinate of cells, on two values of allocated and different cells, gives cells whose first limb
the first limb of the coordinate reaches. -/
private theorem step_reads {r a b v : Val} {s t : Builder}
    (run : (do a.add (← r.mul (← a.add b)) : Build Val).run s = some (v, t))
    {A B R : Ext} (ha : a.cells = some A) (hb : b.cells = some B) (hA : A[0] < s.values.size) (ne : A[0] ≠ B[0])
    (hr : r.cells = some R) : ∃ V, v.cells = some V ∧ Reaches t (· = V[0]) R[0] := by
  obtain ⟨⟨sum, s₁⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp run
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) h₁
  have z₃ : UnitsGrowth s₂ t := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) h₃
  obtain ⟨T, hT⟩ : ∃ T, sum.cells = some T := by
    rcases add_cases h₁ with ⟨none, -⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨-, -, P, -, -, -, e, -⟩
    · simp [hb] at none
    · simp [ha] at none
    · rw [ha, hb] at same; cases same; exact absurd rfl ne
    · exact ⟨P, e⟩
  obtain ⟨cs, k⟩ := sum
  cases hT
  have one : r ≠ .constant 1 := by rintro rfl; simp [Val.constant] at hr
  have zero : r ≠ .constant 0 := by rintro rfl; simp [Val.constant] at hr
  obtain ⟨M, hM, newM, -, -, reads⟩ := mul_reader one zero h₂
  have reach : Reaches s₂ (· = M[0]) R[0] := (reads R hr R[0] (by simp)).reaches
  rcases add_cases h₃ with ⟨none, -⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, V, -, hy, -, e, emitted, -⟩
  · simp [hM] at none
  · simp [ha] at none
  · rw [ha, hM] at same; cases same; exact absurd (z₁.1.size.trans newM) (Nat.not_le.mpr hA)
  · rw [hM] at hy
    cases hy
    exact ⟨V, e, reach.move z₃.1.gates fun _ e => e ▸ .gate emitted (.here rfl) (by simp [gateSlots])⟩

/-- Where the values have `FirstCells` and the last coordinate of the point has cells, the first limb of the
coordinate reaches the first limb of the evaluation. -/
theorem multilinearEval_lastReaches {values point : List Val} {s t : Builder} {v : Val}
    (run : (multilinearEval values point).run s = some (v, t)) (cells : FirstCells values s.values.size)
    {r : Val} (last : point.getLast? = some r) {R : Ext} (hr : r.cells = some R) :
    ∃ E, v.cells = some E ∧ Reaches t (· = E[0]) R[0] := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [multilinearEval, StateT.run_bind] at run
  obtain ⟨⟨⟨⟩, s₁⟩, hg, body⟩ := Option.bind_eq_some_iff.mp run
  clear run
  obtain ⟨-, rfl⟩ := guard_run hg
  rw [StateT.run_bind] at body
  obtain ⟨⟨xs, s₂⟩, fold, run⟩ := Option.bind_eq_some_iff.mp body
  rw [List.foldlM_append, StateT.run_bind] at fold
  obtain ⟨⟨ys, s₃⟩, fold₁, fold₂⟩ := Option.bind_eq_some_iff.mp fold
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at fold₂
  obtain ⟨⟨alloc, nodup⟩, -⟩ := foldPoint_cells init values fold₁ cells
  rcases ys with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp only [foldPairs, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at fold₂
    obtain ⟨rfl, rfl⟩ := fold₂
    simp at run
  · simp [foldPairs, Option.failure_eq_none] at fold₂
  rw [foldPairs] at fold₂
  obtain ⟨⟨w, s₄⟩, hw, more⟩ := Option.bind_eq_some_iff.mp fold₂
  obtain ⟨⟨ws, s₅⟩, hws, done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  obtain ⟨A, ha, hA⟩ := alloc a (by simp)
  obtain ⟨B, hb, -⟩ := alloc b (by simp)
  have ne : A[0] ≠ B[0] := by
    intro e
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, ha, hb, Option.map_some, e, true_or,
      not_true_eq_false, false_and] at nodup
  have z₄ : UnitsGrowth s₃ s₄ := KeepsPorts.eq (inv := unitsInvariant)
    (KeepsPorts.bind (KeepsPorts.add _ _) fun _ => KeepsPorts.bind (KeepsPorts.mul _ _) fun _ =>
      KeepsPorts.add _ _) hw
  have restCells : FirstCells rest s₄.values.size :=
    ⟨fun x hx => let ⟨X, hX, lt⟩ := alloc x (by simp [hx]); ⟨X, hX, lt.trans_le z₄.1.size⟩,
      (List.nodup_cons.mp (List.nodup_cons.mp nodup).2).2⟩
  obtain ⟨V, hV, reach⟩ := step_reads hw ha hb hA ne hr
  exact ⟨V, hV, reach.move (foldPairs_cells r rest hws restCells).2.1.1.gates fun _ e => .here e⟩

/-- A product with a value of cells `B` at a factor that is not the constant 0 has the cells `B`, or new cells that
`B[0]` reaches. -/
private theorem mul_reachesFactor {a b m : Val} {s t : Builder} {B : Ext} (run : (a.mul b).run s = some (m, t))
    (hb : b.cells = some B) (zero : a ≠ .constant 0) :
    m.cells = some B ∨ ∃ P, m.cells = some P ∧ Reaches t (· = P[0]) B[0] := by
  obtain ⟨ca, k⟩ := a
  obtain ⟨cb, l⟩ := b
  cases hb
  have reads {u : Builder} {x y z P : Ext} (g : (gate x y z).run u = some (P, t))
      (h : B[0] ∈ gateSlots ⟨x, y, z, P⟩) : Reaches t (· = P[0]) B[0] :=
    .gate (gate_out g).2.2 (.here rfl) h
  cases ca with
  | none =>
    have k0 : k ≠ 0 := fun h => zero (by subst h; rfl)
    by_cases k1 : k = 1
    · subst k1
      simp [Val.mul, Val.scale] at run
      obtain ⟨rfl, rfl⟩ := run
      exact .inl rfl
    simp only [Val.mul, Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    exact .inr ⟨P, rfl, reads g (by simp [gateSlots])⟩
  | some x =>
    by_cases h1 : k = 0 ∧ l = 1
    · simp only [Val.mul, h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .inr ⟨P, rfl, reads g (by simp [gateSlots])⟩
    by_cases h2 : k = 1 ∧ l = 0
    · simp only [Val.mul, h2.1, h2.2, one_ne_zero, decide_false, decide_true, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .inr ⟨P, rfl, reads g (by simp [gateSlots])⟩
    have c1 : (decide (k = 0) && decide (l = 1)) = false := by simpa using fun a => (h1 ⟨a, ·⟩)
    have c2 : (decide (k = 1) && decide (l = 0)) = false := by simpa using fun a => (h2 ⟨a, ·⟩)
    simp only [Val.mul, c1, c2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨X, s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    by_cases l1 : l = 1
    · simp only [l1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .inr ⟨P, rfl, reads g (by simp [gateSlots])⟩
    simp only [l1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨Y, s₂⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₃⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    rcases (limbs_reader lim).2 with rfl | ⟨K, hK, -⟩
    · exact .inr ⟨P, rfl, reads g (by simp [gateSlots])⟩
    · exact .inr ⟨P, rfl, .gate ((KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g).1.gates _ hK)
        (.gate (gate_out g).2.2 (.here rfl) (by simp [gateSlots])) (by simp [gateSlots])⟩

private theorem JoinedClass.same {b : Builder} {j k : Word} (h : JoinedClass b j) (bound : k < b.parent.size)
    (eq : root b.parent j = root b.parent k) : JoinedClass b k :=
  let ⟨_, g, hg, g', hg', ne, bg, bg', eg, eg'⟩ := h
  ⟨bound, g, hg, g', hg', ne, bg, bg', eg.trans eq, eg'.trans eq⟩

/-- The terminal check `w = claim`, where the claim has the bounded cells `O` of a gate of `s` and `w` is a constant or
has the bounded cells `Y` of another gate of `s` past `O`: after it the first limb of the claim reaches a kept class,
and the class of `Y[0]` is kept. -/
theorem terminal_keptValue {w claim : Val} {s b : Builder} {O : Ext} (hs : AllocationForest s)
    (hc : claim.cells = some O) (bound : Bounded O s) (defined : ∃ g ∈ s.circuit.gates, g.d = O)
    (hw : w.cells = none ∨ ∃ Y, w.cells = some Y ∧ O[0] < Y[0] ∧ Bounded Y s ∧ ∃ g ∈ s.circuit.gates, g.d = Y)
    (run : (w.assertEq claim).run s = some ((), b)) :
    Reaches b (KeptClass b) O[0] ∧ ∀ Y, w.cells = some Y → KeptClass b Y[0] := by
  have size := hs.allocated.size
  obtain ⟨A, hA, hAd⟩ := defined
  obtain ⟨cw, kw⟩ := w
  obtain ⟨cc, kc⟩ := claim
  cases hc
  cases cw with
  | none =>
    refine ⟨terminal_kept hs rfl bound ⟨A, hA, hAd⟩ (.inl rfl) run, fun Y hY => by simp at hY⟩
  | some Y =>
    obtain hw | ⟨Y', hY, lt, hYb, G, hG, hGd⟩ := hw
    · simp at hw
    cases hY
    have ne : A ≠ G := fun e => by
      have := congrArg (fun g : Gate => g.d[0]) e
      simp only [hAd, hGd] at this
      exact absurd this (Nat.ne_of_lt lt)
    by_cases k0 : kw + kc = 0
    · simp only [Val.assertEq, k0, Val.limbs, ↓reduceIte, StateT.run_bind, StateT.run_pure] at run
      obtain ⟨eq, circuit, -, psize⟩ := joins_root hs hYb bound run
      have joined : JoinedClass b O[0] := ⟨psize ▸ size ▸ bound _ (by simp), A, circuit ▸ hA, G, circuit ▸ hG, ne,
        psize ▸ size ▸ hAd ▸ bound _ (by simp), psize ▸ size ▸ hGd ▸ hYb _ (by simp), by rw [hAd],
        by rw [hGd]; exact eq⟩
      refine ⟨.here (.inr joined), fun Z hZ => ?_⟩
      cases hZ
      exact .inr (joined.same (psize ▸ size ▸ hYb _ (by simp)) eq.symm)
    · simp only [Val.assertEq, k0, Val.limbs, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨R, s₂⟩, limbs, joins⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨K, s₁⟩, hK, hR⟩ := Option.bind_eq_some_iff.mp limbs
      have g₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports (.constant (kw + kc))) hK
      have g₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) hR
      obtain ⟨fresh, hRb, emitted⟩ := gate_out hR
      have forest := (g₁.trans g₂).1.allocationForest hs
      have hYb' : Bounded Y s₂ := fun i hi => (hYb i hi).trans_le (g₁.trans g₂).1.size
      obtain ⟨eq, circuit, -, psize⟩ := joins_root forest hYb' hRb joins
      have sz := forest.allocated.size
      have ne : (⟨O, oneExt, K, R⟩ : Gate) ≠ G := fun e => by
        have := congrArg (fun g : Gate => g.d[0]) e
        simp only [hGd] at this
        exact absurd (this ▸ g₁.1.size.trans fresh) (Nat.not_le.mpr (hYb _ (by simp)))
      have joined : JoinedClass b R[0] := ⟨psize ▸ sz ▸ hRb _ (by simp), _, circuit ▸ emitted, G,
        circuit ▸ g₂.1.gates _ (g₁.1.gates _ hG), ne, psize ▸ sz ▸ hRb _ (by simp),
        psize ▸ sz ▸ hGd ▸ hYb' _ (by simp), rfl, by rw [hGd]; exact eq⟩
      refine ⟨.gate (circuit ▸ emitted) (.here (.inr joined)) (by simp [gateSlots]), fun Z hZ => ?_⟩
      cases hZ
      exact .inr (joined.same (psize ▸ sz ▸ hYb' _ (by simp)) eq.symm)

/-- The checks after the levels from `UnitsCalm`, a ready builder of at least the size `n`, a bounded fold state with
folds fresh at `n` and a residual with cells of different first limbs, where the selector of the last final round is
not the constant 0, the weight of the terminal check is not the constant 0 at challenges fresh at `n` (`weight`) and the
weight program keeps the ports. After them the two readers of each unit cell and of each word of `W` reach covered words
or kept classes. -/
theorem lastU_read {m n : Nat} {state : FoldState} {opening : Universal.Opening} {s b : Builder} {t u : Transcript}
    (basis : ∀ p, @KeepsPorts unitsInvariant _ (opening.basis p))
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (weight : TerminalWeight opening n) (ready : FinishReady s) (sponge : SpongeBound t.sponge s)
    (ladder : LadderBound opening.ladder s) (le : n ≤ s.values.size) (folds : ∀ v ∈ state.folds, Fresh n v)
    (h : UnitsCalm W m s t) (fold : FoldBoundU state s) (residual : FirstCells state.residual s.values.size)
    (run : ((state.last opening).run t).run s = some (((), u), b)) :
    UnitsGrowth s b ∧ UnitsRead W (fun i => CoveredWord b i ∨ KeptClass b i) b u := by
  have select (candidate : Config → List Val) : @KeepsPorts unitsInvariant _ (opening.ladder.select candidate) :=
    keepPorts_list (m := Build) _ fun _ => Whir.Ladder.pick_ports _ _
  obtain ⟨sel, last, zero⟩ := final
  obtain ⟨init, rounds⟩ := List.getLast?_eq_some_iff.mp last
  unfold FoldState.last at run
  dsimp only at run
  obtain ⟨_, t1, s1, loop, k1⟩ := seq_run run
  have calm := (WalkPost.forList (fun _ _ => WalkPost.bind (lift_calm (novelEval_ports _ _)) fun _ =>
    WalkPost.bind (lift_calm (keepPorts_assert _ _)) fun _ => WalkPost.pureStep _) _ _).run h loop
  have g1 : UnitsGrowth s s1 := KeepsPorts.eq (inv := unitsInvariant) ((keepPorts_for (m := Walk) _ _ fun _ _ =>
    PortActions.bind (transcript_lift (novelEval_ports _ _)) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_assert _ _)) fun _ => PortActions.pure _) t) loop
  obtain ⟨ready1, z1, sponge1, -⟩ := (ReadyWalk.forList _ _ _ (fun _ _ => True) trivial fun x m _ c _ z _ => by
    obtain ⟨value, coords⟩ := x
    exact (ReadyWalk.liftBuild (novelEval_ready (listBound_grow fold.residual z)
      (listBound_grow (fold.normalized coords (List.of_mem_zip m).2) z))).bind fun e _ d z₁ he =>
        (ReadyWalk.liftBuild (readyAssertEq _ _ he (valBound_grow (fold.values value (List.of_mem_zip m).1)
          (z.trans z₁)))).bind fun _ _ _ _ _ => .pure trivial).run ready sponge loop
  rw [rounds] at k1
  obtain ⟨⟨tail, claim'⟩, t2, s2, sum, k2⟩ := seq_run k1
  dsimp only at k2
  obtain ⟨ready2, z2, -, htail, -⟩ := (switchedSumcheck_ready t1 state.claim 3 _ (valBound_grow fold.claim z1)
    fun x m => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
      exact ⟨valBound_grow (ladder.2.2.2.2 y (rounds ▸ my)) z1, fun _ e => nomatch e⟩).run ready1 sponge1 sum
  have ftail := switchedSumcheck_fresh calm sum
  obtain ⟨g2, length, r, lastR, cells, read⟩ :=
    switchedSumcheck_read zero calm (valBound_grow fold.claim g1.1.size) sum
  obtain ⟨point, t3, s3, h3, k3⟩ := seq_run k2
  obtain ⟨r3, rfl⟩ := liftWalk h3
  obtain ⟨rotated, t4, s4, h4, k4⟩ := seq_run k3
  obtain ⟨r4, rfl⟩ := liftWalk h4
  obtain ⟨bv, t5, s5, h5, k5⟩ := seq_run k4
  obtain ⟨r5, rfl⟩ := liftWalk h5
  obtain ⟨gl, t6, s6, h6, k6⟩ := seq_run k5
  obtain ⟨r6, rfl⟩ := liftWalk h6
  obtain ⟨wt, t7, s7, h7, k7⟩ := seq_run k6
  obtain ⟨r7, rfl⟩ := liftWalk h7
  obtain ⟨eval, t8, s8, h8, k8⟩ := seq_run k7
  obtain ⟨r8, rfl⟩ := liftWalk h8
  obtain ⟨term, t9, s9, h9, k9⟩ := seq_run k8
  obtain ⟨r9, rfl⟩ := liftWalk h9
  obtain ⟨r10, rfl⟩ := liftWalk k9
  have g3 : UnitsGrowth s2 s7 := (KeepsPorts.eq (inv := unitsInvariant) (select _) r3).trans
    ((KeepsPorts.eq (inv := unitsInvariant) (select _) r4).trans ((KeepsPorts.eq (inv := unitsInvariant) (basis _)
      r5).trans ((KeepsPorts.eq (inv := unitsInvariant) (gluedSum_ports _ _) r6).trans
        (KeepsPorts.eq (inv := unitsInvariant) (keepPorts_add _ _) r7))))
  have g8 : UnitsGrowth s7 s8 := KeepsPorts.eq (inv := unitsInvariant) (mle_ports _ _) r8
  have g9 : UnitsGrowth s8 s9 := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_mul _ _) r9
  have g10 : UnitsGrowth s9 b := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_assert _ _) r10
  have nonzero : wt ≠ .constant 0 := weight ready2 (ladder.grow (z1.trans z2)) (fold.grow (z1.trans z2)) htail
    (le.trans (z1.trans z2)) (fun v m => (List.mem_append.mp m).elim (folds v) fun m => (ftail v m).mono (le.trans z1))
    (by
      unfold terminalWeight; simp only [StateT.run_bind, r3, r4, r5, r6, r7, Option.bind_eq_bind, Option.bind_some];
      rfl)
  have size : s.values.size ≤ s7.values.size := g1.1.size.trans (g2.1.size.trans g3.1.size)
  have first : FirstCells state.residual s7.values.size :=
    ⟨fun x hx => let ⟨X, hX, lt⟩ := residual.1 x hx; ⟨X, hX, lt.trans_le size⟩, residual.2⟩
  obtain ⟨E, he, newE, boundE, gateE⟩ := multilinearEval_new r8 first lastR (by rintro rfl; exact cells rfl)
  have hw := terminalValue_new r9 he newE boundE gateE g8.1.size
  have early : UnitsGrowth s2 s9 := g3.trans (g8.trans g9)
  have forest : AllocationForest s9 := (g1.trans (g2.trans early)).1.allocationForest h.1.1.forest
  have late : UnitsGrowth s2 b := early.trans g10
  have terminal {k : Word} (claimCell : ClaimCell s1 s2 claim' k) :
      Reaches b (KeptClass b) k ∧ Reaches b (fun i => CoveredWord b i ∨ KeptClass b i) E[0] := by
    obtain ⟨O, hO, rfl, -, boundO, G, hG, hd⟩ := claimCell
    have hw' : term.cells = none ∨ ∃ Y, term.cells = some Y ∧ O[0] < Y[0] ∧ Bounded Y s9 ∧
        ∃ g ∈ s9.circuit.gates, g.d = Y :=
      hw.imp_right fun ⟨Y, hY, lo, rest⟩ => ⟨Y, hY, (boundO _ (by simp)).trans_le (g3.1.size.trans lo), rest⟩
    obtain ⟨keptO, keptY⟩ := terminal_keptValue forest hO (fun i hi => (boundO i hi).trans_le early.1.size)
      ⟨G, early.1.gates _ hG, hd⟩ hw' r10
    refine ⟨keptO, ?_⟩
    rcases mul_reachesFactor r9 he nonzero with same | ⟨P, hP, reach⟩
    · exact .here (.inr (keptY E same))
    · exact reach.move g10.1.gates fun _ e => e ▸ .here (.inr (keptY P hP))
  refine ⟨g1.trans (g2.trans late), read.move late.1.gates fun i hi => ?_⟩
  rcases hi with covered | ⟨⟨R, hR, rfl⟩, k, claimCell⟩ | claimCell
  · exact .here (.inl (late.1.covered covered))
  · obtain ⟨E', he', reachR⟩ := multilinearEval_lastReaches r8 first lastR hR
    rw [he] at he'
    cases he'
    exact reachR.move (g9.trans g10).1.gates fun _ e => e ▸ (terminal claimCell).2
  · exact (terminal claimCell).1.move (fun _ => id) fun _ k => .here (.inr k)

/-- `verifyWhir` from `UnitsCalm` and a ready builder, where the levels leave a residual with cells of different first
limbs (`ResidualCells`), the selector of the last final round is not the constant 0 and the weight of the terminal check
is not the constant 0 at challenges fresh at `n`, at most the size of the start (`weight`). After it the two readers of
each unit cell and of each word of `W` reach covered words or kept classes. -/
theorem verifyWhirU_read {merkle : Openings} {bound : merkle.Pool → Builder → Prop} (units : OpeningsUnits merkle)
    (ready : OpeningsReady merkle bound) {opening : Universal.Opening}
    (folds : ∀ top, opening.ladder.top = some top → ∀ count ∈ top.folds, 0 < count)
    (basis : ∀ p, @KeepsPorts unitsInvariant _ (opening.basis p))
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (residual : ResidualCells merkle opening)
    {n : Nat} (weight : TerminalWeight opening n)
    {m : Nat} {s b : Builder} {t u : Transcript} {x : List Val × merkle.Pool} (h : UnitsCalm W m s t)
    (hs : FinishReady s) (sponge : SpongeBound t.sponge s) (target : ValBound opening.target s)
    (root : Bounded opening.root s) (ladder : LadderBound opening.ladder s) (le : n ≤ s.values.size)
    (run : ((verifyWhir merkle opening).run t).run s = some ((x, u), b)) :
    UnitsRead W (fun i => CoveredWord b i ∨ KeptClass b i) b u := by
  unfold verifyWhir at run
  obtain ⟨_, t1, s1, hg, k1⟩ := seq_run run
  obtain ⟨⟨state, pool⟩, t2, s2, loop, k2⟩ := seq_run k1
  obtain ⟨_, t3, s3, last, k3⟩ := seq_run k2
  obtain ⟨sizes, t4, s4, h4, k4⟩ := seq_run k3
  obtain ⟨r4, rfl⟩ := liftWalk h4
  obtain ⟨pool', t5, s5, h5, k5⟩ := seq_run k4
  obtain ⟨r5, rfl⟩ := liftWalk h5
  cases k5
  obtain ⟨ready1, z1, sponge1, -⟩ := (ReadyWalk.guard _ s t).run hs sponge hg
  obtain ⟨calm, ready2, sponge2, fold, -, z2, fresh⟩ := levelsU_fresh units ready folds _ _
    ((post_guard _ _).run h hg) ready1 sponge1 (FoldBoundU.new opening (valBound_grow target z1) (root.grow z1))
    (ready.default _) (ladder.grow z1) (le.trans z1) (by simp [FoldState.new]) loop
  obtain ⟨g3, read⟩ := lastU_read basis final weight ready2 sponge2 (ladder.grow (z1.trans z2))
    (le.trans (z1.trans z2)) fresh calm fold (residual loop) last
  have g : UnitsGrowth s3 b := (KeepsPorts.eq (inv := unitsInvariant) (keepPorts_option _) r4).trans
    (KeepsPorts.eq (inv := unitsInvariant) (units.close _ _) r5)
  have forest : AllocationForest s3 := g3.1.allocationForest calm.1.1.forest
  exact read.move g.1.gates fun i hi => .here (hi.imp (g.1.covered ·) (·.grow forest g.1))

end VerifierCircuit.Proof