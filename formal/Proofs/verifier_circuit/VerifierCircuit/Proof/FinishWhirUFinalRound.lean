module

public import VerifierCircuit.Proof.FinishWhirUUnitsRounds
public import VerifierCircuit.Proof.FinishWhirUFinalLive
import VerifierCircuit.Proof.FinishWhirUClassesReach
import VerifierCircuit.Proof.FinishWhirUUnitsSponge
import Batteries.Control.Lemmas

/-! # The last round of the final sumcheck reads its selector through the claim

A sumcheck round ends with a sample, whose duplex takes each held word as a Keccak input. So after the step of a round
each cell of each unit selector reaches a covered word (`roundStep_covers`), and the next claim has new cells. The
selection of the claim `sel * (next + claim) + claim` then records a gate whose first output limb each cell of the
selector reaches (`mux_claim`). So after a switched round each unit cell reaches a covered word or the first limb of
the claim, a gate output (`finalRound_reach`). The selection of the sponge is not used: its lane 18 has no later
reader where the round is the last step of the recording that renews the sponge.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.Field Spec.VerifierCircuit
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- Each cell of each unit selector and each word of `W` reach a word of `P` through the gates. -/
def UnitsReach (W P : Word → Prop) (b : Builder) (t : Transcript) : Prop :=
  (∀ x ∈ t.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, Reaches b P j) ∧ ∀ j, W j → Reaches b P j

/-- `UnitsReach` moves to a builder with more gates, where each word of `P` reaches a word of `Q`. -/
theorem UnitsReach.move {P Q : Word → Prop} {s b : Builder} {t : Transcript} (h : UnitsReach W P s t)
    (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates) (f : ∀ i, P i → Reaches b Q i) : UnitsReach W Q b t :=
  ⟨fun x hx c hc j hj => (h.1 x hx c hc j hj).move gates f, fun j hj => (h.2 j hj).move gates f⟩

/-- A word read twice reaches a held word through the gates. -/
theorem ReadTwice.reaches {b : Builder} {p : Sponge} {j : Word} (h : ReadTwice b p j) : Reaches b (Held b p) j := by
  obtain ⟨g, hg, -, -, -, read, -, out, -⟩ := h
  exact .gate hg out (by simp only [gateSlots, List.mem_append]; tauto)

/-- `UnitsReady` gives `UnitsReach` to the held words. -/
theorem UnitsReady.reach {b : Builder} {t : Transcript} (h : UnitsReady W b t) : UnitsReach W (Held b t.sponge) b t :=
  ⟨fun x hx c hc j hj => (h.units x hx c hc j hj).reaches, fun j hj => (h.words j hj).reaches⟩

theorem liftWalk {α : Type} {f : Build α} {t u : Transcript} {s b : Builder} {x : α}
    (run : ((liftM f : Walk α).run t).run s = some ((x, u), b)) : f.run s = some (x, b) ∧ u = t := by
  obtain ⟨⟨y, c⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp run
  cases h2; exact ⟨h1, rfl⟩

private theorem free_list_words : ∀ (vs : List UInt64) {s t : Builder} {ws : List Word},
    (vs.mapM Word.free).run s = some (ws, t) → ws = List.range' s.values.size vs.length
  | [], s, t, ws, run => by cases run; rfl
  | v :: vs, s, t, ws, run => by
    rw [List.mapM_cons] at run
    change ((vs.mapM Word.free).run
        {s with values := s.values.push v, parent := s.parent.push s.values.size}).bind _ = _ at run
    obtain ⟨⟨tail, b⟩, next, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    rw [free_list_words vs next]
    simp [List.range'_succ]

/-- A permutation with an input word that is no cached constant records new output words, so its lanes 0 and 3
differ. -/
private theorem keccak_distinct {s t : Builder} {a o : Lanes} (run : (keccak_f a).run s = some (o, t))
    {i : Word} (hi : i ∈ a.toList) (un : Uncached s i) : o[0] ≠ o[3] := by
  let v := Spec.Keccak.keccakF1600 (a.map (fun i => s.values[i]!))
  let push (out : Lanes) (u : Builder) : Builder :=
    {u with circuit.permutations := u.circuit.permutations.push ⟨a, out⟩}
  have form : (keccak_f a).run s = if a.toList.all (fun i => s.constants[s.values[i]!]? == some i) then
      (v.mapM Word.constant).run s else (do let (out, u) ← (v.mapM Word.free).run s; pure (out, push out u)) := by
    simp only [keccak_f, StateT.run_bind, StateT.run_get, pure_bind]; split <;> rfl
  rw [form] at run
  split at run
  next all => exact absurd (beq_iff_eq.mp (List.all_eq_true.mp all i hi)) (un _)
  next =>
    cases e : (v.mapM Word.free).run s with
    | none => simp [e] at run
    | some pair =>
      obtain ⟨lanes, u⟩ := pair
      simp [e] at run
      obtain ⟨rfl, rfl⟩ := run
      have eq : Array.toList <$> (Vector.toArray <$> v.mapM Word.free) = v.toList.mapM Word.free := by
        rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
      have words := free_list_words v.toList (s := s) (t := u) (ws := lanes.toList)
        (by rw [← eq]; simp only [StateT.run_map, e]; rfl)
      have at0 : lanes.toList[0]'(by simp) = s.values.size := by simp only [words, List.getElem_range']; rfl
      have at3 : lanes.toList[3]'(by simp) = s.values.size + 3 := by simp only [words, List.getElem_range']
      simp only [Vector.getElem_toList] at at0 at3
      intro h
      rw [at0, at3] at h
      simp at h

/-- The duplex from allocated lanes 18 and 21 that are no cached constants gives a state whose lanes 0 and 3 differ. -/
private theorem duplex_distinct {p q : Sponge} {b c : Builder} (run : p.duplex.run b = some (q, c))
    (lanes : LanesAllocated b p) : q.state[0] ≠ q.state[3] := by
  change ((do let gs ← p.pending.mapM absorbGroup
              let state ← keccak_f (Sponge.duplexLanes 0 p.state gs.flatten)
              pure {p with state, pending := []} : Build Sponge).run b) = _ at run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨gs, a⟩, groups, next⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨state, d⟩, perm, last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  have ga : UnitsGrowth b a := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_list (m := Build) p.pending
    (f := absorbGroup) fun x => by unfold absorbGroup; repeat port_step) groups
  have first : (18 : Fin 25) ∈ unitLanes := by decide
  have input : p.state[18] ∈ (Sponge.duplexLanes 0 p.state gs.flatten).toList := by
    have e : (Sponge.duplexLanes 0 p.state gs.flatten)[18] = p.state[18] := by simp [Sponge.duplexLanes]
    rw [← e]; simp
  exact keccak_distinct perm input ((lanes 18 first).2.grow ga (lanes 18 first).1)

private theorem challenge_new {p : Sponge} {s t : Builder} {v : Val} (run : p.challenge.run s = some (v, t))
    (distinct : p.state[0] ≠ p.state[3]) : v.offset = 0 ∧ v.cells ≠ none ∧ ∀ x ∈ v.cells, s.values.size ≤ x[0] := by
  unfold Sponge.challenge at run
  have same : (#v[p.state[0], p.state[1], p.state[2]] : Ext) ≠ #v[p.state[3], p.state[3], 0] := fun e =>
    distinct (by simpa using congrArg (·[0]) e)
  rw [add_gate same] at run
  change ((gate _ oneExt _).run s).bind _ = _ at run
  obtain ⟨⟨T, a⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  exact ⟨rfl, by simp [Val.fromLimbs], fun x hx => by cases hx; exact (gate_first g).ge⟩

private theorem spongeSample_covers {p q : Sponge} {b c : Builder} {v : Val} (run : p.sample.run b = some ((v, q), c))
    (ground : p.ground = none) (forest : AllocationForest b) (rate : p.pending.length ≤ 4)
    (lanes : LanesAllocated b p) :
    UnitsGrowth b c ∧ (∀ j, Held b p j → CoveredWord c j) ∧ v.offset = 0 ∧ v.cells ≠ none ∧
      ∀ x ∈ v.cells, b.values.size ≤ x[0] := by
  simp only [Sponge.sample, ground, StateT.run_bind] at run
  obtain ⟨⟨sp, d⟩, flushed, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨v', b'⟩, challenge, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  obtain ⟨gd, -, -, covered, -, -⟩ := duplex_units flushed forest rate lanes
  have gc : UnitsGrowth d _ := KeepsPorts.eq (inv := unitsInvariant) (challenge_ports sp) challenge
  obtain ⟨off, cells, new⟩ := challenge_new challenge (duplex_distinct flushed lanes)
  exact ⟨gd.trans gc, fun j hj => gc.1.covered (covered j hj), off, cells, fun x hx => gd.1.size.trans (new x hx)⟩

/-- A sample from `UnitsCalm` duplexes, so each unit cell and each word of `W` reach a covered word after it. Its value
has new cells and no offset. -/
theorem sample_covers {m : Nat} {s b : Builder} {t u : Transcript} {v : Val} (h : UnitsCalm W m s t)
    (run : (Transcript.sample.run t).run s = some ((v, u), b)) :
    UnitsGrowth s b ∧ UnitsReach W (CoveredWord b) b u ∧ v.offset = 0 ∧ v.cells ≠ none ∧
      ∀ x ∈ v.cells, s.values.size ≤ x[0] := by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sample, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨g, covered, off, cells, new⟩ :=
    spongeSample_covers sample h.2 h.1.1.forest h.1.1.queue.rate h.1.1.lanes
  exact ⟨g, h.1.1.reach.move g.1.gates fun i hi => .here (covered i hi), off, cells, new⟩

/-- A product is a constant (where a factor is the constant 0 or both are constants), the cells of one factor where
the other is the constant one, or the cells of a new gate output. -/
theorem mul_cases {a r m : Val} {s t : Builder} (run : (a.mul r).run s = some (m, t)) :
    m.cells = none ∧ (a.cells = none ∧ (r.cells = none ∨ a.offset = 0) ∨ r.cells = none ∧ r.offset = 0) ∨
      (r.cells = none ∧ r.offset = 1 ∧ m.cells = a.cells) ∨
      (a.cells = none ∧ a.offset = 1 ∧ m.cells = r.cells) ∨
        ∃ P, m.cells = some P ∧ s.values.size ≤ P[0] ∧ Bounded P t ∧ ∃ g ∈ t.circuit.gates, g.d = P := by
  have final {u : Builder} {x y z P : Ext} (g : (gate x y z).run u = some (P, t)) (le : s.values.size ≤ u.values.size)
      (e : m.cells = some P) :
      ∃ P, m.cells = some P ∧ s.values.size ≤ P[0] ∧ Bounded P t ∧ ∃ g ∈ t.circuit.gates, g.d = P :=
    let ⟨fresh, bound, emitted⟩ := gate_out g
    ⟨P, e, le.trans fresh, bound, _, emitted, rfl⟩
  obtain ⟨ca, k⟩ := a
  obtain ⟨cr, l⟩ := r
  cases ca with
  | none =>
    cases cr with
    | none => simp [Val.mul, Val.constant] at run; obtain ⟨rfl, rfl⟩ := run; exact .inl ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
    | some y =>
      by_cases k0 : k = 0
      · simp [Val.mul, Val.scale, k0, Val.constant] at run; obtain ⟨rfl, rfl⟩ := run
        exact .inl ⟨rfl, .inl ⟨rfl, .inr k0⟩⟩
      by_cases k1 : k = 1
      · simp [Val.mul, Val.scale, k1] at run; obtain ⟨rfl, rfl⟩ := run; exact .inr (.inr (.inl ⟨rfl, k1, rfl⟩))
      simp only [Val.mul, Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨K, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .inr (.inr (.inr (final g (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim).1.size rfl)))
  | some x =>
    cases cr with
    | none =>
      by_cases l0 : l = 0
      · simp [Val.mul, Val.scale, l0, Val.constant] at run; obtain ⟨rfl, rfl⟩ := run
        exact .inl ⟨rfl, .inr ⟨rfl, l0⟩⟩
      by_cases l1 : l = 1
      · simp [Val.mul, Val.scale, l1] at run; obtain ⟨rfl, rfl⟩ := run; exact .inr (.inl ⟨rfl, l1, rfl⟩)
      simp only [Val.mul, Val.scale, l0, l1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨K, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .inr (.inr (.inr (final g (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim).1.size rfl)))
    | some y =>
      refine .inr (.inr (.inr ?_))
      by_cases h1 : k = 0 ∧ l = 1
      · simp only [Val.mul, h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, StateT.run_bind] at run
        obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
        cases done
        exact final g le_rfl rfl
      by_cases h2 : k = 1 ∧ l = 0
      · simp only [Val.mul, h2.1, h2.2, one_ne_zero, decide_false, decide_true, Bool.false_and, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
        obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
        cases done
        exact final g le_rfl rfl
      have c1 : (decide (k = 0) && decide (l = 1)) = false := by simpa using fun a => (h1 ⟨a, ·⟩)
      have c2 : (decide (k = 1) && decide (l = 0)) = false := by simpa using fun a => (h2 ⟨a, ·⟩)
      simp only [Val.mul, c1, c2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨X, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
      have z₁ := (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim).1.size
      by_cases l1 : l = 1
      · simp only [l1, ↓reduceIte, StateT.run_bind] at run
        obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
        cases done
        exact final g z₁ rfl
      simp only [l1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨Y, s₂⟩, lim', run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨P, s₃⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact final g (z₁.trans (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim').1.size) rfl

/-- A sum keeps the cells of a side where the other has none, has no cells where both have the same cells, or has the
cells of a new addition gate of both cells. -/
theorem add_cases {a b v : Val} {s t : Builder} (run : (a.add b).run s = some (v, t)) :
    (b.cells = none ∧ v.cells = a.cells) ∨ (a.cells = none ∧ v.cells = b.cells) ∨
      (a.cells = b.cells ∧ v.cells = none) ∨
        ∃ x y P, a.cells = some x ∧ b.cells = some y ∧ x ≠ y ∧ v.cells = some P ∧
          (⟨x, oneExt, y, P⟩ : Gate) ∈ t.circuit.gates ∧ s.values.size ≤ P[0] ∧ Bounded P t := by
  obtain ⟨ca, k⟩ := a
  obtain ⟨cb, l⟩ := b
  cases ca with
  | none => cases cb <;> simp [Val.add] at run <;> obtain ⟨rfl, rfl⟩ := run <;> simp
  | some x =>
    cases cb with
    | none => simp [Val.add] at run; obtain ⟨rfl, rfl⟩ := run; simp
    | some y =>
      by_cases e : x = y
      · subst e; simp [Val.add] at run; obtain ⟨rfl, rfl⟩ := run; simp
      · simp only [Val.add, e, beq_iff_eq, ↓reduceIte, StateT.run_bind, StateT.run_map] at run
        obtain ⟨⟨Q, s₁⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
        cases done
        cases h : (gate x oneExt y).run s with
        | none => simp [h] at g
        | some p =>
        obtain ⟨P, s₂⟩ := p
        simp only [h] at g
        simp at g
        obtain ⟨rfl, rfl⟩ := g
        obtain ⟨fresh, bound, emitted⟩ := gate_out h
        exact .inr (.inr (.inr ⟨x, y, P, rfl, rfl, e, rfl, emitted, fresh, bound⟩))

theorem next_new {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.next.run t).run s = some ((v, u), b)) :
    ∃ C, v = Val.fromLimbs C ∧ s.values.size ≤ C[0] ∧ Bounded C b := by
  cases run
  refine ⟨_, rfl, by simp, ?_⟩
  simp +arith only [Bounded, Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Array.size_push]
  and_intros <;> simp

/-- The polynomial of a round without an equality factor starts with a read scalar of new cells. -/
private theorem roundPoly_head {claim : Val} {s b : Builder} {t u : Transcript} {cs : List Val}
    (run : ((Transcript.sumcheckRoundPoly 3 claim none).run t).run s = some ((cs, u), b)) :
    UnitsGrowth s b ∧ ∃ C rest, cs = Val.fromLimbs C :: rest ∧ s.values.size ≤ C[0] ∧ Bounded C b := by
  unfold Transcript.sumcheckRoundPoly at run
  obtain ⟨c, t1, s1, h1, rest⟩ := seq_run run
  unfold Transcript.nextScalar at h1
  obtain ⟨v, t2, s2, h2, k⟩ := seq_run h1
  obtain ⟨C, rfl, lo, hi⟩ := next_new h2
  have g2 : UnitsGrowth s s2 := (next_ports (inv := unitsInvariant) t).eq h2
  obtain ⟨⟨⟩, t3, s3, h3, k⟩ := seq_run k
  cases k
  have g3 : UnitsGrowth s2 s1 := (observe_ports (inv := unitsInvariant) _ t2).eq h3
  obtain ⟨tail, t4, s4, h4, k⟩ := seq_run rest
  have g4 : UnitsGrowth s1 s4 :=
    (keepPorts_list (m := Walk) _ (fun _ => scalar_ports (inv := unitsInvariant)) t1).eq h4
  obtain ⟨sum, t5, s5, h5, k⟩ := seq_run k
  have g5 : UnitsGrowth s4 s5 :=
    KeepsPorts.eq (inv := unitsInvariant) (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _) (liftWalk h5).1
  obtain ⟨x, t6, s6, h6, k⟩ := seq_run k
  have g6 : UnitsGrowth s5 s6 := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_add _ _) (liftWalk h6).1
  cases k
  have g : UnitsGrowth s2 b := g3.trans (g4.trans (g5.trans g6))
  exact ⟨g2.trans g, C, _, rfl, lo, fun i h => (hi i h).trans_le g.1.size⟩

private theorem polyEval_cons (c : Val) (rest : List Val) (r : Val) :
    polyEval (c :: rest) r = (do let a ← polyEval rest r; let m ← a.mul r; m.add c) := by
  simp [polyEval, List.foldlM_append]

/-- The step of a sumcheck round without an equality factor, from `UnitsCalm`: each unit cell and each word of `W`
reach a covered word after it, and the next claim has new cells. -/
theorem roundStep_covers {m : Nat} {claim : Val} {s b : Builder} {t u : Transcript} {r next : Val}
    (h : UnitsCalm W m s t)
    (run : ((do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r) : Walk (Val × Val)).run t).run s = some (((r, next), u), b)) :
    UnitsGrowth s b ∧ UnitsReach W (CoveredWord b) b u ∧ r.cells ≠ none ∧
      ∃ n, next.cells = some n ∧ s.values.size ≤ n[0] ∧ Bounded n b := by
  obtain ⟨cs, t1, s1, h1, rest⟩ := seq_run run
  obtain ⟨r', t2, s2, h2, rest⟩ := seq_run rest
  obtain ⟨v, t3, s3, h3, rest⟩ := seq_run rest
  cases rest
  obtain ⟨hp, rfl⟩ := liftWalk h3
  have calm := (roundPoly_calm m 3 claim none).run h h1
  obtain ⟨g1, C, tail, rfl, lo, hi⟩ := roundPoly_head h1
  obtain ⟨g2, reach, off, cells, new⟩ := sample_covers calm h2
  have g3 : UnitsGrowth s2 b := KeepsPorts.eq (inv := unitsInvariant) (polyEval_ports _ _) hp
  refine ⟨g1.trans (g2.trans g3), reach.move g3.1.gates fun i hi => .here (g3.1.covered hi), cells, ?_⟩
  rw [polyEval_cons] at hp
  obtain ⟨⟨a, sa⟩, ha, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨p, sp⟩, hm, hp⟩ := Option.bind_eq_some_iff.mp hp
  have ga : UnitsGrowth s2 sa := KeepsPorts.eq (inv := unitsInvariant) (polyEval_ports _ _) ha
  have gm : UnitsGrowth sa sp := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) hm
  have gv : UnitsGrowth sp b := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) hp
  have late : ∀ z ∈ p.cells, s1.values.size ≤ z[0] := by
    rcases mul_cases hm with ⟨none, -⟩ | ⟨-, one, -⟩ | ⟨-, -, e⟩ | ⟨P, e, fresh, -⟩
    · simp [none]
    · simp [off] at one
    · rw [e]; exact new
    · rw [e]; intro z hz; cases hz; exact g2.1.size.trans (ga.1.size.trans fresh)
  rcases add_cases hp with ⟨hb, -⟩ | ⟨-, e⟩ | ⟨same, -⟩ | ⟨x, y, P, -, hy, -, e, -, fresh, bound⟩
  · simp [Val.fromLimbs] at hb
  · exact ⟨C, e, lo, fun i h => (hi i h).trans_le (g2.trans g3).1.size⟩
  · exact absurd (late C (same.trans rfl)) (Nat.not_le.mpr (hi _ (by simp)))
  · cases hy
    exact ⟨P, e, g1.1.size.trans (g2.1.size.trans (ga.1.size.trans (gm.1.size.trans fresh))), bound⟩

private theorem limbs_reach {s t : Builder} {x X : Ext} {k : E} (run : (Val.limbs ⟨some x, k⟩).run s = some (X, t)) :
    s.values.size ≤ t.values.size ∧ (X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ t.circuit.gates) := by
  refine ⟨(KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) run).1.size, ?_⟩
  by_cases k0 : k = 0
  · subst k0
    simp only [Val.limbs, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    exact .inl run.1.symm
  · simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, -, g⟩ := Option.bind_eq_some_iff.mp run
    exact .inr ⟨K, (gate_out g).2.2⟩

/-- The product of a selector that is not a constant 0 or 1 with a value of cells has the cells of a new gate output,
which each cell of the selector reaches. -/
private theorem mul_any {s t : Builder} {sel p : Val} {T : Ext} {k : E} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (run : (sel.mul ⟨some T, k⟩).run s = some (p, t)) :
    ∃ P, p.cells = some P ∧ s.values.size ≤ P[0] ∧ Bounded P t ∧ (∃ g ∈ t.circuit.gates, g.d = P) ∧
      ∀ c ∈ sel.cells, ∀ i ∈ c.toList, Reaches t (· = P[0]) i := by
  obtain ⟨cs, ks⟩ := sel
  cases cs with
  | none =>
    have k0 : ks ≠ 0 := fun h => zero (by subst h; rfl)
    have k1 : ks ≠ 1 := fun h => one (by subst h; rfl)
    simp only [Val.mul, Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    obtain ⟨fresh, bound, emitted⟩ := gate_out g
    exact ⟨P, rfl, (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim).1.size.trans fresh, bound,
      ⟨_, emitted, rfl⟩, fun c hc => by simp at hc⟩
  | some x =>
    have direct {u : Builder} {a b c P : Ext} (g : (gate a b c).run u = some (P, t))
        (le : s.values.size ≤ u.values.size)
        (reads : ∀ i ∈ x.toList, Reaches t (· = P[0]) i) :
        ∃ P', some P = some P' ∧ s.values.size ≤ P'[0] ∧ Bounded P' t ∧ (∃ g ∈ t.circuit.gates, g.d = P') ∧
          ∀ c ∈ (some x : Option Ext), ∀ i ∈ c.toList, Reaches t (· = P'[0]) i :=
      let ⟨fresh, bound, emitted⟩ := gate_out g
      ⟨P, rfl, le.trans fresh, bound, ⟨_, emitted, rfl⟩, fun c hc => by cases hc; exact reads⟩
    have operand {u : Builder} {X b c P : Ext} (g : (gate X b c).run u = some (P, t))
        (le : s.values.size ≤ u.values.size)
        (lim : X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ t.circuit.gates) :=
      direct g le fun i hi => by
        have top : Reaches t (· = P[0]) X[0] := .gate (gate_out g).2.2 (.here rfl) (by simp [gateSlots])
        rcases lim with rfl | ⟨K, hL⟩
        · exact .gate (gate_out g).2.2 (.here rfl) (by simp [gateSlots, hi])
        · exact .gate hL top (by simp [gateSlots, hi])
    by_cases h1 : ks = 0 ∧ k = 1
    · simp only [Val.mul, h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g le_rfl (.inl rfl)
    by_cases h2 : ks = 1 ∧ k = 0
    · simp only [Val.mul, h2.1, h2.2, one_ne_zero, decide_false, decide_true, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g le_rfl (.inl rfl)
    have c1 : (decide (ks = 0) && decide (k = 1)) = false := by simpa using fun a => (h1 ⟨a, ·⟩)
    have c2 : (decide (ks = 1) && decide (k = 0)) = false := by simpa using fun a => (h2 ⟨a, ·⟩)
    simp only [Val.mul, c1, c2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨X, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨z₁, form⟩ := limbs_reach lim
    have grows {u : Builder} (later : UnitsGrowth s₁ u) :
        X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ u.circuit.gates :=
      form.imp_right fun ⟨K, hK⟩ => ⟨K, later.1.gates _ hK⟩
    by_cases l1 : k = 1
    · simp only [l1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g z₁ (grows (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g))
    simp only [l1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨Y, s₂⟩, lim', run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₃⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have z₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim'
    exact operand g (z₁.trans z₂.1.size)
      (grows (z₂.trans (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g)))

/-- The selection `sel * (on + off) + off` of a value of cells against a value of older cells or none, at a selector
that is not a constant 0 or 1, has the cells of a new gate output, which each cell of the selector reaches. -/
theorem mux_claim {s t : Builder} {sel on off v : Val} {n : Ext} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (hon : on.cells = some n) (older : ∀ e ∈ off.cells, e[0] < n[0])
    (bound : n[0] < s.values.size) (run : (mux sel on off).run s = some (v, t)) :
    ∃ O, v.cells = some O ∧ s.values.size ≤ O[0] ∧ Bounded O t ∧ (∃ g ∈ t.circuit.gates, g.d = O) ∧
      ∀ c ∈ sel.cells, ∀ i ∈ c.toList, Reaches t (· = O[0]) i := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) add
  have cells : ∃ T, sum.cells = some T := by
    rcases add_cases add with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨-, -, P, -, -, -, e, -⟩
    · exact ⟨n, e.trans hon⟩
    · simp [hon] at none
    · exact absurd (older n (same ▸ hon)) (Nat.lt_irrefl _)
    · exact ⟨P, e⟩
  obtain ⟨T, hT⟩ := cells
  obtain ⟨cs, k⟩ := sum
  cases hT
  obtain ⟨P, hP, fresh, below, ⟨G, hG, hGd⟩, reach⟩ := mul_any one zero mul
  have new : s.values.size ≤ P[0] := z₁.1.size.trans fresh
  rcases add_cases last with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, O, hx, -, -, e, emitted, lo, hi⟩
  · have z₃ : UnitsGrowth s₂ t := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) last
    exact ⟨P, e.trans hP, new, fun i h => (below i h).trans_le z₃.1.size, ⟨G, z₃.1.gates _ hG, hGd⟩,
      fun c hc i hi => (reach c hc i hi).move (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) last).1.gates
        fun _ e => .here e⟩
  · simp [hP] at none
  · exact absurd ((older P (same ▸ hP)).trans bound) (Nat.not_lt.mpr new)
  · rw [hP] at hx
    cases hx
    have top : Reaches t (· = O[0]) P[0] := .gate emitted (.here rfl) (by simp [gateSlots])
    exact ⟨O, e, (z₁.trans (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) mul)).1.size.trans lo, hi,
      ⟨_, emitted, rfl⟩, fun c hc i hi' =>
      (reach c hc i hi').move (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) last).1.gates
        fun _ e => e ▸ top⟩

/-- The selection `sel * on` of a value of cells against the constant 0, at a selector that is not a constant 0 or 1,
has cells. -/
private theorem mux_cells {s t : Builder} {sel on v : Val} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (hon : on.cells ≠ none) (run : (mux sel on (Val.constant 0)).run s = some (v, t)) : v.cells ≠ none := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨T, hT⟩ : ∃ T, sum.cells = some T := by
    rcases add_cases add with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, P, hx, hy, rest⟩
    · exact Option.ne_none_iff_exists'.mp (e ▸ hon)
    · exact absurd none hon
    · exact absurd same (by simp [Val.constant, hon])
    · simp [Val.constant] at hy
  obtain ⟨cs, k⟩ := sum
  cases hT
  obtain ⟨P, hP, -⟩ := mul_any one zero mul
  rcases add_cases last with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, P', hx, hy, rest⟩
  · simp [e, hP]
  · simp [hP] at none
  · simp [hP, Val.constant] at same
  · simp [Val.constant] at hy

private theorem calm_of {m : Nat} {s : Builder} {t t' : Transcript} (h : UnitsCalm W m s t)
    (sponge : t'.sponge = t.sponge) (units : t'.units = t.units) : UnitsCalm W m s t' := by
  obtain ⟨⟨⟨forest, queue, pending, lanes, cells, words⟩, above⟩, ground⟩ := h
  exact ⟨⟨⟨forest, sponge ▸ queue, sponge ▸ pending, sponge ▸ lanes, units ▸ sponge ▸ cells,
    sponge ▸ words⟩, sponge ▸ above⟩, sponge ▸ ground⟩

/-- The word is the first limb of the cells of `v`, the first output limb of a gate of `b` past the size of `s`. -/
def ClaimCell (s b : Builder) (v : Val) (i : Word) : Prop :=
  ∃ O, v.cells = some O ∧ i = O[0] ∧ s.values.size ≤ O[0] ∧ Bounded O b ∧ ∃ g ∈ b.circuit.gates, g.d = O

/-- A round of the final sumcheck at a selector that is not the constant 0, from `UnitsCalm` and a claim of allocated
cells: after it each unit cell and each word of `W` reach a covered word or the first limb of the new claim, a new gate
output. The cells of the selector reach the claim through the selection `sel * (next + claim) + claim`. -/
theorem finalRound_reach {m : Nat} {sel claim : Val} {s b : Builder} {t u : Transcript} {p : Val × Val}
    (zero : sel ≠ .constant 0) (h : UnitsCalm W m s t) (hc : ∀ e ∈ claim.cells, e[0] < s.values.size)
    (run : ((Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r))).run t).run s = some ((p, u), b)) :
    UnitsGrowth s b ∧ UnitsReach W (fun i => CoveredWord b i ∨ ClaimCell s b p.2 i) b u ∧ p.1.cells ≠ none ∧
      ∀ e ∈ p.2.cells, Bounded e b := by
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one] at run
    obtain ⟨g, reach, cells, n, hn, -, bound⟩ := roundStep_covers h run
    exact ⟨g, reach.move (fun _ => id) fun i hi => .here (.inl hi), cells, fun e he => by
      rw [hn] at he; cases he; exact bound⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, units, -, units'⟩ := readIf_units hr
  obtain ⟨y1, y2⟩ := y
  obtain ⟨gc, reach, cells, n, hn, lo, hi⟩ := roundStep_covers (calm_of h sponge units) r
  have gd : UnitsGrowth c d := KeepsPorts.eq (inv := unitsInvariant) (Mux.sponge_ports _ _ _) hs
  change ((do return (← Mux.mux y1 sel (Val.constant 0), ← Mux.mux y2 sel claim)) : Build _).run d = _ at ho
  obtain ⟨⟨a, d₁⟩, ha, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨e, d₂⟩, he, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have g₁ : UnitsGrowth d d₁ := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) ha
  have g₂ : UnitsGrowth d₁ b := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) he
  change (mux sel y2 claim).run d₁ = some (e, b) at he
  obtain ⟨O, hO, newO, belowO, gateO, reachO⟩ := mux_claim one zero hn (fun x hx => (hc x hx).trans_le lo)
    ((hi _ (by simp)).trans_le (gd.trans g₁).1.size) he
  have late : UnitsGrowth c b := gd.trans (g₁.trans g₂)
  have claimCell : ClaimCell s b e O[0] :=
    ⟨O, hO, rfl, (gc.trans (gd.trans g₁)).1.size.trans newO, belowO, gateO⟩
  have old (j : Word) (r : Reaches c (CoveredWord c) j) :
      Reaches b (fun i => CoveredWord b i ∨ ClaimCell s b e i) j :=
    r.move late.1.gates fun i hi => .here (.inl (late.1.covered hi))
  change (mux sel y1 (Val.constant 0)).run d = some (a, d₁) at ha
  refine ⟨gc.trans late, ⟨fun x hx cc hcc j hj => ?_, fun j hj => old j (reach.2 j hj)⟩, mux_cells one zero cells ha,
    fun x hx => by rw [hO] at hx; cases hx; exact belowO⟩
  change x ∈ v.units at hx
  rw [units'] at hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact old j (reach.1 x hx cc hcc j hj)
  · exact (reachO cc hcc j hj).move (fun _ => id) fun i e => .here (.inr (e ▸ claimCell))

end VerifierCircuit.Proof
