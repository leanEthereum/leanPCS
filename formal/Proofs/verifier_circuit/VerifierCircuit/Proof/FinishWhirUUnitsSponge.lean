module

public import VerifierCircuit.Proof.FinishWhirUUnits
import Batteries.Control.Lemmas

/-! # The sponge steps of the unit selectors

A duplex from lanes 18 and 21 that are no cached constants records its permutation. Each held word is then a Keccak
input, so it is covered, and the new lanes 18 and 21 are fresh output words (`duplex_units`). An absorb, a sample and
the absorb of a nonce move each held word to a held word and keep or renew the lanes (`absorb_units`,
`spongeSample_units`, `nonce_units`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant

/-- A duplex from an allocated builder whose lanes 18 and 21 are no cached constants covers each held word and renews
the lanes with fresh words. -/
theorem duplex_units {p q : Sponge} {b c : Builder} (run : p.duplex.run b = some (q, c)) (forest : AllocationForest b)
    (rate : p.pending.length ≤ 4) (lanes : LanesAllocated b p) :
    UnitsGrowth b c ∧ q.pending = [] ∧ q.ground = p.ground ∧ (∀ j, Held b p j → CoveredWord c j) ∧
      LanesAbove b.values.size q ∧ LanesAllocated c q := by
  have g : UnitsGrowth b c := KeepsPorts.eq (inv := unitsInvariant) (duplex_ports p) run
  obtain ⟨pend, -⟩ := duplex_pending_covered rate run
  change ((do let gs ← p.pending.mapM absorbGroup
              let state ← keccak_f (Sponge.duplexLanes 0 p.state gs.flatten)
              pure {p with state, pending := []} : Build Sponge).run b) = _ at run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨gs, a⟩, groups, next⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨state, d⟩, perm, last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  have ga : UnitsGrowth b a := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_list (m := Build) p.pending
    (f := absorbGroup) fun x => by unfold absorbGroup; repeat port_step) groups
  have input (n : Fin 25) (hn : n ∈ unitLanes) : p.state[n] ∈ (Sponge.duplexLanes 0 p.state gs.flatten).toList := by
    have e : (Sponge.duplexLanes 0 p.state gs.flatten)[n] = p.state[n] := by
      simp [Sponge.duplexLanes, Nat.not_lt.mpr (unitLanes_lane hn).1]
    rw [← e]; simp
  have first : (18 : Fin 25) ∈ unitLanes := by decide
  have fresh := keccak_fresh perm (ga.1.allocationForest forest) (input 18 first)
    ((lanes 18 first).2.grow ga (lanes 18 first).1)
  have out (n : Fin 25) := fresh state[n] (by simp)
  refine ⟨g, rfl, rfl, fun j hj => ?_, fun n _ => ga.1.size.trans (out n).1, fun n _ => (out n).2⟩
  rcases hj with (old | ⟨e, k, mem, hj⟩) | ⟨n, hn, rfl⟩
  · exact g.1.covered old
  · exact pend e k mem j hj
  · exact keccak_covered perm _ (List.mem_append_left _ (input n hn))

/-- An absorb of a value of bounded cells keeps the queue ready, adds the value to the pending values, moves each held
word and each cell of the value to a held word, and keeps or renews lanes 18 and 21. -/
theorem absorb_units {p q : Sponge} {b c : Builder} {d : Ext} {k : UInt64}
    (run : (p.absorb (.fromLimbs d) k).run b = some (q, c)) (forest : AllocationForest b) (queue : QueueReady p)
    (lanes : LanesAllocated b p) :
    UnitsGrowth b c ∧ QueueReady q ∧ p.ground = none ∧ q.ground = none ∧
      (∀ x ∈ q.pending, x ∈ p.pending ∨ x = (.fromLimbs d, k)) ∧ (∀ j, Held b p j ∨ j ∈ d.toList → Held c q j) ∧
      LaneKept b c p q ∧ (q.pending.length = p.pending.length + 1 ∨ LanesAbove b.values.size q) := by
  have g : UnitsGrowth b c := KeepsPorts.eq (inv := unitsInvariant) (absorb_ports p _ k) run
  have ready := absorb_backs queue run
  cases ground : p.ground with
  | some _ => simp [Sponge.absorb, ground, StateT.run_failure] at run
  | none =>
    by_cases full : p.pending.length = 4
    · simp only [Sponge.absorb, ground, Option.isNone_none, guard_true, pure_bind, full, ite_true,
        StateT.run_bind] at run
      obtain ⟨⟨sp, t⟩, duplex, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨-, flushed, same, covered, fresh, alloc⟩ := duplex_units duplex forest (by omega) lanes
      refine ⟨g, ready.1, rfl, by simp [same, ground], fun x m => ?_, fun j hj => ?_, .fresh fresh alloc,
        .inr fresh⟩
      · simp only [flushed, List.nil_append, List.mem_singleton] at m
        exact .inr m
      · rcases hj with hj | hj
        · exact .inl (.inl (covered j hj))
        · exact .inl (.inr ⟨d, k, by simp [flushed], hj⟩)
    · simp [Sponge.absorb, ground, full] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨g, ready.1, rfl, rfl, fun x m => ?_, fun j hj => ?_, fun _ _ => .inl rfl, .inl (by simp)⟩
      · rcases List.mem_append.mp m with m | m
        · exact .inl m
        · exact .inr (List.mem_singleton.mp m)
      · rcases hj with ((old | ⟨e, t, mem, hj⟩) | lane) | hj
        · exact .inl (.inl old)
        · exact .inl (.inr ⟨e, t, List.mem_append_left _ mem, hj⟩)
        · exact .inr lane
        · exact .inl (.inr ⟨d, k, List.mem_append_right _ (by simp), hj⟩)

/-- A sample empties the queue and the retained challenge, moves each held word to a held word and keeps or renews
lanes 18 and 21. With no retained challenge it duplexes, and the lanes are fresh. -/
theorem spongeSample_units {p q : Sponge} {b c : Builder} {v : Val} (run : p.sample.run b = some ((v, q), c))
    (forest : AllocationForest b) (queue : QueueReady p) (lanes : LanesAllocated b p) :
    UnitsGrowth b c ∧ q.pending = [] ∧ q.ground = none ∧ (∀ j, Held b p j → Held c q j) ∧ LaneKept b c p q ∧
      (p.ground = none → LanesAbove b.values.size q) := by
  have g : UnitsGrowth b c := KeepsPorts.eq (inv := unitsInvariant) (spongeSample_ports p) run
  cases grd : p.ground with
  | some a =>
    simp [Sponge.sample, grd] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    exact ⟨g, queue.ground (by simp [grd]), rfl, fun _ => id, fun _ _ => .inl rfl, fun h => by simp at h⟩
  | none =>
    simp only [Sponge.sample, grd, StateT.run_bind] at run
    obtain ⟨⟨sp, t⟩, flushed, h⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨v', b'⟩, challenge, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨gd, empty, same, covered, fresh, alloc⟩ := duplex_units flushed forest queue.rate lanes
    have gc : UnitsGrowth t _ := KeepsPorts.eq (inv := unitsInvariant) (challenge_ports sp) challenge
    exact ⟨g, empty, by simp [same, grd], fun j hj => .inl (.inl (gc.1.covered (covered j hj))),
      .fresh fresh (alloc.grow gc), fun _ => fresh⟩

/-- The absorb of a nonce of bounded cells covers each held word and each cell of the nonce, retains a challenge and
renews lanes 18 and 21. -/
theorem nonce_units {p q : Sponge} {b c : Builder} {d : Ext} {w : Word}
    (run : (p.absorbNonce (.fromLimbs d)).run b = some ((w, q), c)) (forest : AllocationForest b)
    (queue : QueueReady p) (lanes : LanesAllocated b p) :
    UnitsGrowth b c ∧ q.pending = [] ∧ q.ground ≠ none ∧ (∀ j, Held b p j ∨ j ∈ d.toList → CoveredWord c j) ∧
      LanesAbove b.values.size q ∧ LanesAllocated c q := by
  have g : UnitsGrowth b c := KeepsPorts.eq (inv := unitsInvariant) (nonce_ports p _) run
  simp only [Sponge.absorbNonce, StateT.run_bind] at run
  obtain ⟨⟨sp, t⟩, absorb, h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨sp', u⟩, flush, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, c'⟩, challenge, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨ga, ready, -, -, -, held, kept, -⟩ := absorb_units absorb forest queue lanes
  have bound : LanesAllocated t sp := by
    intro n hn
    rcases kept n hn with same | ⟨-, lt, un⟩
    · rw [same]; exact lanes.grow ga n hn
    · exact ⟨lt, un⟩
  obtain ⟨gu, empty, -, covered, fresh, alloc⟩ := duplex_units flush (ga.1.allocationForest forest) ready.rate bound
  have gc : UnitsGrowth u _ := KeepsPorts.eq (inv := unitsInvariant) (challenge_ports sp') challenge
  exact ⟨g, empty, by simp, fun j hj => gc.1.covered (covered j (held j hj)),
    fresh.mono ga.1.size, alloc.grow gc⟩

end VerifierCircuit.Proof
