module

public import VerifierCircuit.Proof.PoolEmptyQueriesValues
public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.FinishUPortsCounts
import VerifierCircuit.Proof.WhirLevelULadderReplay
import VerifierCircuit.Proof.WhirLevelULadderNew

/-! # The tree height hints of the ladder at the recorded values

Each run of `Ladder.new` records the tree heights as the sums of the products of the entries of the one-hots of the
stack log and the rate. Where these one-hots read as their hints at each assignment that agrees with the values before
the run, the tree height one-hot of each level reads as its hint at each assignment that agrees with the values after
the run (`Ladder.new_heightsKept`, `ladderOf_heightsKept`). The facts hold for each run, also where the hints do not
satisfy the circuit.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)

-- `KeptRun` stays folded, so that a term of it is not applied to its implicit arguments.
attribute [local irreducible] KeptRun

/-- The tree height one-hot of a level has the given entries and the value of the hints of the stack log and the rate
above its low end. -/
private theorem level_height (ladder : Ladder) (i : Nat) (heights : List Val) :
    BuildReturns (ladder.level i heights) fun slot => slot.height.entries = heights ∧
      slot.height.value = slot.height.low + ladder.stack.value - ladder.stack.low + ladder.rate.value -
        ladder.rate.low := by
  unfold Ladder.level
  dsimp only
  repeat refine BuildReturns.skip _ fun _ => ?_
  exact BuildReturns.pure ⟨rfl, rfl⟩

/-- Each successful run with a fact of its result keeps the values where the run keeps the ports. -/
private theorem KeptRun.ofReturns {α : Type} {s : Builder} {f : Build α} {Q : α → Prop}
    (h : @KeepsPorts valuesKept _ f) (r : BuildReturns f Q) : KeptRun s f fun a _ => Q a := by
  have keeps := KeptRun.ofPorts (s := s) h
  unfold KeptRun at keeps ⊢
  exact fun {_ _} run => ⟨(keeps run).1, r.run run⟩

/-- Where the one-hots of the stack log and the rate read as their hints at the values before the run, the tree
height one-hot of each level reads as its hint at the values after the run. -/
theorem Ladder.new_heightsKept {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot}
    (hst : OneHotBound stack s) (hra : OneHotBound rate s)
    (stackReads : ∀ w, Agrees w s → OneHotReads w stack stack.value)
    (rateReads : ∀ w, Agrees w s → OneHotReads w rate rate.value) (configs : List (List Config)) :
    KeptRun s (Universal.Whir.Ladder.new stack rate lanes configs) fun ladder t =>
      ∀ w, Agrees w t → ∀ slot ∈ ladder.levels, OneHotReads w slot.height slot.height.value := by
  unfold Ladder.new
  refine (KeptRun.ofAllocated ?_ hs).bind fun _ t₁ k₁ h₁ => ?_
  · let _ : BuilderInvariant := allocatedKept
    change PortsKept (m := Build) _
    repeat port_step
  refine (KeptRun.ofAllocated ?_ h₁).bind fun top t₂ k₂ h₂ => ?_
  · let _ : BuilderInvariant := allocatedKept
    change PortsKept (m := Build) _
    repeat port_step
  refine (KeptRun.ofAllocated ?_ h₂).bind fun _ t₃ k₃ h₃ => ?_
  · let _ : BuilderInvariant := allocatedKept
    change PortsKept (m := Build) _
    repeat port_step
  have z₃ : s.values.size ≤ t₃.values.size := k₁.size.trans (k₂.size.trans k₃.size)
  let n := stack.entries.length + rate.entries.length - 1
  let a := stack.value - stack.low
  let b := rate.value - rate.low
  let Reads := fun (w : Word → UInt64) => OneHotReads w stack stack.value ∧ OneHotReads w rate rate.value
  refine (KeptRun.ofReplay (replay_loop _ _ _
    (fun pre (heights : List Val) t => s.values.size ≤ t.values.size ∧ heights.length = n ∧ ListBound heights t ∧
      ∀ w, Agrees w t → Reads w → heights.map (eval w) = heightsAt n a b pre.length 0) h₃
    ⟨z₃, by simp [n], fun x hx => (List.eq_of_mem_replicate hx) ▸ constant_bound _ _, fun w _ _ => ?_⟩ ?_)).bind
    fun heights t₄ k₄ ⟨_, hn, _, hh⟩ => ?_
  · simp only [List.map_replicate, eval_constant, heightsAt]
    exact List.ext_getElem (by simp [n]) fun m _ _ => by simp
  · rintro pre ⟨atStack, k⟩ rest heights q split hq ⟨zq, len, hbq, before⟩
    obtain ⟨rfl, hk⟩ := zipIdx_split split
    dsimp only
    refine (replay_loop _ heights _
      (fun pre' (h' : List Val) u => s.values.size ≤ u.values.size ∧ h'.length = n ∧ ListBound h' u ∧
        ∀ w, Agrees w u → Reads w → h'.map (eval w) = heightsAt n a b pre.length pre'.length) hq
      ⟨zq, len, hbq, before⟩ ?_).bind fun h' u hu _ ⟨zu, lenu, hbu, inner⟩ =>
        Replay.pure hu ⟨_, rfl, zu, lenu, hbu, fun w hw reads => ?_⟩
    · rintro pre' ⟨atRate, j⟩ rest' h' v split' hv ⟨zv, lenv, hbv, prev⟩
      obtain ⟨rfl, hj⟩ := zipIdx_split split'
      dsimp only
      have inside : pre.length + pre'.length < h'.length := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega
      refine Replay.option (List.getElem?_eq_getElem inside) ?_
      refine (mul_value hv _ _ (valBound_grow (hst _ (List.mem_of_getElem? hk)) zv)
        (valBound_grow (hra _ (List.mem_of_getElem? hj)) zv)).bind fun p v₁ hv₁ e₁ hp => ?_
      refine (add_value hv₁ _ _ ((hbv _ (List.getElem_mem inside)).lift e₁) hp.1).bind fun y v₂ hv₂ e₂ hy => ?_
      refine Replay.pure hv₂ ⟨_, rfl, zv.trans (e₁.size.trans e₂.size), by simp [lenv], fun z hz => ?_,
        fun w hw reads => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · exact (hbv z hz).lift (e₁.trans e₂)
        · exact hy.1
      · have before := prev w ((e₁.trans e₂).agrees hw) reads
        have at' : (heightsAt n a b pre.length pre'.length)[pre.length + pre'.length]? =
            some (eval w h'[pre.length + pre'.length]) := by
          rw [← before, List.getElem?_map, List.getElem?_eq_getElem inside]
          rfl
        rw [List.map_set, before, hy.2 w hw, hp.2 w (e₂.agrees hw), eval_entry reads.1 hk, eval_entry reads.2 hj,
          List.length_append, List.length_singleton]
        exact heightsAt_step at'
    · rw [inner w hw reads, List.length_append, List.length_singleton, List.length_zipIdx]
      exact heightsAt_next (by have := reads.2.2.1; have := reads.2.1; omega)
  have done : ∀ w, Agrees w t₄ → Reads w → heights.map (eval w) = indicator n (a + b) := fun w hw reads => by
    rw [hh w hw reads, List.length_zipIdx]
    exact heightsAt_full (by have := reads.1.2.1; have := reads.1.1; omega)
  have k : Keeps s t₄ := k₁.trans (k₂.trans (k₃.trans k₄))
  refine (KeptRun.ofReturns (Q := fun ladder => ∀ slot ∈ ladder.levels, slot.height.entries = heights ∧
      slot.height.value = slot.height.low + stack.value - stack.low + rate.value - rate.low) ?_ ?_).imp
    fun ladder u tu facts w hw slot hslot => ?_
  · let _ : BuilderInvariant := valuesKept
    change PortsKept (m := Build) _
    repeat first | monad_port | with_reducible apply Whir.Ladder.level_ports
                 | with_reducible apply Whir.Ladder.masks_ports | port_step
  · dsimp only
    refine BuildReturns.skip _ fun _ => (BuildReturns.mapList _ fun i _ => level_height _ i heights).bind
      fun levels hlevels => BuildReturns.skip _ fun _ => BuildReturns.pure hlevels
  obtain ⟨entries, value⟩ := facts slot hslot
  have ws := k.agrees (tu.agrees hw)
  have reads : Reads w := ⟨stackReads w ws, rateReads w ws⟩
  have := reads.1.1
  have := reads.1.2.1
  have := reads.2.1
  have := reads.2.2.1
  refine ⟨by omega, by rw [entries, hn]; omega, ?_⟩
  rw [entries, hn, done w (tu.agrees hw) reads]
  congr 1
  omega

/-- `Ladder.new_heightsKept` for the ladder that `Counts.new` selects. -/
theorem ladderOf_heightsKept {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot}
    (hst : OneHotBound stack s) (hra : OneHotBound rate s)
    (stackReads : ∀ w, Agrees w s → OneHotReads w stack stack.value)
    (rateReads : ∀ w, Agrees w s → OneHotReads w rate rate.value) :
    KeptRun s (ladderOf stack rate lanes) fun ladder t =>
      ∀ w, Agrees w t → ∀ slot ∈ ladder.levels, OneHotReads w slot.height slot.height.value := by
  unfold ladderOf
  refine (KeptRun.ofAllocated ?_ hs).bind fun configs t k ht =>
    Ladder.new_heightsKept ht (hst.grow k.size) (hra.grow k.size) (fun w hw => stackReads w (k.agrees hw))
      (fun w hw => rateReads w (k.agrees hw)) configs
  let _ : BuilderInvariant := allocatedKept
  change PortsKept (m := Build) _
  repeat port_step

end VerifierCircuit.Proof
