-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Rate.Defs
import PcsUse.Sponge

/-!
# A message has one rate answer, and keeps it

The digest answers of `PcsUse` cannot change because the random oracle caches them. The rest of the rate has no
cache; it cannot change either, for a structural reason that holds on every replay, whatever the answers:

* **one chain a block list** (`ChainInv`): two chains of the replay with one block list are one chain, and every chain
  but the initial one extends a chain by one edge. A new chain is made only at a forward query `x` with no edge
  yet, from the chain of `x`'s capacity; a chain with its block list would have made the edge `x ↦ ·` already
  (`chainInv_step`).
* So all the rate evaluations of a message agree (`eq_of_mem_simRateEvals`), a message's evaluation is its answer
  (`rateAnswersOf_of_mem`), and the replay only adds chains, so an answer is kept by every longer transcript
  (`rateAnswersOf_take_le`).
-/

@[expose] public section

namespace Pi1.Sound.Rate

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs
open PcsUse (SimSt SpSt SpQuery SimLog)

/-- **The chains' invariant**: one chain a block list, and each chain but the initial one extends a chain by an
edge. -/
structure ChainInv (σ : SimSt) : Prop where
  unique : ∀ c ∈ σ.chains, ∀ c' ∈ σ.chains, c.2 = c'.2 → c = c'
  extend : ∀ c ∈ σ.chains, c.2 = [] ∨ ∃ s β B, c.2 = β ++ [B] ∧ (s, β) ∈ σ.chains ∧
    (Common.absorb s B, c.1) ∈ σ.edges

theorem chainInv_init : ChainInv (Common.SimState.init pcsKit.iv) where
  unique c hc c' hc' _ := by
    simp only [Common.SimState.init, List.mem_singleton] at hc hc'
    rw [hc, hc']
  extend c hc := by
    simp only [Common.SimState.init, List.mem_singleton] at hc
    exact Or.inl (by rw [hc])

theorem forwardLookup_ne_none {E : Common.PermutationEdges SpSt} {x y : SpSt} (h : (x, y) ∈ E) :
    Common.forwardLookup E x ≠ none := by
  induction E with
  | nil => cases h
  | cons e E ih =>
    simp only [Common.forwardLookup]
    split_ifs with he
    · exact Option.some_ne_none _
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (by rw [← h]) he
      · exact ih h

/-- More edges keep the extension property. -/
theorem extend_mono {chains : List (SpSt × List (Common.DigestBytes320 × Common.KRest320))}
    {E E' : Common.PermutationEdges SpSt} (hE : ∀ e ∈ E, e ∈ E') {c : SpSt × List (Common.DigestBytes320 ×
      Common.KRest320)}
    (h : c.2 = [] ∨ ∃ s β B, c.2 = β ++ [B] ∧ (s, β) ∈ chains ∧ (Common.absorb s B, c.1) ∈ E) :
    c.2 = [] ∨ ∃ s β B, c.2 = β ++ [B] ∧ (s, β) ∈ chains ∧ (Common.absorb s B, c.1) ∈ E' := by
  rcases h with h | ⟨s, β, B, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, β, B, h1, h2, hE _ h3⟩

/-- **A step of the replay keeps the invariant.** -/
theorem chainInv_step {σ : SimSt} (hσ : ChainInv σ) (e : SpQuery × SpSt) :
    ChainInv (Common.replayStep σ e) := by
  obtain ⟨q, a⟩ := e
  have hcons : ∀ p : SpSt × SpSt, ChainInv ⟨p :: σ.edges, σ.chains⟩ := fun p ↦
    ⟨hσ.unique, fun c hc ↦ extend_mono (fun _ h ↦ List.mem_cons_of_mem _ h) (hσ.extend c hc)⟩
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup σ.edges y with _ | x'
    · rw [PcsUse.replayStep_inverse_none a hy]
      exact hcons _
    · rw [PcsUse.replayStep_inverse_some a hy]
      exact hσ
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · rw [PcsUse.replayStep_forward_unrooted' a hx hch]
        exact hcons _
      · rw [PcsUse.replayStep_forward_rooted a hx hch]
        obtain ⟨hsβ, hs2⟩ := PcsUse.chainOf_spec hch
        have hx' : Common.absorb s (Common.blockTo s x) = x := by
          unfold Common.absorb Common.blockTo
          rw [Common.rxor_cancel, hs2]
        -- no old chain has the new block list
        have hnew : ∀ c ∈ σ.chains, c.2 ≠ β ++ [Common.blockTo s x] := by
          intro c hc hce
          rcases hσ.extend c hc with h0 | ⟨s', β', B', h1, h2, h3⟩
          · rw [hce] at h0; simp at h0
          · rw [hce] at h1
            obtain ⟨rfl, hB⟩ := List.append_inj' h1 rfl
            obtain rfl := List.singleton_inj.mp hB
            have := hσ.unique _ hsβ _ h2 rfl
            cases this
            rw [hx'] at h3
            exact forwardLookup_ne_none h3 hx
        refine ⟨fun c hc c' hc' hcc ↦ ?_, fun c hc ↦ ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc <;> rcases List.mem_cons.mp hc' with rfl | hc'
          · rfl
          · exact absurd hcc.symm (hnew _ hc')
          · exact absurd hcc (hnew _ hc)
          · exact hσ.unique c hc c' hc' hcc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inr ⟨s, β, _, rfl, List.mem_cons_of_mem _ hsβ, by rw [hx']; exact List.mem_cons_self⟩
          · rcases hσ.extend c hc with h | ⟨s', β', B', h1, h2, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨s', β', B', h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
    · rw [PcsUse.replayStep_forward_some a hx]
      exact hσ

/-- **Every replay has the invariant.** -/
theorem chainInv_replay (L : SimLog) : ChainInv (Common.replay pcsKit.iv L) := by
  induction L using List.reverseRecOn with
  | nil => exact chainInv_init
  | append_singleton L e ih =>
    rw [PcsUse.replay_append]
    exact chainInv_step ih e

/-! ## One answer a message -/

/-- **All the rate evaluations of a message agree**, on a state with the invariant. -/
theorem eq_of_mem_simRateEvals {σ : SimSt} (hσ : ChainInv σ) {m : Bytes} {a a' : RateAns}
    (h : (m, a) ∈ simRateEvals σ) (h' : (m, a') ∈ simRateEvals σ) : a = a' := by
  unfold simRateEvals at h h'
  obtain ⟨c, hc, hca⟩ := List.mem_filterMap.mp h
  obtain ⟨c', hc', hca'⟩ := List.mem_filterMap.mp h'
  obtain ⟨m1, hm1, he1⟩ := Option.map_eq_some_iff.mp hca
  obtain ⟨m2, hm2, he2⟩ := Option.map_eq_some_iff.mp hca'
  simp only [Prod.mk.injEq] at he1 he2
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨rfl, rfl⟩ := he2
  have e1 := (pcsKit.pad.unpad_eq_some_iff _ _).mp hm1
  have e2 := (pcsKit.pad.unpad_eq_some_iff _ _).mp hm2
  rw [hσ.unique c hc c' hc' (e1.symm.trans e2)]

/-- **An evaluation of a message is its answer**, on a state with the invariant. -/
theorem simRates_of_mem {σ : SimSt} (hσ : ChainInv σ) {m : Bytes} {a : RateAns}
    (h : (m, a) ∈ simRateEvals σ) : simRates σ m = some a := by
  unfold simRates lookupEval
  rcases hf : (simRateEvals σ).find? (·.1 = m) with _ | p
  · rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ h)
  · have hp := List.mem_of_find?_eq_some hf
    have hpm : p.1 = m := by simpa using List.find?_some hf
    obtain ⟨pm, pa⟩ := p
    subst hpm
    rw [hf]
    exact congrArg some (eq_of_mem_simRateEvals hσ hp h)

theorem mem_of_simRates {σ : SimSt} {m : Bytes} {a : RateAns} (h : simRates σ m = some a) :
    (m, a) ∈ simRateEvals σ := by
  unfold simRates lookupEval at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hpm : p.1 = m := by simpa using List.find?_some hp
  rw [← hpm]
  exact List.mem_of_find?_eq_some hp

/-- **A transcript's evaluation of a message is its rate answer.** -/
theorem rateAnswersOf_of_mem {T : PermutationTranscript} {m : Bytes} {a : RateAns}
    (h : (m, a) ∈ rateEvals T) : rateAnswersOf T m = some a :=
  simRates_of_mem (chainInv_replay _) h

/-! ## Answers are kept -/

/-- A step of the replay only adds chains. -/
theorem chains_replayStep (σ : SimSt) (e : SpQuery × SpSt) : ∀ c ∈ σ.chains, c ∈ (Common.replayStep σ e).chains := by
  intro c hc
  obtain ⟨q, a⟩ := e
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup σ.edges y with _ | x'
    · rw [PcsUse.replayStep_inverse_none a hy]
      exact hc
    · rw [PcsUse.replayStep_inverse_some a hy]
      exact hc
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · rw [PcsUse.replayStep_forward_unrooted' a hx hch]
        exact hc
      · rw [PcsUse.replayStep_forward_rooted a hx hch]
        exact List.mem_cons_of_mem _ hc
    · rw [PcsUse.replayStep_forward_some a hx]
      exact hc

theorem simRateEvals_replayStep (σ : SimSt) (e : SpQuery × SpSt) :
    ∀ p ∈ simRateEvals σ, p ∈ simRateEvals (Common.replayStep σ e) := by
  intro p hp
  unfold simRateEvals at hp ⊢
  obtain ⟨c, hc, hcp⟩ := List.mem_filterMap.mp hp
  exact List.mem_filterMap.mpr ⟨c, chains_replayStep σ e c hc, hcp⟩

/-- A longer log replays to more rate evaluations. -/
theorem simRateEvals_replay_append (L L' : SimLog) :
    ∀ p ∈ simRateEvals (Common.replay pcsKit.iv L), p ∈ simRateEvals (Common.replay pcsKit.iv (L ++ L')) := by
  induction L' using List.reverseRecOn with
  | nil => simp
  | append_singleton L' e ih =>
    intro p hp
    rw [← List.append_assoc, PcsUse.replay_append]
    exact simRateEvals_replayStep _ e p (ih p hp)

/-- **A prefix's rate evaluations are the transcript's.** -/
theorem rateEvals_take_le (T : PermutationTranscript) (k : Nat) :
    ∀ p ∈ rateEvals (T.take k), p ∈ rateEvals T := by
  intro p hp
  unfold rateEvals at hp ⊢
  have h := simRateEvals_replay_append ((T.take k).map pcsKit.entryTo) ((T.drop k).map pcsKit.entryTo) p hp
  rwa [← List.map_append, List.take_append_drop] at h

/-- **A rate answer is kept**: a prefix's answer of a message is the transcript's. -/
theorem rateAnswersOf_take_le {T : PermutationTranscript} {k : Nat} {m : Bytes} {a : RateAns}
    (h : rateAnswersOf (T.take k) m = some a) : rateAnswersOf T m = some a :=
  rateAnswersOf_of_mem (rateEvals_take_le T k _ (mem_of_simRates h))

end Pi1.Sound.Rate

/-- info: 'Pi1.Sound.Rate.chainInv_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.chainInv_replay

/-- info: 'Pi1.Sound.Rate.rateAnswersOf_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.rateAnswersOf_of_mem

/-- info: 'Pi1.Sound.Rate.rateAnswersOf_take_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.rateAnswersOf_take_le

end
