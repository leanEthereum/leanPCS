module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelFront
public import VerifierCircuit.Proof.FinishWhirUAddressesLast
import Batteries.Control.Lemmas

/-! # Copy classes and front classes of the WHIR opening of a range

`verifyWhir` keeps the classes of the input words and the front classes for any hints and selectors, and bounds the
closed pool (`verifyWhirU_frontClasses`). Level 0 starts from the batched target, which is a data value with no
offset, or level 0 has a fold round with the constant one as its selector. Each later level starts from the claim of the
level before. The levels keep the classes (`levelU_frontClasses`) and an empty queue (`levelU_empty`), the checks
after the levels keep them from an empty queue (`lastU_frontClasses`), and the close of the pool reads no front word.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings)
attribute [local instance] growthInvariant

/-- A guard goes on where its condition holds. -/
theorem InputWalk.guardBind {β : Type} {p : Prop} [Decidable p] {s : Builder} {tr : Transcript}
    {k : Unit → Walk β} {P : β → Transcript → Builder → Prop} (next : p → InputWalk s tr (k ()) P) :
    InputWalk s tr (guard p >>= k) P := by
  by_cases hp : p
  · simpa only [guard, hp, ↓reduceIte, pure_bind] using next hp
  · exact ⟨fun run => by simp [guard, hp, StateT.run_failure, Option.failure_eq_none] at run⟩

/-- A fold keeps `I` where each step does. -/
theorem InputWalk.foldlM {α β : Type} (xs : List α) (f : β → α → Walk β)
    (I : β → Transcript → Builder → Prop) {s : Builder} {tr : Transcript} {init : β} (hs : ForestReady s)
    (start : I init tr s) (step : ∀ x ∈ xs, ∀ y u b, ForestReady b → I y u b → InputWalk b u (f y x) I) :
    InputWalk s tr (xs.foldlM f init) I := by
  induction xs generalizing init s tr with
  | nil => exact InputWalk.pure start
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (step x (by simp) init tr s hs start).bind fun y u b g h =>
      ih (g.forest hs) h fun z m => step z (.tail _ m)


private theorem InputWalk.withSponge {α : Type} {s : Builder} {tr : Transcript} {f : Walk α}
    {P : α → Transcript → Builder → Prop} {A B : Sponge → Prop} (h : InputWalk s tr f P) (sp : SpongePost A B f)
    (a : A tr.sponge) : InputWalk s tr f (fun x u b => P x u b ∧ B u.sponge) :=
  ⟨fun run => let ⟨g, k, p⟩ := h.run run; ⟨g, k, p, sp.run a run⟩⟩

/-- WHIR keeps the classes of the input words and the front classes, and bounds the closed pool, for any hints and
selectors. The sponge is an empty queue with no retained challenge at the start, and the front classes hold there. The
batched target is a data value with no offset, or level 0 has a fold round with the constant one as its selector. The
activity words and the height entries after entry 0 of the ladder are words of the walk, each level has one tree height
or several heights of at least two bits, and the Merkle openings keep an empty queue. -/
theorem verifyWhirU_frontClasses {merkle : Openings} {bound : merkle.Pool → Builder → Prop}
    {walk : Builder → Word → Prop} (h : OpeningsClasses merkle bound walk)
    (opens : ∀ pool tree positions rowWords fold,
      EmptyQueueKept (merkle.open pool tree positions rowWords fold))
    (opening : Universal.Opening) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (empty : tr.sponge.pending = []) (clear : tr.sponge.ground = none) (front : FrontClasses s tr)
    (basis : ∀ p, KeepsPorts (opening.basis p)) (quiet : ∀ p, Pins.Quietly (opening.basis p))
    (cells : ∀ v ∈ opening.ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1),
      ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk s i)
    (depth : ∀ slot ∈ opening.ladder.levels, slot.counts.length ≤ 1 ∨ 2 ≤ slot.height.low)
    (target : DataValue s opening.target ∧ opening.target.offset = 0 ∨ FoldsAt opening.ladder 0) :
    InputWalk s tr (Universal.Whir.verifyWhir merkle opening) (fun r u b => bound r.2 b ∧ FrontClasses b u) := by
  have queue : QueueReady tr.sponge := ⟨by simp [empty], fun _ => empty⟩
  have words {a b : Builder}
      (w : ∀ v ∈ opening.ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1),
      ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk a i) (ha : ForestReady a) (g : RecordingGrowth a b)
      (k : InputClassesKept a b) :
      ∀ v ∈ opening.ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1),
      ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk b i := fun v m c mc i mi => h.walkGrow (w v m c mc i mi) ha g k
  unfold Universal.Whir.verifyWhir
  refine InputWalk.guardBind fun nonempty => ?_
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using nonempty : opening.ladder.levels.length ≠ 0)
  simp only [hn, List.range_succ_eq_map, List.foldlM_cons]
  refine InputWalk.bind (P := fun st u b => (LevelFrontClasses bound st u b ∧
      ∀ v ∈ opening.ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1),
      ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk b i) ∧ u.sponge.pending = []) ?levels ?rest
  case levels =>
    refine (((levelU_frontClasses h (FoldState.new opening) merkle.default opening.ladder 0 hs queue clear front
      (h.default s) cells depth target ?_ ?_).carry words hs cells).withSponge
        (levelU_empty opens (FoldState.new opening) merkle.default opening.ladder 0) empty).bind
          fun y u b g ⟨⟨w, post⟩, pend⟩ => ?_
    · intro v m
      simp only [FoldState.new, List.mem_replicate] at m
      rw [m.2]
      exact ⟨ComputedVal.none rfl, rfl⟩
    · intro v m
      simp only [FoldState.new, List.mem_replicate] at m
      rw [m.2]
      exact ComputedVal.none rfl
    refine InputWalk.foldlM _ _ _ (g.forest hs) ⟨⟨post, w⟩, pend⟩
      fun level _ ⟨st, pool⟩ u b hb ⟨⟨post, w⟩, pend⟩ => ?_
    obtain ⟨q, cl, hp, hc, zc, hres, hv, f⟩ := post
    exact (((levelU_frontClasses h st pool opening.ladder level hb q cl f hp w depth (.inl ⟨hc, zc⟩) hres
      hv).carry words hb w).withSponge (levelU_empty opens st pool _ level) pend).imp
        fun _ _ _ _ ⟨⟨w, p⟩, e⟩ => ⟨⟨p, w⟩, e⟩
  rintro ⟨state, pool⟩ u b g ⟨⟨⟨q, -, hp, hc, zc, hres, hv, f⟩, -⟩, pend⟩
  have hb := g.forest hs
  refine ((lastU_classes state opening hb q basis quiet hc zc hres hv).and
    (lastU_frontClasses state opening hb pend basis quiet hc zc hres hv f)).bindWith (R := bound pool)
      (fun r ha g k => h.grow r ha g k) hb hp fun _ u b₁ g₁ r ⟨_, f₁⟩ => ?_
  refine InputWalk.option fun sizes _ => ?_
  have h₁ := g₁.forest hb
  refine (⟨fun run => let ⟨g, k, p⟩ := (h.close u pool sizes h₁ r).run run
    ⟨g, k, p, f₁.same h₁ g k ((FrontSame.lift _).run run)⟩⟩ : InputWalk b₁ u (liftM (merkle.close pool sizes))
      (fun p v c => bound p c ∧ FrontClasses c v)).bind fun _ _ _ _ post => InputWalk.pure post

end VerifierCircuit.Proof
