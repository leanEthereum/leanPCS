module

public import VerifierCircuit.Proof.FinishPoolClasses
public import VerifierCircuit.Proof.FinishComputedAssertions

/-! # Address evidence of the Merkle pool with the ladder words of the walk

`PoolReachedU W` is `PoolReached` with evidence for each part of an opening. The ladder words of an opening, which are
its activity and the entries after entry 0 of its height one-hot, can be gate outputs, so the walk gives them as `W`
words. A query slot cell that is a covered word can be outside the parent array during the recording, so it keeps the
evidence `CoveredWord`. The entries of the row one-hot have no evidence here, and entry 0 of each one-hot can have no
wire in the finished circuit. The evidence grows over each step that keeps the classes of the input words
(`InputClassesKept`), and `Pool.close` keeps it.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle
attribute [local instance] growthInvariant

/-- Address evidence grows over each step that keeps the classes of the input words. -/
theorem Reached.growInput {s t : Builder} {j : Word} (h : Reached s j) (hs : ForestReady s)
    (g : RecordingGrowth s t) (k : InputClassesKept s t) : Reached t j :=
  ⟨h.1.trans_le g.size,h.2.imp (·.grow hs g) (·.imp g.booleanWire fun ⟨d,c,src⟩ =>
    ⟨g.dependency d,k _ src c,g.sourceWord src⟩)⟩

/-- The activity words and the height entries after entry 0 of an opening have address evidence, are covered words
or are `W` words of the walk. Its query slots and the values of its entries have address evidence or are covered
words, the index and the leaf words of its entries have address evidence, and its tree has the bounds of its levels. -/
def OpeningReachedU (W : Builder → Word → Prop) (o : OpeningCells) (b : Builder) : Prop :=
  (∀ v ∈ o.tree.active :: o.tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList,
    Reached b i ∨ CoveredWord b i ∨ W b i) ∧
  (∀ v ∈ o.queries ++ o.entries.map (·.2.2), ∀ c ∈ v.cells, ∀ i ∈ c.toList, Reached b i ∨ CoveredWord b i) ∧
  (∀ x ∈ o.entries, Reached b x.1 ∧ ∀ i ∈ x.2.1, Reached b i) ∧ TreeBounds o.tree

/-- The words of the openings of a pool have the evidence of `OpeningReachedU W`, and the words of its units have
address evidence. -/
def PoolReachedU (W : Builder → Word → Prop) (p : Pool) (b : Builder) : Prop :=
  (∀ o ∈ p.openings, OpeningReachedU W o b) ∧ ∀ u ∈ p.units, UnitWords u (Reached b)

/-- The empty pool has the evidence `PoolReachedU W` at each builder. -/
theorem PoolReachedU.empty (W : Builder → Word → Prop) (b : Builder) : PoolReachedU W {} b := ⟨by simp,by simp⟩

section
variable {W : Builder → Word → Prop}
  (hW : ∀ {i : Word} {s t : Builder}, W s i → ForestReady s → RecordingGrowth s t → InputClassesKept s t → W t i)
  {s t : Builder} (hs : ForestReady s) (g : RecordingGrowth s t) (k : InputClassesKept s t)
include hW hs g k

/-- The evidence of an opening grows over each step that keeps the classes of the input words. -/
theorem OpeningReachedU.grow {o : OpeningCells} (h : OpeningReachedU W o s) : OpeningReachedU W o t :=
  ⟨fun v hv c hc i hi => (h.1 v hv c hc i hi).imp (·.growInput hs g k) (·.imp g.covered (hW · hs g k)),
    fun v hv c hc i hi => (h.2.1 v hv c hc i hi).imp (·.growInput hs g k) g.covered,
    fun x hx => ⟨(h.2.2.1 x hx).1.growInput hs g k,fun i hi => ((h.2.2.1 x hx).2 i hi).growInput hs g k⟩,h.2.2.2⟩

/-- The evidence of a pool grows over each step that keeps the classes of the input words. -/
theorem PoolReachedU.grow {p : Pool} (h : PoolReachedU W p s) : PoolReachedU W p t :=
  ⟨fun o ho => (h.1 o ho).grow @hW hs g k,fun u hu =>
    ⟨fun d hd i hi => ((h.2 u hu).1 d hd i hi).growInput hs g k,(h.2 u hu).2.1.growInput hs g k,
      (h.2 u hu).2.2.growInput hs g k⟩⟩

end

/-- `Pool.close` keeps the evidence `PoolReachedU W` of the pool, and each unit that it adds has its children as
inputs of its hash and its index and level in the source records of the shuffle. -/
theorem Pool.close_classesU {W : Builder → Word → Prop}
    (hW : ∀ {i : Word} {s t : Builder}, W s i → ForestReady s → RecordingGrowth s t → InputClassesKept s t → W t i)
    {p : Pool} {s : Builder} (hs : ForestReady s) (hp : PoolReachedU W p s) (sizes : Sizes) :
    Classes s (p.close sizes) (PoolReachedU W) := by
  have input {b c : Builder} (k : ClassesKept b c) : InputClassesKept b c := fun j _ h => k j h
  let J := fun (q : Pool) (b : Builder) => (∀ o ∈ q.openings, OpeningReachedU W o b) ∧
    ∀ u ∈ q.units, UnitWords u (Reached b) ∨ PendingUnit q b u
  have grow {q q' : Pool} {b c : Builder} (h : J q b) (hb : ForestReady b) (g : RecordingGrowth b c)
      (k : ClassesKept b c) (units : q'.units = q.units) (openings : q'.openings = q.openings)
      (gives : ∀ r ∈ q.gives, r ∈ q'.gives) : J q' c :=
    ⟨fun o ho => (h.1 o (openings ▸ ho)).grow @hW hb g (input k),
      fun u hu => (h.2 u (units ▸ hu)).imp (·.grow hb g k) (·.grow hb g k gives)⟩
  have fieldStep {q : Pool} {f : Build Pool} {b : Builder} (hb : ForestReady b) (h : J q b) (a : ClassAction f)
      (fields : Fields q f) : Classes b f J :=
    (Classes.action hb a fields.run).post fun _ _ g k ⟨u,o,gv⟩ => grow h hb g k u o gv
  have same {α : Type} {f : Build α} {q : Pool} {b : Builder} (hb : ForestReady b) (h : J q b)
      (c : Classes b f fun _ _ => True) : Classes b f fun _ c => J q c :=
    c.post fun _ _ g k _ => grow h hb g k rfl rfl fun _ => id
  unfold Pool.close
  refine Classes.bind hs (hints_classes hs _) fun _ b₁ h₁ g₁ k₁ _ => ?_
  refine Classes.bind h₁ (hints_classes h₁ _) fun _ b₂ h₂ g₂ k₂ _ => ?_
  refine Classes.bind h₂ (option_classes h₂ _) fun ⟨units,frees,sinks⟩ b₃ h₃ g₃ k₃ _ => ?_
  have hp₃ := ((hp.grow @hW hs g₁ (input k₁)).grow @hW h₁ g₂ (input k₂)).grow @hW h₂ g₃ (input k₃)
  refine Classes.bind h₃ (Classes.fold J h₃ ⟨hp₃.1,fun u hu => .inl (hp₃.2 u hu)⟩ fun n _ q b hb hq =>
    (Pool.unit_classes hb n).post fun q' c g k ⟨u,units,openings,gives,pending⟩ =>
      ⟨fun o ho => (hq.1 o (openings ▸ ho)).grow @hW hb g (input k),fun u' hu' => by
        rw [units,Array.mem_push] at hu'
        rcases hu' with hu' | rfl
        · exact (hq.2 u' hu').imp (·.grow hb g k) (·.grow hb g k gives)
        · exact .inr pending⟩) fun q₁ b₄ h₄ _ _ hq₁ => ?_
  refine Classes.bind h₄ (Classes.fold J h₄ hq₁ fun n _ q b hb hq => fieldStep hb hq
    (ClassAction.quiet (Pool.free_ports _ _) (Pins.Pool.free_quiet _ _)) (by
      unfold Pool.free
      exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
        (BuildReturns.any _).bind fun _ _ => give_fields _ _)) fun q₂ b₅ h₅ _ _ hq₂ => ?_
  refine Classes.bind h₅ (Classes.fold J h₅ hq₂ fun n _ q b hb hq => fieldStep hb hq
    (ClassAction.quiet (Pool.sink_ports _ _) (Pins.Pool.sink_quiet _ _)) (by
      unfold Pool.sink
      exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
        ⟨fun run => let ⟨u,o,e⟩ := (take_fields _ _).run run; ⟨u,o,fun _ h => e ▸ h⟩⟩))
    fun q b₆ h₆ _ _ hq => ?_
  refine Classes.bind h₆ (same h₆ hq (hints_classes h₆ _)) fun _ b₇ h₇ _ _ hq₇ => ?_
  refine Classes.bind h₇ (same h₇ hq₇ (hints_classes h₇ _)) fun _ b₈ h₈ _ _ hq₈ => ?_
  refine Classes.bind h₈ (same h₈ hq₈ ((option_classes h₈ _).post fun _ _ _ _ _ => trivial))
    fun dest b₉ h₉ _ _ hq₉ => ?_
  refine Classes.bind h₉ (shuffle_classes h₉ _ _) fun out b₁₀ h₁₀ g₁₀ k₁₀ ⟨covered,sources⟩ => ?_
  have hq₁₀ : PoolReachedU W q b₁₀ := by
    refine ⟨fun o ho => (hq₉.1 o ho).grow @hW h₉ g₁₀ (input k₁₀),fun u hu => ?_⟩
    rcases hq₉.2 u hu with ready | pending
    · exact ready.grow h₉ g₁₀ k₁₀
    obtain ⟨children,index,level,d3,member⟩ := pending.grow h₉ g₁₀ k₁₀ (fun _ => id)
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp member
    have cover := sources r hr #v[d3,u.index,u.level] (.inr eq)
    exact ⟨children,covered_reached h₁₀ index (cover _ (by simp)),covered_reached h₁₀ level (cover _ (by simp))⟩
  refine Classes.bind h₁₀ (Classes.loop h₁₀ fun z hz b hb g => ?_) fun _ _ _ g₁₁ k₁₁ _ =>
    Classes.pure (hq₁₀.grow @hW h₁₀ g₁₁ (input k₁₁))
  obtain ⟨a,c,eq,cover⟩ := covered z.1 (List.of_mem_zip hz).1
  obtain ⟨⟨_,_⟩,take⟩ := z
  cases eq
  have now (j) (hj : j ∈ a.toList ++ c.toList) : CoveredClass b j := (cover j hj).grow h₁₀ g
  refine Classes.bind hb (assert_classes hb take.1 fun j hj => now j (List.mem_append_left _ hj))
    fun _ b' hb' g' _ _ => ?_
  exact Classes.bind hb' (assert_classes hb' take.2 fun j hj =>
    (now j (List.mem_append_right _ hj)).grow hb g') fun _ _ _ _ _ _ => Classes.pure trivial

end VerifierCircuit.Proof
