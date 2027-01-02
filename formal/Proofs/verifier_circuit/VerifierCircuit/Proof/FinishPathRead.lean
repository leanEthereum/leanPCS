module

import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.ComposeTopology

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A hint-reading walk preserves the raw builder, sponge and recorded front cells. -/
structure HintRead {α : Type} (f : Walk α) (P : α → Prop) : Prop where
  run {x y s t v} : (f.run x).run s = some ((v,y),t) → s = t ∧ SameTranscript x y ∧ P v

private theorem hint_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : HintRead (pure a) P :=
  ⟨fun run => by cases run; exact ⟨rfl,⟨rfl,rfl⟩,h⟩⟩

private theorem hint_fail {α : Type} (P : α → Prop) : HintRead failure P := by
  constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run

private theorem hint_bind {α β : Type} {f : Walk α} {g : α → Walk β} {P : α → Prop} {Q : β → Prop}
    (first : HintRead f P) (next : ∀ a, P a → HintRead (g a) Q) : HintRead (f >>= g) Q := by
  constructor; intro x z s t v run
  change (((f.run x).run s).bind _) = _ at run
  obtain ⟨⟨⟨a,y⟩,u⟩,ra,rb⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨rfl,xy,ok⟩ := first.run ra
  obtain ⟨rfl,yz,fin⟩ := (next a ok).run rb
  exact ⟨rfl,⟨xy.1.trans yz.1,xy.2.trans yz.2⟩,fin⟩

private theorem hint_for {α β : Type} {f : α → β → Walk (ForInStep β)} {P : β → Prop}
    (xs : List α) (a : β) (init : P a)
    (step : ∀ x a, P a → HintRead (f x a) (fun k => match k with | .yield b | .done b => P b)) :
    HintRead (forIn xs a f) P := by
  induction xs generalizing a with
  | nil => exact hint_pure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply hint_bind (step x a init); intro k h
    cases k with
    | done => exact hint_pure h
    | yield => exact ih _ h

private theorem hint_map {α β : Type} {f : α → Walk β} {P : β → Prop}
    (step : ∀ a, HintRead (f a) P) (xs : List α) :
    HintRead (xs.mapM f) (fun ys => xs.length = ys.length ∧ ∀ y ∈ ys, P y) := by
  induction xs with
  | nil => exact hint_pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply hint_bind (step x); intro a ok
    apply hint_bind ih; intro as has
    apply hint_pure; exact ⟨by simp [has.1],by simpa using And.intro ok has.2⟩

private theorem take_words_count (n : Nat) {data : Bytes} {ws : List K} {r : Bytes}
    (read : takeWords n data = some (ws,r)) : ws.length = n := by
  induction n generalizing data ws r with
  | zero => cases read; rfl
  | succ n ih =>
    change ((takeWord data).bind _) = _ at read
    obtain ⟨⟨w,d⟩,_,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨xs,t⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq; simp [ih rest]

private theorem take_row_count {n : Nat} {data : Bytes} {ws : List K} {r : Bytes}
    (read : takeRowBack n data = some (ws,r)) : ws.length = n := by
  obtain ⟨⟨d,b⟩,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨xs,t⟩,inner,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq; exact take_words_count _ inner

private theorem read_back (n : Nat) : HintRead (Transcript.read .back n) (fun _ => True) := by
  constructor; intro x y s t v run
  cases run; exact ⟨rfl,⟨rfl,rfl⟩,trivial⟩

theorem readPaths_hint (qs : List Nat) (height width : Nat) : HintRead (Merkle.readPaths qs height width)
    (fun ps => qs.length = ps.length ∧ ∀ p ∈ ps, p.leaf.length = width) := by
  simp only [Merkle.readPaths,Std.Legacy.Range.forIn_eq_forIn_range']
  apply hint_bind (hint_for _ _ (P := fun _ => True) trivial (fun _ _ _ => hint_pure trivial)); rintro ⟨is,len⟩ _
  apply hint_bind (read_back _); intro rest _
  apply hint_bind (hint_for _ _ (P := fun (a : Bytes × Array (Nat × List K)) =>
    ∀ c ∈ a.2, c.2.length = width) (by simp) ?_); rintro ⟨rest,rows⟩ good
  · cases h : Id.run (climbLevels (m := Id) LeanVM.Semantics.keccakF1600 height _ rest) with
    | none => exact hint_fail _
    | some r =>
      obtain ⟨levels,nodes,tail⟩ := r
      by_cases empty : tail.isEmpty = true
      · simp only [empty,guard_true,pure_bind]
        apply hint_map; intro q
        cases found : rows.toList.find? (fun x => x.1 == q) with
        | none => exact hint_fail _
        | some pair =>
          obtain ⟨i,ws⟩ := pair
          apply hint_pure
          exact good (i,ws) (by simpa using List.mem_of_find?_eq_some found)
      · constructor; intro _ _ _ _ _ run; simp [empty,Option.failure_eq_none] at run
  · rintro q ⟨rest,rows⟩ prev
    cases read : takeRowBack width rest with
    | none => constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run
    | some r =>
      obtain ⟨ws,t⟩ := r
      apply hint_pure
      intro c hc
      rcases Array.mem_push.mp hc with old | rfl
      · exact prev _ old
      · simp [take_row_count read]


/-- Reading and expanding the stock path hints leaves the builder unchanged. -/
theorem readPaths_builder {qs : List Nat} {height width : Nat} {t u : Transcript} {s b : Builder} {ps}
    (run : ((Merkle.readPaths qs height width).run t).run s = some ((ps,u),b)) : b = s := by
  obtain ⟨rfl,_⟩ := (readPaths_hint qs height width).run run
  rfl

theorem readPaths_transcript {qs : List Nat} {h w : Nat} {a b x y ps}
    (run : ((Merkle.readPaths qs h w).run x).run a = some ((ps,y),b)) : SameTranscript x y :=
  ((readPaths_hint qs h w).run run).2.1

end VerifierCircuit.Proof
