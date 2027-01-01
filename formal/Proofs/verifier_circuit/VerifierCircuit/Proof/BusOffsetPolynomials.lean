module

public import VerifierCircuit.Proof.WalkOffsetRounds
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Add a fact about every successful result to the replay postcondition. -/
theorem ReplayFor.withResult {I : Builder → Prop} {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
      {Q : α → Prop}
    (h : ReplayFor I s f P) (q : BuildReturns f Q) : ReplayFor I s f (fun a b => P a b ∧ Q a) := by
  obtain ⟨a,b,raw,hb,sb,hp⟩ := h
  exact ⟨a,b,raw,hb,sb,hp,q.run raw⟩

theorem Replay.withResult {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} {Q : α → Prop}
    (h : Replay s f P) (q : BuildReturns f Q) : Replay s f (fun a b => P a b ∧ Q a) :=
  ReplayFor.withResult (I := Allocated) h q

theorem Stage.withResult {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α → Builder → Prop} {Q : α → Prop}
    (h : Stage s t f P) (q : WalkReturns f Q) : Stage s t f (fun a b => P a b ∧ Q a) := by
  obtain ⟨⟨a,u⟩,b,raw,hb,sb,hu,hp⟩ := h
  exact ⟨(a,u),b,raw,hb,sb,hu,hp,q.run raw⟩

theorem product_zero_offsets (xs : List Val) (ne : xs≠[]) (hs : ZeroOffsets xs) :
    BuildReturns (product xs) (fun v => v.offset=0) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    apply (mul_offset_zero (.constant 1) x (.inr (hs x (by simp)))).bind
    intro a ha
    exact BuildReturns.fold ha (fun y _ z hz => mul_offset_zero z y (.inl hz))

private theorem pairsOffsets (r : Val) (xs : List Val) (hs : ZeroOffsets xs) :
    BuildReturns (foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs) ZeroOffsets := by
  match xs with
  | [] => exact BuildReturns.pure (by simp [ZeroOffsets])
  | [a] => exact ⟨fun raw => by simp [foldPairs, Option.failure_eq_none] at raw⟩
  | a::b::xs =>
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    simp only [foldPairs,bind_assoc]
    apply (add_zero_offsets a b ha hb).bind
    intro v hv
    apply (mul_offset_zero r v (.inr hv)).bind
    intro ar har
    apply (add_zero_offsets a ar ha har).bind
    intro c hc
    apply (pairsOffsets r xs (fun x hx => hs x (by simp [hx]))).bind
    intro tail ht
    exact BuildReturns.pure (by simpa [ZeroOffsets,hc] using ht)

theorem multilinear_zero_offsets (xs pt : List Val) (hs : ZeroOffsets xs) :
    BuildReturns (multilinearEval xs pt) (fun v => v.offset=0) := by
  unfold multilinearEval
  apply BuildReturns.skip; intro _
  apply (BuildReturns.fold hs (fun r _ vs hv => pairsOffsets r vs hv)).bind
  intro ys hy
  cases ys with
  | nil => exact ⟨fun raw => by cases raw⟩
  | cons y ys => exact ⟨fun raw => by cases raw; exact hy y (by simp)⟩

end VerifierCircuit.Proof
