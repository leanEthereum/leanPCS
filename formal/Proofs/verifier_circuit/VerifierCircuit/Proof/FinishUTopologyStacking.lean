module

public import VerifierCircuit.Proof.FinishUTopologyOrder
import Batteries.Control.Lemmas

/-! # Topology of the stacking

The sizes that the stacking derives from like one-hots are like: the log sizes and the lanes (`logSize_topology`,
`lanes_topology`), and the whole stacking with its kappas, its column blocks and its bus blocks
(`stackingNew_topology`). The bits of a total below `2^64 - 1` are the same at each hint, so the stack log of the
layout must be below 64.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

private theorem total_parts {a b : Total} (h : Erase.total a = Erase.total b) :
    a.power = b.power ∧ a.low = b.low ∧ a.high = b.high := by
  obtain ⟨p, v, l, hi⟩ := a
  obtain ⟨p', v', l', hi'⟩ := b
  simp only [Erase.total, Total.mk.injEq] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The log size of like totals records the same cells. The one-hots agree up to their values and the bits are the
same, where the largest log size is below 64. -/
theorem logSize_topology {t t' : Total} (h : Erase.total t = Erase.total t') (floor : Nat)
    (small : max floor (log2Ceil t.high) < 64) :
    SameRuns (logSize t floor) (logSize t' floor) (fun a b => Erase.oneHot a.1 = Erase.oneHot b.1 ∧ a.2 = b.2) := by
  obtain ⟨hp, hl, hh⟩ := total_parts h
  unfold logSize
  rw [← hp, ← hl, ← hh]
  apply SameRuns.bind (mul_topology _ _).sameRuns; rintro p _ rfl
  apply SameRuns.bind (exponentBits_topology _ _ _ _ _ small); rintro bits _ rfl
  apply SameRuns.bind (Mirrors.foldEq _ _ fun k x => ?_).sameRuns
  · rintro ⟨below, _⟩ _ rfl
    dsimp only
    apply SameRuns.bind (fixed_option _).sameRuns; rintro first _ rfl
    apply SameRuns.bind (Mirrors.mapListEq _ fun _ => add_topology _ _).sameRuns; rintro entries _ rfl
    apply SameRuns.pure; exact ⟨rfl, rfl⟩
  · obtain ⟨below, product⟩ := x
    exact (fixed_option _).bindEq fun _ => (add_topology _ _).bindEq fun _ => (mul_topology _ _).bindEq fun _ =>
      .pure rfl

theorem lanes_erase (stack : OneHot) (bits : List Val) (total : Total) :
    Universal.lanes (Erase.oneHot stack) bits total = Universal.lanes stack bits total := rfl

/-- The lanes of like stack logs and totals record the same cells and agree up to their values. -/
theorem lanes_topology {stack stack' : OneHot} (hs : Erase.oneHot stack = Erase.oneHot stack') (bits : List Val)
    {t t' : Total} (ht : Erase.total t = Erase.total t') :
    SameRuns (Universal.lanes stack bits t) (Universal.lanes stack' bits t')
      (fun a b => Erase.oneHot a = Erase.oneHot b) := by
  obtain ⟨-, hl, hh⟩ := total_parts ht
  rw [← lanes_erase stack', ← hs, lanes_erase]
  unfold Universal.lanes
  rw [← hl, ← hh]
  apply SameRuns.bind (fixed_option _).sameRuns; rintro least _ rfl
  apply SameRuns.bind (fixed_option _).sameRuns; rintro most _ rfl
  split
  · exact oneHotNew_topology _ _ _ _
  apply SameRuns.bind (Mirrors.mapListEq _ fun _ => (Mirrors.mapListEq _ fun _ => fixed_option _).bindEq fun _ =>
    select_topology _ _).sameRuns
  rintro digits _ rfl
  apply SameRuns.bind (kernel_topology digits).sameRuns; rintro entries _ rfl
  apply SameRuns.bind (Mirrors.guard _).sameRuns; rintro _ _ rfl
  apply SameRuns.pure; rfl

private theorem capped_like {a b : Total} (h : Erase.total a = Erase.total b) (cap : Nat) :
    Erase.total { a with high := min a.high cap } = Erase.total { b with high := min b.high cap } := by
  obtain ⟨hp, hl, hh⟩ := total_parts h
  simp only [Erase.total, hp, hl, hh]

private theorem capped_small {high : Nat} (floor stackLog : Nat) (hf : floor < 64) (hs : stackLog < 64)
    (capped : high ≤ 2 ^ stackLog) : max floor (log2Ceil high) < 64 := by
  have := (log2Ceil_le _ _).mpr capped
  omega

/-- The pops of the column blocks commute with erasing the indices. -/
private theorem pops_erase {next : StateT (List Block) Option Block}
    (spec : ∀ bs, next.run bs = match bs with | b :: rest => some (b, rest) | [] => none)
    (sources : List (Option Source)) (bs : List Block) :
    ((sources.mapM fun (source : Option Source) => source.mapM fun _ => next).run (bs.map Erase.block)) =
      ((sources.mapM fun (source : Option Source) => source.mapM fun _ => next).run bs).map
        fun p => (p.1.map (Option.map Erase.block), p.2.map Erase.block) := by
  induction sources generalizing bs with
  | nil => rfl
  | cons source rest ih =>
    simp only [List.mapM_cons, StateT.run_bind]
    cases source with
    | none =>
      simp only [Option.mapM_none, StateT.run_pure, pure_bind, ih]
      cases (List.mapM (fun (source : Option Source) => Option.mapM (fun _ => next) source) rest).run bs <;> rfl
    | some _ =>
      simp only [Option.mapM_some, StateT.run_map, spec]
      cases bs with
      | nil => rfl
      | cons b bs =>
        simp only [List.map_cons, Functor.map, Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
        cases (List.mapM (fun (source : Option Source) => Option.mapM (fun _ => next) source) rest).run bs <;> rfl

private theorem zipIdx_forall₂ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ (fun a b => R a.1 b.1 ∧ a.2 = b.2) (xs.zipIdx n) (ys.zipIdx n) := by
  induction rel generalizing n with
  | nil => exact .nil
  | cons r _ ih => exact .cons ⟨r, rfl⟩ (ih (n + 1))

/-- Stackings of like sizes are like. -/
theorem stackingNew_topology {memory memory' : OneHot} {heights heights' : List OneHot}
    (hm : Erase.oneHot memory = Erase.oneHot memory') (hh : heights.map Erase.oneHot = heights'.map Erase.oneHot)
    (l : LeanVM.Protocol.Verifier.Layout) (small : l.stackLog < 64) :
    SameRuns (Stacking.new memory heights l) (Stacking.new memory' heights' l) StackingLike := by
  unfold Stacking.new
  dsimp only
  apply SameRuns.bind (Mirrors.guard _).sameRuns; rintro _ _ rfl
  apply SameRuns.bind (orderNew_topology hm hh _); intro o o' ho
  apply SameRuns.bind (((layOut_topology _).bind fun a b ⟨hb, ht⟩ => (layOut_topology _).bind fun c d ⟨hc, hd⟩ =>
    (layOut_topology _).bind fun e f ⟨he, _⟩ =>
      StatePair.pure (R := fun (x y : List Block × Total × List Block × Total × List Block) =>
        x.1.map Erase.block = y.1.map Erase.block ∧ Erase.total x.2.1 = Erase.total y.2.1 ∧
        x.2.2.1.map Erase.block = y.2.2.1.map Erase.block ∧ Erase.total x.2.2.2.1 = Erase.total y.2.2.2.1 ∧
        x.2.2.2.2.map Erase.block = y.2.2.2.2.map Erase.block ∧ x.2.1.high ≤ 2 ^ l.stackLog ∧
        x.2.2.2.1.high ≤ 2 ^ l.stackLog)
        ⟨hb, capped_like ht _, hc, capped_like hd _, he, Nat.min_le_right _ _, Nat.min_le_right _ _⟩).run ho)
  rintro ⟨⟨stacked, stackTotal, push, busTotal, count⟩, o₂⟩ ⟨⟨stacked', stackTotal', push', busTotal', count'⟩, o₂'⟩
    ⟨⟨hStacked, hStack, hPush, hBus, hCount, stackCap, busCap⟩, ho₂⟩
  dsimp only
  apply SameRuns.bind
    (logSize_topology hStack _ (capped_small LeanVM.Parameters.Whir.minLogStack _ (by decide) small stackCap))
  rintro ⟨stack, bits⟩ ⟨stack', _⟩ ⟨hs, rfl⟩
  apply SameRuns.bind (lanes_topology hs bits hStack); intro lanes lanes' hl
  apply SameRuns.bind (logSize_topology hBus _ (capped_small 0 _ (by decide) small busCap))
  rintro ⟨depth, _⟩ ⟨depth', _⟩ ⟨hd, -⟩
  have spec : ∀ bs : List Block, (do
      let __x ← get
      match __x with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block).run bs =
      match bs with | b :: rest => some (b, rest) | [] => none := by
    intro bs; cases bs <;> simp
  apply SameRuns.bind (SameRuns.option (E := List.map (Option.map Erase.block)) ?_)
  · intro byColumn byColumn' hc
    apply SameRuns.bind (SameRuns.option (E := Erase.block) ?_)
    · intro q q' hq
      have qpower : q.power = q'.power := by have e := congrArg Block.power hq; exact e
      apply SameRuns.bind (SameRuns.option (E := Erase.oneHot) ?_)
      · intro height height' hh'
        apply SameRuns.bind (SameRuns.mapM (Q := fun a b => Option.map Erase.block a = Option.map Erase.block b) ?_
          (zipIdx_forall₂ (Erase.forall₂_of_map hc) 0))
        · intro cols cols' hcols
          apply SameRuns.pure
          refine ⟨ho₂.1, ?_⟩
          simp only at hs hd
          simp only [Erase.stacking, hs, hl, hd, Erase.map_of_forall₂ hcols]
          congr 1
          apply Vector.toList_inj.mp
          simp [hPush, hCount]
        · rintro ⟨b, j⟩ ⟨b', j'⟩ ⟨hb, rfl⟩
          cases b <;> cases b' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hb
          · dsimp only
            cases LeanVM.Protocol.Verifier.keccakSlot j with
            | none => simp only [Option.mapM_none]; apply SameRuns.pure; rfl
            | some slot =>
              simp only [Option.mapM_some, OneHot.select_like hh'.symm, OneHot.low_like hh'.symm,
                OneHot.high_like hh'.symm, qpower, map_eq_pure_bind, bind_assoc, pure_bind]
              apply SameRuns.bind (select_topology _ _).sameRuns; rintro x _ rfl
              apply SameRuns.bind (mul_topology _ _).sameRuns; rintro power _ rfl
              apply SameRuns.pure; rfl
          · apply SameRuns.pure; simp [hb]
      · rw [← List.getElem?_map, ← List.getElem?_map, hh]
    · have e := congrArg (fun xs => (xs[LeanVM.Protocol.Verifier.qkeccak]?).join) hc
      simp only [List.getElem?_map] at e
      cases h1 : byColumn[LeanVM.Protocol.Verifier.qkeccak]? <;> cases h2 :
          byColumn'[LeanVM.Protocol.Verifier.qkeccak]? <;>
        simp_all
  · simp only at hStacked
    have e1 := pops_erase spec (columnKappaSources l.logBytecode) stacked
    have e2 := pops_erase spec (columnKappaSources l.logBytecode) stacked'
    rw [hStacked, e2] at e1
    have e' := congrArg (Option.map Prod.fst) e1
    simp only [Option.map_map, Function.comp_def] at e'
    simp only [StateT.run', Functor.map, Option.map_map, Function.comp_def]
    exact e'.symm
end VerifierCircuit.Proof
