module

public import VerifierCircuit.Proof.FinishUReadyOrder
public import VerifierCircuit.Proof.SizesUStack
import Batteries.Control.Lemmas

/-! # Readiness of the stacking of a class

The stacking that the layout of a class derives from bounded one-hots of its sizes keeps the builder ready for the
finisher and is bounded (`StackingBound`), for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Source Kappa Order Block Total)

/-- Each block that a run of `next` over the columns hands out is a block of its start list. -/
private theorem mapM_next (sources : List (Option Source)) :
    ∀ (blocks : List Block) columns rest,
      (sources.mapM fun (source : Option Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block)).run blocks = some (columns, rest) →
      ∀ column ∈ columns, ∀ block ∈ column, block ∈ blocks := by
  induction sources with
  | nil =>
    intro blocks columns rest run
    cases run
    simp
  | cons source sources ih =>
    intro blocks columns rest run
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    have head : (∀ block ∈ column, block ∈ blocks) ∧ ∀ block ∈ mid, block ∈ blocks := by
      cases source with
      | none =>
        cases first
        simp
      | some _ =>
        cases blocks with
        | nil =>
          simp [Option.mapM, StateT.run_failure, Option.failure_eq_none] at first
        | cons b bs =>
          cases first
          exact ⟨by simp, fun _ h => List.mem_cons_of_mem _ h⟩
    have tail := ih mid columns' rest' others
    intro c hc block hb
    rcases List.mem_cons.mp hc with rfl | hc
    · exact head.1 _ hb
    · exact head.2 _ (tail c hc block hb)

/-- The stacking of bounded one-hots of the memory log and the table heights keeps the builder ready and is bounded. -/
theorem Stacking.new_ready {memory : OneHot} {heights : List OneHot} {s : Builder} (hm : OneHotBound memory s)
    (hh : ∀ o ∈ heights, OneHotBound o s) (l : Layout) :
    ReadyStep s (Universal.Stacking.new memory heights l) StackingBound := by
  unfold Universal.Stacking.new
  dsimp only
  apply (guard_ready _ s).bind; intro _ _ _ z₀ _
  apply (Order.new_ready (hm.grow z₀) (fun o m => (hh o m).grow z₀) _).bind; intro order t ht z hob
  let LaidOut := fun (r : List Block × Total × List Block × Total × List Block) (b : Builder) =>
    (∀ block ∈ r.1, ValBound block.power b) ∧ ValBound r.2.1.power b ∧ (∀ block ∈ r.2.2.1, ValBound block.power b) ∧
      ValBound r.2.2.2.1.power b ∧ ∀ block ∈ r.2.2.2.2, ValBound block.power b
  apply StateStep.bind (show StateReady OrderBound t order _ LaidOut from ?_)
  · rintro ⟨⟨stacked, stackTotal, push, busTotal, count⟩, order'⟩ u _ z₁ ⟨hob', hs, hst, hp, hbt, hc⟩
    apply (logSize_ready hst _).bind; intro ⟨stack, bits⟩ _ _ z₂ ⟨hstack, hbits⟩
    apply (lanes_ready hstack hbits _).bind; intro lanes _ _ z₃ hlanes
    apply (logSize_ready (valBound_grow hbt (by omega)) _).bind; intro ⟨depth, _⟩ _ _ z₄ ⟨hdepth, _⟩
    apply (readyOption (P := fun c _ => _ = some c) _ _ fun _ e => e).bind; intro byColumn _ _ z₅ hbyColumn
    have fromStack : ∀ column ∈ byColumn, ∀ block ∈ column, block ∈ stacked := by
      obtain ⟨⟨columns', rest⟩, run, e⟩ := Option.map_eq_some_iff.mp hbyColumn
      cases e
      exact mapM_next _ _ _ _ run
    apply (readyOption (P := fun q _ => byColumn[LeanVM.Protocol.Verifier.qkeccak]?.join = some q) _ _ fun _ e =>
                                                                                                            e).bind
    intro qkeccak b₆ _ z₆ hqk
    have qkeccakBound : ValBound qkeccak.power b₆ := by
      cases found : byColumn[LeanVM.Protocol.Verifier.qkeccak]? with
      | none => simp [found] at hqk
      | some column =>
        have e : column = some qkeccak := by simpa [found] using hqk
        subst e
        exact valBound_grow (hs _ (fromStack _ (List.mem_of_getElem? found) _ rfl)) (by omega)
    apply (readyOption (P := fun h _ => heights[LeanVM.Protocol.Verifier.opKeccak]? = some h) _ _ fun _ e => e).bind
    intro height _ _ z₇ hheight
    have heightBound := (hh height (List.mem_of_getElem? hheight)).grow (z₀.trans (z.trans (z₁.trans (z₂.trans
      (z₃.trans (z₄.trans (z₅.trans (z₆.trans z₇))))))))
    apply (StateStep.mapList _ (P := fun (column : Option Block) b => ∀ block ∈ column, ValBound block.power b)
      (fun h z block hb => valBound_grow (h block hb) z) fun y hy c z' => ?_).bind
    · intro columns _ _ z₈ hcolumns
      refine .pure ⟨hstack.grow (by omega), hlanes.grow (by omega), hdepth.grow (by omega),
        fun source kappa e => (hob'.grow (by omega)).1 source kappa e, hcolumns, fun side hside block hb => ?_⟩
      simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hside
      rcases hside with rfl | rfl
      · exact valBound_grow (hp block hb) (by omega)
      · exact valBound_grow (hc block hb) (by omega)
    split
    · rename_i block e
      have mem : some block ∈ byColumn := e ▸ List.zipIdx_map_fst 0 byColumn ▸ List.mem_map_of_mem hy
      exact .pure fun b hb => by
        cases Option.mem_def.mp hb
        exact valBound_grow (hs _ (fromStack _ mem _ rfl)) (by omega)
    · cases LeanVM.Protocol.Verifier.keccakSlot y.2 with
      | none => exact .pure fun b hb => by cases hb
      | some slot =>
        simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
        apply (OneHot.select_ready (heightBound.grow z') fun v hv => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact constant_bound _ _).bind
        intro sel _ _ z₉ hsel
        apply (readyMul _ _ (valBound_grow qkeccakBound (by omega)) hsel).bind; intro power _ _ _ hpower
        exact .pure fun b hb => by cases Option.mem_def.mp hb; exact hpower
  · apply (Order.layOut_ready _ hob).bind; intro ⟨a, ta⟩ y₁ u₁ z₁ hy₁ ⟨ha, hta⟩
    apply (Order.layOut_ready _ hy₁).bind; intro ⟨b, tb⟩ y₂ u₂ z₂ hy₂ ⟨hb, htb⟩
    apply (Order.layOut_ready _ hy₂).bind; intro ⟨c, tc⟩ y₃ u₃ z₃ hy₃ ⟨hc, _⟩
    exact .pure hy₃ ⟨fun x m => valBound_grow (ha x m) (by omega), valBound_grow hta (by omega),
      fun x m => valBound_grow (hb x m) z₃, valBound_grow htb z₃, hc⟩

end VerifierCircuit.Proof
