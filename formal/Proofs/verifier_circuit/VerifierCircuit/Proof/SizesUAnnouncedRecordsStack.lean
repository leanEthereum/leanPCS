module

public import VerifierCircuit.Proof.SizesUAnnouncedRecordsOrder
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsLog
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsOneHot
public import VerifierCircuit.Proof.SizesUStackReplay
import VerifierCircuit.Proof.SizesUClass
import Mathlib.Data.List.ReduceOption

/-! # Records of the stacking for any hints

From an allocated builder with any hints, `Stacking.new` records its run at one-hots of the memory log and the table
heights that fit, where the stack of the class fits the stack log of the range (`stacking_records`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

private theorem records_some {α β : Type} {s : Builder} {o : Option β} {x : β} {f : β → Build α}
    {P : α → Builder → Prop} (hx : o = some x) (h : Records s (f x) P) : Records s (liftM o >>= f) P := by
  subst hx
  exact h

private theorem records_mapM_true {α β : Type} (f : β → Build α) :
    ∀ (xs : List β) {s : Builder}, Allocated s →
      (∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Records t (f x) fun _ _ => True) →
      Records s (xs.mapM f) fun _ _ => True
  | [], _, hs, _ => Records.pure hs trivial
  | x :: xs, s, hs, step => by
    rw [List.mapM_cons]
    exact (step x (by simp) s hs le_rfl).bind fun _ t ht st _ =>
      (records_mapM_true f xs ht fun x' hx' u hu tu => step x' (by simp [hx']) u hu (st.trans tu)).bind
        fun _ u hu _ _ => Records.pure hu trivial

private theorem KappaFits.grow {s t : Builder} {kappa : Universal.Kappa} (h : KappaFits s kappa) (hs : Allocated s)
    (ht : Allocated t) (g : s.values.size ≤ t.values.size) : KappaFits t kappa :=
  ⟨h.1.grow hs ht g, h.2⟩

/-- `Stacking.new` records its run from an allocated builder with any hints. -/
theorem stacking_records {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s)
    (heightCount : LeanVM.Protocol.Verifier.tables.length ≤ heights.length)
    (memoryFits : SizeFits s memory) (heightsFit : ∀ o ∈ heights, SizeFits s o)
    (fits : stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤ 2 ^ l.stackLog) :
    Records s (Universal.Stacking.new memory heights l) (fun st t => StackingBound st t ∧
      LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧ st.stack.high ≤ l.stackLog ∧ st.stack.entries ≠ []) := by
  have lt := pushTotal_lt l.logBytecode memory.value (heights.map (·.value))
  have pushPositive : 1 ≤ pushTotal l.logBytecode memory.value (heights.map (·.value)) := by
    rw [pushTotal_value]
    simp only [Nat.add_assoc]
    exact Nat.le_add_right _ _
  have capacity : 2 ^ l.stackLog ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack := Nat.pow_le_pow_right (by omega) window.2
  have capped (high : Nat) : log2Ceil (min high (2 ^ l.stackLog)) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr (Nat.min_le_right _ _)
  have runs : Records s (Universal.Stacking.new memory heights l) (fun st _ =>
      LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧ st.stack.high ≤ l.stackLog ∧ st.stack.entries ≠ []) := by
    unfold Universal.Stacking.new
    dsimp only
    refine Records.guard (push_eq_pull _ push pull) ?_
    have inside := sources_inside l.logBytecode
    refine (order_new_records hs hm hh memoryFits heightsFit _ fun source mem big => by
        have := inside source (List.contains_iff_mem.mp (Std.TreeSet.mem_ofList.mp mem))
        omega).records.bind fun order t₁ ht₁ st₁ ⟨hob₁, ⟨contains₁, _⟩, values₁⟩ => ?_
    have inOrder : ∀ k ∈ (Universal.columnKappaSources l.logBytecode).reduceOption ++
        Universal.blockKappaSources l.logBytecode, k ∈ order.kappas :=
      fun k hk => contains₁ k (Std.TreeSet.mem_ofList.mpr (List.contains_iff_mem.mpr hk))
    simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
    refine (layOut_records ht₁ _ hob₁ (fun src k e => (values₁ src k e).2)
      fun k hk => inOrder k (List.mem_append_left _ hk)).records.bind
      fun r₁ t₂ ht₂ st₂ ⟨kappas₂, hob₂, map₂, bounds₂, power₂, ⟨sizes₂, found₂, low₂, value₂, _⟩, lowV₂, valueH₂,
        const₂⟩ => ?_
    refine (layOut_records ht₂ _ hob₂ (fun src k e => ((values₁ src k (kappas₂ ▸ e)).2).grow ht₁ ht₂ st₂)
      fun k hk => by
        rw [kappas₂]
        simp only [List.splitAt_eq] at hk
        exact inOrder k (List.mem_append_right _ (List.mem_of_mem_take hk))).records.bind
      fun r₂ t₃ ht₃ st₃ ⟨kappas₃, hob₃, _, _, power₃, ⟨sizes₃, found₃, _, value₃, _⟩, lowV₃, valueH₃, const₃⟩ => ?_
    refine (layOut_records ht₃ _ hob₃ (fun src k e =>
        ((values₁ src k (kappas₂ ▸ kappas₃ ▸ e)).2).grow ht₁ ht₃ (st₂.trans st₃))
      fun k hk => by
        rw [kappas₃, kappas₂]
        simp only [List.splitAt_eq] at hk
        exact inOrder k (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_drop hk)))).records.bind
      fun r₃ t₄ ht₄ st₄ _ => ?_
    have stackValue : r₁.1.2.value = stackTotal l.logBytecode memory.value (heights.map (·.value)) :=
      value₂.trans (total_value (fun a b c => (values₁ a b c).1) found₂)
    have stacked : (2 + LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits) ∈
        (Universal.columnKappaSources l.logBytecode).reduceOption :=
      List.reduceOption_mem_iff.mpr (List.mem_of_getElem? (qkeccak_source _))
    have lowPositive : 1 ≤ r₁.1.2.low := low₂ ▸ one_le_sum _ fun e => by
      subst e
      cases List.forall₂_nil_right_iff.mp found₂ ▸ stacked
    have stackCap : stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤
        min r₁.1.2.high (2 ^ l.stackLog) := le_min (stackValue ▸ valueH₂) fits
    refine (logSize_records ht₄ (total := ⟨r₁.1.2.power, r₁.1.2.value, r₁.1.2.low, min r₁.1.2.high (2 ^ l.stackLog)⟩)
      (valBound_grow power₂ (st₃.trans st₄)) LeanVM.Parameters.Whir.minLogStack _
      (fun none => (const₂ none).trans (by rw [stackValue])) stackValue (stackValue ▸ lowV₂)
      (by have := stackValue ▸ lowV₂; omega)
      (stackCap.trans (((log2Ceil_le _ _).mp le_rfl).trans (Nat.pow_le_pow_right (by omega)
        (le_max_right _ _))))).bind fun ⟨stack, bits⟩ t₅ ht₅ st₅ ⟨hstack, hbits, stackLow, _, stackHigh, bitsLength,
        stackFull⟩ => ?_
    refine (lanes_records ht₅ ⟨r₁.1.2.power, r₁.1.2.value, r₁.1.2.low, min r₁.1.2.high (2 ^ l.stackLog)⟩ hstack hbits
      _ stackValue (stackValue ▸ lowV₂) stackCap lowPositive ((Nat.min_le_right _ _).trans capacity) stackHigh.le
      (stackLow ▸ le_max_left _ _) stackFull).bind fun lanes t₆ ht₆ st₆ _ => ?_
    have pushSum : ((List.splitAt (4 + l.push.length) (Universal.blockKappaSources l.logBytecode)).1.map
        fun k => 2 ^ kappaValue memory.value (heights.map (·.value)) k).sum =
        pushTotal l.logBytecode memory.value (heights.map (·.value)) := by
      rw [List.splitAt_eq, push]
      rfl
    have pushValue : r₂.1.2.value = pushTotal l.logBytecode memory.value (heights.map (·.value)) :=
      value₃.trans ((total_value (fun source kappa e => (values₁ source kappa (kappas₂ ▸ e)).1) found₃).trans pushSum)
    have pushCap : pushTotal l.logBytecode memory.value (heights.map (·.value)) ≤ min r₂.1.2.high (2 ^ l.stackLog) :=
      le_min (pushValue ▸ valueH₃) (lt.le.trans fits)
    refine (logSize_records ht₆ (total := ⟨r₂.1.2.power, r₂.1.2.value, r₂.1.2.low, min r₂.1.2.high (2 ^ l.stackLog)⟩)
      (valBound_grow power₃ (st₄.trans (st₅.trans st₆))) 0 _ (fun none => (const₃ none).trans (by rw [pushValue]))
      pushValue (pushValue ▸ lowV₃) pushPositive
      (pushCap.trans (((log2Ceil_le _ _).mp le_rfl).trans (Nat.pow_le_pow_right (by omega)
        (le_max_right _ _))))).bind fun _ t₇ ht₇ st₇ _ => ?_
    obtain ⟨columns, rest, run₈, placed⟩ := next_run (Universal.columnKappaSources l.logBytecode) r₁.1.1
      (by rw [← map₂, List.length_map])
    refine records_some (x := columns) (congrArg (Option.map Prod.fst) run₈) ?_
    obtain ⟨qkeccak, qkeccakMem, qkeccakAt⟩ := placed LeanVM.Protocol.Verifier.qkeccak _ (qkeccak_source _)
    refine records_some (x := qkeccak) (by rw [qkeccakAt]; rfl) ?_
    have heightAt : LeanVM.Protocol.Verifier.opKeccak < heights.length := (by decide :
                                                                               LeanVM.Protocol.Verifier.opKeccak <
                                                                                   6).trans_le
      ((by decide : 6 = LeanVM.Protocol.Verifier.tables.length) ▸ heightCount)
    refine records_some (List.getElem?_eq_getElem heightAt) ?_
    have grown : s.values.size ≤ t₇.values.size := by omega
    have heightBound : OneHotBound heights[LeanVM.Protocol.Verifier.opKeccak] t₇ :=
      (hh _ (List.getElem_mem heightAt)).grow grown
    have heightFull : 0 < heights[LeanVM.Protocol.Verifier.opKeccak].entries.length :=
      List.length_pos_of_ne_nil (heightsFit _ (List.getElem_mem heightAt)).1
    have qkeccakBound : ValBound qkeccak.power t₇ := valBound_grow (bounds₂ _ qkeccakMem) (by omega)
    refine (records_mapM_true _ _ ht₇ fun x _ u hu su => ?_).bind fun _ v hv _ _ =>
      Records.pure hv ⟨stackLow ▸ le_max_left _ _, ?_, stackFull⟩
    · split
      · exact Records.pure hu trivial
      · cases LeanVM.Protocol.Verifier.keccakSlot x.2 with
        | none => exact Records.pure hu trivial
        | some slot =>
          simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
          refine (oneHot_select_replay hu _ _ (heightBound.grow su) (fun c hc => ?_) ?_ ?_).records.bind
            fun select u₁ hu₁ su₁ hselect => ?_
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
            exact constant_bound _ u
          · simp only [List.length_map, List.length_range', OneHot.high]
            omega
          · refine List.ne_nil_of_length_pos ?_
            simp only [List.length_map, List.length_range', OneHot.high]
            omega
          exact (mul_replay hu₁ _ _ (valBound_grow qkeccakBound (su.trans su₁)) hselect).records.bind
            fun _ u₂ hu₂ _ _ => Records.pure hu₂ trivial
    · exact stackHigh.trans_le (bitsLength.trans_le (Nat.max_le.mpr ⟨window.1, capped _⟩))
  exact (runs.checked (stacking_checked hs window push hm hh)).imp fun _ _ _ _ ⟨⟨a, b, c⟩, d⟩ => ⟨d, a, b, c⟩

end VerifierCircuit.Proof
