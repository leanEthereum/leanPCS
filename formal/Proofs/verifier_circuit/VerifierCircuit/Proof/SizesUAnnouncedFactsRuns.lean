module

public import VerifierCircuit.Proof.SizesUStackingFits
public import VerifierCircuit.Proof.FinishUReadyRuns
public import VerifierCircuit.Proof.WhirLevelUHints
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption
import VerifierCircuit.Proof.SizesULogReplay

/-! # The structural facts of each run of the stacking

Each run of `Stacking.new` has a stack one-hot and a depth one-hot with an entry. A kappa of a stacked column, or of a
push block, that fits the stack log lies below the largest value of the stack one-hot, or of the depth one-hot
(`stacking_new_runs`). Where the stack of the least one-hots fits the stack log, the lanes one-hot has its largest
value between one and `2^initialFold` (`lanes_high`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak committedLanes qkeccakSlotBits)
open LeanVM.Parameters.Whir (minLogStack maxLogStack initialFold)

attribute [local instance] lexOrd

private theorem columnSources_drop (b : Nat) :
    (columnKappaSources b).drop 5 = (columnKappaSources 0).drop 5 := by
  simp [columnKappaSources]

private theorem stacked_of_drop {b : Nat} {source : Source} (h : some source ∈ (columnKappaSources 0).drop 5) :
    source ∈ (columnKappaSources b).reduceOption :=
  List.reduceOption_mem_iff.mpr (List.mem_of_mem_drop (i := 5) (by rw [columnSources_drop]; exact h))

/-- Each table has a stacked column, whose source is the height of the table and an offset. -/
theorem table_column_source (b : Nat) {t : Nat} (ht : t < tables.length) :
    ∃ k, (2 + t, k) ∈ (columnKappaSources b).reduceOption := by
  have all : ((List.range tables.length).all fun t =>
      ((columnKappaSources 0).drop 5).any fun o => o.any (·.1 == 2 + t)) = true := by decide +kernel
  obtain ⟨o, ho, hany⟩ := List.any_eq_true.mp (List.all_eq_true.mp all t (List.mem_range.mpr ht))
  cases o with
  | none => simp at hany
  | some source =>
    simp only [Option.any_some, beq_iff_eq] at hany
    exact ⟨source.2, by rw [← hany]; exact stacked_of_drop ho⟩

/-- The column `q_keccak` is stacked, with the Keccak height and `qkeccakSlotBits` as its source. -/
theorem qkeccak_column_source (b : Nat) :
    (2 + opKeccak, qkeccakSlotBits) ∈ (columnKappaSources b).reduceOption := by
  have mem : ((columnKappaSources 0).drop 5).contains (some (2 + opKeccak, qkeccakSlotBits)) = true := by
    decide +kernel
  exact stacked_of_drop (List.contains_iff_mem.mp mem)

/-- Each table has a block on the push side of the bus. -/
theorem table_push_source (b : Nat) {t : Nat} (ht : t < tables.length) :
    (2 + t, 0) ∈ (blockKappaSources b).take (4 + (tables.map (·.flushes.push.length)).sum) := by
  have len : (tables.flatMap fun table => List.replicate table.flushes.push.length (2 + table.opcode, 0)).length =
      (tables.map (·.flushes.push.length)).sum := by decide
  have all : ((List.range tables.length).all fun t =>
      (tables.flatMap fun table => List.replicate table.flushes.push.length (2 + table.opcode, 0)).contains
        (2 + t, 0)) = true := by decide
  rw [← len, Nat.add_comm]
  simp only [blockKappaSources, List.cons_append, List.nil_append, List.append_assoc, List.take_succ_cons,
    List.take_left]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.contains_iff_mem.mp (List.all_eq_true.mp all t (List.mem_range.mpr ht))))))

private theorem liftReturns {α : Type} (o : Option α) : BuildReturns (liftM o : Build α) (fun a => o = some a) :=
  ⟨fun run => liftM_run run⟩

/-- The lanes one-hot of a total between one and `2^maxLogStack` has its largest value between one and
`2^initialFold`. -/
theorem lanes_high (stack : OneHot) (bits : List Val) (total : Total) (positive : 1 ≤ total.low)
    (order : total.low ≤ total.high) (cap : total.high ≤ 2 ^ maxLogStack) :
    BuildReturns (Universal.lanes stack bits total) (fun o => 0 < o.high ∧ o.high ≤ 2 ^ initialFold) := by
  unfold Universal.lanes
  dsimp only
  refine (liftReturns _).bind fun least hleast => (liftReturns _).bind fun most hmost => ?_
  obtain ⟨⟨x, hx, hxT⟩, y, hy, hyT⟩ := lanes_between total.low total.high total.low le_rfl order cap
  have ordered : least ≤ most :=
    ((List.min?_eq_some_iff.mp hleast).2 x hx).trans (hxT.trans (hyT.trans ((List.max?_eq_some_iff.mp hmost).2 y hy)))
  have leastPos : 1 ≤ least := by
    have mem := (List.min?_eq_some_iff.mp hleast).1
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨_, -, rfl⟩ | rfl
    · exact lanes_pos _ (by omega)
    · exact lanes_pos _ positive
  have mostTop : most ≤ 2 ^ initialFold := by
    have mem := (List.max?_eq_some_iff.mp hmost).1
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨_, _, rfl⟩ | rfl <;> exact lanes_le _
  split
  · rename_i same
    subst same
    refine (OneHot.new_top _ _ _).imp fun o h => ?_
    omega
  refine BuildReturns.skip _ fun _ => BuildReturns.bind ⟨fun run => eqKernel_size _ run⟩ fun entries _ => ?_
  refine (guardReturns _).bind fun _ ⟨one, fits⟩ => BuildReturns.pure ?_
  simp only [OneHot.high, List.length_take, List.length_drop]
  omega

/-- The one-hots that `layOut` totals, found in the kappas of an order. -/
private abbrev Found (order : Order) (sources : List Source) (sizes : List OneHot) : Prop :=
  List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) sources sizes

/-- A kappa of a table height that fits `S` lies below the log of the capped total of the one-hots of its list. -/
private theorem table_kappa_le {memory : OneHot} {heights : List OneHot} {order : Order}
    (shape : ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa →
      KappaShape memory heights source kappa.oneHot)
    {sources : List Source} {sizes : List OneHot} (found : Found order sources sizes) {t k : Nat}
    (mem : (2 + t, k) ∈ sources) {o : OneHot} (ho : heights[t]? = some o) (entries : o.entries ≠ []) {S : Nat}
    (fits : o.high + k ≤ S) : o.high + k ≤ log2Ceil (min (sizes.map fun o => 2 ^ o.high).sum (2 ^ S)) := by
  obtain ⟨o', mem', ho'⟩ := forall₂_mem found.flip mem
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp ho'
  have kshape := shape _ kappa hk
  simp only [KappaShape, show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega, ↓reduceIte,
    show 2 + t - 2 = t by omega, ho, Option.some.injEq, exists_eq_left'] at kshape
  have high : kappa.oneHot.high = o.high + k := by
    rw [kshape]
    have := List.length_pos_iff.mpr entries
    simp only [OneHot.high]
    omega
  rw [← high] at fits ⊢
  exact le_log2Ceil (le_min (List.le_sum_of_mem (List.mem_map_of_mem mem'))
    (Nat.pow_le_pow_right (by decide) fits))

private theorem logSize_entries (total : Total) (floor : Nat) :
    BuildReturns (logSize total floor) (fun p => p.1.entries ≠ []) := by
  unfold logSize
  repeat (first | exact BuildReturns.pure (by simp) | refine BuildReturns.skip _ fun _ => ?_)

/-- The structural facts of each run of `Stacking.new`. The stack one-hot and the depth one-hot have an entry. A
stacked column, or a push block, of a table whose kappa fits the stack log lies below the largest value of the stack
one-hot, or of the depth one-hot. Where the one-hots have entries and the stack of the least one-hots fits the stack
log, the lanes one-hot has its largest value between one and `2^initialFold`, and its value is at most that. -/
theorem stacking_new_runs {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : Layout}
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st, t)) :
    st.stack.entries ≠ [] ∧ st.depth.entries ≠ [] ∧
    (∀ i k, (2 + i, k) ∈ (columnKappaSources l.logBytecode).reduceOption → ∀ o, heights[i]? = some o →
      o.entries ≠ [] → o.high + k ≤ l.stackLog → o.high + k ≤ st.stack.high) ∧
    (∀ i, (2 + i, 0) ∈ (blockKappaSources l.logBytecode).take (4 + l.push.length) → ∀ o, heights[i]? = some o →
      o.entries ≠ [] → o.high ≤ l.stackLog → o.high ≤ st.depth.high) ∧
    (memory.entries ≠ [] → (∀ o ∈ heights, o.entries ≠ []) →
      stackTotal l.logBytecode memory.low (heights.map (·.low)) ≤ 2 ^ l.stackLog → l.stackLog ≤ maxLogStack →
        0 < st.lanes.high ∧ st.lanes.high ≤ 2 ^ initialFold) ∧
    st.lanes.value ≤ 2 ^ initialFold := by
  unfold Stacking.new at run
  dsimp only at run
  simp only [guard] at run
  split at run
  swap
  · simp [StateT.run_failure] at run
  simp only [StateT.run_bind, StateT.run_pure] at run
  obtain ⟨_, e, run⟩ := Option.bind_eq_some_iff.mp run
  cases e
  obtain ⟨⟨order, t1⟩, hOrder, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨⟨stackedBlocks, stackTotal', pushBlocks, busTotal, countBlocks⟩, order'⟩, t2⟩, hLay, run⟩ :=
    Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨r1, o1⟩, u1⟩, h1, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, h2, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lanes, t4⟩, hLanes, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨depth, depthBits⟩, t5⟩, hDepth, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 h2 hStack hLanes hDepth ⊢
  have shape := order_new_shape hOrder
  obtain ⟨sizes1, found1, low1, high1⟩ := layOut_totals _ h1
  obtain ⟨sizes2, found2, -, high2⟩ := layOut_totals _ h2
  rw [layOut_kappas _ h1] at found2
  refine ⟨(logSize_entries _ _).run hStack, (logSize_entries _ _).run hDepth, fun i k mem o ho entries fits => ?_,
    fun i mem o ho entries fits => ?_, fun memoryEntries heightsEntries lowFits small => ?_,
    (lanes_value_le _ _ _).run hLanes⟩
  · rw [logSize_high hStack]
    have := table_kappa_le shape found1 mem ho entries fits
    dsimp only
    rw [high1] at *
    omega
  · rw [logSize_high hDepth]
    rw [List.splitAt_eq] at found2
    have := table_kappa_le shape found2 mem ho entries (by omega)
    dsimp only
    rw [high2] at *
    omega
  · have lowTotal : (sizes1.map fun o => 2 ^ o.low).sum =
        stackTotal l.logBytecode memory.low (heights.map (·.low)) := by
      rw [stackTotal]
      exact congrArg List.sum (map_of_forall₂ (found1.imp fun {k o} h => by
        obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [(kappaShape_bounds (shape k kappa hk)).1]))
    have ordered : ∀ o ∈ sizes1, o.low ≤ o.high := by
      intro o mem
      obtain ⟨k, -, h⟩ := forall₂_mem found1 mem
      obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      have kshape := shape k kappa hk
      unfold KappaShape at kshape
      split at kshape
      · simp only [OneHot.high]
        omega
      obtain ⟨size, hsize, e⟩ := kshape
      have : size.entries ≠ [] := by
        split at hsize
        · cases hsize; exact memoryEntries
        · exact heightsEntries size (List.mem_of_getElem? hsize)
      have := List.length_pos_iff.mpr this
      rw [e]
      simp only [OneHot.high]
      omega
    obtain ⟨i, column⟩ := table_column_source l.logBytecode (t := 0) (by decide)
    obtain ⟨o, mem, -⟩ := forall₂_mem found1.flip column
    have positive : 1 ≤ (sizes1.map fun o => 2 ^ o.low).sum :=
      Nat.one_le_two_pow.trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun o => 2 ^ o.low) mem))
    refine (lanes_high _ _ _ ?_ ?_ ?_).run hLanes <;> dsimp only
    · exact low1 ▸ positive
    · rw [low1, high1]
      exact le_min (List.sum_le_sum fun o mem => Nat.pow_le_pow_right (by decide) (ordered o mem))
        (lowTotal ▸ lowFits)
    · exact (Nat.min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) small)

end VerifierCircuit.Proof
