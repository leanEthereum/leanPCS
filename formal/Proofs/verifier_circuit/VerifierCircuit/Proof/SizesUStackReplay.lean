module

public import VerifierCircuit.Proof.SizesUStack
public import VerifierCircuit.Proof.SizesULogReplay
public import VerifierCircuit.Proof.SizesUOrderReplay
import VerifierCircuit.Proof.SizesUClass
import Mathlib.Data.List.ReduceOption

/-! # The honest recording of the stacking

At the hints of a class, `Stacking.new` records a run that leaves an honest builder (`stacking_replay`). The readings
of the stack log, the level-0 lanes and the bus depth come from the extract lemma `stacking_checked`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

/-- A step with a known honest run continues from its end. -/
theorem bind_run {α β : Type} {s t : Builder} {f : Build α} {g : α → Build β} {a : α}
    {C : β → Builder → Prop} (run : f.run s = some (a, t)) (ht : Allocated t) (wt : Honest t)
    (st : s.values.size ≤ t.values.size) (ag : ∀ w, Agrees w t → Agrees w s) (h : HonestBuild t (g a) C) :
    HonestBuild s (f >>= g) C :=
  HonestBuild.bind (B := fun x u => x = a ∧ u = t) ⟨a, t, run, ht, wt, st, ag, rfl, rfl⟩
    fun _ _ _ _ _ _ ⟨ea, et⟩ => ea ▸ et ▸ h

/-- The push side and the pull side of the bus have the same blocks. -/
theorem push_eq_pull (b : Nat) {pushCount pullCount : Nat}
    (push : pushCount = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (pull : pullCount = (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum) :
    (List.splitAt (4 + pushCount) (Universal.blockKappaSources b)).1 =
      (List.splitAt (4 + pullCount) (List.splitAt (4 + pushCount) (Universal.blockKappaSources b)).2).1 := by
  have same : (LeanVM.Protocol.Verifier.tables.flatMap fun table =>
      List.replicate table.flushes.pull.length ((2 + table.opcode, 0) : Universal.Source)) =
      LeanVM.Protocol.Verifier.tables.flatMap fun table =>
        List.replicate table.flushes.push.length (2 + table.opcode, 0) := by
    decide +kernel
  have length : (LeanVM.Protocol.Verifier.tables.flatMap fun table =>
      List.replicate table.flushes.push.length ((2 + table.opcode, 0) : Universal.Source)).length = 56 := by
    decide +kernel
  have pushSum : (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum = 56 := by decide +kernel
  have pullSum : (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum = 56 := by decide +kernel
  subst push pull
  unfold Universal.blockKappaSources
  simp only [same, pushSum, pullSum, List.splitAt_eq, List.append_assoc]
  simp [length]

/-- Each source of a column or a bus block is a constant, the memory log or the height of a table. -/
theorem sources_inside (b : Nat) :
    ∀ source ∈ (Universal.columnKappaSources b).reduceOption ++ Universal.blockKappaSources b,
      source.1 < 2 + LeanVM.Protocol.Verifier.tables.length := by
  have opcodes : ∀ table ∈ LeanVM.Protocol.Verifier.tables, table.opcode < LeanVM.Protocol.Verifier.tables.length := by
    decide +kernel
  have six : LeanVM.Protocol.Verifier.tables.length = 6 := by decide +kernel
  intro source mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨⟨src, column⟩, hp, e⟩ := List.mem_map.mp (List.reduceOption_mem_iff.mp mem)
    simp only at e
    split at e
    · cases e
    injection e with e
    subst e
    have inList := List.fst_mem_of_mem_zipIdx hp
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_replicate, List.not_mem_nil,
      or_false] at inList
    rcases inList with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨_, table⟩, ht, _, rfl⟩
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six, LeanVM.Protocol.Verifier.opKeccak]
    · have := (List.mem_zipIdx ht).2.1
      simp only at this ⊢
      omega
  · unfold Universal.blockKappaSources at mem
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_replicate, List.not_mem_nil,
      or_false] at mem
    rcases mem with (((rfl | rfl | rfl | rfl) | ⟨table, ht, _, rfl⟩) |
      ((rfl | rfl | rfl | rfl) | ⟨table, ht, _, rfl⟩)) | ⟨table, ht, _, rfl⟩
    all_goals first
      | (simp [six]; done)
      | (have := opcodes table ht; simp only; omega)

/-- Column `qkeccak` has a block of its own, at the kappa of the slot height. -/
theorem qkeccak_source (b : Nat) : (Universal.columnKappaSources b)[LeanVM.Protocol.Verifier.qkeccak]? = some (some (2
                                                                                                                      +
                                                                                                                          LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits)) := by
  unfold Universal.columnKappaSources
  simp only [List.getElem?_map, List.getElem?_zipIdx, LeanVM.Protocol.Verifier.qkeccak]
  simp
  decide +kernel

/-- With a block for each source, the run of `next` over the columns hands a block of the list to each column with a
source. -/
theorem next_run (sources : List (Option Universal.Source)) :
    ∀ (blocks : List Universal.Block), sources.reduceOption.length ≤ blocks.length →
      ∃ columns rest, (sources.mapM fun (source : Option Universal.Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Universal.Block) Option Universal.Block)).run blocks = some (columns, rest) ∧
      ∀ (i : Nat) (source : Universal.Source), sources[i]? = some (some source) →
        ∃ block ∈ blocks, columns[i]? = some (some block) := by
  induction sources with
  | nil => exact fun blocks _ => ⟨[], blocks, rfl, by simp⟩
  | cons source sources ih =>
    intro blocks room
    cases source with
    | none =>
      obtain ⟨columns, rest, run, placed⟩ := ih blocks (by simpa [List.reduceOption_cons_of_none] using room)
      refine ⟨none :: columns, rest, ?_, fun i source found => ?_⟩
      · simp only [bind_pure_comp] at run
        simp [List.mapM_cons, run]
      · cases i with
        | zero => simp at found
        | succ i => simpa using placed i source (by simpa using found)
    | some source =>
      cases blocks with
      | nil => simp [List.reduceOption_cons_of_some] at room
      | cons block blocks =>
        obtain ⟨columns, rest, run, placed⟩ := ih blocks (by simpa [List.reduceOption_cons_of_some] using room)
        refine ⟨some block :: columns, rest, ?_, fun i source found => ?_⟩
        · simp only [bind_pure_comp] at run
          simp [List.mapM_cons, run]
        · cases i with
          | zero => exact ⟨block, List.mem_cons_self, rfl⟩
          | succ i =>
            obtain ⟨b, hb, e⟩ := placed i source (by simpa using found)
            exact ⟨b, List.mem_cons_of_mem _ hb, by simpa using e⟩

/-- The total of a layout at the values of its kappas. -/
theorem total_value {order : Universal.Order} {value : Universal.Source → Nat}
    (values : ∀ (source : Universal.Source) kappa, order.kappas[source]? = some kappa →
      kappa.oneHot.value = value source) {kappas : List Universal.Source} {sizes : List OneHot}
    (found : List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes) :
    (sizes.map fun o => 2 ^ o.value).sum = (kappas.map fun k => 2 ^ value k).sum := by
  refine congrArg List.sum (map_of_forall₂ (found.imp fun k o e => ?_))
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [values k kappa hk]

theorem one_le_sum {α : Type} (f : α → Nat) {xs : List α} (h : xs ≠ []) :
    1 ≤ (xs.map fun x => 2 ^ f x).sum := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  have := Nat.one_le_two_pow (n := f x)
  simp only [List.map_cons, List.sum_cons]
  omega

set_option warningAsError false in
/-- At the hints of a class, `Stacking.new` records a run that leaves an honest builder and reads the stack log, the
level-0 lanes and the bus depth of the class. `l` is the layout of the range, with the push and the pull blocks of the
tables. The one-hots hold the memory log `m` and a height of `hs` for each table. The stack of the class fits the stack
log of the circuit. -/
theorem stacking_replay {s : Builder} (hs : Allocated s) (honest : Honest s) {memory : OneHot}
    {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s)
    (heightCount : LeanVM.Protocol.Verifier.tables.length ≤ heights.length) {m : Nat} {hs' : List Nat}
    (memoryValue : memory.value = m) (heightValues : heights.map (·.value) = hs')
    (memoryReads : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsReads : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs')
    (fits : stackTotal l.logBytecode m hs' ≤ 2 ^ l.stackLog) :
    HonestBuild s (Universal.Stacking.new memory heights l) (fun st t => StackingBound st t ∧
      LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧ st.stack.high ≤ l.stackLog ∧ ∀ w, Agrees w t →
      OneHotReads w st.stack (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs'))) ∧
      OneHotReads w st.lanes (LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode m hs')
        (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs')))) ∧
      OneHotReads w st.depth (log2Ceil (pushTotal l.logBytecode m hs'))) := by sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
