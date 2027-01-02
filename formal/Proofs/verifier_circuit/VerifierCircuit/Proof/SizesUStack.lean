module

public import VerifierCircuit.Proof.SizesUOrder
public import VerifierCircuit.Proof.SizesULog
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

/-! # The sizes that the stacking derives from the one-hots of a class

A satisfying assignment of `Stacking.new` at one-hots that read as the memory log `m` and the table heights `hs` reads
the stack one-hot as the stack log of the class's stack, the lanes one-hot as its level-0 lanes and the depth one-hot
as the depth of its push side (`stacking_checked`). The stack fits `2^stack.high`, and `stack.high` is the stack log of
a total capped at the stack log of the circuit, which bounds the stack log of the class by the capacity.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

/-- Each value of a stacking is bounded. -/
def StackingBound (st : Universal.Stacking) (t : Builder) : Prop :=
  OneHotBound st.stack t ∧ OneHotBound st.lanes t ∧ OneHotBound st.depth t ∧
    (∀ (source : Universal.Source) kappa, st.kappas[source]? = some kappa → KappaBound kappa t) ∧
    (∀ column ∈ st.columns, ∀ block ∈ column, ValBound block.power t) ∧
    ∀ side ∈ st.sides.toList, ∀ block ∈ side, ValBound block.power t

theorem StackingBound.grow {st : Universal.Stacking} {t u : Builder} (h : StackingBound st t)
    (g : t.values.size ≤ u.values.size) : StackingBound st u :=
  ⟨h.1.grow g, h.2.1.grow g, h.2.2.1.grow g,
    fun source kappa hk => let ⟨a, b, c⟩ := h.2.2.2.1 source kappa hk; ⟨a.grow g, listBound_grow b g,
      valBound_grow c g⟩,
    fun column hc block hb => valBound_grow (h.2.2.2.2.1 column hc block hb) g,
    fun side hs block hb => valBound_grow (h.2.2.2.2.2 side hs block hb) g⟩

theorem log_capped_le {floor k : Nat} (hf : floor ≤ k) (high : Nat) :
    max floor (log2Ceil (min high (2 ^ k))) ≤ k :=
  Nat.max_le.mpr ⟨hf, (log2Ceil_le _ _).mpr (Nat.min_le_right _ _)⟩

/-- Each block that a run of `next` over the columns hands out is a block of its start list. -/
private theorem mapM_next (sources : List (Option Universal.Source)) :
    ∀ (blocks : List Universal.Block) columns rest,
      (sources.mapM fun (source : Option Universal.Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Universal.Block) Option Universal.Block)).run blocks = some (columns, rest) →
      (∀ column ∈ columns, ∀ block ∈ column, block ∈ blocks) ∧ ∀ block ∈ rest, block ∈ blocks := by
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
    obtain ⟨tail, last⟩ := ih mid columns' rest' others
    refine ⟨fun c hc block hb => ?_, fun block hb => head.2 _ (last _ hb)⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact head.1 _ hb
    · exact head.2 _ (tail c hc block hb)

/-- A satisfying assignment reads the derived sizes of the class whose memory log and table heights the one-hots read:
the stack log, the lanes and the bus depth of its totals. Its stack fits `2^k` for the stack log `k` of a total capped
at `2^l.stackLog`. `l` is the layout of the range (`Range.layout`), with a stack log in the window and the push blocks
of the tables. -/
theorem stacking_checked {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) :
    Checked s (Universal.Stacking.new memory heights l) StackingBound
      (fun w st => ∀ m hs, OneHotReads w memory m → List.Forall₂ (OneHotReads w) heights hs →
        stackTotal l.logBytecode m hs < 2 ^ 64 → pushTotal l.logBytecode m hs < 2 ^ 64 →
        (∃ high, stackTotal l.logBytecode m hs ≤
          2 ^ max LeanVM.Parameters.Whir.minLogStack (log2Ceil (min high (2 ^ l.stackLog)))) ∧
        OneHotReads w st.stack (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs))) ∧
        OneHotReads w st.lanes (LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode m hs)
          (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs)))) ∧
        OneHotReads w st.depth (log2Ceil (pushTotal l.logBytecode m hs))) := by
  unfold Universal.Stacking.new
  dsimp only
  refine Checked.guard fun _ => ?_
  refine Checked.seq (order_new_checked hs hm hh _) fun order t ht st ⟨hob, _⟩ => ?_
  -- The three layouts run in one state of the order. They are the stacked columns, the push side and the count side.
  let stacked := (Universal.columnKappaSources l.logBytecode).reduceOption
  let pushed := (List.splitAt (4 + l.push.length) (Universal.blockKappaSources l.logBytecode)).1
  let total := fun (kappas : List Universal.Source) (value : Universal.Source → Nat) =>
    (kappas.map fun k => 2 ^ value k).sum
  let layOutBound := fun (r : List Universal.Block × Universal.Total × List Universal.Block × Universal.Total ×
      List Universal.Block) (t : Builder) =>
    (∀ block ∈ r.1, ValBound block.power t) ∧ ValBound r.2.1.power t ∧ (∀ block ∈ r.2.2.1, ValBound block.power t) ∧
      ValBound r.2.2.2.1.power t ∧ (∀ block ∈ r.2.2.2.2, ValBound block.power t) ∧
      (∃ high, r.2.1.high = min high (2 ^ l.stackLog)) ∧ (∃ high, r.2.2.2.1.high = min high (2 ^ l.stackLog))
  let layOutReads := fun (w : Word → UInt64) (value : Universal.Source → Nat) (r : List Universal.Block ×
      Universal.Total × List Universal.Block × Universal.Total × List Universal.Block) =>
    (r.2.1.low ≤ total stacked value ∧ (total stacked value ≤ 2 ^ l.stackLog → total stacked value ≤ r.2.1.high) ∧
      eval w r.2.1.power = LeanVM.Protocol.Verifier.gpow (total stacked value)) ∧
    (r.2.2.2.1.low ≤ total pushed value ∧ eval w r.2.2.2.1.power = LeanVM.Protocol.Verifier.gpow (total pushed value))
  refine Checked.seq (B := fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧ layOutBound r.1 t)
    (P := fun w r => ∀ value, OrderReads w value order → OrderReads w value r.2 ∧ layOutReads w value r.1) ?_
    fun x u hu tu ⟨_, hob', hx⟩ => ?_
  · show Ordered t order _ layOutBound layOutReads
    refine Ordered.seq (layOut_ordered ht stacked hob) fun a t1 o1 ht1 s1 hk1 hob1 ⟨_, ha, hpa, _⟩ => ?_
    refine Ordered.seq (layOut_ordered ht1 pushed hob1) fun b t2 o2 ht2 s2 hk2 hob2 ⟨_, hb, hpb, _⟩ => ?_
    refine Ordered.seq (layOut_ordered ht2 _ hob2) fun c t3 o3 ht3 s3 hk3 hob3 ⟨_, hc, hpc, _⟩ => ?_
    refine Ordered.pure ht3 hob3 ⟨fun block h => valBound_grow (ha block h) (s2.trans s3),
      valBound_grow hpa (s2.trans s3), fun block h => valBound_grow (hb block h) s3, valBound_grow hpb s3, hc,
      ⟨_, rfl⟩, ⟨_, rfl⟩⟩ fun w value _ _ _ ⟨lowB, _, powerB⟩ ⟨lowA, highA, powerA⟩ =>
        ⟨⟨lowA, fun cap => le_min highA cap, powerA⟩, lowB, powerB⟩
  obtain ⟨stackedBound, stackPower, pushedBound, pushPower, countBound, ⟨stackHigh, capStack⟩,
    ⟨pushHigh, capPush⟩⟩ := hx
  have smallStack : max LeanVM.Parameters.Whir.minLogStack (log2Ceil x.1.2.1.high) ≤ 63 := by
    rw [capStack]
    exact (log_capped_le window.1 _).trans (window.2.trans (by decide))
  refine Checked.seq (logSize_checked hu stackPower _ smallStack) fun sb v hv uv hsb => ?_
  obtain ⟨stack, bits⟩ := sb
  obtain ⟨hstack, hbits, _, hlen⟩ := hsb
  have cap : x.1.2.1.high ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack := by
    rw [capStack]
    exact (Nat.min_le_right _ _).trans (Nat.pow_le_pow_right (by omega) window.2)
  refine Checked.seq (lanes_checked hv x.1.2.1 hstack hbits cap) fun lanes v2 hv2 uv2 hlanes => ?_
  refine Checked.seq (logSize_checked hv2 (valBound_grow pushPower (uv.trans uv2)) 0
    (by rw [capPush]; exact (log_capped_le (Nat.zero_le _) _).trans (window.2.trans (by decide))))
    fun db v3 hv3 uv3 hdb => ?_
  obtain ⟨depth, _⟩ := db
  refine Checked.seq (Checked.option hv3 _) fun byColumn v4 hv4 v34 hbyColumn => ?_
  have fromStack : ∀ column ∈ byColumn, ∀ block ∈ column, block ∈ x.1.1 := by
    obtain ⟨⟨columns', rest⟩, run, e⟩ := Option.map_eq_some_iff.mp hbyColumn
    cases e
    exact (mapM_next _ _ _ _ run).1
  refine Checked.seq (Checked.option hv4 _) fun qkeccak v5 hv5 v45 hqk => ?_
  have qkeccakBound : ValBound qkeccak.power v5 := by
    cases found : byColumn[LeanVM.Protocol.Verifier.qkeccak]? with
    | none => simp [found] at hqk
    | some column =>
      have e : column = some qkeccak := by simpa [found] using hqk
      subst e
      exact valBound_grow (stackedBound _ (fromStack _ (List.mem_of_getElem? found) _ rfl)) (by omega)
  refine Checked.seq (Checked.option hv5 _) fun height v6 hv6 v56 hheight => ?_
  have heightBound : OneHotBound height v6 := (hh height (List.mem_of_getElem? hheight)).grow (by omega)
  refine Checked.seq (Checked.mapM _ (fun (column : Option Universal.Block) t => ∀ block ∈ column,
      ValBound block.power t) (fun _ _ _ => True) (fun _ _ _ h g block hb => valBound_grow (h block hb) g) _ hv6
      fun y hy t ht s6 => ?_) fun columns v7 hv7 v67 ⟨_, hcolumns⟩ => ?_
  · split
    · rename_i block e
      have mem : some block ∈ byColumn := e ▸ List.zipIdx_map_fst 0 byColumn ▸ List.mem_map_of_mem hy
      exact Checked.pure ht (fun b hb => by
        cases Option.mem_def.mp hb
        exact valBound_grow (stackedBound _ (fromStack _ mem _ rfl)) (by omega)) fun _ _ => trivial
    · cases LeanVM.Protocol.Verifier.keccakSlot y.2 with
      | none => exact Checked.pure ht (fun b hb => by cases hb) fun _ _ => trivial
      | some slot =>
        simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
        refine Checked.seq (select_checked ht height _ (heightBound.grow s6) fun c hc => ?_)
          fun sel t1 ht1 s1 hsel => ?_
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
          exact constant_bound _ t
        refine Checked.seq (mul_checked ht1 (valBound_grow qkeccakBound (by omega)) hsel)
          fun power t2 ht2 s2 hpower => ?_
        exact Checked.pure ht2 (fun b hb => by cases Option.mem_def.mp hb; exact hpower) fun _ _ _ _ => trivial
  refine Checked.pure hv7 ⟨hstack.grow (by omega), hlanes.grow (by omega), hdb.1.grow (by omega),
    fun source kappa e => (hob'.grow (by omega)).1 source kappa e, hcolumns, fun side hside block hb => ?_⟩
    fun w _ _ _ _ _ depthReads lanesReads stackReads layOutReads newReads m hs hmr hhr fitsStack fitsPush => ?_
  · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hside
    rcases hside with rfl | rfl
    · exact valBound_grow (pushedBound block hb) (by omega)
    · exact valBound_grow (countBound block hb) (by omega)
  obtain ⟨_, ⟨lowStack, highStack, powerStack⟩, lowPush, powerPush⟩ := layOutReads _ (newReads m hs hmr hhr)
  have pushTotal_eq : total pushed (kappaValue m hs) = pushTotal l.logBytecode m hs := by
    simp only [pushed, total, List.splitAt_eq, push]
    rfl
  obtain ⟨fits, stackRead, bitsRead⟩ := stackReads (stackTotal l.logBytecode m hs) lowStack fitsStack powerStack
  have below : stackTotal l.logBytecode m hs ≤ 2 ^ l.stackLog :=
    fits.trans (Nat.pow_le_pow_right (by omega) (by rw [hlen, capStack]; exact log_capped_le window.1 _))
  refine ⟨⟨stackHigh, by rw [← capStack, ← hlen]; exact fits⟩, stackRead,
    lanesReads _ lowStack (highStack below) stackRead bitsRead, ?_⟩
  simpa using (depthReads _ (pushTotal_eq ▸ lowPush) fitsPush (pushTotal_eq ▸ powerPush)).2.1

end VerifierCircuit.Proof
