module

public import VerifierCircuit.Proof.StackUPlaceNew
public import VerifierCircuit.Proof.SizesUClass
public import VerifierCircuit.Proof.SizesUBaseReplay
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.TakeWhile

/-! # The structural facts of the stacking of the universal circuit

A run of `Stacking.new` has a stack one-hot and a depth one-hot whose largest values lie between 1 and 32, each kappa at
most the larger of the two, at most `2^8` columns and blocks in each bus side, and the block of each column outside the
slots of q_keccak at the kappa source of its column (`stacking_facts`). These are the structural hypotheses of
`placements_checked`. The inputs that they ask for hold at the least and the largest class of the range of a capacity
(`capacity_stacking_inputs`, `stacking_facts_of_capacity`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout tableLogFloors tables)

attribute [local instance] lexOrd

/-- The structural facts of a stacking that `placements_checked` asks for. -/
structure StackingFacts (st : Stacking) (logBytecode : Nat) : Prop where
  stackTop : 1 ≤ st.stack.high ∧ st.stack.high ≤ LeanVM.Parameters.Whir.maxLogStack
  depthTop : 1 ≤ st.depth.high ∧ st.depth.high ≤ LeanVM.Parameters.Whir.maxLogStack
  few : st.columns.length ≤ 2 ^ 8 ∧ st.sides[0].length ≤ 2 ^ 8 ∧ st.sides[1].length ≤ 2 ^ 8
  kappaWithin : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    kappa.oneHot.high ≤ max st.stack.high st.depth.high
  sources : StackingSources st logBytecode

theorem StackingFacts.alone {st : Stacking} {logBytecode : Nat} (h : StackingFacts st logBytecode) :
    QkeccakAlone st :=
  qkeccakAlone_of_sources h.sources

/-- A run of a bound action is a run of each part. -/
theorem run_bind {α β : Type} {f : Build α} {g : α → Build β} {s u : Builder} {b : β}
    (run : (f >>= g).run s = some (b, u)) : ∃ a t, f.run s = some (a, t) ∧ (g a).run t = some (b, u) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, t⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a, t, first, rest⟩

private theorem products_length (bits : List Val) (ks : List Nat) :
    ∀ (init : List Val × Val) {s t : Builder} {r : List Val × Val},
      (ks.foldlM (fun ((below, product) : List Val × Val) k => do
        let product ← product.mul (← (Val.constant 1).add (← liftM bits[k]?))
        return (product :: below, product)) init).run s = some (r, t) → r.1.length = init.1.length + ks.length := by
  induction ks with
  | nil => intro init s t r run; cases run; simp
  | cons k ks ih =>
    intro init s t r run
    rw [List.foldlM_cons] at run
    obtain ⟨mid, u, first, rest⟩ := run_bind run
    obtain ⟨x, u1, -, first⟩ := run_bind first
    obtain ⟨a, u2, -, first⟩ := run_bind first
    obtain ⟨p, u3, -, first⟩ := run_bind first
    simp only [StateT.run_pure] at first
    obtain ⟨rfl, rfl⟩ := first
    rw [ih _ rest]
    simp only [List.length_cons]
    omega

/-- A run of `logSize` gives a one-hot whose largest value is the larger log of the two totals. -/
theorem logSize_high {total : Total} {floor : Nat} {s t : Builder} {o : OneHot} {bits : List Val}
    (run : (logSize total floor).run s = some ((o, bits), t)) :
    o.high = max (max floor (log2Ceil total.low)) (max floor (log2Ceil total.high)) := by
  unfold logSize at run
  dsimp only at run
  obtain ⟨p, t1, -, run⟩ := run_bind run
  obtain ⟨bits', t2, -, run⟩ := run_bind run
  obtain ⟨⟨below, product⟩, t3, fold, run⟩ := run_bind run
  dsimp only at run
  obtain ⟨first, t4, hfirst, run⟩ := run_bind run
  obtain ⟨entries, t5, hentries, run⟩ := run_bind run
  simp only [StateT.run_pure] at run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
  have below_length := products_length _ _ _ fold
  have entries_length := mapM_run_length _ _ hentries
  simp only [List.length_nil, List.length_reverse, List.length_range', List.length_zip, List.length_tail,
    List.length_append, List.length_cons] at below_length entries_length
  simp only [OneHot.high, List.length_cons]
  omega

/-- A run of a lifted optional value gives the value. -/
theorem liftM_run {α : Type} {o : Option α} {s t : Builder} {a : α}
    (run : (liftM o : Build α).run s = some (a, t)) : o = some a := by
  cases o with
  | none => exact nomatch run
  | some b =>
    cases run
    rfl

/-- A run of `mapM` whose steps keep their input as the first component keeps the inputs. -/
theorem mapM_run_fst {α β : Type} (f : α → Build (α × β))
    (hf : ∀ x {s t y}, (f x).run s = some (y, t) → y.1 = x) :
    ∀ (xs : List α) {s t : Builder} {ys : List (α × β)}, (xs.mapM f).run s = some (ys, t) → ys.map Prod.fst = xs
  | [], _, _, _, built => by cases built; rfl
  | x :: xs, _, _, _, built => by
    rw [List.mapM_cons] at built
    obtain ⟨y, u, first, run⟩ := run_bind built
    obtain ⟨zs, v, rest, run⟩ := run_bind run
    cases run
    simp [hf x first, mapM_run_fst f hf xs rest]

/-- Each key of the kappas of `Order.new` is one of its sources. -/
theorem order_new_keys {memory : OneHot} {heights : List OneHot} {sources : Std.TreeSet Source}
    {s t : Builder} {order : Order} (run : (Order.new memory heights sources).run s = some (order, t))
    {source : Source} {kappa : Kappa} (found : order.kappas[source]? = some kappa) : source ∈ sources := by
  unfold Order.new at run
  obtain ⟨kappas, u, hk, run⟩ := run_bind run
  cases run
  have keys := mapM_run_fst _ (fun x s t y run => by
    obtain ⟨_, _, -, run⟩ := run_bind run
    obtain ⟨_, _, -, run⟩ := run_bind run
    obtain ⟨_, _, -, run⟩ := run_bind run
    cases run
    rfl) _ hk
  by_contra outside
  rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by
    simpa [keys, Std.TreeSet.mem_toList] using outside)] at found
  cases found

/-- A run of `next` over the columns hands each column with a source the next block, whose kappa is that source. -/
theorem next_kappas (sources : List (Option Source)) :
    ∀ (blocks : List Block) (columns : List (Option Block)) rest,
      (sources.mapM fun (source : Option Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block)).run blocks = some (columns, rest) →
      (blocks.map (·.kappa)).take sources.reduceOption.length = sources.reduceOption →
      List.Forall₂ (fun source column => column.map (·.kappa) = source) sources columns := by
  induction sources with
  | nil =>
    intro blocks columns rest run _
    cases run
    exact .nil
  | cons source sources ih =>
    intro blocks columns rest run prefix_
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    cases source with
    | none =>
      cases first
      exact .cons rfl (ih _ _ _ others (by simpa [List.reduceOption] using prefix_))
    | some k =>
      cases blocks with
      | nil => simp [Option.mapM, StateT.run_failure, Option.failure_eq_none] at first
      | cons b bs =>
        cases first
        have e : (some k :: sources).reduceOption = k :: sources.reduceOption := rfl
        rw [e, List.length_cons, List.map_cons, List.take_succ_cons, List.cons.injEq] at prefix_
        exact .cons (by simp [prefix_.1]) (ih _ _ _ others prefix_.2)

/-- A column outside the slots of q_keccak keeps the block that the columns hand it. -/
theorem columns_kept {f : Option Block × Nat → Build (Option Block)}
    (hf : ∀ x, LeanVM.Protocol.Verifier.keccakSlot x.2 = none → f x = pure x.1) :
    ∀ (xs : List (Option Block × Nat)) {s t : Builder} {columns : List (Option Block)},
      (xs.mapM f).run s = some (columns, t) →
      List.Forall₂ (fun x column => LeanVM.Protocol.Verifier.keccakSlot x.2 = none → column = x.1) xs columns
  | [], _, _, _, built => by cases built; exact .nil
  | x :: xs, _, _, _, built => by
    rw [List.mapM_cons] at built
    obtain ⟨y, u, first, run⟩ := run_bind built
    obtain ⟨zs, v, rest, run⟩ := run_bind run
    cases run
    refine .cons (fun slot => ?_) (columns_kept hf xs rest)
    rw [hf x slot] at first
    cases first
    rfl

/-- The one-hot of a kappa holds the value of its source at the least one-hots, and at most at the largest. -/
theorem kappaShape_bounds {memory : OneHot} {heights : List OneHot} {source : Source} {o : OneHot}
    (h : KappaShape memory heights source o) :
    o.low = kappaValue memory.low (heights.map (·.low)) source ∧
      o.high ≤ kappaValue memory.high (heights.map (·.high)) source := by
  unfold KappaShape at h
  by_cases zero : source.1 = 0
  · simp only [zero, ↓reduceIte] at h
    simp only [kappaValue, zero, ↓reduceIte, OneHot.high, h.1, h.2]
    omega
  · simp only [zero, ↓reduceIte] at h
    obtain ⟨size, found, rfl⟩ := h
    by_cases one : source.1 = 1
    · simp only [one, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp [kappaValue, one, OneHot.high]
      omega
    · simp only [one, ↓reduceIte] at found
      simp [kappaValue, zero, one, List.getD_eq_getElem?_getD, found, OneHot.high]
      omega

/-- A power of two at most `n` has its exponent at most `log2Ceil n`. -/
theorem le_log2Ceil {c n : Nat} (h : 2 ^ c ≤ n) : c ≤ log2Ceil n := by
  by_contra small
  have := (log2Ceil_le n (c - 1)).mp (by omega)
  have : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have := Nat.two_pow_pos (c - 1)
  omega

private theorem columnKappaSources_drop (lb : Nat) :
    (columnKappaSources lb).drop 6 = (columnKappaSources 0).drop 6 := by
  apply List.ext_getElem?
  intro c
  unfold columnKappaSources
  simp only [List.getElem?_drop, List.getElem?_map, List.getElem?_zipIdx]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
  simp

/-- Each source of a bus block other than the state block and the public input block is the source of a column in the
stack. -/
theorem blockSources_stacked (lb : Nat) :
    ∀ k ∈ blockKappaSources lb, k = (0, 0) ∨ k = (0, 1) ∨ k ∈ (columnKappaSources lb).reduceOption := by
  have tables : ∀ table ∈ LeanVM.Protocol.Verifier.tables,
      ((2 + table.opcode, 0) : Source) ∈ ((columnKappaSources 0).drop 6).reduceOption := by decide +kernel
  have stacked : ∀ k ∈ ((columnKappaSources 0).drop 6).reduceOption, k ∈ (columnKappaSources lb).reduceOption :=
    fun k h => by
      rw [← columnKappaSources_drop lb] at h
      exact List.reduceOption_mem_iff.mpr ((List.drop_sublist _ _).subset (List.reduceOption_mem_iff.mp h))
  have at_ : ∀ c k, (columnKappaSources lb)[c]? = some (some k) → k ∈ (columnKappaSources lb).reduceOption :=
    fun _ _ h => List.reduceOption_mem_iff.mpr (List.mem_of_getElem? h)
  have memory : (1, 0) ∈ (columnKappaSources lb).reduceOption := at_ 0 _ (by
    unfold columnKappaSources
    rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_append_left (by simp)]
    rfl)
  have bytecode : (0, lb) ∈ (columnKappaSources lb).reduceOption := at_ 4 _ (by
    unfold columnKappaSources
    rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_append_left (by simp)]
    rfl)
  intro k hk
  unfold blockKappaSources at hk
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with (((rfl | rfl | rfl | rfl) | h) | ((rfl | rfl | rfl | rfl) | h)) | h
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr memory)
    | exact .inr (.inr bytecode)
    | (obtain ⟨table, mem, h⟩ := List.mem_flatMap.mp h
       rw [(List.mem_replicate.mp h).2]
       exact .inr (.inr (stacked _ (tables table mem))))



/-- A stack that fits `2^k` has each kappa at most `k`. -/
private theorem kappas_of_fits {b m k : Nat} {hs : List Nat} (fits : stackTotal b m hs ≤ 2 ^ k) :
    ∀ source ∈ (columnKappaSources b).reduceOption, kappaValue m hs source ≤ k := fun _ mem =>
  (le_log2Ceil ((List.le_sum_of_mem (List.mem_map_of_mem mem)).trans fits)).trans
    ((log2Ceil_le _ _).mpr (Nat.le_refl _))

/-- A built layout fits its stack. -/
theorem built_fits {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) : stackTotal lc.logBytecode m lc.tableLogHeights ≤ 2 ^ lc.stackLog := by
  obtain ⟨_, -, -, -, -, -, -, -, -, stack, -, bytecode, -⟩ := buildLayout_parts built
  have total : lc.stackLog = max LeanVM.Parameters.Whir.minLogStack
      (log2Ceil (stackTotal lc.logBytecode m lc.tableLogHeights)) := by
    rw [stack, bytecode, (placementsOf_stack _ _ _).1, stackTotal_groups]
    rfl
  exact (log2Ceil_le _ _).mp (total ▸ le_max_right _ _)

/-- Two layouts built from one bytecode have one bytecode log. -/
theorem built_bytecode {code : List K} {m m' : Nat} {rows rows' : List Nat} {lc lc' : Layout}
    (built : buildLayout code m rows = some lc) (built' : buildLayout code m' rows' = some lc') :
    lc.logBytecode = lc'.logBytecode := by
  obtain ⟨_, hlog, -, -, -, -, -, -, -, -, -, bytecode, -⟩ := buildLayout_parts built
  obtain ⟨_, hlog', -, -, -, -, -, -, -, -, -, bytecode', -⟩ := buildLayout_parts built'
  rw [hlog] at hlog'
  cases hlog'
  rw [bytecode, bytecode']

theorem kappaValue_mono {m m' : Nat} {hs hs' : List Nat} (hm : m ≤ m')
    (hh : ∀ i, hs.getD i 0 ≤ hs'.getD i 0) (source : Source) : kappaValue m hs source ≤ kappaValue m' hs' source := by
  unfold kappaValue
  have := hh (source.1 - 2)
  split_ifs <;> omega

theorem getD_le {n : Nat} {a b : List Nat} (la : a.length = n) (lb : b.length = n)
    (h : ∀ i < n, a[i]! ≤ b[i]!) (i : Nat) : a.getD i 0 ≤ b.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · have := h i hi
    rw [getElem!_pos a i (by omega), getElem!_pos b i (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The last value that `takeWhile` keeps passes. -/
theorem last_passes {p : Nat → Bool} {xs : List Nat} {v : Nat} (h : (xs.takeWhile p).getLast? = some v) :
    p v = true :=
  List.mem_takeWhile_imp (List.mem_of_getLast? h)

/-- A successful `mapM` over options relates each input to its output. -/
theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], _, h => by cases h; exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons hy (mapM_forall₂ hz)

/-- In the range of a capacity, each kappa of the largest class is at most the capacity: the kappa of the memory and of
each table is that of a class at the floors elsewhere that fits the capacity. -/
private theorem capacity_kappas {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) :
    ∀ source ∈ (columnKappaSources l.logBytecode).reduceOption,
      kappaValue r.high.logMemory r.high.tableLogHeights source ≤ r.capacity := by
  obtain ⟨_, ⟨lowLayout, lowFixed, lowCap⟩, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  -- A class that fits the capacity bounds each kappa that it shares with the largest class.
  have fits : ∀ c : Shape, ((c.layout code).any fun x => decide (x.stackLog ≤ r.capacity)) = true →
      ∀ source ∈ (columnKappaSources highLayout.logBytecode).reduceOption,
        kappaValue c.logMemory c.tableLogHeights source ≤ r.capacity := by
    intro c hfits source mem
    obtain ⟨lc, hlc, small⟩ : ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
      cases h : c.layout code with
      | none => simp [h] at hfits
      | some lc => exact ⟨lc, rfl, by simpa [h] using hfits⟩
    obtain ⟨built, heights, -⟩ := fixed_facts hlc
    have := kappas_of_fits (built_fits built) source (built_bytecode built highBuilt ▸ mem)
    rw [heights] at this
    omega
  have lowFits : ((r.low.layout code).any fun x => decide (x.stackLog ≤ r.capacity)) = true := by
    simp [lowFixed, lowCap]
  intro source mem
  have lowLength := (range_window hr).1
  have highLength := (range_window hr).2.1
  have floors : tableLogFloors.length = tables.length := by decide
  unfold Range.ofCapacity at hc
  simp only [guard, bind] at hc
  obtain ⟨_, h₁, hc⟩ := Option.bind_eq_some_iff.mp hc
  split_ifs at h₁ with window
  obtain ⟨M, hM, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨HS, hHS, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  have lowKappa := fits _ lowFits source mem
  by_cases zero : source.1 = 0
  · simpa [kappaValue, zero] using lowKappa
  by_cases one : source.1 = 1
  · simpa [kappaValue, one] using fits _ (last_passes hM) source mem
  have each := mapM_forall₂ hHS
  have hsLength : HS.length = tables.length := by simpa using each.length_eq.symm
  by_cases inside : source.1 - 2 < tables.length
  · have at_ := (List.forall₂_iff_get.mp each).2 (source.1 - 2) (by simpa using inside) (by omega)
    simp only [List.get_eq_getElem, List.getElem_range] at at_
    have := fits _ (last_passes at_) source mem
    simp only [kappaValue, zero, one, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : source.1 - 2 < tableLogFloors.length), Option.getD_some,
      List.getElem?_eq_getElem (by omega : source.1 - 2 < HS.length)] at this ⊢
    exact this
  · simp only [kappaValue, zero, one, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : tableLogFloors.length ≤ source.1 - 2),
      List.getElem?_eq_none (by omega : HS.length ≤ source.1 - 2)] at lowKappa ⊢
    exact lowKappa

/-- The inputs of `stacking_facts` at the least and the largest class of the range of a capacity: the stack log in the
window, the push blocks of the tables, the stack of the least class within the stack log, and each kappa of the largest
class at most the stack log. -/
theorem capacity_stacking_inputs {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) :
    (LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) ∧
      l.push.length = (tables.map (·.flushes.push.length)).sum ∧
      stackTotal l.logBytecode r.low.logMemory r.low.tableLogHeights ≤ 2 ^ l.stackLog ∧
      ∀ source ∈ (columnKappaSources l.logBytecode).reduceOption,
        kappaValue r.high.logMemory r.high.tableLogHeights source ≤ l.stackLog := by
  obtain ⟨window, push, -⟩ := range_layout_window hr
  have capped := capacity_kappas hc hr
  obtain ⟨lowLength, highLength, memoryOrder, -, between⟩ := range_window hr
  obtain ⟨_, ⟨lowLayout, lowFixed, lowCap⟩, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨lowBuilt, lowHeights, -⟩ := fixed_facts lowFixed
  obtain ⟨_, -, -, -, -, -, -, highRows, highHeights, -⟩ := buildLayout_parts highBuilt
  have floors : tableLogFloors.length = tables.length := by decide
  have highBelow : ∀ i, r.high.tableLogHeights.getD i 0 ≤ highLayout.tableLogHeights.getD i 0 :=
    getD_le highLength (by rw [highHeights]; simp [highLength, floors]) fun i hi => by
      rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by rw [highHeights]; simp [highLength, floors]; omega)]
      simp only [highHeights, List.getElem_zipWith, List.getElem_map]
      exact le_max_of_le_left (le_log2Ceil (Nat.le_refl _))
  have lowBelow : ∀ i, r.low.tableLogHeights.getD i 0 ≤ r.high.tableLogHeights.getD i 0 :=
    getD_le lowLength highLength fun i hi => (between i hi).2.1
  have sameBytecode := built_bytecode lowBuilt highBuilt
  have lowFits := built_fits lowBuilt
  rw [lowHeights, sameBytecode] at lowFits
  have highFits := built_fits highBuilt
  have mono : stackTotal highLayout.logBytecode r.low.logMemory r.low.tableLogHeights ≤
      stackTotal highLayout.logBytecode r.high.logMemory highLayout.tableLogHeights :=
    List.sum_le_sum fun source _ => Nat.pow_le_pow_right (by decide)
      (kappaValue_mono memoryOrder (fun i => (lowBelow i).trans (highBelow i)) source)
  refine ⟨window, push, ?_, fun source mem => le_min ?_ (capped source mem)⟩
  · rcases Nat.le_total highLayout.stackLog r.capacity with h | h
    · exact (mono.trans highFits).trans (Nat.pow_le_pow_right (by decide) (by simp [h]))
    · exact lowFits.trans (Nat.pow_le_pow_right (by decide) (by simp only; omega))
  · exact (kappaValue_mono (Nat.le_refl _) highBelow source).trans (kappas_of_fits highFits source mem)

/-- The stack inputs of `stacking_highs_le` and the kappa bounds hold together at the capacity 27: a bytecode of one
tuple, one-hots of the single values 16 for the memory and 10 for each table, and the layout of stack log 27 with the
blocks of the stock layout of that class. -/
theorem stacking_facts_guard : ∃ (code : List K) (lc l : Layout) (memory : OneHot) (heights : List OneHot),
    buildLayout code 16 (List.replicate 6 (2 ^ 10)) = some lc ∧ l.stackLog = 27 ∧
    (LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) ∧
    l.push.length = (tables.map (·.flushes.push.length)).sum ∧
    stackTotal l.logBytecode memory.low (heights.map (·.low)) ≤ 2 ^ l.stackLog ∧
    ∀ source ∈ (columnKappaSources l.logBytecode).reduceOption,
      kappaValue memory.high (heights.map (·.high)) source ≤ l.stackLog := by
  have built : (buildLayout (List.replicate 16 (0 : K)) 16 (List.replicate 6 (2 ^ 10))).isSome := by decide +kernel
  obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp built
  obtain ⟨logLength, hlog, -, -, -, -, -, -, heights, -, -, bytecode, buses⟩ := buildLayout_parts hlc
  have four : LeanVM.Protocol.Verifier.log2Strict (List.replicate 16 (0 : K)).length = some 4 := by decide +kernel
  rw [four, Option.some_inj] at hlog
  subst hlog
  have ten : lc.tableLogHeights = List.replicate 6 10 := by rw [heights]; decide +kernel
  have pushLength : lc.push.length = (tables.map (·.flushes.push.length)).sum := by
    have := congrArg (·.1.length) buses
    rw [ten] at this
    simp only at this
    rw [this]
    decide +kernel
  let single := fun (v : Nat) => (⟨v, v, [Val.constant 0]⟩ : OneHot)
  have fits : stackTotal lc.logBytecode 16 (List.replicate 6 10) ≤ 2 ^ 27 := by
    simp only [bytecode, stackTotal_groups, stackGroups]
    decide
  refine ⟨_, lc, { lc with stackLog := 27 }, single 16, List.replicate 6 (single 10), hlc, rfl,
    ⟨show 16 ≤ 27 by decide, show 27 ≤ 32 by decide⟩, pushLength, fits, kappas_of_fits fits⟩

end VerifierCircuit.Proof
