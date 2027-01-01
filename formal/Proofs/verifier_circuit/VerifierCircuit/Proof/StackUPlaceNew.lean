module

public import VerifierCircuit.Proof.StackUPlaceSteps
public import VerifierCircuit.Proof.StackUGroupPlace
import VerifierCircuit.Proof.BusOffsetsRange
import Mathlib.Tactic.IntervalCases

/-! # The placements of the universal circuit read as the stock placements of the class

A satisfying assignment of `Placements.new` reads its placements as the stock placements of the class whose stacking
it reads (`placements_checked`): each window above reads `[k ≥ v]`, each committed column reads as its stock
placement, and each bus block as the placement of its stock bus layout.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout gpow buildLayout placementsOf columnKappas keccakSlot qkeccak
  qkeccakSlotBits)

attribute [local instance] lexOrd

/-- No column outside the slots of q_keccak has the kappa source of the block of q_keccak. -/
def QkeccakAlone (st : Stacking) : Prop :=
  ∀ qk, st.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some qk) → ∀ (c : Nat) (b : Block),
    st.columns[c]? = some (some b) → LeanVM.Protocol.Verifier.keccakSlot c = none → b.kappa = qk.kappa →
      c = LeanVM.Protocol.Verifier.qkeccak

/-- The stock placement of each column in a slot of q_keccak lies in its slot. -/
def SlotsFollow (l : Layout) : Prop :=
  ∀ (c slot : Nat) (pc pq : Placement), LeanVM.Protocol.Verifier.keccakSlot c = some slot → l.placements[c]? = some
      (some pc) →
    l.placements[LeanVM.Protocol.Verifier.qkeccak]? = some (some pq) → InSlot pq pc slot

/-- An open fact of `Stacking.new`. The block of each column outside the slots of q_keccak has the kappa source
of its column. -/
def StackingSources (st : Stacking) (logBytecode : Nat) : Prop :=
  ∀ (c : Nat) (b : Block), st.columns[c]? = some (some b) → LeanVM.Protocol.Verifier.keccakSlot c = none →
    (columnKappaSources logBytecode)[c]? = some (some b.kappa)

/-- Only the column of q_keccak has the kappa source of q_keccak. -/
theorem columnKappaSources_qkeccak (lb c : Nat)
    (h : (columnKappaSources lb)[c]? = some (some (2 + LeanVM.Protocol.Verifier.opKeccak,
                                                    LeanVM.Protocol.Verifier.qkeccakSlotBits))) :
    c = LeanVM.Protocol.Verifier.qkeccak := by
  have bits : LeanVM.Protocol.Verifier.qkeccakSlotBits ≠ 0 := by decide
  unfold columnKappaSources at h
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨⟨source, column⟩, ⟨a, ha, e'⟩, e⟩ := h
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  have hsource : a = (2 + LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits) := by
    split at e
    · cases e
    · exact Option.some.inj e
  subst hsource
  by_cases lt : c < 6
  · rw [List.getElem?_append_left (by simpa using lt)] at ha
    interval_cases c <;> first | rfl | (simp at ha; omega)
  · rw [List.getElem?_append_right (by simp; omega)] at ha
    have mem := List.mem_of_getElem? ha
    simp only [List.mem_flatMap, List.mem_replicate] at mem
    obtain ⟨_, _, -, e⟩ := mem
    exact absurd (congrArg Prod.snd e).symm (Ne.symm bits)

/-- The column of q_keccak has the source of the KECCAK height with the slot bits. -/
theorem columnKappaSources_at_qkeccak (lb : Nat) :
    (columnKappaSources lb)[LeanVM.Protocol.Verifier.qkeccak]? =
      some (some (2 + LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits)) := by
  have slot : LeanVM.Protocol.Verifier.keccakSlot LeanVM.Protocol.Verifier.qkeccak = none := by decide
  have virtual : LeanVM.Protocol.Verifier.qkeccak ∉ LeanVM.Protocol.Verifier.keccakVirtualColumns := by decide
  unfold columnKappaSources
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_append_left (by simp [LeanVM.Protocol.Verifier.qkeccak])]
  simp [LeanVM.Protocol.Verifier.qkeccak] at slot virtual ⊢
  simp [slot, virtual]

/-- The blocks that carry the sources of their columns leave q_keccak alone with its kappa source. -/
theorem qkeccakAlone_of_sources {st : Stacking} {lb : Nat} (h : StackingSources st lb) : QkeccakAlone st := by
  intro qk hqk c b hc hslot same
  have hq := h _ qk hqk (by decide)
  rw [columnKappaSources_at_qkeccak] at hq
  have hb := h c b hc hslot
  rw [same, ← Option.some.inj (Option.some.inj hq)] at hb
  exact columnKappaSources_qkeccak lb c hb

/-- The placements that `Placements.new st L` records read as the stock placements of each class `l` whose stacking the
blocks of `st` read. The heights `stack.high` and `depth.high` are between 1 and 31, so each exponent of `x` stays
below `2^63` and two equal powers give equal exponents (`group_checked`). Each kappa's `oneHot.high` is at most the
length `max stack.high depth.high` of the windows above, so a window covers the size of its kappa.
`alone` keeps the group of q_keccak for its slots (`qkeccakAlone_of_sources`).
The reading asks for `SlotsFollow l` and the bus block counts of `L` (`slotsFollow_of_built`, `busLengths_of_built`). -/
theorem placements_checked {s : Builder} (hs : Allocated s) (st : Stacking) (L : Layout)
    (bound : StackingBound st s) (stackTop : 1 ≤ st.stack.high ∧ st.stack.high ≤ 31)
    (depthTop : 1 ≤ st.depth.high ∧ st.depth.high ≤ 31)
    (kappaWithin : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
      kappa.oneHot.high ≤ max st.stack.high st.depth.high)
    (alone : QkeccakAlone st) :
    Checked s (Placements.new st L) PlacementsBound
      (fun w P => ∀ value (l : Layout), StackingBlocks w value st l → SlotsFollow l →
        L.push.length = l.push.length → L.count.length = l.count.length → PlacementsReads w value P l) := by
  have kappaTop : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → kappa.oneHot.high ≤ 31 :=
    fun k x e => (kappaWithin k x e).trans (max_le stackTop.2 depthTop.2)
  unfold Placements.new
  simp only []
  refine Checked.seq (Checked.mapM₂ _ (fun (x : Source × Kappa) (y : Source × List Val) t => y.1 = x.1 ∧
      y.2.length = max st.stack.high st.depth.high ∧ ∀ v ∈ y.2, ValBound v t)
    (fun w (x : Source × Kappa) (y : Source × List Val) => ∀ v, OneHotReads w x.2.oneHot v →
      x.2.mask.map (eval w) = (List.range x.2.oneHot.high).map (fun k => if k < v then 1 else 0) →
      y.2.map (eval w) = (List.range y.2.length).map fun k => if v ≤ k then 1 else 0)
    (fun _ _ _ _ ⟨a, b, c⟩ g => ⟨a, b, fun v m => valBound_grow (c v m) g⟩) _ hs ?_)
    fun aboveWindow t ht st_ windows => ?_
  · intro x hx t ht st_
    obtain ⟨source, kappa⟩ := x
    have hm : ListBound kappa.mask t := listBound_grow
      (bound.2.2.2.1 source kappa (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)).2.1 st_
    refine Checked.seq (above_checked ht kappa hm _) fun above u hu tu ⟨alen, ab⟩ =>
      Checked.pure hu ⟨rfl, alen, ab⟩ fun w _ reads v one mask => ?_
    simpa [alen] using reads v one mask
  · have keys : aboveWindow.map Prod.fst = st.kappas.toList.map Prod.fst :=
      forall₂_keys (windows.imp fun {_ _} h => h.1)
    have distinct : aboveWindow.Pairwise fun a b => a.1 ≠ b.1 := by
      have := (Std.TreeMap.distinct_keys_toList (t := st.kappas)).imp fun h e =>
        h (Std.LawfulEqCmp.compare_eq_iff_eq.mpr e)
      rw [← List.pairwise_map (R := (· ≠ ·)), keys, List.pairwise_map]
      exact this
    have aboveAt : ∀ (source : Source) (above : List Val),
        (Std.TreeMap.ofList aboveWindow compare)[source]? = some above →
        above.length = max st.stack.high st.depth.high ∧ ListBound above t ∧
        ∃ kappa : Kappa, st.kappas[source]? = some kappa := by
      intro source above e
      obtain ⟨⟨source', kappa⟩, hk, rfl, len, b⟩ := forall₂_mem_right windows ((treeMap_ofList_getElem? distinct).mp e)
      exact ⟨len, b, kappa, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hk⟩
    let P0 : Placements := ⟨st.kappas, Std.TreeMap.ofList aboveWindow compare, #v[[], [], []],
      List.replicate st.columns.length none, #v[#v[[], []], #v[[], []], #v[[], []]], none⟩
    have hP0 : PlacementsBound P0 t := by
      refine ⟨fun k x e => ?_, fun k x e => (aboveAt k x e).2.1, ?_, ?_, ?_, fun _ _ e => nomatch e⟩
      · obtain ⟨a, b, c⟩ := bound.2.2.2.1 k x e
        exact ⟨a.grow st_, listBound_grow b st_, valBound_grow c st_⟩
      · simp [P0]
      · intro c m; simp [P0] at m; obtain ⟨-, rfl⟩ := m; simp
      · simp only [P0]
        intro side m places n place o
        simp at m
        have empty : side.toList = [[], []] := by simp [Vector.toList, m]
        rw [empty] at n
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at n
        subst n
        cases o
    simp only [StateT.run_bind, bind_assoc]
    -- The blocks of the committed columns, split into the slots of q_keccak and the others.
    generalize hblocks : (st.columns.zipIdx.filterMap fun x => Option.map (fun b => (x.2, b)) x.1) = blocks
    generalize hsplit : blocks.partition (fun x => (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome) = split
    obtain ⟨slots, stacked⟩ := split
    simp only []
    have powers : ∀ x ∈ blocks, ValBound x.2.power t := by
      intro x hx
      subst hblocks
      obtain ⟨⟨block, c⟩, hm, e⟩ := List.mem_filterMap.mp hx
      cases block with
      | none => cases e
      | some b =>
        cases e
        exact valBound_grow (bound.2.2.2.2.1 _ (List.fst_mem_of_mem_zipIdx hm) b rfl) st_
    have parts : slots = blocks.filter (fun x => (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome) ∧ stacked =
                                                  blocks.filter (fun x => !(LeanVM.Protocol.Verifier.keccakSlot
                                                                             x.1).isSome) := by
      rw [List.partition_eq_filter_filter] at hsplit
      cases hsplit
      exact ⟨rfl, rfl⟩
    have kappaTop0 : ∀ (source : Source) (kappa : Kappa), P0.kappas[source]? = some kappa → kappa.oneHot.high ≤ 31 :=
      kappaTop
    refine Checked.seq (place_checked 0 (stacked.map Prod.snd) st.stack.high stackTop.1 stackTop.2 ht hP0
      (fun b hb => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        rw [parts.2] at hx
        exact powers x (List.mem_of_mem_filter hx)) kappaTop0)
      fun r1 t1 ht1 st1 ⟨hb1, frame1, columns1, extend1, length1, bound1, shape1⟩ => ?_
    refine Checked.runPure (setColumns_run _ _ _) ?_
    refine Checked.liftOption' fun qk hqk => ?_
    dsimp only
    generalize hcols : (stacked.zip r1.1).foldl (fun columns x => columns.set x.1.1 (some x.2)) r1.2.columns = cols
    generalize hP2 : ({ r1.2 with columns := cols } : Placements) = P2
    -- Facts on the committed blocks.
    have hmem : ∀ c b, (c, b) ∈ blocks ↔ st.columns[c]? = some (some b) := fun c b => hblocks ▸ committed_mem _ c b
    have hnodup : (blocks.map Prod.fst).Nodup := hblocks ▸ committed_nodup _
    have slotsNodup : (slots.map Prod.fst).Nodup :=
      (List.Sublist.map _ (parts.1 ▸ List.filter_sublist)).nodup hnodup
    have stackedNodup : (stacked.map Prod.fst).Nodup :=
      (List.Sublist.map _ (parts.2 ▸ List.filter_sublist)).nodup hnodup
    have length1' : r1.1.length = stacked.length := by simpa using length1
    let zipped := (stacked.zip r1.1).map fun x => (x.1.1, x.2)
    have zippedFst : zipped.map Prod.fst = stacked.map Prod.fst := by
      simp only [zipped, List.map_map]
      rw [show (Prod.fst ∘ fun x : (Nat × Block) × Place => (x.1.1, x.2)) = Prod.fst ∘ Prod.fst from rfl,
        ← List.map_map, List.map_fst_zip (le_of_eq length1'.symm)]
    have colsZipped : cols = zipped.foldl (fun cols x => cols.set x.1 (some x.2)) r1.2.columns := by
      rw [← hcols, List.foldl_map]
    have hP2bound : PlacementsBound P2 t1 := by
      rw [← hP2, colsZipped]
      refine hb1.setColumns zipped fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact bound1 _ (List.of_mem_zip hy).2
    have qkColumn : st.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some qk) := by
      cases e : st.columns[LeanVM.Protocol.Verifier.qkeccak]? with
      | none => rw [e] at hqk; cases hqk
      | some o => rw [e] at hqk; cases o <;> cases hqk; rfl
    have qkSlot : LeanVM.Protocol.Verifier.keccakSlot LeanVM.Protocol.Verifier.qkeccak = none := by decide
    have qkMem : (LeanVM.Protocol.Verifier.qkeccak, qk) ∈ stacked := by
      rw [parts.2, List.mem_filter]
      exact ⟨(hmem _ _).mpr qkColumn, by simp [qkSlot]⟩
    have columnsLength : r1.2.columns.length = st.columns.length := by
      rw [columns1]; simp
    have qkLt : LeanVM.Protocol.Verifier.qkeccak < r1.2.columns.length := by
      rw [columnsLength]; exact (List.getElem?_eq_some_iff.mp qkColumn).1
    have shape : ∀ place, P2.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some place) →
        (∃ bits kappa, place = .fixed bits kappa) ∨ ∃ g, place = .grouped g qk.kappa [] (.constant 0) := by
      intro place hplace
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp qkMem
      have ilt : i < r1.1.length := length1' ▸ (List.getElem?_eq_some_iff.mp hi).1
      have zipAt : (stacked.zip r1.1)[i]? = some ((LeanVM.Protocol.Verifier.qkeccak, qk), r1.1[i]) :=
        List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem ilt⟩
      have inZipped : (LeanVM.Protocol.Verifier.qkeccak, r1.1[i]) ∈ zipped :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? zipAt, rfl⟩
      have at_ : P2.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some r1.1[i]) := by
        rw [← hP2]
        simp only []
        rw [colsZipped]
        exact foldlSet_mem zipped _ (zippedFst ▸ stackedNodup) _ inZipped qkLt
      rw [at_] at hplace
      cases hplace
      refine shape1 i qk (by simp [List.getElem?_map, hi]) (fun j b' hj same => ?_) r1.1[i]
        (List.getElem?_eq_getElem ilt)
      obtain ⟨⟨c, b''⟩, hjc, e⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hj)
      simp only at e
      subst e
      have mem := List.mem_of_getElem? hjc
      rw [parts.2, List.mem_filter] at mem
      have c5 := alone qk qkColumn c b'' ((hmem c b'').mp mem.1) (by simpa using mem.2) same
      subst c5
      exact nodup_getElem?_inj (a := LeanVM.Protocol.Verifier.qkeccak) stackedNodup (by simp [List.getElem?_map, hjc])
        (by simp [List.getElem?_map, hi])
    have P2frame : SameFrame P0 P2 := by rw [← hP2]; exact frame1
    have qkBound : ValBound qk.power t1 :=
      valBound_grow (bound.2.2.2.2.1 _ (List.mem_of_getElem? qkColumn) qk rfl) (st_.trans st1)
    have sideBound : ∀ i : Fin 2, ∀ b ∈ st.sides[i], ValBound b.power t :=
      fun i b hb => valBound_grow (bound.2.2.2.2.2 _ (by simp) b hb) st_
    refine Checked.seq (placeSlots_checked ht1 hP2bound slots qk st.stack.high
      (fun x hx => valBound_grow (powers x (by rw [parts.1] at hx; exact List.mem_of_mem_filter hx)) st1)
      slotsNodup shape group_one stackTop.1 stackTop.2 qkBound
        (fun k x e => kappaTop k x (by rw [P2frame.1] at e; exact e)))
      fun r4 t4 ht4 st4 ⟨hb4, frame4, ⟨more4, groups4⟩, length4, others4⟩ => ?_
    refine Checked.guardRun fun pushLe => ?_
    refine Checked.seq (place_checked 1 st.sides[0] st.depth.high depthTop.1 depthTop.2 ht4 hb4
      (fun b hb => valBound_grow (sideBound 0 b hb) (st1.trans st4))
      (fun k x e => kappaTop k x (by rw [frame4.1, P2frame.1] at e; exact e)))
      fun r5 t5 ht5 st5 ⟨hb5, frame5, columns5, extend5, length5, bound5, _⟩ => ?_
    refine Checked.runPure rfl ?_
    refine Checked.guardRun fun countLe => ?_
    refine Checked.seq (place_checked 2 st.sides[1] st.depth.high depthTop.1 depthTop.2 ht5 hb5
      (fun b hb => valBound_grow (sideBound 1 b hb) (st1.trans (st4.trans st5)))
      (fun k x e => kappaTop k x (by rw [frame5.1, frame4.1, P2frame.1] at e; exact e)))
      fun r7 t7 ht7 st7 ⟨hb7, frame7, columns7, extend7, length7, bound7, _⟩ => ?_
    refine Checked.runPure rfl ?_
    refine Checked.runPure rfl ?_
    refine Checked.pure ht7 ?_ ?_
    · refine ⟨hb7.kappas, hb7.above, hb7.groups, hb7.columns, ?_, hb7.pushed⟩
      intro side m places n place o
      simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
        rcases n with rfl | rfl
        · exact (bound5 place (List.mem_of_mem_take o)).grow st7
        · exact (bound5 place (List.mem_of_mem_drop o)).grow st7
      · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
        rcases n with rfl | rfl
        · exact (bound5 place (List.mem_of_mem_take o)).grow st7
        · exact (bound5 place (List.mem_of_mem_drop o)).grow st7
      · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
        rcases n with rfl | rfl
        · exact bound7 place (List.mem_of_mem_take o)
        · exact bound7 place (List.mem_of_mem_drop o)
    · intro w base R7 R5 R4 R1 R0 value l blocksRead follow pushLength countLength
      -- The kappas and the windows above read as their values.
      have kr0 : KappasRead w value P0 := by
        refine ⟨fun k x e => ⟨(blocksRead.kappas k x e).1, (blocksRead.kappas k x e).2.2⟩, fun k above e => ?_⟩
        obtain ⟨⟨k', kappa⟩, hk, reads, same, -⟩ :=
          forall₂_mem_right (forall₂_and R0 windows) ((treeMap_ofList_getElem? distinct).mp e)
        simp only at same
        subst same
        obtain ⟨one, mask, -⟩ := blocksRead.kappas k kappa (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hk)
        exact reads _ one mask
      have kr2 : KappasRead w value P2 := kr0.frame P2frame
      have kr4 : KappasRead w value r4.2 := kr2.frame frame4
      have kr5 : KappasRead w value r5.2 := kr4.frame frame5
      let stock : Nat → Placement := fun c => (l.placements[c]?.join).getD default
      have stockAt : ∀ c b, st.columns[c]? = some (some b) →
          l.placements[c]? = some (some (stock c)) ∧ BlockReads w value b (stock c) := by
        intro c b hc
        obtain ⟨o, ho, r⟩ := forall₂_getElem? blocksRead.columns hc
        cases r with
        | some r => exact ⟨by simp [stock, ho], by simpa [stock, ho] using r⟩
      have smallAt : ∀ c b, st.columns[c]? = some (some b) → (stock c).index < 2 ^ 32 :=
        fun c b hc => blocksRead.small.1 c _ (stockAt c b hc).1
      have inBlocks : ∀ x ∈ stacked ++ slots, st.columns[x.1]? = some (some x.2) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [parts.2] at hx; exact (hmem x.1 x.2).mp (List.mem_of_mem_filter hx)
        · rw [parts.1] at hx; exact (hmem x.1 x.2).mp (List.mem_of_mem_filter hx)
      have stackReads := R1 value (stacked.map fun x => stock x.1) kr0
        (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x hx =>
          (stockAt x.1 x.2 (inBlocks x (List.mem_append_left _ hx))).2)))
        (fun p hp => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          exact smallAt x.1 x.2 (inBlocks x (List.mem_append_left _ hx)))
      have stackPlace := forall₂_zip_map (fun x : Nat × Block => stock x.1) stackReads
      have p2At : ∀ x ∈ stacked.zip r1.1, P2.columns[x.1.1]? = some (some x.2) := by
        intro x hx
        have lt : x.1.1 < r1.2.columns.length := by
          rw [columnsLength]
          exact (List.getElem?_eq_some_iff.mp (inBlocks x.1 (List.mem_append_left _ (List.of_mem_zip hx).1))).1
        rw [← hP2]
        simp only []
        rw [colsZipped]
        exact foldlSet_mem zipped _ (zippedFst ▸ stackedNodup) (x.1.1, x.2) (List.mem_map_of_mem hx) lt
      have p2Groups : P2.groups = r1.2.groups := by rw [← hP2]
      have qkPlaceReads : ∀ place, P2.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some place) → PlaceReads w
          value P2.groups[0] place (stock LeanVM.Protocol.Verifier.qkeccak) := by
        intro place hplace
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp qkMem
        have jlt : j < r1.1.length := length1' ▸ (List.getElem?_eq_some_iff.mp hj).1
        have zipAt : ((LeanVM.Protocol.Verifier.qkeccak, qk), r1.1[j]) ∈ stacked.zip r1.1 :=
          List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem jlt⟩)
        rw [p2At _ zipAt] at hplace
        cases hplace
        rw [p2Groups]
        exact stackPlace _ zipAt
      have slotReads := R4 value (stock LeanVM.Protocol.Verifier.qkeccak) stock kr2 (stockAt _ _ qkColumn).2
        (smallAt _ _ qkColumn) qkPlaceReads fun x hx => by
          have hc := inBlocks x (List.mem_append_right _ hx)
          rw [parts.1, List.mem_filter] at hx
          obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hx.2
          exact ⟨(stockAt _ _ hc).2, smallAt _ _ hc, slot, hslot,
            follow x.1 slot _ _ hslot (stockAt _ _ hc).1 (stockAt _ _ qkColumn).1⟩
      dsimp only
      have kr7 : KappasRead w value r7.2 := kr5.frame frame7
      have g0 : r7.2.groups[0] = r4.2.groups[0] := (extend7.2 0 (by decide)).trans (extend5.2 0 (by decide))
      have g4 : r4.2.groups[0] = r1.2.groups[0] ++ more4 := by rw [groups4, ← p2Groups]; simp
      have g1 : r7.2.groups[1] = r5.2.groups[1] := extend7.2 1 (by decide)
      have cols7 : r7.2.columns = r4.2.columns := by rw [columns7, columns5]
      have p2Cols : P2.columns = cols := by rw [← hP2]
      have colsLength : cols.length = st.columns.length := by
        rw [colsZipped, foldlSet_length, columnsLength]
      refine ⟨fun k x e => (kr7.1 k x e).1, kr7.2, ?_, ?_, ?_, rfl, ?_, ?_⟩
      · intro k above e
        rw [frame7.2.1, frame5.2.1, frame4.2.1, P2frame.2.1] at e
        obtain ⟨len, -, kappa, hk⟩ := aboveAt k above e
        have lt := (blocksRead.kappas k kappa hk).1.2.1
        have within : kappa.oneHot.low + kappa.oneHot.entries.length - 1 ≤ max st.stack.high st.depth.high :=
          kappaWithin k kappa hk
        omega
      · rw [cols7, g0]
        refine forall₂_of_getElem? (by rw [length4, p2Cols, colsLength, blocksRead.columns.length_eq])
          fun i o q ho hq => ?_
        have ilt : i < st.columns.length := by
          have := (List.getElem?_eq_some_iff.mp ho).1
          rwa [length4, p2Cols, colsLength] at this
        obtain ⟨sb, hsb⟩ : ∃ sb, st.columns[i]? = some sb := ⟨_, List.getElem?_eq_getElem ilt⟩
        have notSlot : ∀ b', (i, b') ∈ slots → ∃ slot, LeanVM.Protocol.Verifier.keccakSlot i = some slot ∧ sb = some b'
            := by
          intro b' hb'
          have hc := inBlocks (i, b') (List.mem_append_right _ hb')
          rw [parts.1, List.mem_filter] at hb'
          obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hb'.2
          rw [hsb] at hc
          exact ⟨slot, hslot, Option.some.inj hc⟩
        cases sb with
        | none =>
          obtain ⟨q', hq', rel⟩ := forall₂_getElem? blocksRead.columns hsb
          rw [hq] at hq'
          cases hq'
          cases rel
          have notSlots : i ∉ slots.map Prod.fst := fun m => by
            obtain ⟨⟨c, b'⟩, hm, rfl⟩ := List.mem_map.mp m
            obtain ⟨-, -, e⟩ := notSlot b' hm
            cases e
          have notStacked : i ∉ zipped.map Prod.fst := fun m => by
            rw [zippedFst] at m
            obtain ⟨⟨c, b'⟩, hm, rfl⟩ := List.mem_map.mp m
            have := inBlocks (c, b') (List.mem_append_left _ hm)
            rw [hsb] at this
            cases this
          rw [others4 i notSlots, p2Cols, colsZipped, foldlSet_other _ _ _ notStacked, columns1] at ho
          simp only [List.getElem?_replicate, ilt, ite_true] at ho
          cases ho
          exact .none
        | some b =>
          obtain ⟨hl, -⟩ := stockAt i b hsb
          rw [hq] at hl
          cases hl
          cases hslot : LeanVM.Protocol.Verifier.keccakSlot i with
          | none =>
            have hm : (i, b) ∈ stacked := by
              rw [parts.2, List.mem_filter]
              exact ⟨(hmem i b).mpr hsb, by simp [hslot]⟩
            have notSlots : i ∉ slots.map Prod.fst := fun m => by
              obtain ⟨⟨c, b'⟩, hm', e⟩ := List.mem_map.mp m
              simp only at e
              subst e
              obtain ⟨slot, hs, -⟩ := notSlot b' hm'
              rw [hslot] at hs
              cases hs
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
            have jlt : j < r1.1.length := length1' ▸ (List.getElem?_eq_some_iff.mp hj).1
            have zipAt : ((i, b), r1.1[j]) ∈ stacked.zip r1.1 :=
              List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem jlt⟩)
            rw [others4 i notSlots, p2At _ zipAt] at ho
            cases ho
            rw [g4]
            exact .some ((stackPlace _ zipAt).append more4)
          | some slot =>
            have hm : (i, b) ∈ slots := by
              rw [parts.1, List.mem_filter]
              exact ⟨(hmem i b).mpr hsb, by simp [hslot]⟩
            obtain ⟨place, at_, reads⟩ := slotReads (i, b) hm (by rw [p2Cols, colsLength]; exact ilt)
            rw [at_] at ho
            cases ho
            exact .some reads
      · obtain ⟨fwLen, tablesLen⟩ := busLayout_lengths [0, l.logMemory, l.logBytecode] l.push
        have pushReads := R5 value _ kr4 blocksRead.push blocksRead.small.2.1
        have k : st.sides[0].length - L.push.length = (stockSide l 0).framework.length := by
          have := blocksRead.push.length_eq
          simp only [stockSide, List.length_append] at this fwLen tablesLen ⊢
          omega
        rw [g1, k]
        have first := List.forall₂_take (stockSide l 0).framework.length pushReads
        have rest := List.forall₂_drop (stockSide l 0).framework.length pushReads
        rw [List.take_left' rfl] at first
        rw [List.drop_left' rfl] at rest
        exact ⟨first, rest⟩
      · obtain ⟨fwLen, tablesLen⟩ := busLayout_lengths [] l.count
        have countReads := R7 value _ kr5 blocksRead.count blocksRead.small.2.2
        have k : st.sides[1].length - L.count.length = (stockSide l 2).framework.length := by
          have := blocksRead.count.length_eq
          simp only [stockSide, List.length_append] at this fwLen tablesLen ⊢
          omega
        rw [k]
        have first := List.forall₂_take (stockSide l 2).framework.length countReads
        have rest := List.forall₂_drop (stockSide l 2).framework.length countReads
        rw [List.take_left' rfl] at first
        rw [List.drop_left' rfl] at rest
        exact ⟨first, rest⟩
      · intro point selectors e
        rw [frame7.2.2.2, frame5.2.2.2, frame4.2.2.2, P2frame.2.2.2] at e
        cases e

private theorem keccakSlot_lt {c slot : Nat} (h : keccakSlot c = some slot) : slot < 2 ^ qkeccakSlotBits := by
  unfold keccakSlot LeanVM.Protocol.Verifier.keccakSlotOf at h
  have : LeanVM.Protocol.Verifier.qkeccakSlots + LeanVM.Protocol.Verifier.qkeccakSpare ≤ 2 ^ qkeccakSlotBits ∧
      25 ≤ 2 ^ qkeccakSlotBits := by decide
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · contradiction
  · contradiction

/-- The placements of a stock layout follow the slots of q_keccak. -/
theorem slotsFollow_of_built {code : List LeanVM.Parameters.K} {m : Nat} {rows : List Nat} {l : Layout}
    (built : buildLayout code m rows = some l) : SlotsFollow l := by
  have placements : l.placements = (placementsOf (columnKappas m l.logBytecode l.tableLogHeights)).1 := by
    unfold buildLayout at built
    split at built
    · contradiction
    · split at built
      · cases built; rfl
      · contradiction
  have length : (columnKappas m l.logBytecode l.tableLogHeights).length = 208 := by
    simp only [columnKappas, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
      List.length_replicate]
    decide +kernel
  intro c slot pc pq hslot hc hq
  rw [placements] at hc hq
  have hlen : c < (columnKappas m l.logBytecode l.tableLogHeights).length := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    simpa [placementsOf] using this
  rw [placementsOf_slot _ _ _ c slot hlen hslot] at hc
  have q := placementsOf_group m l.logBytecode l.tableLogHeights 2 0 (by simp [stackGroups]) (by simp [stackGroups])
  rw [length, show groupStart (stackGroups m l.logBytecode l.tableLogHeights) 2 + 0 = 5 from rfl,
    show (committedColumns 208).getD 5 0 = qkeccak by decide +kernel] at q
  rw [q] at hq
  cases hc; cases hq
  exact ⟨by simp, by simp [stackGroups], keccakSlot_lt hslot⟩

private theorem busBlocks_lengths (heights rows : List Nat) (hh : heights.length =
                                                              LeanVM.Protocol.Verifier.tables.length) (hr : rows.length
                                                                                                        =
                                                                                                            LeanVM.Protocol.Verifier.tables.length) : (LeanVM.Protocol.Verifier.busBlocks heights rows).1.length = (LeanVM.Protocol.Verifier.tables.map fun t => t.flushes.push.length).sum ∧ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2.length = (LeanVM.Protocol.Verifier.tables.map fun t => t.countColumns.length).sum := by
  have z : (LeanVM.Protocol.Verifier.tables.zip (heights.zip rows)).map Prod.fst = LeanVM.Protocol.Verifier.tables :=
    List.map_fst_zip (by simp; omega)
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.length_flatMap, List.length_map]
  constructor
  · conv => rhs; rw [← z]
    simp [List.map_map, Function.comp_def]
  · conv => rhs; rw [← z]
    simp [List.map_map, Function.comp_def]

/-- Two layouts of one program have as many push and count bus blocks. -/
theorem busLengths_of_built {code code' : List LeanVM.Parameters.K} {m m' : Nat} {rows rows' : List Nat} {l l' : Layout}
    (built : buildLayout code m rows = some l) (built' : buildLayout code' m' rows' = some l') :
    l.push.length = l'.push.length ∧ l.count.length = l'.count.length := by
  have lengths : ∀ {code : List LeanVM.Parameters.K} {m : Nat} {rows : List Nat} {l : Layout},
      buildLayout code m rows = some l →
      l.push.length = (LeanVM.Protocol.Verifier.tables.map fun t => t.flushes.push.length).sum ∧
      l.count.length = (LeanVM.Protocol.Verifier.tables.map fun t => t.countColumns.length).sum := by
    intro code m rows l built
    obtain ⟨_, _, _, _, _, _, _, length, heights, _, _, _, blocks⟩ := buildLayout_parts built
    have floors : LeanVM.Protocol.Verifier.tableLogFloors.length = LeanVM.Protocol.Verifier.tables.length := by decide
    obtain ⟨push, count⟩ := busBlocks_lengths l.tableLogHeights rows (by rw [heights]; simp [length, floors])
      length
    rw [← blocks] at push count
    exact ⟨push, count⟩
  obtain ⟨a, b⟩ := lengths built
  obtain ⟨c, d⟩ := lengths built'
  exact ⟨a.trans c.symm, b.trans d.symm⟩

end VerifierCircuit.Proof
