module

public import VerifierCircuit.Proof.StackUPlaceReplaySlots
public import VerifierCircuit.Proof.SizesUStack
import VerifierCircuit.Proof.StackUPlaceSteps
import Mathlib.Data.List.ReduceOption
import Batteries.Control.Lemmas

/-! # The honest run of the placements

`Placements.new st L` records for any hints where the data of the stacking fits (`NewFits`). Its checks hold where the
stacking reads its honest values (`StackingHonest`, open), and its placements are bounded and in shape
(`PlacementsShape`) (`placements_honestly`). From an honest builder it leaves an honest builder (`placements_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout gpow keccakSlot qkeccak qkeccakSlotBits)

attribute [local instance] lexOrd

/-- The committed blocks of the stacking with their columns. -/
def committedBlocks (st : Stacking) : List (Nat × Block) :=
  st.columns.zipIdx.filterMap fun x => Option.map (fun b => (x.2, b)) x.1

/-- The committed blocks in the slots of q_keccak. -/
def slotBlocks (st : Stacking) : List (Nat × Block) :=
  (committedBlocks st).filter fun x => (keccakSlot x.1).isSome

/-- The committed blocks outside the slots of q_keccak, which `Placements.new` places in the stack. -/
def stackedBlocks (st : Stacking) : List Block :=
  ((committedBlocks st).filter fun x => !(keccakSlot x.1).isSome).map Prod.snd

/-- The data of a stacking that `Placements.new st L` needs to record for any hints and to keep its places in shape. -/
structure NewFits (st : Stacking) (L : Layout) : Prop where
  /-- Each one-hot holds its value in its range, so that the window above reads `[k ≥ value]`, and the mask has a bit
  below the top of the one-hot, which the window above reads. -/
  kappas : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    kappa.oneHot.low ≤ kappa.oneHot.value ∧ kappa.oneHot.value ≤ kappa.oneHot.high ∧
      kappa.oneHot.high ≤ kappa.mask.length
  /-- q_keccak has a block, which the slots of q_keccak look up. -/
  qkBlock : ∃ qk, st.columns[qkeccak]? = some (some qk)
  /-- Each run of the stacked blocks fits the stack. -/
  stack : ∀ run ∈ (stackedBlocks st).splitBy (fun a b => a.kappa == b.kappa), RunFits st.kappas st.stack.high run
  /-- Where each power of the slots is a constant, it is `x^index` with the index below `2^stack.high`, the value that
  `exponentBits` expects, and its kappa is known, so that its place has a window above. -/
  slotsFixed : (∀ x ∈ slotBlocks st, x.2.power.cells = none) → ∀ x ∈ slotBlocks st,
    x.2.power = .constant (gpow x.2.index) ∧ x.2.index < 2 ^ st.stack.high ∧ ∃ k, st.kappas[x.2.kappa]? = some k
  /-- Else the group of q_keccak fits the stack, and the kappa of each slot keeps the bits of its slot in the stack. -/
  slotsGrouped : (∃ x ∈ slotBlocks st, x.2.power.cells.isSome) →
    (∀ qk, st.columns[qkeccak]? = some (some qk) → GroupFits st.kappas st.stack.high [qk]) ∧
      ∀ x ∈ slotBlocks st, ∃ k, st.kappas[x.2.kappa]? = some k ∧ k.oneHot.high + qkeccakSlotBits ≤ st.stack.high
  /-- Each run of the push blocks fits the bus. -/
  push : ∀ run ∈ st.sides[0].splitBy (fun a b => a.kappa == b.kappa), RunFits st.kappas st.depth.high run
  /-- Each run of the count blocks fits the bus. -/
  count : ∀ run ∈ st.sides[1].splitBy (fun a b => a.kappa == b.kappa), RunFits st.kappas st.depth.high run
  /-- The tables of each side are blocks of the side, as the guards of `Placements.new` ask. -/
  tables : L.push.length ≤ st.sides[0].length ∧ L.count.length ≤ st.sides[1].length

/-- Open, for SIZES-STACKING (`Stacking.new`). The honest values of a stacking that the checks of `Placements.new`
read. Inside its one-hot and below the size of the windows above, the mask of each kappa reads `[k < value]`. The step
of each kappa reads `x^(2^value)`. The power of each stacked block and of each block of the push and count sides reads
`x^index`. -/
structure StackingHonest (w : Word → UInt64) (st : Stacking) : Prop where
  masks : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → ∀ k (h : k < kappa.mask.length),
    kappa.oneHot.low ≤ k → k < kappa.oneHot.high → k < max st.stack.high st.depth.high →
      eval w kappa.mask[k] = if k < kappa.oneHot.value then 1 else 0
  steps : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    eval w kappa.step = gpow (2 ^ kappa.oneHot.value)
  stack : ∀ b ∈ stackedBlocks st, eval w b.power = gpow b.index
  sides : ∀ side : Fin 2, ∀ b ∈ st.sides[side], eval w b.power = gpow b.index

/-- The shape of the placements of `Placements.new st L` that the weights of the stack and of the bus look up. The
kappas are those of the stacking. The stack is cube 0 of `stack.high` coordinates, and the push and count sides are the
cubes 1 and 2 of `depth.high` coordinates. Each group and each place fits its cube, and q_keccak has a place. The push
side is held twice. The first part of each side has the blocks of the side before its tables. No push selectors are
stored. -/
structure PlacementsShape (st : Stacking) (L : Layout) (P : Placements) : Prop where
  kappas : P.kappas = st.kappas
  stackGroups : ∀ group ∈ P.groups[0], GroupShape P st.stack.high group
  pushGroups : ∀ group ∈ P.groups[1], GroupShape P st.depth.high group
  countGroups : ∀ group ∈ P.groups[2], GroupShape P st.depth.high group
  columns : ∀ place ∈ P.columns.reduceOption, PlaceShape P 0 st.stack.high place
  qkeccak : P.commits qkeccak
  sides : ∃ push count : Vector (List Place) 2, P.sides = #v[push, push, count] ∧
    push[0].length = st.sides[0].length - L.push.length ∧ count[0].length = st.sides[1].length - L.count.length ∧
    (∀ part ∈ push.toList, ∀ place ∈ part, PlaceShape P 1 st.depth.high place) ∧
    ∀ part ∈ count.toList, ∀ place ∈ part, PlaceShape P 2 st.depth.high place
  pushed : P.pushed = none

/-- The window above of a kappa reads `[k ≥ value]` for each `k` below `top`. -/
private theorem above_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} (kappa : Kappa)
    (hm : ListBound kappa.mask s) (top : Nat) (lowValue : kappa.oneHot.low ≤ kappa.oneHot.value)
    (valueHigh : kappa.oneHot.value ≤ kappa.oneHot.high) (maskLength : kappa.oneHot.high ≤ kappa.mask.length)
    (masks : ∀ w, Agrees w s → pre w → ∀ k (h : k < kappa.mask.length), kappa.oneHot.low ≤ k →
      k < kappa.oneHot.high → k < top → eval w kappa.mask[k] = if k < kappa.oneHot.value then 1 else 0) :
    Honestly s ((List.range top).mapM fun k =>
        if k < kappa.oneHot.low then pure (Val.constant 0)
        else if k ≥ kappa.oneHot.high then pure (Val.constant 1)
        else do (Val.constant 1).add (← liftM kappa.mask[k]?))
      (fun above t => above.length = top ∧ ListBound above t)
      (fun w above => above.map (eval w) = (List.range top).map fun k => if kappa.oneHot.value ≤ k then 1 else 0)
      pre := by
  refine (Honestly.mapM _ (List.range top) (fun _ a t => ValBound a t)
    (fun w k a => eval w a = if kappa.oneHot.value ≤ k then 1 else 0) (fun h k => valBound_grow h k.size) hs ?_).imp
    (fun _ _ h => h) (fun as t _ _ rel => ⟨by simpa using rel.length_eq.symm, fun v hv => ?_⟩)
    fun w as _ _ rel => (forall₂_map (rel.imp fun {_ _} h => h.symm)).symm
  · intro k hk t ht kt
    have klt : k < top := List.mem_range.mp hk
    split
    · exact Honestly.pure ht (constant_bound _ t) fun w _ _ => by
        rw [eval_constant]
        split <;> first | rfl | omega
    split
    · exact Honestly.pure ht (constant_bound _ t) fun w _ _ => by
        rw [eval_constant]
        split <;> first | rfl | omega
    rename_i low high
    have lt : k < kappa.mask.length := by omega
    have hm' : ValBound kappa.mask[k] t := valBound_grow (hm _ (List.getElem_mem lt)) kt.size
    rw [List.getElem?_eq_getElem lt]
    refine (Honestly.ofCheckedReplay (add_checked ht (constant_bound 1 t) hm')
      (add_replay ht _ _ (constant_bound 1 t) hm')).imp (fun _ _ h => h) (fun _ _ _ _ h => h.1)
      fun w a hw hp ha => ?_
    rw [ha, eval_constant, masks w (kt.agrees hw) hp k lt (by omega) (by omega) klt]
    split <;> split <;> first | omega | simp [CharTwo.add_self_eq_zero]
  · obtain ⟨_, -, h⟩ := forall₂_mem_right rel hv
    exact h

/-- `Placements.new st L` gives bounded placements in shape (`PlacementsShape`). It records for any hints where the
cells of the stacking are bounded and its data fits (`NewFits`). Its checks hold where the stacking reads its honest
values (`StackingHonest`). -/
theorem placements_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} (st : Stacking)
    (L : Layout) (bound : StackingBound st s) (fits : NewFits st L)
    (values : ∀ w, Agrees w s → pre w → StackingHonest w st) :
    Honestly s (Placements.new st L) (fun P t => PlacementsBound P t ∧ PlacementsShape st L P) (fun _ _ => True)
      pre := by
  unfold Placements.new
  dsimp only
  refine (Honestly.mapM _ st.kappas.toList (fun (x : Source × Kappa) (y : Source × List Val) t => y.1 = x.1 ∧
      y.2.length = max st.stack.high st.depth.high ∧ ListBound y.2 t)
    (fun w (x : Source × Kappa) (y : Source × List Val) =>
      y.2.map (eval w) = (List.range y.2.length).map fun k => if x.2.oneHot.value ≤ k then 1 else 0)
    (fun ⟨a, b, c⟩ k => ⟨a, b, listBound_grow c k.size⟩) hs ?_).seq fun aboveWindow t ht kt windows => ?_
  · intro x hx t ht kt
    obtain ⟨source, kappa⟩ := x
    have hk : st.kappas[source]? = some kappa := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx
    obtain ⟨lowValue, valueHigh, maskLength⟩ := fits.kappas source kappa hk
    refine (above_honestly ht kappa (listBound_grow (bound.2.2.2.1 source kappa hk).2.1 kt.size) _ lowValue valueHigh
      maskLength fun w hw hp => (values w (kt.agrees hw) hp).masks source kappa hk).seq
      fun above u hu _ ⟨alen, ab⟩ => Honestly.pure hu ⟨rfl, alen, ab⟩ fun w _ h => ?_
    simpa [alen] using h.2
  -- The windows above and the first placements.
  have keys : aboveWindow.map Prod.fst = st.kappas.toList.map Prod.fst := forall₂_keys (windows.imp fun {_ _} h => h.1)
  have distinct : aboveWindow.Pairwise fun a b => a.1 ≠ b.1 := by
    have := (Std.TreeMap.distinct_keys_toList (t := st.kappas)).imp fun h e =>
      h (Std.LawfulEqCmp.compare_eq_iff_eq.mpr e)
    rw [← List.pairwise_map (R := (· ≠ ·)), keys, List.pairwise_map]
    exact this
  set P0 : Placements := ⟨st.kappas, Std.TreeMap.ofList aboveWindow compare, #v[[], [], []],
    List.replicate st.columns.length none, #v[#v[[], []], #v[[], []], #v[[], []]], none⟩ with hP0def
  have aboveAt : ∀ (source : Source) (above : List Val), P0.aboveWindow[source]? = some above →
      above.length = max st.stack.high st.depth.high ∧ ListBound above t := by
    intro source above e
    obtain ⟨_, _, -, len, b⟩ := forall₂_mem_right windows ((treeMap_ofList_getElem? distinct).mp e)
    exact ⟨len, b⟩
  have aboves : ∀ (source : Source) (kappa : Kappa), P0.kappas[source]? = some kappa →
      ∃ above, P0.aboveWindow[source]? = some above ∧ above.length = max st.stack.high st.depth.high := by
    intro source kappa hk
    obtain ⟨⟨source', above⟩, hy, e, len, -⟩ :=
      forall₂_mem_right windows.flip (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk)
    dsimp only at e
    subst e
    exact ⟨above, (treeMap_ofList_getElem? distinct).mpr hy, len⟩
  have aboveStack : ∀ (source : Source) (kappa : Kappa), P0.kappas[source]? = some kappa →
      ∃ above, P0.aboveWindow[source]? = some above ∧ st.stack.high ≤ above.length := fun source kappa hk =>
    let ⟨above, ha, len⟩ := aboves source kappa hk
    ⟨above, ha, by rw [len]; exact le_max_left _ _⟩
  have aboveDepth : ∀ (source : Source) (kappa : Kappa), P0.kappas[source]? = some kappa →
      ∃ above, P0.aboveWindow[source]? = some above ∧ st.depth.high ≤ above.length := fun source kappa hk =>
    let ⟨above, ha, len⟩ := aboves source kappa hk
    ⟨above, ha, by rw [len]; exact le_max_right _ _⟩
  have honestAt : ∀ w, Agrees w t → pre w ∧ List.Forall₂ (fun (x : Source × Kappa) (y : Source × List Val) =>
      y.2.map (eval w) = (List.range y.2.length).map fun k => if x.2.oneHot.value ≤ k then 1 else 0)
        st.kappas.toList aboveWindow → StackingHonest w st ∧ KappasHonest w P0 := by
    intro w hw ⟨hp, rel⟩
    have honest := values w (kt.agrees hw) hp
    refine ⟨honest, fun source kappa above hk ha => ⟨?_, honest.steps source kappa hk⟩⟩
    obtain ⟨⟨source', kappa'⟩, hx, ⟨e, -⟩, reads⟩ :=
      forall₂_mem_right (forall₂_and windows rel) ((treeMap_ofList_getElem? distinct).mp ha)
    dsimp only at e reads
    subst e
    have same := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx
    rw [hk] at same
    cases same
    exact reads
  have hP0 : PlacementsBound P0 t := by
    refine ⟨fun k x e => ?_, fun k x e => (aboveAt k x e).2, ?_, ?_, ?_, fun _ _ e => nomatch e⟩
    · obtain ⟨a, b, c⟩ := bound.2.2.2.1 k x e
      exact ⟨a.grow kt.size, listBound_grow b kt.size, valBound_grow c kt.size⟩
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
  refine Honestly.seq (B := fun r u => PlacementsBound r.2 u ∧ PlacementsShape st L r.2) (P := fun _ _ => True) ?_
    fun r u hu _ h => Honestly.pure hu h fun _ _ _ => trivial
  -- The committed blocks, split into the slots of q_keccak and the stacked blocks.
  generalize hblocks : (List.filterMap (fun x => Option.map (fun x_1 => (x.2, x_1)) x.1) st.columns.zipIdx) = blocks
  generalize hsplit : blocks.partition (fun x => (keccakSlot x.1).isSome) = split
  obtain ⟨slots, stacked⟩ := split
  dsimp only
  have parts : slots = blocks.filter (fun x => (keccakSlot x.1).isSome) ∧
      stacked = blocks.filter (fun x => !(keccakSlot x.1).isSome) := by
    rw [List.partition_eq_filter_filter] at hsplit
    cases hsplit
    exact ⟨rfl, rfl⟩
  have hmem : ∀ c b, (c, b) ∈ blocks ↔ st.columns[c]? = some (some b) := fun c b => hblocks ▸ committed_mem _ c b
  have stackedNodup : (stacked.map Prod.fst).Nodup :=
    (List.Sublist.map _ (parts.2 ▸ List.filter_sublist)).nodup (hblocks ▸ committed_nodup _)
  have stackedEq : stacked.map Prod.snd = stackedBlocks st := by rw [parts.2, ← hblocks]; rfl
  have slotsEq : slots = slotBlocks st := by rw [parts.1, ← hblocks]; rfl
  have powers : ∀ x ∈ blocks, ValBound x.2.power t := by
    intro x hx
    subst hblocks
    obtain ⟨⟨block, c⟩, hm, e⟩ := List.mem_filterMap.mp hx
    cases block with
    | none => cases e
    | some b =>
      cases e
      exact valBound_grow (bound.2.2.2.2.1 _ (List.fst_mem_of_mem_zipIdx hm) b rfl) kt.size
  have sideBound : ∀ i : Fin 2, ∀ b ∈ st.sides[i], ValBound b.power t :=
    fun i b hb => valBound_grow (bound.2.2.2.2.2 _ (by simp) b hb) kt.size
  -- The stacked blocks.
  refine Honestly.stateSeq (place_honestly ht hP0 (by decide) (stacked.map Prod.snd) st.stack.high
    aboveStack
    (by rw [stackedEq]; exact fits.stack)
    (fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      rw [parts.2] at hx
      exact powers x (List.mem_of_mem_filter hx))
    fun w hw hp => ⟨(honestAt w hw hp).2, fun b hb => (honestAt w hw hp).1.stack b (by rw [← stackedEq]; exact hb)⟩)
    fun r1 t1 ht1 kt1 ⟨hb1, ⟨more1, e1, hmore1⟩, len1, places1⟩ => ?_
  obtain ⟨places, P1⟩ := r1
  dsimp only at e1 len1 places1 hb1 ⊢
  subst e1
  refine Honestly.stateQuiet (setColumns_run _ _ _) ?_
  obtain ⟨qk, qkColumn⟩ := fits.qkBlock
  refine Honestly.stateOption (a := qk) (by simp [qkColumn]) ?_
  have qkSlot : keccakSlot qkeccak = none := by decide
  have qkMem : (qkeccak, qk) ∈ stacked := by
    rw [parts.2, List.mem_filter]
    exact ⟨(hmem _ _).mpr qkColumn, by simp [qkSlot]⟩
  have qkStacked : qk ∈ stackedBlocks st := by
    rw [← stackedEq]
    exact List.mem_map_of_mem qkMem
  obtain ⟨qkRun, hqkRun, qkIn⟩ := run_of_mem qkStacked
  have placesLen : places.length = stacked.length := by simpa using len1
  -- The places of the stacked columns.
  have hP2 := hb1.setColumns ((stacked.zip places).map fun x => (x.1.1, x.2)) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (places1 _ (List.of_mem_zip hy).2).1
  rw [List.foldl_map] at hP2
  refine Honestly.stateSeq (placeSlots_honestly ht1 hP2 slots qk qkeccakSlotBits st.stack.high ?_ ?_
    aboveStack
    (fun x hx => by rw [parts.1, List.mem_filter] at hx; exact hx.2)
    (valBound_grow (powers _ ((hmem _ _).mpr qkColumn)) kt1.size)
    ((fits.stack qkRun hqkRun).constants qk qkIn)
    (fun none => by subst slotsEq; exact fits.slotsFixed none)
    (fun cells => by subst slotsEq; exact ⟨(fits.slotsGrouped cells).1 qk qkColumn, (fits.slotsGrouped cells).2⟩)
    fun w hw hp => ⟨(honestAt w ((kt1).agrees hw) hp.1).2, (honestAt w (kt1.agrees hw) hp.1).1.stack qk qkStacked⟩)
    fun r4 t4 ht4 kt4 ⟨hb4, kept4⟩ => ?_
  · intro place mem
    rcases mem_foldlSet mem with old | new
    · simp [P0] at old
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp new
      exact (places1 _ (List.of_mem_zip hx).2).2
  · refine foldlSet_isSome (by simp [P0]; exact (List.getElem?_eq_some_iff.mp qkColumn).1) (.inr ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp qkMem
    have ilt : i < places.length := placesLen ▸ (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨((qkeccak, qk), places[i]), List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨hi, List.getElem?_eq_getElem ilt⟩), rfl⟩
  -- The push and count sides.
  obtain ⟨⟨more4, cols4, e4, hmore4⟩, columns4, qkSome4⟩ := kept4
  obtain ⟨u4, P4⟩ := r4
  dsimp only at e4 hb4 columns4 qkSome4 ⊢
  subst e4
  simp only [fits.tables.1, fits.tables.2, guard_true, pure_bind, bind_assoc]
  refine Honestly.stateSeq (place_honestly ht4 hb4 (by decide) st.sides[0] st.depth.high
    aboveDepth
    fits.push (fun b hb => valBound_grow (sideBound 0 b hb) (kt1.trans kt4).size)
    fun w hw hp => ⟨(honestAt w ((kt1.trans kt4).agrees hw) hp.1.1).2,
      (honestAt w ((kt1.trans kt4).agrees hw) hp.1.1).1.sides 0⟩)
    fun r5 t5 ht5 kt5 ⟨hb5, ⟨more5, e5, hmore5⟩, len5, places5⟩ => ?_
  obtain ⟨framework5, P5⟩ := r5
  dsimp only at e5 len5 places5 hb5 ⊢
  subst e5
  refine Honestly.stateSeq (place_honestly ht5 hb5 (by decide) st.sides[1] st.depth.high
    aboveDepth
    fits.count (fun b hb => valBound_grow (sideBound 1 b hb) (kt1.trans (kt4.trans kt5)).size)
    fun w hw hp => ⟨(honestAt w ((kt1.trans (kt4.trans kt5)).agrees hw) hp.1.1.1).2,
      (honestAt w ((kt1.trans (kt4.trans kt5)).agrees hw) hp.1.1.1).1.sides 1⟩)
    fun r6 t6 ht6 kt6 ⟨hb6, ⟨more6, e6, hmore6⟩, len6, places6⟩ => ?_
  obtain ⟨framework6, P6⟩ := r6
  dsimp only at e6 len6 places6 hb6 ⊢
  subst e6
  rw [StateT.run_modify]
  refine Honestly.pure ht6 ⟨⟨hb6.kappas, hb6.above, hb6.groups, hb6.columns, ?_, hb6.pushed⟩, ?_⟩
    fun _ _ _ => trivial
  · intro side m parts n place o
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
      rcases n with rfl | rfl
      · exact (places5 place (List.mem_of_mem_take o)).1.grow kt6.size
      · exact (places5 place (List.mem_of_mem_drop o)).1.grow kt6.size
    · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
      rcases n with rfl | rfl
      · exact (places5 place (List.mem_of_mem_take o)).1.grow kt6.size
      · exact (places5 place (List.mem_of_mem_drop o)).1.grow kt6.size
    · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at n
      rcases n with rfl | rfl
      · exact (places6 place (List.mem_of_mem_take o)).1
      · exact (places6 place (List.mem_of_mem_drop o)).1
  refine ⟨rfl, fun group mem => ?_, fun group mem => ?_, fun group mem => ?_,
    fun place mem => (columns4 place mem).mono rfl rfl (by simp), qkSome4, ⟨_, _, rfl, by simp [len5], by simp [len6],
      fun part mem place mp => ?_, fun part mem place mp => ?_⟩, rfl⟩
  · simp [P0] at mem
    rcases mem with mem | mem
    · exact hmore1 group mem
    · exact hmore4 group mem
  · simp [P0] at mem
    exact hmore5 group mem
  · simp [P0] at mem
    exact hmore6 group mem
  · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (places5 place (List.mem_of_mem_take mp)).2.mono rfl rfl (by simp)
    · exact (places5 place (List.mem_of_mem_drop mp)).2.mono rfl rfl (by simp)
  · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (places6 place (List.mem_of_mem_take mp)).2
    · exact (places6 place (List.mem_of_mem_drop mp)).2

/-- From an honest builder, `Placements.new st L` leaves an honest builder with bounded placements in shape. It needs
the cells of the stacking bounded, its data to fit and each assignment of the start to read it honestly. -/
theorem placements_replay {s : Builder} (hs : Allocated s) (honest : Honest s) (st : Stacking) (L : Layout)
    (bound : StackingBound st s) (fits : NewFits st L) (values : ∀ w, Agrees w s → StackingHonest w st) :
    HonestBuild s (Placements.new st L) (fun P t => PlacementsBound P t ∧ PlacementsShape st L P) := by
  obtain ⟨P, t, hrun, ht, kt, hB, clause⟩ :=
    placements_honestly hs (pre := fun _ => True) st L bound fits fun w hw _ => values w hw
  exact ⟨P, t, hrun, ht, fun w hw => (clause w hw (honest w (kt.agrees hw)) trivial).1, kt.size,
    fun _ hw => kt.agrees hw, hB⟩

end VerifierCircuit.Proof
