module

public import VerifierCircuit.Proof.SizesUAnnouncedClaimsLog
public import VerifierCircuit.Proof.SizesUAnnouncedClaimsSpan
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.ReduceOption
import Batteries.Control.Lemmas

/-! # The stack one-hot of constant entries

A stack one-hot of constant entries with two or more entries comes from a stack total whose power is a constant
(`logSize_constant`). The power is the product of the spans of the stacked kappas, and a span of a kappa with separate
entries is a constant only where the kappa has one value (`power_cells`). So each stacked kappa has one value
(`layOut_single`), the least and the largest stack log agree, and the stack one-hot has one entry
(`stacking_constantStack`, `readAnnouncedU_constantStack`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables gpow)

attribute [local instance] lexOrd

private theorem order_lift {α : Type} {f : Build α} {order order' : Order} {s t : Builder} {a : α}
    (run : ((liftM f : StateT Order Build α).run order).run s = some ((a, order'), t)) :
    f.run s = some (a, t) ∧ order' = order := by
  rw [show (liftM f : StateT Order Build α).run order = (do let a ← f; pure (a, order)) from rfl] at run
  obtain ⟨b, u, h, run⟩ := run_bind run
  cases run
  exact ⟨h, rfl⟩

private theorem order_option {α : Type} {o : Option α} {order order' : Order} {s t : Builder} {a : α}
    (run : ((liftM o : StateT Order Build α).run order).run s = some ((a, order'), t)) :
    o = some a ∧ order' = order ∧ t = s := by
  cases o <;> cases run
  exact ⟨rfl, rfl, rfl⟩

private theorem span_run {table : Std.TreeMap Source Kappa} {x : Source × Nat} {order order' : Order}
    {s t : Builder} {y : Val}
    (run : (((fun ((kappa, count) : Source × Nat) =>
      (do power (← liftM table[kappa]?).oneHot count : StateT Order Build Val)) x).run order).run s =
        some ((y, order'), t)) :
    ∃ kappa, table[x.1]? = some kappa ∧ (power kappa.oneHot x.2).run s = some (y, t) := by
  obtain ⟨source, count⟩ := x
  dsimp only at run
  cases hk : table[source]? with
  | none => rw [hk] at run; cases run
  | some kappa =>
    rw [hk] at run
    exact ⟨kappa, rfl, (order_lift (f := power kappa.oneHot count) (order := order) run).1⟩

/-- A run of `mapM` on an order relates each input to its output where each step that starts at `N` or more values
does, and grows the values. -/
private theorem order_mapM {α β : Type} {f : α → StateT Order Build β} {R : α → β → Prop} (N : Nat)
    (hf : ∀ x {order order' : Order} {s t : Builder} {y : β}, ((f x).run order).run s = some ((y, order'), t) →
      N ≤ s.values.size → R x y ∧ s.values.size ≤ t.values.size) :
    ∀ (xs : List α) {order order' : Order} {s t : Builder} {ys : List β},
      ((xs.mapM f).run order).run s = some ((ys, order'), t) → N ≤ s.values.size → List.Forall₂ R xs ys
  | [], _, _, _, _, _, hrun, _ => by cases hrun; exact .nil
  | x :: xs, _, _, _, _, _, hrun, le => by
    rw [List.mapM_cons] at hrun
    obtain ⟨y, mid, u, first, hrun⟩ := order_run_bind hrun
    obtain ⟨zs, mid', w, rest, hrun⟩ := order_run_bind hrun
    cases hrun
    obtain ⟨r, g⟩ := hf x first le
    exact .cons r (order_mapM N hf xs rest (le.trans g))

private theorem chain_head {k : Source} : ∀ {g : List Source}, g.IsChain (fun a b => (a == b) = true) → k ∈ g →
    g.head? = some k
  | [], _, m => by simp at m
  | [a], _, m => by simp at m; simp [m]
  | a :: b :: rest, h, m => by
    rw [List.isChain_cons_cons] at h
    have ab : a = b := by simpa using h.1
    subst ab
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · simpa using chain_head h.2 m

/-- Each kappa of a run of `Order.layOut` whose total power is a constant has one value, where the kappas of the order
have separate entries below the values at the start and the list is shorter than the order of `x`. -/
theorem layOut_single (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (cells : ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa →
      SpanCells s.values.size kappa.oneHot)
    (short : kappas.length < 2 ^ 64 - 1)
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) (constant : r.2.power.cells = none) :
    ∀ k ∈ kappas, ∀ kappa, order.kappas[k]? = some kappa → kappa.oneHot.entries.length = 1 := by
  unfold Order.layOut at run
  obtain ⟨_, _, _, e, run⟩ := order_run_bind run
  cases e
  obtain ⟨sizes, _, _, e, run⟩ := order_run_bind run
  generalize LeanVM.Protocol.Verifier.stackOffsets _ = offsets at run
  obtain ⟨indices, _⟩ := offsets
  dsimp only at run
  obtain ⟨groups, o1, u1, hg, run⟩ := order_run_bind run
  obtain ⟨spans, o2, u2, hs, run⟩ := order_run_bind run
  obtain ⟨_, o3, u3, -, run⟩ := order_run_bind run
  obtain ⟨p, o4, u4, hp, run⟩ := order_run_bind run
  cases run
  dsimp only at constant
  obtain ⟨found, e1, e2⟩ := order_option e
  rw [e1, e2] at hg
  obtain ⟨hgroups, e3, e4⟩ := order_option hg
  rw [e3, e4] at hs
  obtain ⟨hp, -⟩ := order_lift hp
  have groupOf := mapM_forall₂ hgroups
  have facts : ∀ x ∈ groups, 0 < x.2 ∧ x.2 < 2 ^ 64 - 1 := by
    intro x m
    obtain ⟨g, mg, hx⟩ := forall₂_mem groupOf m
    obtain ⟨h, hh, rfl⟩ : ∃ h, g.head? = some h ∧ x = (h, g.length) := by
      cases eh : g.head? with
      | none => simp [eh] at hx
      | some h => exact ⟨h, rfl, by simpa [eh, eq_comm] using hx⟩
    have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem_splitBy mg)
    have le : g.length ≤ kappas.length := by
      conv_rhs => rw [← List.flatten_splitBy (fun x1 x2 => x1 == x2) kappas]
      rw [List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem mg)
    exact ⟨pos, by omega⟩
  have spansOf := order_mapM (f := fun ((kappa, count) : Source × Nat) =>
      (do power (← liftM order.kappas[kappa]?).oneHot count : StateT Order Build Val))
    (R := fun (x : Source × Nat) (y : Val) => x ∈ groups →
      y.cells = none → (∀ kappa, order.kappas[x.1]? = some kappa → kappa.oneHot.entries.length = 1) ∧ y.offset ≠ 0)
    s.values.size (fun x order₁ order₂ s' t' y hrun le => by
      obtain ⟨kappa, hk, hpow⟩ := span_run hrun
      refine ⟨fun m hy => ?_, grows (power_ports (inv := growthInvariant) _ _) hpow⟩
      obtain ⟨pos, short⟩ := facts x m
      rcases power_cells hpow ((cells _ _ hk).mono le) pos short with c | ⟨one, -, nz⟩
      · simp [hy] at c
      · exact ⟨fun kappa' h => by rw [hk] at h; cases h; exact one, nz⟩) groups hs (Nat.le_refl _)
  have spanFacts : ∀ y ∈ spans, y.cells = none →
      ∃ x ∈ groups, (∀ kappa, order.kappas[x.1]? = some kappa → kappa.oneHot.entries.length = 1) ∧ y.offset ≠ 0 :=
    fun y m hy => by
      obtain ⟨x, mx, h⟩ := forall₂_mem spansOf m
      exact ⟨x, mx, h mx hy⟩
  obtain ⟨-, allNone⟩ := product_none hp (fun _ => one_ne_zero)
    (fun y m hy => let ⟨_, _, _, nz⟩ := spanFacts y m hy; nz) constant
  intro k mk kappa hk
  obtain ⟨g, mg, kg⟩ : ∃ g ∈ kappas.splitBy (fun x1 x2 => x1 == x2), k ∈ g := by
    have := mk
    rw [← List.flatten_splitBy (fun x1 x2 => x1 == x2) kappas] at this
    exact List.mem_flatten.mp this
  have head := chain_head (List.isChain_of_mem_splitBy mg) kg
  obtain ⟨x, mx, hx⟩ := forall₂_mem groupOf.flip mg
  simp only [head] at hx
  simp at hx
  subst hx
  obtain ⟨y, my, hy⟩ := forall₂_mem spansOf.flip mx
  exact (hy mx (allNone y my)).1 kappa hk

/-- A one-hot of one value has the constant one as its entry. -/
theorem oneHot_single {d : Nat} {s t : Builder} {o : OneHot} (run : (OneHot.new d d d).run s = some (o, t)) :
    o.entries = [.constant 1] := by
  have len : BuildReturns (booleans ((List.range (log2Ceil (d - d + 1))).map (d - d).testBit))
      (fun bs => bs.length = 0) := by
    unfold booleans
    exact BuildReturns.bind ⟨fun run => mapM_run_length _ _ run⟩ fun bits h =>
      BuildReturns.skip _ fun _ => BuildReturns.pure (by simp [h, show log2Ceil 1 = 0 from rfl])
  unfold OneHot.new at run
  obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  obtain ⟨bits, _, hb, run⟩ := Pins.Front.build_bind run
  obtain ⟨entries, _, he, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  cases run
  rw [List.length_eq_zero_iff.mp (len.run hb)] at he
  cases he
  simp

private theorem stacked_short (b : Nat) : (columnKappaSources b).reduceOption.length < 2 ^ 64 - 1 := by
  refine lt_of_le_of_lt (List.reduceOption_length_le _) ?_
  rw [show (columnKappaSources b).length = (columnKappaSources 0).length by simp [columnKappaSources]]
  decide +kernel

/-- The stack one-hot of each run of `Stacking.new` has one entry where its entries are constants, if the memory and
the table one-hots have separate entries below the values at the start. -/
theorem stacking_constantStack {memory : OneHot} {heights : List OneHot} {l : Layout} {s t : Builder} {st : Stacking}
    (hm : SpanCells s.values.size memory) (hh : ∀ o ∈ heights, SpanCells s.values.size o)
    (run : (Stacking.new memory heights l).run s = some (st, t)) :
    (∀ x ∈ st.stack.entries, x.cells = none) → st.stack.entries.length = 1 := by
  have nonempty := (stacking_new_runs run).1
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
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 hStack nonempty ⊢
  clear * - hm hh hOrder h1 hStack nonempty
  obtain ⟨blocks1, total1⟩ := r1
  dsimp only at hStack
  intro constant
  have grown := grows (Order.new_ports (inv := growthInvariant) _ _ _) hOrder
  have each := order_new_each (SpanCells s.values.size) hm hh (fun o d h => h)
    (fun d _ _ _ r => by
      refine ⟨.inl (by rw [oneHot_single r]; rfl), fun x m c hc => ?_⟩
      rw [oneHot_single r, List.mem_singleton] at m
      subst m
      cases hc) hOrder
  by_contra ne
  have two : 2 ≤ stack.entries.length := by
    match stack.entries, nonempty, ne with
    | [], n, _ => exact absurd rfl n
    | [_], _, n => exact absurd rfl n
    | _ :: _ :: _, _, _ => simp
  have powerNone := logSize_constant hStack two constant
  dsimp only at powerNone
  have single := layOut_single _ (fun source kappa hk => (each source kappa hk).mono grown)
    (stacked_short l.logBytecode) h1 powerNone
  obtain ⟨sizes, found, low1, high1⟩ := layOut_totals _ h1
  have same : (sizes.map fun o => 2 ^ o.high) = sizes.map fun o => 2 ^ o.low := by
    refine List.map_congr_left fun o mo => ?_
    obtain ⟨k, mk, h⟩ := forall₂_mem found mo
    obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    have := single k mk kappa hk
    simp [OneHot.high, this]
  have high := logSize_high hStack
  have low := (logSize_low _ _).run hStack
  dsimp only at high low
  rw [high1, same, ← low1] at high
  have mono : log2Ceil (min total1.low (2 ^ l.stackLog)) ≤ log2Ceil total1.low :=
    (log2Ceil_le _ _).mpr ((Nat.min_le_left _ _).trans ((log2Ceil_le _ _).mp (Nat.le_refl _)))
  simp only [OneHot.high] at high
  omega

private theorem heights_spanCells {f : Nat → Build OneHot}
    (hf : ∀ n {s t : Builder} {o : OneHot}, (f n).run s = some (o, t) →
      SpanCells t.values.size o ∧ s.values.size ≤ t.values.size) :
    ∀ (xs : List Nat) {s t : Builder} {os : List OneHot}, (xs.mapM f).run s = some (os, t) →
      (∀ o ∈ os, SpanCells t.values.size o) ∧ s.values.size ≤ t.values.size
  | [], _, _, _, hrun => by cases hrun; simp
  | x :: xs, _, _, _, hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨o, u, first, hrun⟩ := Pins.Front.build_bind hrun
    obtain ⟨os, w, rest, hrun⟩ := Pins.Front.build_bind hrun
    cases hrun
    obtain ⟨c, g⟩ := hf x first
    obtain ⟨cs, gs⟩ := heights_spanCells hf xs rest
    refine ⟨fun o' m => ?_, g.trans gs⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact c.mono gs
    · exact cs o' m

/-- The stack one-hot of each run of the size gadget has one entry where its entries are constants. -/
theorem readAnnouncedU_constantStack (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x =>
      (∀ y ∈ x.1.stacking.stack.entries, y.cells = none) → x.1.stacking.stack.entries.length = 1) := by
  rw [readAnnouncedU_form]
  refine WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c => BuildReturns.liftWalk ⟨fun {s b x} run => ?_⟩
  unfold sizesOf announcedSize at run
  simp only [bind_assoc, pure_bind, counts_form] at run
  obtain ⟨memory, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u5, h5, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u6, h6, run⟩ := Pins.Front.build_bind run
  obtain ⟨heights, u7, h7, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u8, h8, run⟩ := Pins.Front.build_bind run
  obtain ⟨st, u9, h9, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  cases run
  have g2 := grows (OneHot.select_ports (inv := growthInvariant) _ _) h2
  have g3 := grows (KeepsPorts.assertEq (inv := growthInvariant) _ _) h3
  have g4 := grows (OneHot.new_ports (inv := growthInvariant) _ _ _) h4
  have g5 := grows (OneHot.select_ports (inv := growthInvariant) _ _) h5
  have g6 := grows (KeepsPorts.assertEq (inv := growthInvariant) _ _) h6
  obtain ⟨hh, g7⟩ := heights_spanCells (fun _ _ _ _ run =>
    ⟨oneHot_new_spanCells run, grows (OneHot.new_ports (inv := growthInvariant) _ _ _) run⟩) _ h7
  have g8 := grows (ports_mapM (fun _ => rowCountU_ports (inv := growthInvariant) _ _ _) _) h8
  exact stacking_constantStack ((oneHot_new_spanCells h1).mono (by omega))
    (fun o m => (hh o m).mono g8) h9

end VerifierCircuit.Proof
