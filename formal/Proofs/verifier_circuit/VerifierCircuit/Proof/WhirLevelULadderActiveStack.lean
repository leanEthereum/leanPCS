module

public import VerifierCircuit.Proof.WhirLevelULadderActive
public import VerifierCircuit.Proof.FinishUPortsStacking
public import VerifierCircuit.Proof.FinishRecording
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUClassesReach

open LeanPCS

/-! # The stack one-hot of the size gadget

`logSize` gives the stack one-hot from the bits of `total - 1`. Where the power of the total has cells, the bits are new
words, and the entries are a product, sums of two products and the top bit. These are new gate outputs and a bit, so
the one-hot has separate cells. Where the power is a constant, the entries are constants (`logSize_cells`). The size
gadget gives the stack one-hot of `Stacking.new` to the ladder (`readAnnouncedU_stackCells`). A stack one-hot of
constant entries has one entry only by a fact of the range, which is the premise of `readAnnouncedU_levelsActive`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Layout)
open LeanPCS.Spec.VerifierCircuit.Universal (Range)

theorem grows {α : Type} {f : Build α} (h : @KeepsPorts growthInvariant α f) {s t : Builder} {a : α}
    (run : f.run s = some (a, t)) : s.values.size ≤ t.values.size :=
  (KeepsPorts.eq (inv := growthInvariant) h run).size

private theorem ports_for {α β : Type} (xs : List α) (a : β) {f : α → β → Build (ForInStep β)}
    (h : ∀ x b, @KeepsPorts growthInvariant _ (f x b)) : @KeepsPorts growthInvariant _ (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact KeepsPorts.pure (inv := growthInvariant) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact KeepsPorts.bind (inv := growthInvariant) (h _ _) fun step => by
      cases step
      · exact KeepsPorts.pure (inv := growthInvariant) _
      · exact ih _

theorem ports_mapM {α β : Type} {f : α → Build β} (h : ∀ x, @KeepsPorts growthInvariant _ (f x)) :
    ∀ xs : List α, @KeepsPorts growthInvariant _ (xs.mapM f)
  | [] => KeepsPorts.pure (inv := growthInvariant) _
  | x :: xs => by
    rw [List.mapM_cons]
    exact KeepsPorts.bind (inv := growthInvariant) (h x) fun _ =>
      KeepsPorts.bind (inv := growthInvariant) (ports_mapM h xs) fun _ => KeepsPorts.pure (inv := growthInvariant) _

private theorem gate_new {p q r d : Ext} {s u t : Builder} (le : s.values.size ≤ u.values.size)
    (run : (gate p q r).run u = some (d, t)) : s.values.size ≤ d[0] ∧ d[0] < t.values.size :=
  ⟨(gate_first run).symm ▸ le, gate_bounded run d[0] (by simp)⟩

/-- A product of two values with cells is a new gate output. -/
private theorem mul_new {a b v : Val} {s t : Builder} (run : (a.mul b).run s = some (v, t))
    (ha : a.cells.isSome) (hb : b.cells.isSome) :
    ∃ d, v.cells = some d ∧ s.values.size ≤ d[0] ∧ d[0] < t.values.size := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hb
  simp only [Val.mul] at run
  split at run
  · obtain ⟨d, u, g, ret⟩ := Pins.Front.build_bind run
    cases ret
    exact ⟨d, rfl, gate_new (Nat.le_refl _) g⟩
  split at run
  · obtain ⟨d, u, g, ret⟩ := Pins.Front.build_bind run
    cases ret
    exact ⟨d, rfl, gate_new (Nat.le_refl _) g⟩
  obtain ⟨x', u, hl, run⟩ := Pins.Front.build_bind run
  have le := grows (limbs_ports (inv := growthInvariant) _) hl
  split at run
  · obtain ⟨d, w, g, ret⟩ := Pins.Front.build_bind run
    cases ret
    exact ⟨d, rfl, gate_new le g⟩
  · obtain ⟨y', w, hl', run⟩ := Pins.Front.build_bind run
    obtain ⟨d, w', g, ret⟩ := Pins.Front.build_bind run
    cases ret
    exact ⟨d, rfl, gate_new (le.trans (grows (limbs_ports (inv := growthInvariant) _) hl')) g⟩

/-- The bits of `booleans` are the next words, below the values after the run. -/
private theorem booleans_new {vs : List Bool} {s t : Builder} {bs : List Val}
    (run : (booleans vs).run s = some (bs, t)) :
    bs = (List.range' s.values.size vs.length).map Val.ofWord ∧ s.values.size + vs.length ≤ t.values.size := by
  unfold booleans at run
  obtain ⟨ws, u, hw, run⟩ := Pins.Front.build_bind run
  have all := Pins.frees_run (vs.map fun b => if b = true then (1 : UInt64) else 0) s
  rw [List.mapM_map] at all
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans all))
  obtain ⟨_, v, loop, ret⟩ := Pins.Front.build_bind run
  cases ret
  refine ⟨by simp only [List.length_map], ?_⟩
  have le := grows (ports_for _ _ fun _ _ => by
    repeat first | apply KeepsPorts.mul (inv := growthInvariant) | apply KeepsPorts.add (inv := growthInvariant)
                 | apply KeepsPorts.assertEq (inv := growthInvariant) | apply KeepsPorts.pure (inv := growthInvariant)
                 | apply KeepsPorts.bind (inv := growthInvariant) | intro x) loop
  simp only [Array.size_append, List.size_toArray, List.length_map] at le
  exact le

/-- The bits of `exponentBits` from bit 0 are constants, or the next words below the values after the run. -/
private theorem exponentBits_cases {power : Val} {e n : Nat} {s t : Builder} {bits : List Val}
    (run : (Universal.exponentBits power e 0 n).run s = some (bits, t)) :
    (∀ b ∈ bits, b.cells = none) ∨ ∃ v, bits = (List.range' v n).map Val.ofWord ∧ v + n ≤ t.values.size := by
  unfold Universal.exponentBits at run
  obtain ⟨pv, u, hv, run⟩ := Pins.Front.build_bind run
  split at run
  · left
    obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
    obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
    cases run
    intro b m
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
    rfl
  · right
    obtain ⟨hs, u1, hh, run⟩ := Pins.Front.build_bind run
    obtain ⟨pw, u2, hp, run⟩ := Pins.Front.build_bind run
    obtain ⟨_, u3, ha, run⟩ := Pins.Front.build_bind run
    cases run
    unfold Universal.hints at hh
    obtain ⟨_, u0, -, hh⟩ := Pins.Front.build_bind hh
    obtain ⟨bs, u4, hb, ret⟩ := Pins.Front.build_bind hh
    cases ret
    obtain ⟨rfl, le⟩ := booleans_new hb
    refine ⟨u0.values.size, by simp, ?_⟩
    have := grows (powerOf_ports (inv := growthInvariant) _) hp
    have := grows (KeepsPorts.assertEq (inv := growthInvariant) _ _) ha
    simp only [List.length_map, List.length_range', Nat.sub_zero] at le
    omega

/-- The first word of the cells of a value. -/
private def stamp (v : Val) : Option Nat := v.cells.map fun c => c[0]

/-- The products of constant bits are constants. -/
private theorem products_constant {bits : List Val} (hb : ∀ b ∈ bits, b.cells = none) :
    ∀ {ks : List Nat} {acc : List Val × Val} {s t : Builder} {r : List Val × Val},
    (ks.foldlM (fun (x : List Val × Val) k => do
        let bit ← liftM bits[k]?
        let one ← (Val.constant 1).add bit
        let product ← x.2.mul one
        pure (product :: x.1, product)) acc).run s = some (r, t) →
    (∀ x ∈ acc.1, x.cells = none) → acc.2.cells = none → ∀ x ∈ r.1, x.cells = none
  | [], _, _, _, _, run, h1, _ => by cases run; exact h1
  | k :: ks, acc, s, t, r, run, h1, h2 => by
    rw [List.foldlM_cons] at run
    obtain ⟨next, u, step, run⟩ := Pins.Front.build_bind run
    obtain ⟨bit, u1, hbit, step⟩ := Pins.Front.build_bind step
    obtain ⟨one, u2, hone, step⟩ := Pins.Front.build_bind step
    obtain ⟨product, u3, hprod, ret⟩ := Pins.Front.build_bind step
    cases ret
    have bitNone := hb bit (List.mem_of_getElem? ((liftM_returns _).run hbit))
    obtain ⟨rfl, -⟩ := Pins.add_none_left hone rfl
    have prodNone : product.cells = none := by
      rcases Pins.mul_none_left hprod h2 with ⟨-, rfl, -⟩ | ⟨y, hy, -⟩
      · rfl
      · simp [bitNone] at hy
    exact products_constant hb run (fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact prodNone
      · exact h1 x m) prodNone

/-- The products of new bits have cells with different first words below the values. The first product keeps the
cells of its bit, and each later product is a new gate output. -/
private theorem products_fresh {bits : List Val} {N : Nat} (hb : ∀ b ∈ bits, ∃ w, b = Val.ofWord w ∧ w < N) :
    ∀ {ks : List Nat} {acc : List Val × Val} {s t : Builder} {r : List Val × Val},
    (ks.foldlM (fun (x : List Val × Val) k => do
        let bit ← liftM bits[k]?
        let one ← (Val.constant 1).add bit
        let product ← x.2.mul one
        pure (product :: x.1, product)) acc).run s = some (r, t) →
    N ≤ s.values.size → (∀ x ∈ acc.1, ∃ c, x.cells = some c ∧ c[0] < s.values.size) →
    (acc.1.map stamp).Nodup → acc.2 = acc.1.head?.getD (.constant 1) →
    (∀ x ∈ r.1, ∃ c, x.cells = some c ∧ c[0] < t.values.size) ∧ (r.1.map stamp).Nodup ∧
      r.1.length = acc.1.length + ks.length
  | [], _, _, _, _, run, _, h1, h2, _ => by cases run; exact ⟨h1, h2, rfl⟩
  | k :: ks, acc, s, t, r, run, le, h1, h2, h3 => by
    rw [List.foldlM_cons] at run
    obtain ⟨next, u, step, run⟩ := Pins.Front.build_bind run
    obtain ⟨bit, u1, hbit, step⟩ := Pins.Front.build_bind step
    obtain ⟨one, u2, hone, step⟩ := Pins.Front.build_bind step
    obtain ⟨product, u3, hprod, ret⟩ := Pins.Front.build_bind step
    cases ret
    have le1 := grows (keepPorts_option (inv := growthInvariant) _) hbit
    obtain ⟨w, rfl, wlt⟩ := hb bit (List.mem_of_getElem? ((liftM_returns _).run hbit))
    obtain ⟨rfl, rfl⟩ := Pins.add_none_left hone rfl
    have le3 := grows (KeepsPorts.mul (inv := growthInvariant) _ _) hprod
    have fresh : ∃ c, product.cells = some c ∧ c[0] < u.values.size ∧ ∀ x ∈ acc.1, stamp x ≠ some c[0] := by
      cases e : acc.1 with
      | nil =>
        rw [e] at h3
        rw [h3] at hprod
        rcases Pins.mul_none_left hprod rfl with ⟨h, -⟩ | ⟨y, hy, hsc⟩
        · cases h
        obtain ⟨rfl, rfl⟩ := Pins.Front.scale_one hsc
        refine ⟨y, rfl, ?_, by simp⟩
        cases hy
        exact Nat.lt_of_lt_of_le wlt (le.trans le1)
      | cons h rest =>
        rw [e] at h3 h1
        obtain ⟨c, hc, -⟩ := h1 h (by simp)
        obtain ⟨d, hd, lo, hi⟩ := mul_new hprod (by rw [h3]; simp [hc]) rfl
        refine ⟨d, hd, hi, fun x m e' => ?_⟩
        obtain ⟨c', hc', lt⟩ := h1 x m
        simp only [stamp, hc', Option.map_some, Option.some.injEq] at e'
        rw [← e'] at lo
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le lt le1) lo)
    obtain ⟨c, hc, clt, apart⟩ := fresh
    obtain ⟨r1, r2, r3⟩ := products_fresh hb run (le.trans (le1.trans le3))
      (fun x m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨c, hc, clt⟩
        · obtain ⟨c', hc', lt⟩ := h1 x m
          exact ⟨c', hc', Nat.lt_of_lt_of_le lt (le1.trans le3)⟩)
      (by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun m => ?_, h2⟩
        obtain ⟨x, mx, ex⟩ := List.mem_map.mp m
        exact apart x mx (by rw [ex]; simp [stamp, hc]))
      rfl
    refine ⟨r1, r2, ?_⟩
    rw [r3, List.length_cons, List.length_cons]
    omega

/-- The sums of pairs of constants are constants. -/
private theorem adds_none : ∀ {ps : List (Val × Val)} {s t : Builder} {os : List Val},
    (ps.mapM fun (x : Val × Val) => x.1.add x.2).run s = some (os, t) →
    (∀ p ∈ ps, p.1.cells = none ∧ p.2.cells = none) → ∀ o ∈ os, o.cells = none
  | [], _, _, _, run, _ => by cases run; simp
  | p :: ps, s, t, os, run, h => by
    rw [List.mapM_cons] at run
    obtain ⟨o, u, first, run⟩ := Pins.Front.build_bind run
    obtain ⟨rest, v, hrest, ret⟩ := Pins.Front.build_bind run
    cases ret
    obtain ⟨rfl, -⟩ := Pins.add_none_left first (h p (by simp)).1
    intro o' m
    rcases List.mem_cons.mp m with rfl | m
    · exact (h p (by simp)).2
    · exact adds_none hrest (fun q m => h q (by simp [m])) o' m

/-- The sums of pairs with different cells are new gate outputs, in order. -/
private theorem adds_fresh : ∀ {ps : List (Val × Val)} {s t : Builder} {os : List Val},
    (ps.mapM fun (x : Val × Val) => x.1.add x.2).run s = some (os, t) →
    (∀ p ∈ ps, ∃ x y, p.1.cells = some x ∧ p.2.cells = some y ∧ x ≠ y) →
    (∀ o ∈ os, ∃ d, o.cells = some d ∧ s.values.size ≤ d[0]) ∧ (os.map stamp).Nodup
  | [], _, _, _, run, _ => by cases run; simp
  | p :: ps, s, t, os, run, h => by
    rw [List.mapM_cons] at run
    obtain ⟨o, u, first, run⟩ := Pins.Front.build_bind run
    obtain ⟨rest, v, hrest, ret⟩ := Pins.Front.build_bind run
    cases ret
    obtain ⟨x, y, hx, hy, ne⟩ := h p (by simp)
    rcases Pins.Front.add_run first hx hy with ⟨e, -⟩ | ⟨-, d, g, hd⟩
    · exact absurd e ne
    obtain ⟨lo, hi⟩ := gate_new (Nat.le_refl _) g
    obtain ⟨r1, r2⟩ := adds_fresh hrest (fun q m => h q (by simp [m]))
    refine ⟨fun o' m => ?_, ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨d, hd, lo⟩
      · obtain ⟨d', hd', lo'⟩ := r1 o' m
        exact ⟨d', hd', Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt lo hi)) lo'⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun m => ?_, r2⟩
      obtain ⟨o', mo', e⟩ := List.mem_map.mp m
      obtain ⟨d', hd', lo'⟩ := r1 o' mo'
      simp only [stamp, hd', hd, Option.map_some, Option.some.injEq] at e
      rw [e] at lo'
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hi lo')

private theorem zip_tail_append {c : Val} : ∀ {L : List Val} (h : L ≠ []),
    (L ++ [c]).zip (L ++ [c]).tail = L.zip L.tail ++ [(L.getLast h, c)]
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    have ih := zip_tail_append (c := c) (L := b :: rest) (by simp)
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
    rw [ih, List.getLast_cons_cons]

private theorem zip_tail_apart : ∀ {L : List Val}, (∀ x ∈ L, ∃ c, x.cells = some c) → (L.map stamp).Nodup →
    ∀ p ∈ L.zip L.tail, ∃ x y, p.1.cells = some x ∧ p.2.cells = some y ∧ x ≠ y
  | [], _, _, p, m => by simp at m
  | [_], _, _, p, m => by simp at m
  | a :: b :: rest, hc, nd, p, m => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at m
    rcases m with rfl | m
    · obtain ⟨x, hx⟩ := hc a (by simp)
      obtain ⟨y, hy⟩ := hc b (by simp)
      refine ⟨x, y, hx, hy, fun e => ?_⟩
      rw [List.map_cons, List.nodup_cons] at nd
      exact nd.1 (List.mem_map.mpr ⟨b, by simp, by simp [stamp, hx, hy, e]⟩)
    · exact zip_tail_apart (fun x mx => hc x (List.mem_cons_of_mem _ mx)) (List.nodup_cons.mp nd).2 p m

/-- The stack one-hot of `logSize` has separate cells, or its entries are constants. -/
theorem logSize_cells (total : Universal.Total) (floor : Nat) :
    BuildReturns (Universal.logSize total floor)
      (fun p => OneHot.SeparateCells p.1 ∨ ∀ x ∈ p.1.entries, x.cells = none) := by
  constructor
  intro s b p run
  unfold Universal.logSize at run
  dsimp only at run
  obtain ⟨pw, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨bits, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨⟨below, last⟩, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨first, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨entries, u5, h5, run⟩ := Pins.Front.build_bind run
  cases run
  have hfirst := (liftM_returns _).run h4
  have le4 := grows (keepPorts_option (inv := growthInvariant) _) h4
  dsimp only
  cases below with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hfirst
    subst hfirst
    simp only [List.nil_append, List.tail_cons, List.zip_nil_right, List.mapM_nil] at h5
    cases h5
    exact .inl (.inl rfl)
  | cons x0 rest =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
    subst hfirst
    rcases exponentBits_cases h2 with constant | ⟨v, rfl, vle⟩
    · have consts := products_constant constant h3 (by simp) rfl
      dsimp only at consts h5
      refine .inr fun x m => ?_
      rcases List.mem_cons.mp m with rfl | m
      · exact consts x (by simp)
      · refine adds_none h5 (fun q mq => ?_) x m
        have mem : ∀ y ∈ x0 :: rest ++ [Val.constant 1], y.cells = none := fun y my => by
          rcases List.mem_append.mp my with my | my
          · exact consts y my
          · rw [List.mem_singleton.mp my]; rfl
        exact ⟨mem _ (List.of_mem_zip mq).1, mem _ (List.mem_of_mem_tail (List.of_mem_zip mq).2)⟩
    · obtain ⟨cells, nodup, -⟩ := products_fresh (N := v + max floor (Spec.Keccak.log2Ceil total.high))
        (fun x m => by
          obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
          exact ⟨w, rfl, (List.mem_range'_1.mp mw).2⟩) h3 vle (by simp) (by simp) rfl
      dsimp only at cells nodup h5
      rw [zip_tail_append (List.cons_ne_nil x0 rest), List.mapM_append] at h5
      obtain ⟨os, u6, hos, h5⟩ := Pins.Front.build_bind h5
      obtain ⟨last', u7, hlast, ret⟩ := Pins.Front.build_bind h5
      cases ret
      simp only [List.mapM_cons, List.mapM_nil, pure_bind] at hlast
      obtain ⟨o, u8, ho, ret⟩ := Pins.Front.build_bind hlast
      cases ret
      obtain ⟨rfl, -⟩ := Pins.add_none_right ho rfl
      have le6 := grows (ports_mapM (fun _ => KeepsPorts.add (inv := growthInvariant) _ _) _) hos
      obtain ⟨osFresh, osNodup⟩ := adds_fresh hos
        (zip_tail_apart (fun x m => let ⟨c, hc, _⟩ := cells x m; ⟨c, hc⟩) nodup)
      have stampLow : ∀ y ∈ x0 :: rest, ∀ n, stamp y = some n → n < u4.values.size := fun y m n e => by
        obtain ⟨c, hc, lt⟩ := cells y m
        simp only [stamp, hc, Option.map_some, Option.some.injEq] at e
        rw [← e]; exact Nat.lt_of_lt_of_le lt le4
      have stampHigh : ∀ o ∈ os, ∀ n, stamp o = some n → u4.values.size ≤ n := fun o m n e => by
        obtain ⟨d, hd, lo⟩ := osFresh o m
        simp only [stamp, hd, Option.map_some, Option.some.injEq] at e
        rw [← e]; exact lo
      refine .inl (.inr ⟨fun e m => ?_, ?_⟩)
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
        rcases m with rfl | m | rfl
        · obtain ⟨c, hc, -⟩ := cells e (by simp)
          simp [hc]
        · obtain ⟨d, hd, -⟩ := osFresh e m
          simp [hd]
        · obtain ⟨c, hc, -⟩ := cells _ (List.getLast_mem (List.cons_ne_nil x0 rest))
          simp only [hc, Option.isSome_some]
      cases rest with
      | nil =>
        simp only [List.tail_cons, List.zip_nil_right, List.mapM_nil] at hos
        cases hos
        exact .inl rfl
      | cons x1 rest' =>
        refine .inr (List.Nodup.of_map (Option.map fun c : Ext => c[0]) ?_)
        rw [List.map_map]
        change ((x0 :: (os ++ [_])).map stamp).Nodup
        have gIn : (x0 :: x1 :: rest').getLast (List.cons_ne_nil _ _) ∈ x1 :: rest' :=
          List.getLast_mem (l := x1 :: rest') (List.cons_ne_nil _ _)
        have gNe : stamp x0 ≠ stamp ((x0 :: x1 :: rest').getLast (List.cons_ne_nil _ _)) := fun e =>
          (List.nodup_cons.mp nodup).1 (List.mem_map.mpr ⟨_, gIn, e.symm⟩)
        obtain ⟨cl, hcl, -⟩ := cells _ (List.getLast_mem (List.cons_ne_nil _ _))
        have gLow := stampLow _ (List.getLast_mem (List.cons_ne_nil _ _)) cl[0]
          (by simp only [stamp, hcl, Option.map_some])
        obtain ⟨c0, hc0, -⟩ := cells x0 (by simp)
        have x0Low := stampLow x0 (by simp) c0[0] (by simp [stamp, hc0])
        rw [List.map_cons, List.nodup_cons, List.map_append, List.nodup_append]
        refine ⟨fun m => ?_, osNodup, by simp, fun a ma b mb e => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · obtain ⟨o', mo', e⟩ := List.mem_map.mp m
            have high := stampHigh o' mo' c0[0] (by rw [e]; simp [stamp, hc0])
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x0Low high)
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
            exact gNe m
        · obtain ⟨o', mo', rfl⟩ := List.mem_map.mp ma
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at mb
          subst mb
          have high := stampHigh o' mo' cl[0] (by rw [e]; simp only [stamp, hcl, Option.map_some])
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le gLow high)

/-- The stack one-hot of `Stacking.new` has separate cells, or its entries are constants. -/
theorem Stacking.new_stackCells (memory : OneHot) (heights : List OneHot) (l : Layout) :
    BuildReturns (Universal.Stacking.new memory heights l)
      (fun st => OneHot.SeparateCells st.stack ∨ ∀ x ∈ st.stack.entries, x.cells = none) := by
  unfold Universal.Stacking.new
  dsimp only
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    (logSize_cells _ _).bind fun _ stack => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
        BuildReturns.skip _ fun _ => BuildReturns.pure stack

private theorem sizesOf_stackCells (l : Layout) (r : Range) (announced : List Val) (c : Shape) :
    BuildReturns (sizesOf l r announced c) (fun x => x.1.ladder.stack = x.1.stacking.stack ∧
      (OneHot.SeparateCells x.1.stacking.stack ∨ ∀ y ∈ x.1.stacking.stack.entries, y.cells = none)) := by
  unfold sizesOf
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun _ => ?_
  simp only [counts_form, bind_assoc, pure_bind]
  exact (Stacking.new_stackCells _ _ _).bind fun _ hst => (ladderOf_heights _ _ _).bind
    fun _ h => BuildReturns.pure ⟨h.1, hst⟩

/-- Each run of the size gadget gives the ladder the stack one-hot of the stacking, which has separate cells or
constant entries. -/
theorem readAnnouncedU_stackCells (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => x.1.ladder.stack = x.1.stacking.stack ∧
      (OneHot.SeparateCells x.1.stacking.stack ∨ ∀ y ∈ x.1.stacking.stack.entries, y.cells = none)) := by
  rw [readAnnouncedU_form]
  exact WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c =>
    (sizesOf_stackCells l r announced c).liftWalk

/-- Each level of the ladder of a run of the size gadget has an activity bit that is not the constant 0. The premise
`constantStack` is a fact of the range. The stack one-hot has constant entries only where the power of the stack total
of `Stacking.new` is a constant. Then each stacked kappa of the range has one value, so the least and the largest stack
log of the range agree. -/
theorem readAnnouncedU_levelsActive {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t))
    (constantStack : (∀ x ∈ counts.stacking.stack.entries, x.cells = none) →
      counts.stacking.stack.entries.length = 1) :
    ∀ slot ∈ counts.ladder.levels, slot.active ≠ .constant 0 := by
  obtain ⟨same, cells⟩ := (readAnnouncedU_stackCells l r).run run
  refine readAnnouncedU_active hr alloc ready run ?_
  rw [same]
  exact cells.elim id fun constant => .inl (constantStack constant)

end VerifierCircuit.Proof
