module

public import VerifierCircuit.Proof.WhirLevelULadderActiveStack
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutSelect
import VerifierCircuit.Proof.WhirLevelULadderActive
import Batteries.Control.Lemmas

/-! # Spans of a one-hot with separate cells

A one-hot of `OneHot.new` has separate entries below the values after the run (`oneHot_new_spanCells`). The entries of
`eqKernel` are the constant 1, the two values of one bit, or new gate outputs. A span of a kappa with separate entries
has cells, or the kappa has one entry and the span is a nonzero constant (`power_cells`). The facts hold for each
builder, because they use only the first word of the cells and the growth of the values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The entries of a one-hot are separate and their cells start below `N`. -/
def SpanCells (N : Nat) (o : OneHot) : Prop :=
  OneHot.SeparateCells o ∧ ∀ e ∈ o.entries, ∀ c, e.cells = some c → c[0] < N

theorem SpanCells.mono {N M : Nat} {o : OneHot} (h : SpanCells N o) (le : N ≤ M) : SpanCells M o :=
  ⟨h.1, fun e m c hc => Nat.lt_of_lt_of_le (h.2 e m c hc) le⟩

/-- The value has cells whose first word is in `lo..hi`. -/
private def Within (lo hi : Nat) (v : Val) : Prop := ∃ c : Ext, v.cells = some c ∧ lo ≤ c[0] ∧ c[0] < hi

/-- The pairs of a step of `eqKernel` on values with cells below the values are new gate outputs. -/
private theorem kernel_pairs {r : Val} (hr : r.cells.isSome) : ∀ {low : List Val} {s t : Builder}
    {pairs : List (Val × Val)},
    (low.mapM fun (v : Val) => do
      let hi ← v.mul r
      return (← v.add hi, hi)).run s = some (pairs, t) →
    (∀ v ∈ low, ∃ c : Ext, v.cells = some c ∧ c[0] < s.values.size) →
    s.values.size ≤ t.values.size ∧
      (∀ x ∈ pairs.map Prod.fst ++ pairs.map Prod.snd, Within s.values.size t.values.size x) ∧
      ((pairs.map Prod.fst ++ pairs.map Prod.snd).map stamp).Nodup
  | [], _, _, _, run, _ => by cases run; simp
  | v :: low, s, t, pairs, run, hv => by
    rw [List.mapM_cons] at run
    obtain ⟨p, u, first, run⟩ := Pins.Front.build_bind run
    obtain ⟨rest, w, hrest, ret⟩ := Pins.Front.build_bind run
    cases ret
    obtain ⟨hi, u1, hmul, first⟩ := Pins.Front.build_bind first
    obtain ⟨sum, u2, hadd, ret⟩ := Pins.Front.build_bind first
    cases ret
    obtain ⟨c, hc, clt⟩ := hv v (by simp)
    obtain ⟨d, hd, dlo, dhi⟩ := mul_new hmul (by simp [hc]) hr
    rcases Pins.Front.add_run hadd hc hd with ⟨e, -⟩ | ⟨-, g, hg, hsum⟩
    · subst e; exact absurd clt (Nat.not_lt.mpr dlo)
    obtain ⟨glo, ghi⟩ := gate_new (Nat.le_refl _) hg
    replace clt := Nat.succ_le_of_lt clt
    replace dhi := Nat.succ_le_of_lt dhi
    replace ghi := Nat.succ_le_of_lt ghi
    obtain ⟨le, r1, r2⟩ := kernel_pairs hr hrest fun x m =>
      let ⟨c', hc', lt⟩ := hv x (by simp [m])
      ⟨c', hc', Nat.lt_of_lt_of_le lt (by omega)⟩
    have high : ∀ y ∈ (rest.map Prod.fst ++ rest.map Prod.snd).map stamp, y ≠ some g[0] ∧ y ≠ some d[0] :=
      fun y m => by
        obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
        obtain ⟨c', hc', lo, -⟩ := r1 x mx
        simp only [stamp, hc', Option.map_some, ne_eq, Option.some.injEq]
        omega
    refine ⟨by omega, fun x m => ?_, ?_⟩
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at m
      rcases m with rfl | m | rfl | m
      · exact ⟨g, hsum, by omega, Nat.lt_of_succ_le (by omega)⟩
      · obtain ⟨c', hc', lo, hi'⟩ := r1 x (List.mem_append_left _ m)
        exact ⟨c', hc', by omega, hi'⟩
      · exact ⟨d, hd, dlo, Nat.lt_of_succ_le (by omega)⟩
      · obtain ⟨c', hc', lo, hi'⟩ := r1 x (List.mem_append_right _ m)
        exact ⟨c', hc', by omega, hi'⟩
    · have sg : stamp sum = some g[0] := by simp [stamp, hsum]
      have sd : stamp hi = some d[0] := by simp [stamp, hd]
      rw [List.map_append] at r2 high
      rw [List.map_cons, List.map_cons, List.cons_append, List.map_cons, List.map_append, List.map_cons,
        List.nodup_cons, List.nodup_middle, List.nodup_cons, sg, sd]
      refine ⟨fun m => ?_, fun m => (high _ m).2 rfl, r2⟩
      simp only [List.mem_append, List.mem_cons] at m
      rcases m with m | e | m
      · exact (high _ (List.mem_append_left _ m)).1 rfl
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le dhi) glo) (Option.some.inj e)
      · exact (high _ (List.mem_append_right _ m)).1 rfl

/-- The entries of `eqKernel` so far: the constant 1, or values with cells below `n` that are two or separate. -/
private def KernelCells (n : Nat) (E : List Val) : Prop :=
  E = [.constant 1] ∨ (∀ e ∈ E, ∃ c : Ext, e.cells = some c ∧ c[0] < n) ∧ (E.length = 2 ∨ (E.map stamp).Nodup)

private theorem kernel_cells {N : Nat} : ∀ {bits E out : List Val} {s t : Builder},
    (bits.foldlM (fun (low : List Val) (r : Val) => do
      let pairs ← low.mapM fun (v : Val) => do
        let hi ← v.mul r
        return (← v.add hi, hi)
      return pairs.map Prod.fst ++ pairs.map Prod.snd) E).run s = some (out, t) →
    (∀ b ∈ bits, ∃ c : Ext, b.cells = some c ∧ c[0] < N) → N ≤ s.values.size → KernelCells s.values.size E →
    s.values.size ≤ t.values.size ∧ KernelCells t.values.size out
  | [], _, _, _, _, run, _, _, h => by cases run; exact ⟨Nat.le_refl _, h⟩
  | r :: rest, E, out, s, t, run, hb, le, h => by
    rw [List.foldlM_cons] at run
    obtain ⟨next, u, step, run⟩ := Pins.Front.build_bind run
    obtain ⟨pairs, u1, hp, ret⟩ := Pins.Front.build_bind step
    cases ret
    obtain ⟨c, hc, clt⟩ := hb r (by simp)
    have tail : ∀ b ∈ rest, ∃ c : Ext, b.cells = some c ∧ c[0] < N := fun b m => hb b (by simp [m])
    have next : s.values.size ≤ u.values.size ∧
        KernelCells u.values.size (pairs.map Prod.fst ++ pairs.map Prod.snd) := by
      rcases h with rfl | ⟨cells, -⟩
      · simp only [List.mapM_cons, List.mapM_nil] at hp
        obtain ⟨p, u2, hp1, hp⟩ := Pins.Front.build_bind hp
        obtain ⟨_, u3, hnil, ret⟩ := Pins.Front.build_bind hp
        cases hnil
        cases ret
        obtain ⟨hi, u4, hmul, hp1⟩ := Pins.Front.build_bind hp1
        obtain ⟨sum, u5, hadd, ret⟩ := Pins.Front.build_bind hp1
        cases ret
        rcases Pins.mul_none_left hmul rfl with ⟨e, -⟩ | ⟨y, hy, hsc⟩
        · simp [hc] at e
        obtain ⟨rfl, rfl⟩ := Pins.Front.scale_one hsc
        obtain ⟨rfl, rfl⟩ := Pins.add_none_left hadd rfl
        rw [hc] at hy
        cases hy
        refine ⟨Nat.le_refl _, .inr ⟨fun e m => ?_, .inl (by simp)⟩⟩
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl <;> exact ⟨c, rfl, Nat.lt_of_lt_of_le clt (by omega)⟩
      · obtain ⟨le1, within, nodup⟩ := kernel_pairs (by simp [hc]) hp cells
        exact ⟨le1, .inr ⟨fun e m => let ⟨c', hc', _, hi'⟩ := within e m; ⟨c', hc', hi'⟩, .inr nodup⟩⟩
    obtain ⟨le2, h2⟩ := kernel_cells run tail (le.trans next.1) next.2
    exact ⟨next.1.trans le2, h2⟩

/-- Each run of `OneHot.new` gives separate entries below the values after the run. -/
theorem oneHot_new_spanCells {low high value : Nat} {s t : Builder} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) : SpanCells t.values.size o := by
  unfold OneHot.new at run
  dsimp only at run
  obtain ⟨_, u0, g0, run0⟩ := Pins.Front.build_bind run
  obtain ⟨-, rfl⟩ := guard_run g0
  obtain ⟨_, u1, g1, run1⟩ := Pins.Front.build_bind run0
  obtain ⟨-, rfl⟩ := guard_run g1
  obtain ⟨bits, u2, hb, run2⟩ := Pins.Front.build_bind run1
  obtain ⟨entries, u3, he, run3⟩ := Pins.Front.build_bind run2
  obtain ⟨_, u4, hloop, ret⟩ := Pins.Front.build_bind run3
  cases ret
  obtain ⟨hbits, ble⟩ := booleans_new hb
  rw [hbits] at he
  have le4 := grows (ports_for _ _ fun _ _ => by
    repeat first | apply KeepsPorts.assertEq (inv := growthInvariant) | apply KeepsPorts.pure (inv := growthInvariant)
                 | apply KeepsPorts.bind (inv := growthInvariant) | intro x) hloop
  unfold eqKernel at he
  obtain ⟨-, h⟩ := kernel_cells (N := u2.values.size) he (fun b m => by
      obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
      have := (List.mem_range'_1.mp mw).2
      simp only [List.length_map, List.length_range] at ble this
      exact ⟨_, rfl, Nat.lt_of_lt_of_le this (by omega)⟩)
    (Nat.le_refl _) (.inl rfl)
  rcases h with rfl | ⟨cells, sep⟩
  · refine ⟨.inl (by simp), fun e m c hc => ?_⟩
    simp only [List.take_succ_cons, List.take_nil, List.mem_singleton] at m
    subst m
    cases hc
  refine ⟨.inr ⟨fun e m => ?_, ?_⟩, fun e m c hc => ?_⟩
  · obtain ⟨c, hc, -⟩ := cells e (List.mem_of_mem_take m)
    simp [hc]
  · rcases sep with two | nodup
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp two
      rcases Nat.lt_or_ge (high - low + 1) 2 with lt | ge
      · obtain e | e : high - low + 1 = 0 ∨ high - low + 1 = 1 := by omega
        · omega
        · rw [e]; simp
      · exact .inl (by simp; omega)
    · refine .inr (List.Nodup.of_map (Option.map fun c : Ext => c[0]) ?_)
      rw [List.map_map]
      exact nodup.sublist ((List.take_sublist _ _).map _)
  · obtain ⟨c', hc', lt⟩ := cells e (List.mem_of_mem_take m)
    rw [hc] at hc'
    cases hc'
    exact Nat.lt_of_lt_of_le lt le4

/-- The sums of `distinct`, from `sums_cells` with the growth of the values in place of the allocation. -/
private theorem sums_new {N : Nat} : ∀ {rest done d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d', t) →
    N ≤ s.values.size →
    (∀ x ∈ done ++ rest, ∃ c : Ext, x.1.cells = some c ∧ c[0] < N) →
    rest.Pairwise (fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (∀ x ∈ done, ∀ y ∈ rest, x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (d.map Prod.fst).Nodup → (∀ x ∈ done, ∃ p ∈ d, p.1 = x.2) →
    (∀ p ∈ d, p.1 ∈ done.map Prod.snd ∧ ((∃ x ∈ done, p = (x.2, x.1)) ∨ NewCells N p.2)) →
    (d'.map Prod.fst).Nodup ∧ (∀ x ∈ done ++ rest, ∃ p ∈ d', p.1 = x.2) ∧
      ∀ p ∈ d', p.1 ∈ (done ++ rest).map Prod.snd ∧ ((∃ x ∈ done ++ rest, p = (x.2, x.1)) ∨ NewCells N p.2)
  | [], done, d, d', s, t, run, _, _, _, _, nd, cover, hd => by
    cases run; exact ⟨nd, by simpa using cover, by simpa using hd⟩
  | x :: rest, done, d, d', s, t, run, le, hx, pw, hdone, nd, cover, hd => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1, u, h, run'⟩ := Pins.Front.build_bind run
    have ule := grows (OneHot.addTo_ports (inv := growthInvariant) _ _ _) h
    obtain ⟨y, hy, ylt⟩ := hx x (by simp)
    have step : (d1.map Prod.fst).Nodup ∧ (∀ z ∈ done ++ [x], ∃ p ∈ d1, p.1 = z.2) ∧
        ∀ p ∈ d1, p.1 ∈ (done ++ [x]).map Prod.snd ∧ ((∃ z ∈ done ++ [x], p = (z.2, z.1)) ∨ NewCells N p.2) := by
      have keep : ∀ p, p.1 ∈ done.map Prod.snd ∧ ((∃ z ∈ done, p = (z.2, z.1)) ∨ NewCells N p.2) →
          p.1 ∈ (done ++ [x]).map Prod.snd ∧ ((∃ z ∈ done ++ [x], p = (z.2, z.1)) ∨ NewCells N p.2) :=
        fun p ⟨m, o⟩ => ⟨by simp only [List.map_append, List.mem_append]; exact .inl m,
          o.imp_left fun ⟨z, mz, e⟩ => ⟨z, List.mem_append_left _ mz, e⟩⟩
      rcases Pins.Front.addTo_cases h with ⟨none, rfl, rfl⟩ | ⟨pre, sum, rest', sum', rfl, hs, rfl⟩
      · refine ⟨?_, fun z mz => ?_, fun p m => ?_⟩
        · rw [List.map_append, List.nodup_append]
          exact ⟨nd, by simp, fun a ma b mb e => by
            obtain ⟨p, mp, rfl⟩ := List.mem_map.mp ma
            exact none p mp (by simpa [← e] using mb)⟩
        · rcases List.mem_append.mp mz with mz | mz
          · obtain ⟨p, mp, e⟩ := cover z mz
            exact ⟨p, List.mem_append_left _ mp, e⟩
          · rw [List.mem_singleton.mp mz]; exact ⟨(x.2, x.1), by simp, rfl⟩
        · rcases List.mem_append.mp m with m | m
          · exact keep p (hd p m)
          · rw [List.mem_singleton.mp m]; exact ⟨by simp, .inl ⟨x, by simp, rfl⟩⟩
      · have old := hd (x.2, sum) (by simp)
        obtain ⟨z, hz, apart⟩ : ∃ z, sum.cells = some z ∧ z ≠ y := by
          rcases old.2 with ⟨w, mw, e⟩ | ⟨z, hz, nz⟩
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            obtain ⟨z, hz, -⟩ := hx w (List.mem_append_left _ mw)
            refine ⟨z, e2 ▸ hz, fun ezy => hdone w mw x (by simp) e1.symm ?_⟩
            rw [hz, hy, ezy]
          · exact ⟨z, hz, fun ezy => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ylt (ezy ▸ nz))⟩
        have fresh : NewCells N sum' := by
          rcases Pins.Front.add_run hs hz hy with ⟨e, -⟩ | ⟨-, g, hg, hc⟩
          · exact absurd e apart
          · exact ⟨g, hc, (gate_first hg).symm ▸ le⟩
        refine ⟨by simpa using nd, fun w mw => ?_, fun p m => ?_⟩
        · rcases List.mem_append.mp mw with mw | mw
          · obtain ⟨p, mp, e⟩ := cover w mw
            simp only [List.mem_append, List.mem_cons] at mp
            rcases mp with mp | rfl | mp
            · exact ⟨p, by simp [mp], e⟩
            · exact ⟨(x.2, sum'), by simp, e⟩
            · exact ⟨p, by simp [mp], e⟩
          · rw [List.mem_singleton.mp mw]; exact ⟨(x.2, sum'), by simp, rfl⟩
        · simp only [List.mem_append, List.mem_cons] at m
          rcases m with m | rfl | m
          · exact keep p (hd p (by simp [m]))
          · exact ⟨(keep _ old).1, .inr fresh⟩
          · exact keep p (hd p (by simp [m]))
    obtain ⟨nd', cover', hd'⟩ := sums_new run' (le.trans ule)
      (fun z m => hx z (by simpa using m)) (List.pairwise_cons.mp pw).2
      (fun a ma b mb => by
        rcases List.mem_append.mp ma with ma | ma
        · exact hdone a ma b (by simp [mb])
        · rw [List.mem_singleton.mp ma]; exact (List.pairwise_cons.mp pw).1 b mb)
      step.1 step.2.1 step.2.2
    exact ⟨nd', by simpa using cover', by simpa using hd'⟩

/-- The sum of the products of sums with cells and constants other than 0 and 1 has cells after one term. -/
private theorem terms_cells : ∀ {d : List (Val × Val)} {acc : Val} {s t : Builder} {v : Val},
    (d.foldlM (fun (acc : Val) ((value, sum) : Val × Val) => do acc.add (← sum.mul value)) acc).run s =
      some (v, t) →
    (∀ p ∈ d, (∃ g, p.1 = .constant g ∧ g ≠ 0 ∧ g ≠ 1) ∧ p.2.cells.isSome) →
    (acc.cells = none ∨ ∃ c : Ext, acc.cells = some c ∧ c[0] < s.values.size) →
    (acc.cells.isSome ∨ d ≠ []) → ∃ c : Ext, v.cells = some c ∧ c[0] < t.values.size
  | [], acc, s, t, v, run, _, hacc, nonempty => by
    cases run
    rcases hacc with hn | h
    · simp [hn] at nonempty
    · exact h
  | (value, sum) :: d, acc, s, t, v, run, hd, hacc, _ => by
    rw [List.foldlM_cons] at run
    obtain ⟨acc', u, step, rest⟩ := Pins.Front.build_bind run
    dsimp only at step
    obtain ⟨term, u1, hm, ha⟩ := Pins.Front.build_bind step
    obtain ⟨⟨g, e, g0, g1⟩, hs⟩ := hd (value, sum) List.mem_cons_self
    dsimp only at e hs
    subst e
    rcases Pins.mul_none_right hm rfl with ⟨e, -⟩ | ⟨x, -, hsc⟩
    · simp [e] at hs
    rcases Pins.Front.scale_run hsc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨w, r, dd, hl, hg, rfl⟩
    · exact absurd e g0
    · exact absurd e g1
    obtain ⟨lo, hi⟩ := gate_new (grows (limbs_ports (inv := growthInvariant) _) hl) hg
    have next : ∃ c : Ext, acc'.cells = some c ∧ c[0] < u.values.size := by
      rcases hacc with hn | ⟨c, hc, clt⟩
      · obtain ⟨rfl, rfl⟩ := Pins.add_none_left ha hn
        exact ⟨dd, rfl, hi⟩
      · rcases Pins.Front.add_run ha hc rfl with ⟨e, -⟩ | ⟨-, e', he, hc'⟩
        · subst e; exact absurd clt (Nat.not_lt.mpr lo)
        · exact ⟨e', hc', (gate_new (Nat.le_refl _) he).2⟩
    obtain ⟨c, hc, clt⟩ := next
    exact terms_cells rest (fun p m => hd p (List.mem_cons_of_mem _ m)) (.inr ⟨c, hc, clt⟩) (.inl (by simp [hc]))

/-- A span of a kappa with separate entries has cells, or the kappa has one entry and the span is a nonzero constant. -/
theorem power_cells {kappa : OneHot} {count : Nat} {s t : Builder} {v : Val}
    (run : (Universal.power kappa count).run s = some (v, t)) (cells : SpanCells s.values.size kappa)
    (h0 : 0 < count) (h1 : count < 2 ^ 64 - 1) :
    v.cells.isSome ∨ (kappa.entries.length = 1 ∧ v.cells = none ∧ v.offset ≠ 0) := by
  unfold Universal.power at run
  obtain ⟨sep, below⟩ := cells
  have differ : 2 ≤ kappa.entries.length → ((List.range' kappa.low (kappa.high + 1 - kappa.low)).map fun k =>
      Val.constant (LeanVM.Protocol.Verifier.gpow (count * 2 ^ k)))[0]? ≠
      ((List.range' kappa.low (kappa.high + 1 - kappa.low)).map fun k =>
        Val.constant (LeanVM.Protocol.Verifier.gpow (count * 2 ^ k)))[1]? := fun two => by
    obtain ⟨n, hn⟩ : ∃ n, kappa.high + 1 - kappa.low = n + 2 := ⟨kappa.entries.length - 2, by unfold OneHot.high; omega⟩
    rw [hn]
    simp only [List.range'_succ, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, ne_eq,
      Option.some.injEq]
    exact fun e => Pins.Front.gpow_ne_double kappa.low h0 h1 (Val.mk.inj e).2
  have hv : ∀ x ∈ (List.range' kappa.low (kappa.high + 1 - kappa.low)).map fun k =>
      Val.constant (LeanVM.Protocol.Verifier.gpow (count * 2 ^ k)), ∃ g, x = .constant g ∧ g ≠ 0 ∧ g ≠ 1 := fun x m =>
                                                                                                                 by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact ⟨_, rfl, Pins.Front.gpow_ne_zero _, Pins.Front.gpow_mul_ne_one k h0 h1⟩
  generalize (List.range' kappa.low (kappa.high + 1 - kappa.low)).map (fun k =>
    Val.constant (LeanVM.Protocol.Verifier.gpow (count * 2 ^ k))) = values at run differ hv
  cases values with
  | nil => exact absurd rfl (Pins.Front.OneHot.select_ne_nil run)
  | cons first rest =>
  rw [select_form] at run
  obtain ⟨_, u, g, run1⟩ := Pins.Front.build_bind run
  obtain ⟨len, hu⟩ := guard_run g
  rw [hu] at run1
  split at run1
  · rename_i all
    obtain ⟨c, e, c0, -⟩ := hv first (by simp)
    cases run1
    refine .inr ⟨?_, by rw [e]; rfl, by rw [e]; exact c0⟩
    refine (Nat.lt_or_ge kappa.entries.length 2).elim (fun lt => by simp at len; omega)
      fun two => absurd ?_ (differ two)
    obtain ⟨second, rest', rfl⟩ : ∃ second rest', rest = second :: rest' :=
      List.exists_cons_of_ne_nil fun e => by subst e; simp at len; omega
    simp only [List.all_eq_true, decide_eq_true_eq] at all
    simp [all second (by simp)]
  rename_i all
  obtain ⟨hcells, ns⟩ := sep.resolve_left fun one => by
    rw [one] at len
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
    simp at all
  have hzip := Pins.Front.zip_sep ns len fun l2 => differ (by omega)
  obtain ⟨d, w, hd, run2⟩ := Pins.Front.build_bind run1
  have entry : ∀ z ∈ [] ++ kappa.entries.zip (first :: rest), ∃ c : Ext, z.1.cells = some c ∧ c[0] < s.values.size := by
    intro z m
    have mz := (List.of_mem_zip (by simpa using m)).1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hcells z.1 mz)
    exact ⟨c, hc, below z.1 mz c hc⟩
  obtain ⟨-, cover, hds⟩ := sums_new (N := s.values.size) (done := []) hd (Nat.le_refl _) entry hzip
    (by simp) (by simp) (by simp) (by simp)
  have pairs : ∀ p ∈ d, (∃ g, p.1 = .constant g ∧ g ≠ 0 ∧ g ≠ 1) ∧ p.2.cells.isSome := fun p m => by
    have mem := (hds p m).1
    simp only [List.nil_append, List.map_snd_zip (Nat.le_of_eq len)] at mem
    refine ⟨hv _ mem, ?_⟩
    rcases (hds p m).2 with ⟨z, mz, e⟩ | fresh
    · rw [e]; exact hcells z.1 (List.of_mem_zip (by simpa using mz)).1
    · obtain ⟨x, hx, -⟩ := fresh
      simp [hx]
  have keep : d.filter (fun x => decide (x.1 ≠ .constant 0)) = d := List.filter_eq_self.mpr fun p m => by
    obtain ⟨g, e, g0, -⟩ := (pairs p m).1
    simp [e, Val.constant, g0]
  rw [keep] at run2
  obtain ⟨e0, es, he⟩ : ∃ e0 es, kappa.entries = e0 :: es :=
    List.exists_cons_of_ne_nil fun e => by simp [e] at len
  obtain ⟨q, mq, -⟩ := cover (e0, first) (by simp [he])
  obtain ⟨c, hc, -⟩ := terms_cells run2 pairs (.inl rfl) (.inr (List.ne_nil_of_mem mq))
  exact .inl (by simp [hc])

end VerifierCircuit.Proof
