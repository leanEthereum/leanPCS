module

public import VerifierCircuit.Count.ZeroPins
public import VerifierCircuit.Proof.ComposePinsStep
public import VerifierCircuit.Proof.ComposePinsFrontRead
import Batteries.Control.Lemmas

/-! # The copy class of word 0 through boolean hints and bit decompositions

The checks of `booleans` and `bits` meet word 0 only with word 0, new gate outputs and the bit words of a base-field
gate input, so they keep `ZeroPins`.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A gate with word 0 in its top limb has its first input in the base field. -/
theorem gate_upper {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d,t)) (st : Pins.PinState s)
    (top : d[2] = 0) : a[1] = 0 ∧ a[2] = 0 := by
  cases h : inK a
  · exact absurd top (gate_ext run h (st.size ▸ Nat.lt_trans Nat.zero_lt_one st.base) 2)
  · simpa [inK] using h

theorem loop_inv {α : Type} {xs : List α} {f : α → PUnit → Build (ForInStep PUnit)} {I : Builder → Prop}
    (h : ∀ x ∈ xs, ∀ {s y t}, (f x PUnit.unit).run s = some (y,t) → I s → I t) :
    ∀ {s t : Builder} {y : PUnit}, (forIn xs PUnit.unit f).run s = some (y,t) → I s → I t := by
  induction xs with
  | nil => intro s t y run hs; cases run; exact hs
  | cons x xs ih =>
    intro s t y run hs
    rw [List.forIn_cons] at run
    obtain ⟨⟨step,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
    have iu := h x (by simp) h1 hs
    cases step with
    | done b => cases h2; exact iu
    | yield b => exact ih (fun z m => h z (by simp [m])) h2 iu

private theorem mul_self_gate {s t : Builder} {x : Ext} {v : Val}
    (run : ((Val.fromLimbs x).mul (Val.fromLimbs x)).run s = some (v,t)) :
    ∃ d, v = Val.fromLimbs d ∧ (gate x x zeroExt).run s = some (d,t) := by
  simp only [Val.mul, Val.fromLimbs, Val.limbs, zero_ne_one, decide_false, decide_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_pure_comp] at run
  cases hg : (gate x x zeroExt).run s with
  | none => simp [hg] at run
  | some z =>
    obtain ⟨d,w⟩ := z
    simp [hg] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨d, rfl, rfl⟩

private theorem add_gate {s t : Builder} {x y : Ext} {v : Val}
    (run : ((Val.fromLimbs x).add (Val.fromLimbs y)).run s = some (v,t)) (ne : x ≠ y) :
    ∃ d, v = Val.fromLimbs d ∧ (gate x oneExt y).run s = some (d,t) := by
  unfold Val.add at run
  simp [Val.fromLimbs, ne] at run
  obtain ⟨d, hd, rfl⟩ := run
  exact ⟨d, rfl, hd⟩

private theorem getD_cases {g : List Word} (n : Nat) : g.getD n 0 = 0 ∨ g.getD n 0 ∈ g := by
  rw [List.getD_eq_getElem?_getD]
  cases h : g[n]? with
  | none => simp
  | some x =>
    obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp h
    exact .inr (by simp [← e])

/-- A pair whose first side is an alone word that no other word of the pairs equals follows `ZeroPlan`. -/
private theorem alone_side {s : Builder} {pairs : List (Word × Word)} {n : Nat} (h : n < pairs.length)
    (al : Pins.Alone s pairs[n].1)
    (other : ∀ m (hm : m < pairs.length), m ≠ n → pairs[m].1 ≠ pairs[n].1 ∧ pairs[m].2 ≠ pairs[n].1) :
    ∃ w, (w = pairs[n].1 ∨ w = pairs[n].2) ∧ Pins.Plain s w ∧ ∀ m (hm : m < pairs.length), m ≠ n →
      root s.parent pairs[m].1 ≠ root s.parent w ∧ root s.parent pairs[m].2 ≠ root s.parent w :=
  ⟨_, .inl rfl, al.plain, fun m hm ne =>
    ⟨fun e => (other m hm ne).1 (al.only _ e), fun e => (other m hm ne).2 (al.only _ e)⟩⟩

/-- The pairs of a new gate output `d` with older words `r`: a pair with a nonzero limb of `d` follows `ZeroPlan`. -/
theorem fresh_pairs {s : Builder} {d r : Ext} {n₀ : Nat} (al : Pins.AloneCells s d)
    (news : ∀ i : Fin 3, d[i] = 0 ∨ n₀ ≤ d[i]) (old : ∀ i : Fin 3, r[i] < n₀) {n : Nat}
    (h : n < (d.toList.zip r.toList).length) (nz : (d.toList.zip r.toList)[n].1 ≠ 0) :
    ∃ w, (w = (d.toList.zip r.toList)[n].1 ∨ w = (d.toList.zip r.toList)[n].2) ∧ Pins.Plain s w ∧
      ∀ m (hm : m < (d.toList.zip r.toList).length), m ≠ n →
        root s.parent (d.toList.zip r.toList)[m].1 ≠ root s.parent w ∧
          root s.parent (d.toList.zip r.toList)[m].2 ≠ root s.parent w := by
  have n3 : n < 3 := by simpa using h
  simp only [List.getElem_zip, Vector.getElem_toList] at nz ⊢
  let i : Fin 3 := ⟨n, n3⟩
  obtain ⟨ali, dist⟩ := (al i).resolve_left nz
  refine ⟨d[i], .inl rfl, ali.plain, fun m hm ne => ?_⟩
  have m3 : m < 3 := by simpa using hm
  let j : Fin 3 := ⟨m, m3⟩
  have big := (news i).resolve_left nz
  have jne : j ≠ i := fun e => ne (congrArg Fin.val e)
  refine ⟨fun e => dist j jne (ali.only _ e), fun e => ?_⟩
  have e1 := ali.only _ e
  have e2 : r[m] < n₀ := old j
  have e3 : n₀ ≤ d[n] := big
  word_omega

/-- One group check of `booleans` keeps `ZeroPins`: the sum is a new gate output, and its top limb is word 0 only
when the third bit is word 0. -/
private theorem group_zero {s s2 s3 t : Builder} {a b c : Word} {m sum : Val} (st : Pins.PinState s)
    (hs : ZeroPins s) (ha : a = 0 ∨ a < s.parent.size) (hc : c = 0 ∨ c < s.parent.size)
    (hm : ((Val.fromLimbs #v[a, b, c]).mul (Val.fromLimbs #v[a, b, c])).run s = some (m,s2))
    (hadd : (m.add (.fromLimbs #v[a, c, b])).run s2 = some (sum,s3))
    (hassert : (sum.assertEq (.fromLimbs #v[0, 0, c])).run s3 = some ((),t)) :
    Pins.PinState t ∧ ZeroPins t := by
  obtain ⟨d1, rfl, hg1⟩ := mul_self_gate hm
  have q1 := Pins.gate_quiet _ _ _ hg1 st.size
  have st2 := q1.state st
  have first := (Pins.gate_cells hg1 st).2.2.1
  have ne : d1 ≠ #v[a, c, b] := by
    intro e
    have h0 : d1[0] = a := by rw [e]; rfl
    have := st.base
    rcases ha with z | lt <;> word_omega
  obtain ⟨d2, rfl, hg2⟩ := add_gate hadd ne
  have q2 := Pins.gate_quiet _ _ _ hg2 st2.size
  have st3 := q2.state st2
  obtain ⟨al, news⟩ := Pins.gate_alone hg2 st2
  have first2 := (Pins.gate_cells hg2 st2).2.2.1
  refine ⟨Pins.assertEq_state hassert st3 (.inl ⟨d2, rfl, al.fresh st3⟩),
    ZeroPins.assertEq hassert (hs.quiet st (q1.trans q2)) st3 ?_⟩
  have base := st.base
  have c3 : c < s2.parent.size := by have := q1.size; rcases hc with z | lt <;> word_omega
  have old : ∀ i : Fin 3, (#v[0, 0, c] : Ext)[i] < s2.parent.size := by
    intro i; match i with
    | ⟨0,_⟩ | ⟨1,_⟩ => change 0 < _; have := q1.size; word_omega
    | ⟨2,_⟩ => exact c3
  change (∀ i : Fin 3, d2[i] < s3.parent.size ∧ (#v[0, 0, c] : Ext)[i] < s3.parent.size) ∧
    ((0 : E) + 0 = 0 → ZeroPlan s3 (d2.toList.zip (#v[0, 0, c] : Ext).toList)) ∧
    ((0 : E) + 0 ≠ 0 → (#v[0, 0, c] : Ext)[1] = 0 ∧ (#v[0, 0, c] : Ext)[2] = 0 → ∀ i : Fin 3, i ≠ 0 → Apart s3 d2 i)
  refine ⟨fun i => ⟨?_, Nat.lt_of_lt_of_le (old i) q2.size⟩, fun _ => ?_, fun h => absurd (add_zero 0) h⟩
  · rcases al i with z | ⟨ali, _⟩
    · rw [z]; have := st3.base; word_omega
    · exact ali.bound
  intro n hn hz
  by_cases nz : (d2.toList.zip (#v[0, 0, c] : Ext).toList)[n].1 = 0
  · left
    have n3 : n < 3 := by simpa using hn
    simp only [List.getElem_zip, Vector.getElem_toList] at nz ⊢
    rw [nz]
    match n, n3 with
    | 0, _ => exact absurd nz (by have := q1.size; word_omega)
    | 1, _ => rfl
    | 2, _ =>
      have top := (gate_upper hg1 st (gate_upper hg2 st2 nz).2).2
      change c = 0 at top
      change root s3.parent 0 = root s3.parent c
      rw [top]
  · exact .inr (fresh_pairs al news old hn nz)

theorem booleans_zero {values : List Bool} {s t : Builder} {bs : List Val}
    (run : (booleans values).run s = some (bs,t)) (st : Pins.PinState s) (hs : ZeroPins s) : ZeroPins t := by
  unfold booleans at run
  obtain ⟨⟨ws,u⟩,hw,run⟩ := Option.bind_eq_some_iff.mp run
  have q := Pins.Quietly.list _ (fun _ => Pins.Word.free_quiet _) hw st.size
  have all := Pins.frees_run (values.map fun b => if b = true then (1 : UInt64) else 0) s
  rw [List.mapM_map] at all
  obtain ⟨rfl,hu⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans all))
  obtain ⟨⟨_,t'⟩,hloop,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have size : u.parent.size = s.values.size + values.length := by rw [hu]; simp [← st.size]
  have inv := loop_inv (I := fun b => Pins.PinState b ∧ ZeroPins b ∧ u.parent.size ≤ b.parent.size)
    (fun g hg s1 y t1 h1 ⟨st1, z1, le1⟩ => ?_) hloop ⟨q.state st, hs.quiet st q, Nat.le_refl _⟩
  · exact inv.2.1
  obtain ⟨m, s2, hm, r1⟩ := Pins.Front.build_bind h1
  obtain ⟨sum, s3, hadd, r2⟩ := Pins.Front.build_bind r1
  obtain ⟨_, s4, hassert, hp⟩ := Pins.Front.build_bind r2
  cases hp
  have below (n : Nat) : g.getD n 0 = 0 ∨ g.getD n 0 < s1.parent.size := by
    rcases getD_cases (g := g) n with z | m
    · exact .inl z
    · have := List.mem_range'_1.mp (Pins.groups_mem hg _ m)
      simp only [List.length_map] at this
      right; word_omega
  obtain ⟨st4, z4⟩ := group_zero st1 z1 (below 0) (below 2) hm hadd hassert
  have q2 := Pins.Val.mul_quiet _ _ hm st1.size
  have q3 := Pins.Val.add_quiet _ _ hadd (q2.state st1).size
  exact ⟨st4, z4, Nat.le_trans le1 (Nat.le_trans (q2.trans q3).size
    (Pins.assertEq_size hassert ((q2.trans q3).state st1)))⟩

/-- The bits of an alone word keep `ZeroPins`: the packed value is a new gate output or has no cells. -/
theorem bits_zero {word : Word} {start : Nat} {s t : Builder} {bs : List Val}
    (run : (bits word start).run s = some (bs,t)) (st : Pins.PinState s) (hs : ZeroPins s) (al : Pins.Alone s word) :
    ZeroPins t := by
  unfold bits at run
  obtain ⟨⟨x,s1⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨bs',s2⟩,hb,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p,s3⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s4⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have q1 := Pins.Word.value_quiet _ hv st.size
  have st1 := q1.state st
  obtain ⟨rb, -⟩ := Pins.booleans_reach (old := []) hb st1
  have z2 := booleans_zero hb st1 (hs.quiet st q1)
  have q3 := Pins.pack_quiet _ _ hp rb.state.size
  have st3 := q3.state rb.state
  obtain ⟨op, cp⟩ := Pins.pack_cells hp rb.state
  have al2 := rb.alone word (al.quiet q1) (by simp)
  have al3 := al2.quiet q3
  have nz := al3.ne_zero
  refine ZeroPins.assertEq ha (z2.quiet rb.state q3) st3 ?_
  obtain ⟨pc, po⟩ := p
  change po = 0 at op
  subst op
  rcases cp with hn0 | ⟨⟨d, hd, ad⟩, news⟩
  · change pc = none at hn0
    subst hn0
    have w0 : words ((0 : E) + 0) = #v[0, 0, 0] := by rw [add_zero]; decide
    change ∀ i : Fin 3, (#v[word, 0, 0] : Ext)[i] < s3.parent.size ∧
      (root s3.parent (#v[word, 0, 0] : Ext)[i] = 0 → (words ((0 : E) + 0))[i] = 0) ∧
      ((words ((0 : E) + 0))[i] = 0 → Apart s3 #v[word, 0, 0] i)
    rw [w0]
    have base := st3.base
    intro i
    match i with
    | ⟨0,_⟩ =>
      refine ⟨al3.bound, fun _ => rfl, fun _ => .inr ⟨al3.plain, fun j ne => ?_⟩⟩
      match j, ne with
      | ⟨1,_⟩, _ | ⟨2,_⟩, _ =>
        change root s3.parent 0 ≠ root s3.parent word
        rw [Pins.root_zero_word, al3.self_root]; exact Ne.symm nz
    | ⟨1,_⟩ | ⟨2,_⟩ => exact ⟨by change 0 < _; word_omega, fun _ => rfl, fun _ => .inl (Pins.root_zero_word _)⟩
  · change pc = some d at hd
    subst hd
    have news' : ∀ i : Fin 3, d[i] = 0 ∨ s2.parent.size ≤ d[i] := news d rfl
    have old : ∀ i : Fin 3, (#v[word, 0, 0] : Ext)[i] < s2.parent.size := by
      have := al2.bound
      have := rb.state.base
      intro i; match i with
      | ⟨0,_⟩ => exact al2.bound
      | ⟨1,_⟩ | ⟨2,_⟩ => change 0 < _; word_omega
    change (∀ i : Fin 3, d[i] < s3.parent.size ∧ (#v[word, 0, 0] : Ext)[i] < s3.parent.size) ∧
      ((0 : E) + 0 = 0 → ZeroPlan s3 (d.toList.zip (#v[word, 0, 0] : Ext).toList)) ∧
      ((0 : E) + 0 ≠ 0 → (#v[word, 0, 0] : Ext)[1] = 0 ∧ (#v[word, 0, 0] : Ext)[2] = 0 →
        ∀ i : Fin 3, i ≠ 0 → Apart s3 d i)
    refine ⟨fun i => ⟨?_, Nat.lt_of_lt_of_le (old i) q3.size⟩, fun _ => ?_, fun h => absurd (add_zero 0) h⟩
    · rcases ad i with z | ⟨ali, _⟩
      · rw [z]; have := st3.base; word_omega
      · exact ali.bound
    intro n hn hz
    by_cases z : (d.toList.zip (#v[word, 0, 0] : Ext).toList)[n].1 = 0
    · have n3 : n < 3 := by simpa using hn
      simp only [List.getElem_zip, Vector.getElem_toList] at z ⊢
      match n, n3 with
      | 0, _ =>
        right
        have apart (j : Fin 3) : root s3.parent d[j] ≠ word := by
          rcases ad j with dz | ⟨alj, _⟩
          · rw [dz, Pins.root_zero_word]; exact Ne.symm nz
          · rw [alj.self_root]
            have := (news' j).resolve_left alj.ne_zero
            have := al2.bound
            intro e; word_omega
        have zw : root s3.parent 0 ≠ word := by rw [Pins.root_zero_word]; exact Ne.symm nz
        refine ⟨word, .inr rfl, al3.plain, fun m hm ne => ?_⟩
        have m3 : m < 3 := by simpa using hm
        rw [al3.self_root]
        match m, m3, ne with
        | 1, _, _ => exact ⟨apart ⟨1, by decide⟩, zw⟩
        | 2, _, _ => exact ⟨apart ⟨2, by decide⟩, zw⟩
      | 1, _ | 2, _ => left; rw [z]; rfl
    · exact .inr (fresh_pairs ad news' old hn z)

end VerifierCircuit.Count
