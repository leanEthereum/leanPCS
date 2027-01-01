module

public import VerifierCircuit.Count.ZeroPinsFull
public import VerifierCircuit.Count.ZeroPinsSteps
public import VerifierCircuit.Proof.ComposePinsUSizesAnnounced
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsOneHot
import Batteries.Control.Lemmas

/-! # The copy class of word 0 through a one-hot

`OneHot.new` keeps `ZeroPins`: its boolean hints by `booleans_zero`, and the checks of the entries past `high` since
these entries are new alone gate outputs of `eqKernel` with pairwise different words.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The nonzero limbs of the cells of a value. -/
def nzWords (e : Val) : List Word := match e.cells with
  | some d => d.toList.filter (· ≠ 0)
  | none => []

/-- Alone cells with a first limb and the other nonzero limbs in `[n, m)`. -/
def KernelFresh (n m : Nat) (t : Builder) (e : Val) : Prop :=
  ∃ d, e.cells = some d ∧ AloneCells t d ∧ n ≤ d[0] ∧ ∀ i : Fin 3, d[i] = 0 ∨ n ≤ d[i] ∧ d[i] < m

theorem KernelFresh.quiet {n m : Nat} {s t : Builder} {e : Val} (h : KernelFresh n m s e) (q : Quiet s t) :
    KernelFresh n m t e :=
  let ⟨d, hd, al, lo, r⟩ := h; ⟨d, hd, al.quiet q, lo, r⟩

theorem KernelFresh.mono {n m n' m' : Nat} {t : Builder} {e : Val} (h : KernelFresh n m t e) (ln : n' ≤ n)
    (lm : m ≤ m') : KernelFresh n' m' t e :=
  let ⟨d, hd, al, lo, r⟩ := h
  ⟨d, hd, al, Nat.le_trans ln lo, fun i => (r i).imp_right fun ⟨a, b⟩ => ⟨Nat.le_trans ln a, Nat.lt_of_lt_of_le b lm⟩⟩

theorem KernelFresh.words {n m : Nat} {t : Builder} {e : Val} (h : KernelFresh n m t e) :
    ∀ w ∈ nzWords e, n ≤ w ∧ w < m := by
  obtain ⟨d, hd, -, -, r⟩ := h
  intro w hw
  simp only [nzWords, hd, List.mem_filter, decide_eq_true_eq] at hw
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw.1
  have i3 : i < 3 := by simpa using hi
  have e' : d[i] = w := by simpa using e
  rcases r ⟨i, i3⟩ with z | b
  · exact absurd (by rw [← e']; exact z) hw.2
  · exact ⟨by rw [← e']; exact b.1, by rw [← e']; exact b.2⟩

theorem KernelFresh.nodup {n m : Nat} {t : Builder} {e : Val} (h : KernelFresh n m t e) : (nzWords e).Nodup := by
  obtain ⟨d, hd, al, -, -⟩ := h
  simp only [nzWords, hd]
  refine List.pairwise_filter.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj lt a b => ?_)
  have i3 : i < 3 := by simpa using hi
  have j3 : j < 3 := by simpa using hj
  simp only [Vector.getElem_toList, ne_eq, decide_eq_true_eq] at a b ⊢
  rcases al ⟨i, i3⟩ with z | ⟨-, d'⟩
  · exact absurd z a
  · exact fun e => d' ⟨j, j3⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega) e.symm

theorem kernel_pair_fresh {s t : Builder} {v r : Val} {p : Val × Val}
    (run : (do let hi ← v.mul r; return (← v.add hi, hi) : Build (Val × Val)).run s = some (p,t)) (st : PinState s)
    (hr : r.offset = 0) {x y : Ext} (hx : v.cells = some x) (bx : Bound s x) (hy : r.cells = some y) :
    ∃ m, s.parent.size ≤ m ∧ m ≤ t.parent.size ∧ KernelFresh m t.parent.size t p.1 ∧
      KernelFresh s.parent.size m t p.2 ∧ p.1.offset = v.offset ∧ p.2.offset = 0 := by
  obtain ⟨hi,u,h1,run⟩ := build_bind run
  obtain ⟨a,w,h2,run⟩ := build_bind run
  cases run
  have q1 := Val.mul_quiet _ _ h1 st.size
  have su := q1.state st
  obtain ⟨d,hd,al,lo,nw⟩ := mul_gate h1 st hx hy
  have off : hi.offset = 0 := mul_offset_zero h1 st (.inr hr)
  rcases add_run h2 hx hd with ⟨e,_⟩ | ⟨_,c,hc,h⟩
  · exact absurd e (ne_of_new bx lo)
  · have q2 := gate_quiet _ _ _ hc su.size
    obtain ⟨-, nwc, loc, -⟩ := gate_cells hc su
    have alc := (gate_alone hc su).1
    refine ⟨u.parent.size, q1.size, q2.size, ⟨c, h, alc, loc, fun i => ?_⟩,
      ⟨d, hd, al.quiet q2, lo, fun i => ?_⟩, by rw [add_offset h2, off]; exact add_zero _, off⟩
    · rcases nwc i with z | big
      · exact .inl z
      · rcases alc i with z | ⟨ali, -⟩
        · exact .inl z
        · exact .inr ⟨big, ali.bound⟩
    · rcases nw i with z | big
      · exact .inl z
      · rcases al i with z | ⟨ali, -⟩
        · exact .inl z
        · exact .inr ⟨big, ali.bound⟩

private theorem nodup_ranges {A B : List Word} {a b c : Nat} (hA : ∀ w ∈ A, a ≤ w ∧ w < b)
    (hB : ∀ w ∈ B, b ≤ w ∧ w < c) (nA : A.Nodup) (nB : B.Nodup) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨nA, nB, fun x mx y my e =>
    absurd (by rw [e]; exact (hB y my).1 : b ≤ x) (Nat.not_le_of_lt (hA x mx).2)⟩

theorem kernel_pairs_fresh {r : Val} (hr : r.offset = 0) {y : Ext} (hy : r.cells = some y) :
    ∀ {vs : List Val} {s t : Builder} {ps : List (Val × Val)},
    (vs.mapM fun v => (do let hi ← v.mul r; return (← v.add hi, hi) : Build (Val × Val))).run s = some (ps,t) →
    PinState s → (∀ v ∈ vs, Celled s v) →
    (∀ p ∈ ps, KernelFresh s.parent.size t.parent.size t p.1 ∧ KernelFresh s.parent.size t.parent.size t p.2 ∧
      p.2.offset = 0) ∧ (ps.map Prod.fst).map Val.offset = vs.map Val.offset ∧
      ((ps.map Prod.fst).flatMap nzWords ++ (ps.map Prod.snd).flatMap nzWords).Nodup
  | [], _, _, _, hrun, _, _ => by cases hrun; simp
  | v :: vs, s, t, ps, hrun, st, hv => by
    rw [List.mapM_cons] at hrun
    obtain ⟨p,u,h1,hrun⟩ := build_bind hrun
    obtain ⟨qs,w,h2,hrun⟩ := build_bind hrun
    cases hrun
    have q1 : Quiet s u := (by repeat quiet_step : Quietly (do let hi ← v.mul r; return (← v.add hi, hi))) h1 st.size
    have q2 := Quietly.list _ (fun _ => by repeat quiet_step) h2 (q1.values st.size)
    obtain ⟨x, hx, bx⟩ := hv v (by simp)
    obtain ⟨m, lm, mu, f1, f2, o1, o2⟩ := kernel_pair_fresh h1 st hr hx bx hy
    obtain ⟨rest, ro, nd⟩ := kernel_pairs_fresh hr hy h2 (q1.state st) fun v' m' => (hv v' (by simp [m'])).grow q1.size
    have rw1 := fun w (h : w ∈ (qs.map Prod.fst).flatMap nzWords ++ (qs.map Prod.snd).flatMap nzWords) =>
      show u.parent.size ≤ w ∧ w < t.parent.size by
        simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
        rcases h with ⟨e, ⟨q, mq, rfl⟩, mw⟩ | ⟨e, ⟨q, mq, rfl⟩, mw⟩
        · exact (rest q mq).1.words w mw
        · exact (rest q mq).2.1.words w mw
    refine ⟨fun p' m' => ?_, by simp [o1, ro], ?_⟩
    · rcases List.mem_cons.mp m' with rfl | m'
      · exact ⟨(f1.quiet q2).mono lm (Nat.le_refl _) |>.mono (Nat.le_refl _) q2.size,
          ((f2.quiet q2).mono (Nat.le_refl _) (Nat.le_trans mu q2.size)), o2⟩
      · obtain ⟨a, b, c⟩ := rest p' m'
        exact ⟨a.mono q1.size (Nat.le_refl _), b.mono q1.size (Nat.le_refl _), c⟩
    · have perm : List.Perm ((List.map Prod.fst (p :: qs)).flatMap nzWords ++
          (List.map Prod.snd (p :: qs)).flatMap nzWords)
          (nzWords p.2 ++ (nzWords p.1 ++
            ((qs.map Prod.fst).flatMap nzWords ++ (qs.map Prod.snd).flatMap nzWords))) := by
        simp only [List.map_cons, List.flatMap_cons]
        exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.of_eq (by simp only [List.append_assoc]))
      refine perm.nodup_iff.mpr (nodup_ranges (b := m) (c := t.parent.size) (f2.words) ?_ f2.nodup
        (nodup_ranges (b := u.parent.size) (c := t.parent.size) f1.words rw1 f1.nodup nd))
      intro w mw
      have ut := q2.size
      rcases List.mem_append.mp mw with mw | mw
      · obtain ⟨w1, w2⟩ := f1.words w mw; exact ⟨w1, Nat.lt_of_lt_of_le w2 ut⟩
      · obtain ⟨w1, w2⟩ := rw1 w mw; exact ⟨Nat.le_trans mu w1, w2⟩

/-- One level of `eqKernel`. -/
private def eqKernelStep (low : List Val) (r : Val) : Build (List Val) := do
  let pairs ← low.mapM fun v => do
    let hi ← v.mul r
    return (← v.add hi, hi)
  return pairs.map Prod.fst ++ pairs.map Prod.snd

private theorem kernel_first {s t : Builder} {r : Val} {L : List Val}
    (run : (eqKernelStep [.constant 1] r).run s = some (L,t)) (hr : Celled s r) :
    t = s ∧ (∀ v ∈ L, Celled s v) ∧ ∀ v ∈ L, v.cells = r.cells := by
  unfold eqKernelStep at run
  obtain ⟨ps,u,hp,ret⟩ := build_bind run
  cases ret
  rw [List.mapM_cons] at hp
  obtain ⟨p,u1,h1,hp⟩ := build_bind hp
  obtain ⟨qs,u2,h2,hp⟩ := build_bind hp
  rw [List.mapM_nil] at h2
  cases h2
  cases hp
  obtain ⟨hi,u3,hm,h1⟩ := build_bind h1
  obtain ⟨a,u4,ha,h1⟩ := build_bind h1
  cases h1
  obtain ⟨y,hy,bd⟩ := hr
  rcases mul_none_left hm rfl with ⟨hn,-⟩ | ⟨y',hy',hs⟩
  · rw [hy] at hn; cases hn
  · rw [hy] at hy'
    cases hy'
    have one : ((1 : E) = 0) = False := eq_false (by decide)
    change (Val.scale y r.offset 1).run s = _ at hs
    simp only [Val.scale, one, ↓reduceIte] at hs
    cases hs
    obtain ⟨rfl,rfl⟩ := add_none_left ha rfl
    refine ⟨rfl,fun v m => ?_,fun v m => ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at m <;>
    rcases m with rfl | rfl <;> first | exact ⟨y,rfl,bd⟩ | exact hy.symm

private theorem kernel_rest : ∀ {xs L es : List Val} {s t : Builder}, xs ≠ [] →
    (xs.foldlM eqKernelStep L).run s = some (es,t) → PinState s → (∀ v ∈ L, Celled s v) →
    (∀ r ∈ xs, r.offset = 0 ∧ ∃ y, r.cells = some y) →
    (∀ e ∈ es, KernelFresh s.parent.size t.parent.size t e) ∧ (es.flatMap nzWords).Nodup
  | [], _, _, _, _, ne, _, _, _, _ => absurd rfl ne
  | r :: xs, L, es, s, t, _, hrun, st, hL, hx => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨L',u,h1,hrun⟩ := build_bind hrun
    have q : Quiet s u := (by unfold eqKernelStep; repeat quiet_step : Quietly (eqKernelStep L r)) h1 st.size
    obtain ⟨hr,y,hy⟩ := hx r (by simp)
    unfold eqKernelStep at h1
    obtain ⟨ps,u',hp,ret⟩ := build_bind h1
    cases ret
    obtain ⟨fr,-,nd⟩ := kernel_pairs_fresh hr hy hp st hL
    have level : ∀ e ∈ ps.map Prod.fst ++ ps.map Prod.snd, KernelFresh s.parent.size u.parent.size u e := by
      intro e m
      rcases List.mem_append.mp m with m | m <;> obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
      · exact (fr p mp).1
      · exact (fr p mp).2.1
    cases xs with
    | nil => cases hrun; exact ⟨level,by rw [List.flatMap_append]; exact nd⟩
    | cons r' xs =>
      have stu := q.state st
      obtain ⟨f,n⟩ := kernel_rest (List.cons_ne_nil _ _) hrun stu
        (fun v m => let ⟨d,hd,al,_⟩ := level v m; ⟨d,hd,Pins.Front.AloneCells.bound al stu⟩)
        fun r m => hx r (by simp [m])
      exact ⟨fun e m => (f e m).mono q.size (Nat.le_refl _),n⟩

/-- The last level of `eqKernel` on two points or more: new alone cells with pairwise different words. -/
theorem kernel_fresh {s t : Builder} {point es : List Val} (run : (eqKernel point).run s = some (es,t))
    (st : PinState s) (two : 2 ≤ point.length) (hp : ∀ r ∈ point, r.offset = 0 ∧ Celled s r) :
    (∀ e ∈ es, KernelFresh s.parent.size t.parent.size t e) ∧ (es.flatMap nzWords).Nodup := by
  obtain ⟨r0,r1,rest,rfl⟩ : ∃ r0 r1 rest, point = r0 :: r1 :: rest := by
    match point, two with | r0 :: r1 :: rest, _ => exact ⟨r0,r1,rest,rfl⟩
  change ((r0 :: r1 :: rest).foldlM eqKernelStep [.constant 1]).run s = some (es,t) at run
  rw [List.foldlM_cons] at run
  obtain ⟨L,u,h1,hrest⟩ := build_bind run
  obtain ⟨rfl,cl,-⟩ := kernel_first h1 (hp r0 (by simp)).2
  exact kernel_rest (List.cons_ne_nil _ _) hrest st cl fun r m =>
    let ⟨o,y,hy,_⟩ := hp r (by simp [m]); ⟨o,y,hy⟩

/-- The entries of `eqKernel` on points with cells whose first limb is not word 0 have the same property. -/
theorem eqKernel_first {s t : Builder} {point es : List Val} (run : (eqKernel point).run s = some (es,t))
    (st : PinState s) (hp : ∀ r ∈ point, r.offset = 0 ∧ Celled s r ∧ ∀ d, r.cells = some d → d[0] ≠ 0) :
    ∀ e ∈ es, ∀ d, e.cells = some d → d[0] ≠ 0 := by
  match point, run with
  | [], run => cases run; intro e m d hd; simp at m; subst m; cases hd
  | [r0], run =>
    change ([r0].foldlM eqKernelStep [.constant 1]).run s = some (es,t) at run
    rw [List.foldlM_cons] at run
    obtain ⟨L,u,h1,hrest⟩ := build_bind run
    obtain ⟨rfl,-,same⟩ := kernel_first h1 (hp r0 (by simp)).2.1
    cases hrest
    intro e m d hd
    exact (hp r0 (by simp)).2.2 d ((same e m).symm.trans hd)
  | r0 :: r1 :: rest, run =>
    obtain ⟨fr,-⟩ := kernel_fresh run st (by simp) fun r m => ⟨(hp r m).1,(hp r m).2.1⟩
    intro e m d hd
    obtain ⟨d',hd',-,lo,-⟩ := fr e m
    rw [hd] at hd'
    cases hd'
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) lo)

/-- Alone cells of offset 0. -/
def ZeroCheckable (s : Builder) (e : Val) : Prop := ∃ d, e.cells = some d ∧ AloneCells s d ∧ e.offset = 0

/-- Zero checks of values of alone cells with pairwise different words keep the pin state and `ZeroPins`. -/
theorem zero_checks : ∀ {xs : List Val} {s t : Builder} {y : PUnit},
    (forIn xs PUnit.unit fun (outside : Val) _ => do
      outside.assertEq (.constant 0); pure (ForInStep.yield PUnit.unit)).run s = some (y,t) →
    PinState s → ZeroPins s → (∀ e ∈ xs, ZeroCheckable s e) → (xs.flatMap nzWords).Nodup → PinState t ∧ ZeroPins t
  | [], _, _, _, hrun, st, hs, _, _ => by cases hrun; exact ⟨st,hs⟩
  | e :: xs, s, t, y, hrun, st, hs, he, nd => by
    rw [List.forIn_cons] at hrun
    obtain ⟨⟨step,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨_,u',ha,hp⟩ := build_bind h1
    cases hp
    obtain ⟨d,hd,al,off⟩ := he e (by simp)
    have z1 := ZeroPins.assertEq ha hs st
      (zeroSafe_fresh_constant hd (al.fresh st) rfl (by rw [off]; exact add_zero _))
    have st1 := Pins.assertEq_state ha st (.inl ⟨d,hd,al.fresh st⟩)
    rw [List.flatMap_cons] at nd
    obtain ⟨-,nd',dis⟩ := List.nodup_append.mp nd
    have keep (e' : Val) (m : e' ∈ xs) : ZeroCheckable u e' := by
      obtain ⟨d',hd',al',off'⟩ := he e' (by simp [m])
      refine ⟨d',hd',fun i => (al' i).imp_right fun ⟨a,ne⟩ => ⟨Pins.assertEq_alone ha st a ?_ ?_,ne⟩,off'⟩
      · intro x hx mx
        rw [hd] at hx
        cases hx
        have nz : d'[i] ≠ 0 := fun z => a.free 0 (z ▸ st.zero)
        refine dis d'[i] ?_ d'[i] (List.mem_flatMap.mpr ⟨e',m,?_⟩) rfl
        · simp only [nzWords, hd, List.mem_filter, decide_eq_true_eq]; exact ⟨mx,nz⟩
        · simp only [nzWords, hd', List.mem_filter, decide_eq_true_eq]; exact ⟨by simp,nz⟩
      · intro y hy; cases hy
    exact zero_checks h2 st1 z1 keep nd'

theorem oneHot_zero {old : List Word} {s₀ s : Builder} (low high value : Nat) :
    ZBKeeps old s₀ s (OneHot.new low high value) := by
  intro o t run r hs
  have st := r.state
  unfold OneHot.new at run
  dsimp only at run
  obtain ⟨_,u1,g1,run1⟩ := build_bind run
  obtain ⟨⟨lh,-,-⟩,rfl⟩ := guard_run g1
  obtain ⟨_,u2,g2,run2⟩ := build_bind run1
  obtain ⟨-,rfl⟩ := guard_run g2
  obtain ⟨bits,u3,hb,run3⟩ := build_bind run2
  have z3 := booleans_zero hb st hs
  obtain ⟨r3,info⟩ := booleans_reach (old := []) hb st
  have st3 := r3.state
  have len : bits.length = LeanVM.log2Ceil (high - low + 1) := by rw [booleans_words hb]; simp
  obtain ⟨es,u4,he,run4⟩ := build_bind run3
  have q4 := eqKernel_quiet _ he st3.size
  obtain ⟨_,u5,hl,ret⟩ := build_bind run4
  cases ret
  have hp : ∀ r ∈ bits, r.offset = 0 ∧ Celled u3 r := fun v m => by
    obtain ⟨w,rfl,-,hi⟩ := info v m
    exact ⟨rfl,_,rfl,fun i => match i with
      | ⟨0,_⟩ => hi | ⟨1,_⟩ => Nat.lt_trans Nat.zero_lt_one st3.base | ⟨2,_⟩ => Nat.lt_trans Nat.zero_lt_one st3.base⟩
  rcases Nat.lt_or_ge bits.length 2 with small | two
  · have size := eqKernel_size _ he
    have none : es.drop (high - low + 1) = [] := by
      refine List.drop_eq_nil_of_le ?_
      rw [size]
      rcases (by omega : bits.length = 0 ∨ bits.length = 1) with h0 | h1
      · rw [h0]; simp
      · rw [h1]
        refine Nat.le_of_not_lt fun lt => ?_
        have e1 : high - low + 1 = 1 := by omega
        rw [h1, e1] at len
        exact absurd len (by decide)
    rw [none] at hl
    cases hl
    exact z3.quiet st3 q4
  · obtain ⟨fr,nd⟩ := kernel_fresh he st3 two hp
    have offs := eqKernel_offsets (fun v m => (hp v m).1) he
    refine (zero_checks hl (q4.state st3) (z3.quiet st3 q4) (fun e m => ?_) ?_).2
    · obtain ⟨d,hd,al,-⟩ := fr e (List.mem_of_mem_drop m)
      refine ⟨d,hd,al,offs e ?_⟩
      rw [show high - low + 1 = 1 + (high - low) by omega, ← List.drop_drop] at m
      exact List.mem_of_mem_drop m
    · rw [← List.take_append_drop (high - low + 1) es, List.flatMap_append] at nd
      exact (List.nodup_append.mp nd).2.1

/-- The guard of `assertEqIf` fails on a difference with no cells. -/
private theorem difference_cells {s t u : Builder} {d : Val} {v : E} (value : d.value.run s = some (v,t))
    (check : (guard (d ≠ .constant v) : Build Unit).run t = some ((),u)) : ∃ y, d.cells = some y := by
  obtain ⟨c,k⟩ := d
  cases c with
  | some y => exact ⟨y,rfl⟩
  | none =>
    simp only [Val.value,Val.assigned] at value
    cases value
    simp only [Val.constant,Option.elim,zero_add,ne_eq,guard] at check
    exact absurd check (by simp [StateT.run_failure])

theorem zeroSafe_alone_offset {s : Builder} {a b : Val} {x : Ext} (hx : a.cells = some x) (hb : b.cells = none)
    (al : AloneCells s x) (low : x[0] ≠ 0) (st : PinState s)
    (upper : (words (a.offset + b.offset))[1] = 0 ∧ (words (a.offset + b.offset))[2] = 0) : ZeroSafe s a b := by
  unfold ZeroSafe; rw [hx,hb]; exact zeroSafe_alone_constant al low st upper

/-- Away from the constant selector 1, `assertEqIf` keeps `ZeroPins` when the offsets of its sides sum to 0 or 1:
its check is a new product against 0. -/
theorem ZeroPins.assertEqIf_guarded {s t : Builder} {sel a b : Val} (one : sel ≠ .constant 1)
    (off : a.offset + b.offset = 0 ∨ a.offset + b.offset = 1) (run : (assertEqIf sel a b).run s = some ((),t))
    (st : PinState s) (z : ZeroPins s) : ZeroPins t := by
  by_cases zero : sel = .constant 0
  · subst zero; rw [assertEqIf_zero] at run; cases run; exact z
  simp only [assertEqIf,one,zero,↓reduceIte,StateT.run_bind] at run
  obtain ⟨⟨d,s1⟩,hd,run⟩ := Option.bind_eq_some_iff.mp run
  have q1 := Val.add_quiet a b hd st.size
  have od : d.offset = a.offset + b.offset := add_offset hd
  split at run
  · simp only [StateT.run_bind] at run
    obtain ⟨⟨v,s2⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,s3⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨m,s4⟩,hm,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y,hy⟩ := difference_cells hv hg
    have q2 := Val.value_quiet d hv (q1.values st.size)
    have q13 := (q1.trans q2).trans (Quietly.guard _ hg ((q1.trans q2).values st.size))
    have st3 := q13.state st
    have z3 := z.quiet st q13
    cases hs : sel.cells with
    | some x =>
      have q4 := Val.mul_quiet sel d hm st3.size
      obtain ⟨⟨mx,hmx,al⟩,-,om⟩ := mul_cells hm st3 hs hy
      exact ZeroPins.assertEq run (z3.quiet st3 q4) (q4.state st3)
        (zeroSafe_fresh_constant hmx (al.fresh (q4.state st3)) rfl (by rw [om]; exact add_zero _))
    | none =>
      rcases mul_none_left hm hs with ⟨h,-⟩ | ⟨y',hy',hsc⟩
      · rw [hy] at h; cases h
      rw [hy] at hy'
      cases hy'
      have k0 : sel.offset ≠ 0 := fun e => zero (by obtain ⟨c,k⟩ := sel; cases hs; simp only at e; rw [e]; rfl)
      have k1 : sel.offset ≠ 1 := fun e => one (by obtain ⟨c,k⟩ := sel; cases hs; simp only at e; rw [e]; rfl)
      unfold Val.scale at hsc
      simp only [k0,k1,↓reduceIte] at hsc
      obtain ⟨r,u5,hl,hsc⟩ := build_bind hsc
      obtain ⟨e,u6,hge,hsc⟩ := build_bind hsc
      cases hsc
      have ql := Val.limbs_quiet _ hl st3.size
      have st5 := ql.state st3
      have z5 := z3.quiet st3 ql
      have qg := gate_quiet _ _ _ hge st5.size
      have st6 := qg.state st5
      have z6 := z5.quiet st5 qg
      obtain ⟨-,-,e0,-⟩ := gate_cells hge st5
      have alc := (gate_alone hge st5).1
      cases hK : (inK y && inK r && inK zeroExt) with
      | true =>
        have rK : r[1] = 0 ∧ r[2] = 0 := by simp [inK] at hK; exact ⟨hK.1.2.1,hK.1.2.2⟩
        have hw := limbs_constant hl st3.size
        have upper : (words sel.offset)[1] = 0 ∧ (words sel.offset)[2] = 0 :=
          ⟨z5 _ _ (hw 1) (by have e : r[(1 : Fin 3)] = 0 := rK.1; rw [e]; exact root_zero_word _),
            z5 _ _ (hw 2) (by have e : r[(2 : Fin 3)] = 0 := rK.2; rw [e]; exact root_zero_word _)⟩
        have low : e[0] ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st5.base) e0)
        rcases off with o0 | o1
        · exact ZeroPins.assertEq run z6 st6 (zeroSafe_fresh_constant rfl (alc.fresh st6) rfl
            (by simp only [Val.constant,od,o0,zero_mul,add_zero]))
        · exact ZeroPins.assertEq run z6 st6 (zeroSafe_alone_offset rfl rfl alc low st6
            (by simp only [Val.constant,od,o1,one_mul,add_zero]; exact upper))
      | false =>
        exact ZeroPins.assertEq_plain run z6 st6
          (.inl ⟨e,rfl,PlainCells.of_alone alc (gate_mixed hge hK (st5.size ▸ Nat.lt_trans Nat.zero_lt_one st5.base))⟩)
  · cases run; exact z.quiet st q1

end VerifierCircuit.Count
