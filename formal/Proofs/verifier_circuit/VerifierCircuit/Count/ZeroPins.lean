module

public import VerifierCircuit.Proof.ComposePins
public import VerifierCircuit.Proof.ComposePinsAssert
public import VerifierCircuit.Proof.FinishAlloc
import Batteries.Control.Lemmas

/-! # The copy class of word 0

`ZeroPins` states that the class of word 0 holds no cached word of a nonzero constant. The initial builder has it,
quiet steps keep it, and a join keeps it when the class of word 0 meets word 0 or a class with no cached word.
`ZeroSafe` is the premise of one assertion that keeps it, beside `Pins.AssertSafe` that keeps the pin separation.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def ZeroPins (s : Builder) : Prop :=
  ∀ (k : UInt64) (i : Word), s.constants[k]? = some i → root s.parent i = 0 → k = 0

theorem ZeroPins.initial : ZeroPins {} := by
  intro k i h zero
  have pin := initial_allocated.pin k i h
  have eq : root ({} : Builder).parent i = i := by
    rw [Pins.root_def]
    have h : ({} : Builder).parent[i]! = i := by
      have hi : i < 2 := pin.1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]; rfl
      · rw [h]; rfl
    rw [h, ite_eq_right (Nat.lt_irrefl _)]
  have : i = 0 := eq.symm.trans zero
  exact pin.2.symm.trans (this ▸ initial_allocated.zero)

theorem ZeroPins.quiet {s t : Builder} (hs : ZeroPins s) (st : Pins.PinState s) (q : Pins.Quiet s t) :
    ZeroPins t := by
  intro k i hit z
  rcases q.pins k i hit with old | ⟨lo, hi⟩
  · exact hs k i old ((q.root_old (st.cached k i old)).symm.trans z)
  · have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt st.base) lo
    exact absurd ((q.root_new lo hi).symm.trans z) pos.ne'

def Compatible (s : Builder) (x y : Word) : Prop :=
  (root s.parent x = 0 → root s.parent y = 0 ∨ Pins.Plain s y) ∧
  (root s.parent y = 0 → root s.parent x = 0 ∨ Pins.Plain s x)

theorem ZeroPins.join {s t : Builder} {x y : Word} (hs : ZeroPins s)
    (run : (Spec.VerifierCircuit.join x y).run s = some ((),t)) (ok : Compatible s x y) :
    ZeroPins t := by
  intro k i hit z
  have pin : s.constants[k]? = some i := by
    change some _ = some _ at run
    cases run
    exact hit
  rw [Pins.root_join run] at z
  split at z
  · rename_i same
    rcases Nat.le_total (root s.parent x) (root s.parent y) with le | le
    · rw [Nat.min_eq_left le] at z
      rw [Nat.max_eq_right le] at same
      exact hs k i pin (same.trans ((ok.1 z).resolve_right fun plain => plain k i pin same))
    · rw [Nat.min_eq_right le] at z
      rw [Nat.max_eq_left le] at same
      exact hs k i pin (same.trans ((ok.2 z).resolve_right fun plain => plain k i pin same))
  · exact hs k i pin z

/-- A limb is in the class of word 0, or its class holds no cached word and no other limb. -/
def Apart (s : Builder) (x : Ext) (i : Fin 3) : Prop :=
  root s.parent x[i] = 0 ∨ Pins.Plain s x[i] ∧ ∀ j : Fin 3, j ≠ i → root s.parent x[j] ≠ root s.parent x[i]

/-- A pair with a side in the class of word 0 has both sides in one class, or it has a side whose class holds no
cached word and no word of another pair. -/
def ZeroPlan (s : Builder) (pairs : List (Word × Word)) : Prop :=
  ∀ n (h : n < pairs.length), root s.parent pairs[n].1 = 0 ∨ root s.parent pairs[n].2 = 0 →
    root s.parent pairs[n].1 = root s.parent pairs[n].2 ∨
      ∃ w, (w = pairs[n].1 ∨ w = pairs[n].2) ∧ Pins.Plain s w ∧ ∀ m (hm : m < pairs.length), m ≠ n →
        root s.parent pairs[m].1 ≠ root s.parent w ∧ root s.parent pairs[m].2 ≠ root s.parent w

/-- A pair has both sides in the class of word 0, or a chosen side whose class holds no cached word and no chosen side
of another pair. -/
def SidePlan (s : Builder) (pairs : List (Word × Word)) (side : Nat → Word) : Prop :=
  ∀ n (h : n < pairs.length), root s.parent pairs[n].1 = 0 ∧ root s.parent pairs[n].2 = 0 ∨
    (side n = pairs[n].1 ∨ side n = pairs[n].2) ∧ Pins.Plain s (side n) ∧
      ∀ m (hm : m < pairs.length), m ≠ n → ¬(root s.parent pairs[m].1 = 0 ∧ root s.parent pairs[m].2 = 0) →
        root s.parent (side m) ≠ root s.parent (side n)

/-- The premise of one assertion that keeps `ZeroPins`. The limbs are allocated. Against a constant, a limb in the
class of word 0 meets lane 0, and a limb that meets lane 0 is apart. Against cells with a sum of offsets 0, the limb
pairs follow `ZeroPlan`. Otherwise, when the second side is in the base field, the upper limbs of the first side are
apart, since they meet word 0 in a new gate output. -/
def ZeroSafe (s : Builder) (a b : Val) : Prop :=
  match a.cells, b.cells with
  | none, none => True
  | some x, none | none, some x => ∀ i : Fin 3, x[i] < s.parent.size ∧
      (root s.parent x[i] = 0 → (words (a.offset + b.offset))[i] = 0) ∧
      ((words (a.offset + b.offset))[i] = 0 → Apart s x i)
  | some x, some y => (∀ i : Fin 3, x[i] < s.parent.size ∧ y[i] < s.parent.size) ∧
      (a.offset + b.offset = 0 → ZeroPlan s (x.toList.zip y.toList)) ∧
      (a.offset + b.offset ≠ 0 → y[1] = 0 ∧ y[2] = 0 → ∀ i : Fin 3, i ≠ 0 → Apart s x i)

theorem Plain.root_ne_zero {s : Builder} {w : Word} (pl : Pins.Plain s w) (zero : s.constants[(0 : UInt64)]? = some 0) :
    root s.parent w ≠ 0 := fun h => pl 0 0 zero (by rw [Pins.root_zero_word, h])

private theorem ZeroPlan.compatible {s : Builder} {x y : Word} {rest : List (Word × Word)}
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : ZeroPlan s ((x,y) :: rest)) : Compatible s x y := by
  have h := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at h
  constructor
  · intro hx
    rcases h (.inl hx) with same | ⟨w, hw, pl, -⟩
    · exact .inl (same.symm.trans hx)
    · rcases hw with rfl | rfl
      · exact absurd hx (Plain.root_ne_zero pl zero)
      · exact .inr pl
  · intro hy
    rcases h (.inr hy) with same | ⟨w, hw, pl, -⟩
    · exact .inl (same.trans hy)
    · rcases hw with rfl | rfl
      · exact .inr pl
      · exact absurd hy (Plain.root_ne_zero pl zero)

private theorem ZeroPlan.tail {s t : Builder} {x y : Word} {rest : List (Word × Word)}
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : ZeroPlan s ((x,y) :: rest))
    (run : (Spec.VerifierCircuit.join x y).run s = some ((),t)) : ZeroPlan t rest := by
  have r := Pins.root_join run
  have cs : t.constants = s.constants := by change some _ = some _ at run; cases run; rfl
  have moved (u : Word) : root t.parent u = root s.parent u ∨
      root t.parent u = min (root s.parent x) (root s.parent y) := by
    rw [r]; split <;> simp
  have head := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at head
  intro n h hz
  have hn := plan (n+1) (by simpa using h)
  simp only [List.getElem_cons_succ] at hn
  by_cases hs : root s.parent rest[n].1 = 0 ∨ root s.parent rest[n].2 = 0
  · rcases hn hs with same | ⟨w, hw, pl, av⟩
    · left; rw [r, r, same]
    · have a0 := av 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at a0
      have rw' : root t.parent w = root s.parent w := by rw [r]; split <;> word_omega
      right
      refine ⟨w, hw, fun k c hc => ?_, fun m hm ne => ?_⟩
      · rw [cs] at hc
        have := pl k c hc
        rw [rw']; rcases moved c with e | e <;> rw [e] <;> word_omega
      · have am := av (m+1) (by simpa using hm) (by simpa using ne)
        simp only [List.getElem_cons_succ] at am
        rw [rw']
        constructor <;> rcases moved _ with e | e <;> rw [e] <;> word_omega
  · exfalso
    have ns1 : root s.parent rest[n].1 ≠ 0 := fun e => hs (.inl e)
    have ns2 : root s.parent rest[n].2 ≠ 0 := fun e => hs (.inr e)
    have lifted {u : Word} (hu : root t.parent u = 0) (ns : root s.parent u ≠ 0) :
        root s.parent u = max (root s.parent x) (root s.parent y) ∧
          min (root s.parent x) (root s.parent y) = 0 := by
      rw [r] at hu; split at hu
      · exact ⟨‹_›, hu⟩
      · exact absurd hu ns
    obtain ⟨u, hu, top, low⟩ : ∃ u, (u = rest[n].1 ∨ u = rest[n].2) ∧
        root s.parent u = max (root s.parent x) (root s.parent y) ∧
          min (root s.parent x) (root s.parent y) = 0 := by
      rcases hz with z | z
      · exact ⟨_, .inl rfl, lifted z ns1⟩
      · exact ⟨_, .inr rfl, lifted z ns2⟩
    have nsu : root s.parent u ≠ 0 := by rcases hu with e | e <;> rw [e]; exacts [ns1, ns2]
    have z : root s.parent x = 0 ∨ root s.parent y = 0 := by word_omega
    rcases head z with same | ⟨w, hw, pl, av⟩
    · word_omega
    · have a := av (n+1) (by simpa using h) (by simp)
      simp only [List.getElem_cons_succ] at a
      have nz := Plain.root_ne_zero pl zero
      have ru : root s.parent u ≠ root s.parent w := by rcases hu with e | e <;> rw [e]; exacts [a.1, a.2]
      have rw2 : root s.parent w = root s.parent x ∨ root s.parent w = root s.parent y := by
        rcases hw with e | e <;> rw [e] <;> simp
      word_omega

theorem ZeroPins.joinAll {pairs : List (Word × Word)} {s t : Builder} (hs : ZeroPins s)
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : ZeroPlan s pairs)
    (run : (Pins.joinAll pairs).run s = some ((),t)) : ZeroPins t := by
  induction pairs generalizing s with
  | nil => simp [Pins.joinAll] at run; cases run; exact hs
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (Spec.VerifierCircuit.join x y).run s = some ((),u) := rfl
    have tail : (Pins.joinAll rest).run u = some ((),t) := by
      simpa [Pins.joinAll,List.forIn_cons,bind_assoc,he] using run
    exact ih (hs.join he (plan.compatible zero)) zero (plan.tail zero he) tail

private theorem SidePlan.compatible {s : Builder} {x y : Word} {rest : List (Word × Word)} {side : Nat → Word}
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : SidePlan s ((x,y) :: rest) side) : Compatible s x y := by
  have h := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at h
  rcases h with ⟨zx, zy⟩ | ⟨hw, pl, -⟩
  · exact ⟨fun _ => .inl zy, fun _ => .inl zx⟩
  · have nz := Plain.root_ne_zero pl zero
    rcases hw with e | e <;> rw [e] at pl nz
    · exact ⟨fun z => absurd z nz, fun _ => .inr pl⟩
    · exact ⟨fun _ => .inr pl, fun z => absurd z nz⟩

private theorem SidePlan.tail {s t : Builder} {x y : Word} {rest : List (Word × Word)} {side : Nat → Word}
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : SidePlan s ((x,y) :: rest) side)
    (run : (Spec.VerifierCircuit.join x y).run s = some ((),t)) : SidePlan t rest (fun n => side (n+1)) := by
  have r := Pins.root_join run
  have cs : t.constants = s.constants := by change some _ = some _ at run; cases run; rfl
  have moved (u : Word) : root t.parent u = root s.parent u ∧ root s.parent u ≠ root s.parent x ∧
      root s.parent u ≠ root s.parent y ∨ root t.parent u = min (root s.parent x) (root s.parent y) ∧
        (root s.parent u = root s.parent x ∨ root s.parent u = root s.parent y) := by
    rw [r]
    rcases Nat.le_total (root s.parent x) (root s.parent y) with le | le
    · rw [Nat.max_eq_right le, Nat.min_eq_left le]
      split
      · next e => exact .inr ⟨rfl, .inr e⟩
      · next e =>
        by_cases ex : root s.parent u = root s.parent x
        · exact .inr ⟨ex, .inl ex⟩
        · exact .inl ⟨rfl, ex, e⟩
    · rw [Nat.max_eq_left le, Nat.min_eq_right le]
      split
      · next e => exact .inr ⟨rfl, .inl e⟩
      · next e =>
        by_cases ey : root s.parent u = root s.parent y
        · exact .inr ⟨ey, .inr ey⟩
        · exact .inl ⟨rfl, e, ey⟩
  have head := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at head
  have trivial (m : Nat) (hm : m < rest.length) (z : root s.parent rest[m].1 = 0 ∧ root s.parent rest[m].2 = 0) :
      root t.parent rest[m].1 = 0 ∧ root t.parent rest[m].2 = 0 :=
    ⟨Pins.root_zero_join z.1 run, Pins.root_zero_join z.2 run⟩
  intro n h
  rcases plan (n+1) (by simpa using h) with z | ⟨hw, pl, av⟩
  · left; simp only [List.getElem_cons_succ] at z; exact trivial n h z
  simp only [List.getElem_cons_succ] at hw av
  have nz := Plain.root_ne_zero pl zero
  have ntn : ¬(root s.parent rest[n].1 = 0 ∧ root s.parent rest[n].2 = 0) := fun ⟨z1, z2⟩ =>
    nz (by rcases hw with e | e <;> rw [e] <;> assumption)
  -- The class of the chosen side joins only a plain class.
  have other : ∀ u, (root s.parent u = root s.parent x ∨ root s.parent u = root s.parent y) →
      root s.parent (side (n+1)) = root s.parent u → ∀ (k : UInt64) (c : Word), s.constants[k]? = some c →
        root s.parent c ≠ root s.parent x ∧ root s.parent c ≠ root s.parent y := by
    intro u hu e k c hc
    rcases head with ⟨zx, zy⟩ | ⟨hh, plh, avh⟩
    · rcases hu with hu | hu <;> word_omega
    · have a0 := avh (n+1) (by simpa using h) (by simp) (by simpa using ntn)
      have p1 := pl k c hc
      have p2 := plh k c hc
      rcases hh with eh | eh <;> rw [eh] at p2 a0 <;> rcases hu with hu | hu <;> word_omega
  refine .inr ⟨hw, fun k c hc => ?_, fun m hm ne nt => ?_⟩
  · rw [cs] at hc
    have p1 := pl k c hc
    rcases moved (side (n+1)) with ⟨e1, n1, n2⟩ | ⟨e1, hu⟩
    · rcases moved c with ⟨e2, -, -⟩ | ⟨e2, hc'⟩ <;> rw [e1, e2] <;> word_omega
    · have o := other _ hu rfl k c hc
      rcases moved c with ⟨e2, -, -⟩ | ⟨e2, hc'⟩ <;> rw [e1, e2] <;> word_omega
  · have nts : ¬(root s.parent rest[m].1 = 0 ∧ root s.parent rest[m].2 = 0) := fun z => nt (trivial m hm z)
    have am := av (m+1) (by simpa using hm) (by simpa using ne) (by simpa using nts)
    rcases moved (side (n+1)) with ⟨e1, n1, n2⟩ | ⟨e1, hu⟩ <;>
      rcases moved (side (m+1)) with ⟨e2, n3, n4⟩ | ⟨e2, hu'⟩
    · rw [e1, e2]; exact am
    · rw [e1, e2]; word_omega
    · rw [e1, e2]; word_omega
    · exfalso
      rcases head with ⟨zx, zy⟩ | ⟨hh, plh, avh⟩
      · exact nz (by rcases hu with hu | hu <;> word_omega)
      · have an := avh (n+1) (by simpa using h) (by simp) (by simpa using ntn)
        have am' := avh (m+1) (by simpa using hm) (by simp) (by simpa using nts)
        rcases hh with eh | eh <;> rw [eh] at an am' <;> rcases hu with hu | hu <;> rcases hu' with hu' | hu' <;>
          word_omega

theorem ZeroPins.joinAll_side {pairs : List (Word × Word)} {side : Nat → Word} {s t : Builder} (hs : ZeroPins s)
    (zero : s.constants[(0 : UInt64)]? = some 0) (plan : SidePlan s pairs side)
    (run : (Pins.joinAll pairs).run s = some ((),t)) : ZeroPins t := by
  induction pairs generalizing s side with
  | nil => simp [Pins.joinAll] at run; cases run; exact hs
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (Spec.VerifierCircuit.join x y).run s = some ((),u) := rfl
    have tail : (Pins.joinAll rest).run u = some ((),t) := by
      simpa [Pins.joinAll,List.forIn_cons,bind_assoc,he] using run
    exact ih (hs.join he (plan.compatible zero)) zero (plan.tail zero he) tail

private theorem constants_cached (vs : List UInt64) {s u : Builder} {r : List Word}
    (run : (vs.mapM Word.constant).run s = some (r,u)) (size : s.parent.size = s.values.size) :
    ∀ n (h : n < vs.length), ∃ h' : n < r.length, u.constants[vs[n]]? = some r[n] := by
  induction vs generalizing s r with
  | nil => intro n h; simp at h
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨⟨i,s1⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r',u'⟩,hr,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    have q := Pins.Word.constant_quiet v hi size
    intro n h
    cases n with
    | zero =>
      have first : s1.constants[v]? = some i := by
        change (Word.constant v).run s = some (i,s1) at hi
        cases hv : s.constants[v]? with
        | some j => simp [Word.constant,hv] at hi; obtain ⟨rfl,rfl⟩ := hi; exact hv
        | none => simp [Word.constant,Word.free,hv] at hi; obtain ⟨rfl,rfl⟩ := hi; simp
      exact ⟨by simp, (Pins.Quietly.list vs Pins.Word.constant_quiet hr (q.values size)).keep v i first⟩
    | succ n =>
      obtain ⟨h', e⟩ := ih hr (q.values size) n (by simpa using h)
      exact ⟨by simpa using h', by simpa using e⟩

theorem limbs_constant {s u : Builder} {v : E} {r : Ext} (run : (Val.constant v).limbs.run s = some (r,u))
    (size : s.parent.size = s.values.size) : ∀ i : Fin 3, u.constants[(words v)[i]]? = some r[i] := by
  change ((words v).mapM Word.constant).run s = some (r,u) at run
  have eq : Array.toList <$> (Vector.toArray <$> (words v).mapM Word.constant) =
      (words v).toList.mapM Word.constant := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have h := congrArg (fun f => f.run s) eq
  simp only [StateT.run_map,run] at h
  intro i
  obtain ⟨_, e⟩ := constants_cached _ h.symm size i.val (by simp)
  simpa using e

/-- The joins of the limbs of a side with the limbs of a constant keep `ZeroPins`. -/
private theorem against_constant {s u t : Builder} {x r : Ext} {v : E} (hs : ZeroPins s) (st : Pins.PinState s)
    (safe : ∀ i : Fin 3, x[i] < s.parent.size ∧ (root s.parent x[i] = 0 → (words v)[i] = 0) ∧
      ((words v)[i] = 0 → Apart s x i))
    (hl : (Val.constant v).limbs.run s = some (r,u)) (hj : (Pins.joinAll (x.toList.zip r.toList)).run u = some ((),t)) :
    ZeroPins t := by
  have q := Pins.Val.limbs_quiet _ hl st.size
  have stu := q.state st
  have zu := hs.quiet st q
  have cached := limbs_constant hl st.size
  have rx (j : Fin 3) : root u.parent x[j] = root s.parent x[j] := q.root_old (safe j).1
  refine ZeroPins.joinAll zu stu.zero ?_ hj
  intro n hn hz
  have n3 : n < 3 := by simpa using hn
  let i : Fin 3 := ⟨n, n3⟩
  obtain ⟨bound, toLane, fromLane⟩ := safe i
  simp only [List.getElem_zip, Vector.getElem_toList] at hz ⊢
  by_cases lane : (words v)[i] = 0
  · have r0 : r[i] = 0 := by
      have c := cached i
      rw [lane, stu.zero] at c
      exact (Option.some.inj c).symm
    rcases fromLane lane with z | ⟨pl, apart⟩
    · left
      change root u.parent x[i] = root u.parent r[i]
      rw [r0, Pins.root_zero_word, rx]; exact z
    · right
      have plu := pl.quiet bound st q
      refine ⟨x[i], .inl rfl, plu, fun m hm ne => ?_⟩
      have m3 : m < 3 := by simpa using hm
      refine ⟨?_, plu _ _ (cached ⟨m, m3⟩)⟩
      change root u.parent x[(⟨m, m3⟩ : Fin 3)] ≠ root u.parent x[i]
      rw [rx, rx]
      exact apart ⟨m, m3⟩ fun e => ne (congrArg Fin.val e)
  · exfalso
    rcases hz with z | z
    · exact lane (toLane ((rx i).symm.trans z))
    · exact lane (zu _ _ (cached i) z)

/-- A gate with an input outside the base field has no limb word 0. -/
theorem gate_mixed {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d,t))
    (h : (inK a && inK b && inK c) = false) (size : 0 < s.values.size) : ∀ i : Fin 3, d[i] ≠ 0 := by
  simp only [gate,StateT.run_bind,StateT.run_get,pure_bind] at run
  rw [ite_eq_right (by simp [h])] at run
  obtain ⟨⟨e,u⟩,he,rest⟩ := Option.bind_eq_some_iff.mp run
  simp at rest
  obtain ⟨rfl,rfl⟩ := rest
  obtain ⟨hd,-,-⟩ := Pins.vector_frees he
  intro i
  have at_i : e.toList[i.val]'(by simp) = (List.range' s.values.size 3)[i.val]'(by simp) := by simp only [hd]
  simp only [Vector.getElem_toList, List.getElem_range'] at at_i
  change e[i.val] ≠ 0
  rw [at_i]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le size (Nat.le_add_right _ _))

theorem gate_ext {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d,t)) (ha : inK a = false)
    (size : 0 < s.values.size) : ∀ i : Fin 3, d[i] ≠ 0 :=
  gate_mixed run (by simp [ha]) size

/-- The joins of the limbs of a side with the limbs of a new gate output keep `ZeroPins`. -/
private theorem against_gate {s u1 u t : Builder} {x y cs r : Ext} {v : E} (hs : ZeroPins s) (st : Pins.PinState s)
    (bounds : ∀ i : Fin 3, x[i] < s.parent.size) (upper : y[1] = 0 ∧ y[2] = 0 → ∀ i : Fin 3, i ≠ 0 → Apart s x i)
    (hc : ((words v).mapM Word.constant).run s = some (cs,u1)) (hg : (gate y oneExt cs).run u1 = some (r,u))
    (hj : (Pins.joinAll (x.toList.zip r.toList)).run u = some ((),t)) : ZeroPins t := by
  have q1 := Pins.Quietly.vector _ Pins.Word.constant_quiet hc st.size
  have st1 := q1.state st
  obtain ⟨fresh, news, first, alone⟩ := Pins.gate_cells hg st1
  have q := q1.trans (Pins.gate_quiet _ _ _ hg st1.size)
  have stu := q.state st
  have zu := hs.quiet st q
  have rx (j : Fin 3) : root u.parent x[j] = root s.parent x[j] := q.root_old (bounds j)
  have below (j m : Fin 3) (ne : r[m] ≠ 0) : root u.parent x[j] < r[m] := by
    have := root_le s.parent x[j]
    have := bounds j
    have := (news m).resolve_left ne
    have := q1.size
    rw [rx]; word_omega
  refine ZeroPins.joinAll zu stu.zero ?_ hj
  intro n hn hz
  have n3 : n < 3 := by simpa using hn
  let i : Fin 3 := ⟨n, n3⟩
  simp only [List.getElem_zip, Vector.getElem_toList] at hz ⊢
  by_cases gz : r[i] = 0
  · have n0 : i ≠ 0 := by
      intro e
      obtain rfl : n = 0 := congrArg Fin.val e
      have g0 : r[0] = 0 := gz
      have := st1.base
      word_omega
    have ky : y[1] = 0 ∧ y[2] = 0 := by
      cases h : inK y
      · exact absurd gz (gate_ext hg h (st1.size ▸ Nat.lt_trans Nat.zero_lt_one st1.base) i)
      · simpa [inK] using h
    rcases upper ky i n0 with z | ⟨pl, apart⟩
    · left
      change root u.parent x[i] = root u.parent r[i]
      rw [gz, Pins.root_zero_word, rx]; exact z
    · right
      have plu := pl.quiet (bounds i) st q
      refine ⟨x[i], .inl rfl, plu, fun m hm ne => ?_⟩
      have m3 : m < 3 := by simpa using hm
      let j : Fin 3 := ⟨m, m3⟩
      constructor
      · change root u.parent x[j] ≠ root u.parent x[i]
        rw [rx, rx]
        exact apart j fun e => ne (congrArg Fin.val e)
      · change root u.parent r[j] ≠ root u.parent x[i]
        by_cases gm : r[j] = 0
        · rw [gm, Pins.root_zero_word]; exact (Plain.root_ne_zero plu stu.zero).symm
        · rw [(alone j gm).self_root]; exact (below i j gm).ne'
  · have al := alone i gz
    right
    refine ⟨r[i], .inr rfl, al.plain, fun m hm ne => ?_⟩
    have m3 : m < 3 := by simpa using hm
    let j : Fin 3 := ⟨m, m3⟩
    change root u.parent x[j] ≠ root u.parent r[i] ∧ root u.parent r[j] ≠ root u.parent r[i]
    rw [al.self_root]
    refine ⟨(below j i gz).ne, ?_⟩
    by_cases gm : r[j] = 0
    · rw [gm, Pins.root_zero_word]; exact Ne.symm gz
    · rw [← al.self_root]
      exact ((fresh i).2.resolve_left (by rw [al.self_root]; exact gz)).2 j fun e => ne (congrArg Fin.val e)

/-- An assertion keeps `ZeroPins` when it is zero safe. -/
theorem ZeroPins.assertEq {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t)) (hs : ZeroPins s)
    (st : Pins.PinState s) (safe : ZeroSafe s a b) : ZeroPins t := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; exact run ▸ hs
    · simp [hkl] at run
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (y.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    exact against_constant hs st safe hl hj
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    exact against_constant hs st safe hl hj
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨bounds, cancel, upper⟩ := safe
    by_cases hk : k + l = 0
    · simp [Val.limbs,hk] at hl
      obtain ⟨rfl,rfl⟩ := hl
      exact ZeroPins.joinAll hs st.zero (cancel hk) hj
    · simp only [Val.limbs,ite_eq_right hk] at hl
      obtain ⟨⟨cs,v⟩,hc,hg⟩ := Option.bind_eq_some_iff.mp hl
      exact against_gate hs st (fun i => (bounds i).1) (upper hk) hc hg hj

/-- Each limb is allocated, its class holds no cached word, and the limbs are in distinct classes. -/
def PlainCells (s : Builder) (x : Ext) : Prop :=
  ∀ i : Fin 3, x[i] < s.parent.size ∧ Pins.Plain s x[i] ∧ ∀ j : Fin 3, j ≠ i → root s.parent x[j] ≠ root s.parent x[i]

theorem PlainCells.of_alone {s : Builder} {x : Ext} (h : Pins.AloneCells s x) (nz : ∀ i : Fin 3, x[i] ≠ 0) :
    PlainCells s x := by
  intro i
  obtain ⟨al, d⟩ := (h i).resolve_left (nz i)
  refine ⟨al.bound, al.plain, fun j ne => ?_⟩
  obtain ⟨aj, -⟩ := (h j).resolve_left (nz j)
  rw [aj.self_root, al.self_root]; exact d j ne

theorem PlainCells.quiet {s t : Builder} {x : Ext} (h : PlainCells s x) (st : Pins.PinState s) (q : Pins.Quiet s t) :
    PlainCells t x := by
  intro i
  obtain ⟨b, pl, d⟩ := h i
  refine ⟨Nat.lt_of_lt_of_le b q.size, pl.quiet b st q, fun j ne => ?_⟩
  rw [q.root_old b, q.root_old (h j).1]; exact d j ne

private theorem plain_plan_left {s : Builder} {x r : Ext} (h : PlainCells s x) :
    SidePlan s (x.toList.zip r.toList) (fun n => x.toList.getD n 0) := by
  intro n hn
  have n3 : n < 3 := by simpa using hn
  right
  simp only [List.getElem_zip, Vector.getElem_toList, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem n3, Option.getD_some]
  refine ⟨by simp, (h ⟨n, n3⟩).2.1, fun m hm ne _ => ?_⟩
  have m3 : m < 3 := by simpa using hm
  simp only [Vector.getElem?_eq_getElem m3, Option.getD_some]
  exact (h ⟨n, n3⟩).2.2 ⟨m, m3⟩ fun e => ne (congrArg Fin.val e)

private theorem plain_plan_right {s : Builder} {x r : Ext} (h : PlainCells s r) :
    SidePlan s (x.toList.zip r.toList) (fun n => r.toList.getD n 0) := by
  intro n hn
  have n3 : n < 3 := by simpa using hn
  right
  simp only [List.getElem_zip, Vector.getElem_toList, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem n3, Option.getD_some]
  refine ⟨by simp, (h ⟨n, n3⟩).2.1, fun m hm ne _ => ?_⟩
  have m3 : m < 3 := by simpa using hm
  simp only [Vector.getElem?_eq_getElem m3, Option.getD_some]
  exact (h ⟨n, n3⟩).2.2 ⟨m, m3⟩ fun e => ne (congrArg Fin.val e)

/-- An assertion with a side of plain cells keeps `ZeroPins`, whatever the other side is. -/
theorem ZeroPins.assertEq_plain {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t))
    (hs : ZeroPins s) (st : Pins.PinState s)
    (fresh : (∃ x, a.cells = some x ∧ PlainCells s x) ∨ ∃ y, b.cells = some y ∧ PlainCells s y) : ZeroPins t := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; exact run ▸ hs
    · simp [hkl] at run
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (y.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y', hy, py⟩ := fresh.resolve_left (by rintro ⟨_, h, _⟩; cases h)
    cases hy
    have q := Pins.Val.limbs_quiet _ hl st.size
    exact ZeroPins.joinAll_side (hs.quiet st q) (q.state st).zero (plain_plan_left (py.quiet st q)) hj
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨x', hx, px⟩ := fresh.resolve_right (by rintro ⟨_, h, _⟩; cases h)
    cases hx
    have q := Pins.Val.limbs_quiet _ hl st.size
    exact ZeroPins.joinAll_side (hs.quiet st q) (q.state st).zero (plain_plan_left (px.quiet st q)) hj
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    have q := Pins.Val.limbs_quiet _ hl st.size
    by_cases hk : k + l = 0
    · simp [Val.limbs,hk] at hl
      obtain ⟨rfl,rfl⟩ := hl
      rcases fresh with ⟨x', hx, px⟩ | ⟨y', hy, py⟩
      · cases hx; exact ZeroPins.joinAll_side hs st.zero (plain_plan_left px) hj
      · cases hy; exact ZeroPins.joinAll_side hs st.zero (plain_plan_right py) hj
    · rcases fresh with ⟨x', hx, px⟩ | ⟨y', hy, py⟩
      · cases hx; exact ZeroPins.joinAll_side (hs.quiet st q) (q.state st).zero (plain_plan_left (px.quiet st q)) hj
      · cases hy
        simp only [Val.limbs,ite_eq_right hk] at hl
        obtain ⟨⟨cs,v⟩,hc,hg⟩ := Option.bind_eq_some_iff.mp hl
        have q1 := Pins.Quietly.vector _ Pins.Word.constant_quiet hc st.size
        have st1 := q1.state st
        have ext : inK y = false := by
          have nz := Plain.root_ne_zero (py 1).2.1 st.zero
          cases h : inK y
          · rfl
          · simp only [inK, Bool.and_eq_true, beq_iff_eq] at h
            exact absurd (by rw [show y[(1 : Fin 3)] = 0 from h.1]; exact Pins.root_zero_word _) nz
        have nz := gate_ext hg ext (st1.size ▸ Nat.lt_trans Nat.zero_lt_one st1.base)
        have q2 := Pins.gate_quiet _ _ _ hg st1.size
        refine ZeroPins.joinAll_side (hs.quiet st (q1.trans q2)) ((q1.trans q2).state st).zero
          (plain_plan_right (PlainCells.of_alone (Pins.gate_alone hg st1).1 nz)) hj

/-- Alone cells with a nonzero first limb against a constant of the base field: the body of `ZeroSafe` for a side with
cells against a side without cells, at `v` the sum of the offsets. -/
theorem zeroSafe_alone_constant {s : Builder} {x : Ext} {v : E} (al : Pins.AloneCells s x) (low : x[0] ≠ 0)
    (st : Pins.PinState s) (upper : (words v)[1] = 0 ∧ (words v)[2] = 0) :
    ∀ i : Fin 3, x[i] < s.parent.size ∧ (root s.parent x[i] = 0 → (words v)[i] = 0) ∧
      ((words v)[i] = 0 → Apart s x i) := by
  have apart (i : Fin 3) : x[i] < s.parent.size ∧ Apart s x i := by
    rcases al i with z | ⟨ali, d⟩
    · refine ⟨by rw [z]; exact Nat.lt_trans Nat.zero_lt_one st.base, .inl (by rw [z]; exact Pins.root_zero_word _)⟩
    · refine ⟨ali.bound, .inr ⟨ali.plain, fun j ne => ?_⟩⟩
      rw [ali.self_root]
      rcases al j with zj | ⟨alj, -⟩
      · rw [zj, Pins.root_zero_word]; exact Ne.symm ali.ne_zero
      · rw [alj.self_root]; exact d j ne
  intro i
  refine ⟨(apart i).1, fun z => ?_, fun _ => (apart i).2⟩
  match i with
  | ⟨0, _⟩ =>
    rcases al 0 with z0 | ⟨al0, -⟩
    · exact absurd z0 low
    · exact absurd (al0.self_root ▸ z) al0.ne_zero
  | ⟨1, _⟩ => exact upper.1
  | ⟨2, _⟩ => exact upper.2

/-- `SidePlan` for the limb pairs of two extension cells, with the chosen sides `z`. -/
theorem limbPlan {s : Builder} {x r z : Ext}
    (h : ∀ i : Fin 3, root s.parent x[i] = 0 ∧ root s.parent r[i] = 0 ∨
      (z[i] = x[i] ∨ z[i] = r[i]) ∧ Pins.Plain s z[i] ∧ ∀ j : Fin 3, j ≠ i →
        ¬(root s.parent x[j] = 0 ∧ root s.parent r[j] = 0) → root s.parent z[j] ≠ root s.parent z[i]) :
    SidePlan s (x.toList.zip r.toList) (fun n => z.toList.getD n 0) := by
  intro n hn
  have n3 : n < 3 := by simpa using hn
  simp only [List.getElem_zip, Vector.getElem_toList, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem n3, Option.getD_some]
  rcases h ⟨n, n3⟩ with z | ⟨hz, pl, d⟩
  · exact .inl z
  · refine .inr ⟨hz, pl, fun m hm ne nt => ?_⟩
    have m3 : m < 3 := by simpa using hm
    simp only [Vector.getElem?_eq_getElem m3, Option.getD_some]
    exact d ⟨m, m3⟩ (fun e => ne (congrArg Fin.val e)) nt

/-- An assertion of two sides in the base field keeps `ZeroPins` when one side has a plain first limb: the upper limbs
are word 0 on both sides, or lanes 0 of a constant. -/
theorem ZeroPins.assertEq_base {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t))
    (hs : ZeroPins s) (st : Pins.PinState s)
    (ka : ∀ x, a.cells = some x → x[1] = 0 ∧ x[2] = 0) (kb : ∀ y, b.cells = some y → y[1] = 0 ∧ y[2] = 0)
    (kc : a.cells = none ∨ b.cells = none → (words (a.offset + b.offset))[1] = 0 ∧ (words (a.offset + b.offset))[2] = 0)
    (fresh : (∃ x, a.cells = some x ∧ x[0] < s.parent.size ∧ Pins.Plain s x[0]) ∨
      ∃ y, b.cells = some y ∧ y[0] < s.parent.size ∧ Pins.Plain s y[0]) : ZeroPins t := by
  have z0 : ∀ {p : Array Word} (w : Word), w = 0 → root p w = 0 := fun w h => by rw [h]; exact Pins.root_zero_word _
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  -- The plan of a first limb against anything, with word 0 in the other two pairs.
  have first {u : Builder} {x r z : Ext} (zu : u.constants[(0 : UInt64)]? = some 0) (x1 : x[1] = 0) (x2 : x[2] = 0)
      (r1 : r[1] = 0) (r2 : r[2] = 0) (hz : z[0] = x[0] ∨ z[0] = r[0]) (pl : Pins.Plain u z[0]) :
      SidePlan u (x.toList.zip r.toList) (fun n => z.toList.getD n 0) := by
    refine limbPlan fun i => ?_
    match i with
    | ⟨0, _⟩ =>
      refine .inr ⟨hz, pl, fun j ne nt => ?_⟩
      match j, ne with
      | ⟨1, _⟩, _ => exact absurd ⟨z0 _ x1, z0 _ r1⟩ nt
      | ⟨2, _⟩, _ => exact absurd ⟨z0 _ x2, z0 _ r2⟩ nt
    | ⟨1, _⟩ => exact .inl ⟨z0 _ x1, z0 _ r1⟩
    | ⟨2, _⟩ => exact .inl ⟨z0 _ x2, z0 _ r2⟩
  have constant {x r : Ext} {u : Builder} (hl : (Val.constant (k+l)).limbs.run s = some (r,u))
      (lanes : (words (k+l))[1] = 0 ∧ (words (k+l))[2] = 0) (x1 : x[1] = 0) (x2 : x[2] = 0)
      (b0 : x[0] < s.parent.size) (pl : Pins.Plain s x[0])
      (hj : (Pins.joinAll (x.toList.zip r.toList)).run u = some ((),t)) : ZeroPins t := by
    have q := Pins.Val.limbs_quiet _ hl st.size
    have stu := q.state st
    have cached := limbs_constant hl st.size
    have rz (i : Fin 3) (h : (words (k+l))[i] = 0) : r[i] = 0 := by
      have c := cached i; rw [h, stu.zero] at c; exact (Option.some.inj c).symm
    exact ZeroPins.joinAll_side (hs.quiet st q) stu.zero
      (first stu.zero x1 x2 (rz 1 lanes.1) (rz 2 lanes.2) (.inl rfl) (pl.quiet b0 st q)) hj
  cases ac <;> cases bc
  · simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; exact run ▸ hs
    · simp [hkl] at run
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (y.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y', hy, b0, pl⟩ := fresh.resolve_left (by rintro ⟨_, h, _⟩; cases h)
    cases hy
    exact constant hl (kc (.inl rfl)) (kb y rfl).1 (kb y rfl).2 b0 pl hj
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨x', hx, b0, pl⟩ := fresh.resolve_right (by rintro ⟨_, h, _⟩; cases h)
    cases hx
    exact constant hl (kc (.inr rfl)) (ka x rfl).1 (ka x rfl).2 b0 pl hj
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s = _
      at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨x1, x2⟩ := ka x rfl
    obtain ⟨y1, y2⟩ := kb y rfl
    by_cases hk : k + l = 0
    · simp [Val.limbs,hk] at hl
      obtain ⟨rfl,rfl⟩ := hl
      rcases fresh with ⟨x', hx, -, pl⟩ | ⟨y', hy, -, pl⟩
      · cases hx; exact ZeroPins.joinAll_side hs st.zero (first st.zero x1 x2 y1 y2 (.inl rfl) pl) hj
      · cases hy; exact ZeroPins.joinAll_side hs st.zero (first st.zero x1 x2 y1 y2 (.inr rfl) pl) hj
    · simp only [Val.limbs,ite_eq_right hk] at hl
      obtain ⟨⟨cs,v⟩,hc,hg⟩ := Option.bind_eq_some_iff.mp hl
      have q1 := Pins.Quietly.vector _ Pins.Word.constant_quiet hc st.size
      have st1 := q1.state st
      have q2 := Pins.gate_quiet _ _ _ hg st1.size
      have stu := (q1.trans q2).state st
      obtain ⟨fr, -, lo, al⟩ := Pins.gate_cells hg st1
      refine ZeroPins.joinAll_side (hs.quiet st (q1.trans q2)) stu.zero (limbPlan (z := r) fun i => ?_) hj
      by_cases gz : r[i] = 0
      · have xi : x[i] = 0 := by
          match i, gz with
          | ⟨0, _⟩, gz =>
            have g0 : r[0] = 0 := gz
            have := st1.base
            word_omega
          | ⟨1, _⟩, _ => exact x1
          | ⟨2, _⟩, _ => exact x2
        exact .inl ⟨z0 _ xi, z0 _ gz⟩
      · have ali := al i gz
        refine .inr ⟨.inr rfl, ali.plain, fun j ne _ => ?_⟩
        exact ((fr i).2.resolve_left (by rw [ali.self_root]; exact gz)).2 j ne

end VerifierCircuit.Count
