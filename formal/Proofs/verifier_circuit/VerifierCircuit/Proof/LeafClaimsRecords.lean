module

public import VerifierCircuit.Proof.LeafClaims
public import VerifierCircuit.Proof.WhirRunsMerkle
public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.MerkleHonestSteps
public import VerifierCircuit.Proof.SwitchChecked
public import VerifierCircuit.Proof.RingSwitchUWindow
public import VerifierCircuit.Proof.SizesUBase
import LeanPcs.Field
import Batteries.Control.Lemmas
import Std.Data.TreeMap.Lemmas

open LeanPCS

/-!
# The recording of one opening of the hash pool

The recording of one opening of the pool (`Universal.Merkle.opening`) succeeds for any entries and appends its records
and its cells to the pool (`opening_records`). The guard of `Claim.record` needs the index and the level of each claim
in `K` (`InK`), with the cell zero as the constant zero. `zeroInvariant` keeps the constant zero through the steps, and
`ZeroKept` joins it with a fact about the result. `InK.add`, `InK.mul`, `InK.limbs` and `InK.select` keep values in
`K`, and `record_replay` runs the record of a claim with its index and level in `K`.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open Spec.Field Spec.Keccak Spec.VerifierCircuit

/-- The relation of two builders where the second keeps the cell zero as the constant zero of the first. -/
@[instance_reducible] def zeroInvariant : BuilderInvariant where
  rel s t := s.constants[(0 : UInt64)]? = some 0 → t.constants[(0 : UInt64)]? = some 0
  refl _ := id
  trans h k := k ∘ h
  free := by rintro _ _ _ _ ⟨⟩; exact id
  constant := by
    intro s t v i run zero
    cases h : s.constants[v]? <;>
      simp only [Word.constant, Word.free, bind_pure_comp, bind_assoc, bind_map_left, StateT.run_bind, StateT.run_get,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, h, StateT.run_set, StateT.run_map, StateT.run_modify,
        Option.map_eq_map, Option.map_some, StateT.run_pure, Option.some.injEq, Prod.mk.injEq] at run <;>
      obtain ⟨_, rfl⟩ := run
    · have ne : v ≠ 0 := by rintro rfl; simp [h] at zero
      simpa only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, ne, ↓reduceIte] using zero
    · exact zero
  join := by rintro _ _ _ _ ⟨⟩; exact id
  gate _ h _ _ := h

attribute [local instance] zeroInvariant

instance : PermutationInvariant zeroInvariant := ⟨fun _ _ _ => id⟩

instance : ShuffleInvariant zeroInvariant := ⟨fun _ _ _ => id⟩

/-- Each run of `f` from a builder whose constant zero is the cell zero keeps it and returns a value with `P`. -/
structure ZeroKept {α : Type} (f : Build α) (P : α → Prop) : Prop where
  run : ∀ {s t a}, s.constants[(0 : UInt64)]? = some 0 → f.run s = some (a, t) →
    t.constants[(0 : UInt64)]? = some 0 ∧ P a

namespace ZeroKept

variable {α β : Type} {f : Build α} {P : α → Prop}

/-- A step that keeps the relation of `zeroInvariant` keeps the constant zero. -/
theorem ofPorts (k : KeepsPorts f) (r : BuildReturns f P) : ZeroKept f P :=
  ⟨fun zero run => ⟨k.eq run zero, r.run run⟩⟩

/-- A pure step keeps the builder. -/
theorem pure {a : α} (h : P a) : ZeroKept (Pure.pure a) P := ⟨fun zero run => by cases run; exact ⟨zero, h⟩⟩

/-- Two steps keep the constant zero where each step keeps it. -/
theorem bind {g : α → Build β} {Q : β → Prop} (hf : ZeroKept f P) (hg : ∀ a, P a → ZeroKept (g a) Q) :
    ZeroKept (f >>= g) Q := by
  constructor
  intro s t b zero run
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, u⟩, ra, rb⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨zu, pa⟩ := hf.run zero ra
  exact (hg a pa).run zu rb

/-- A weaker fact about the result. -/
theorem imp {Q : α → Prop} (h : ZeroKept f P) (hq : ∀ a, P a → Q a) : ZeroKept f Q :=
  ⟨fun zero run => (h.run zero run).imp_right (hq _)⟩

/-- A recording joins the constant zero and the fact of its result. -/
theorem records {s : Builder} {B : α → Builder → Prop} (k : ZeroKept f P) (h : Records s f B)
    (zero : s.constants[(0 : UInt64)]? = some 0) :
    Records s f (fun a b => B a b ∧ b.constants[(0 : UInt64)]? = some 0 ∧ P a) :=
  h.withRun fun _ _ run => k.run zero run

/-- A guard keeps the builder. -/
theorem guard (p : Prop) [Decidable p] : ZeroKept (guard p : Build Unit) (fun _ => True) :=
  ofPorts (keepPorts_guard p) ⟨fun _ => trivial⟩

/-- A fold keeps the constant zero and an invariant `I` where each step keeps them. -/
theorem foldlM {f : β → α → Build β} {I : β → Prop} (xs : List α) (step : ∀ b x, I b → x ∈ xs → ZeroKept (f b x) I) :
    ∀ init, I init → ZeroKept (xs.foldlM f init) I := by
  induction xs with
  | nil => exact fun _ h => .pure h
  | cons x xs ih =>
    intro init h
    rw [List.foldlM_cons]
    exact (step init x h List.mem_cons_self).bind fun b hb =>
      ih (fun b y hb hy => step b y hb (List.mem_cons_of_mem _ hy)) b hb

end ZeroKept

private theorem constant_zero {s : Builder} (zero : s.constants[(0 : UInt64)]? = some 0) :
    (Word.constant 0).run s = some (0, s) := by simp [Word.constant, zero]

private theorem constants_inK {k : E} (hk : k.c1 = 0 ∧ k.c2 = 0) :
    ZeroKept ((words k).mapM Word.constant) (fun d => inK d) := by
  constructor
  intro s t d zero run
  have eq : Array.toList <$> (Vector.toArray <$> (words k).mapM Word.constant) =
      (words k).toList.mapM Word.constant := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list : ((words k).toList.mapM Word.constant).run s = some (d.toList, t) := by
    rw [← eq]; simp only [StateT.run_map, run]; rfl
  change (([k.c0.lane, k.c1.lane, k.c2.lane].mapM Word.constant).run s) = _ at list
  rw [hk.1, hk.2] at list
  simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind] at list
  obtain ⟨⟨i, u⟩, hi, list⟩ := Option.bind_eq_some_iff.mp list
  have zu : u.constants[(0 : UInt64)]? = some 0 := zeroInvariant.constant hi zero
  simp only [K.lane_zero, constant_zero zu, StateT.run_pure, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq] at list
  obtain ⟨⟨l⟩, hl⟩ := d
  obtain ⟨rfl, rfl⟩ := list
  exact ⟨zu, rfl⟩

private theorem inK_iff {x : Ext} : inK x = true ↔ x[1] = 0 ∧ x[2] = 0 := by simp [inK]

private theorem gate_inK {a b c : Ext} (ha : inK a) (hb : inK b) (hc : inK c) :
    ZeroKept (gate a b c) (fun d => inK d) := by
  refine ZeroKept.ofPorts (KeepsPorts.gate a b c) ⟨fun {s t d} run => ?_⟩
  simp only [gate, ha, hb, hc, Bool.and_self, ite_true, StateT.run_bind, StateT.run_get, pure_bind] at run
  obtain ⟨⟨i, u⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, v⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  rfl

private theorem offset_add {k l : E} (hk : k.c1 = 0 ∧ k.c2 = 0) (hl : l.c1 = 0 ∧ l.c2 = 0) :
    (k + l).c1 = 0 ∧ (k + l).c2 = 0 := by
  change k.c1 + l.c1 = 0 ∧ k.c2 + l.c2 = 0
  rw [hk.1, hk.2, hl.1, hl.2, add_zero]
  exact ⟨rfl, rfl⟩

private theorem offset_mul {k l : E} (hk : k.c1 = 0 ∧ k.c2 = 0) (hl : l.c1 = 0 ∧ l.c2 = 0) :
    (k * l).c1 = 0 ∧ (k * l).c2 = 0 := by
  obtain ⟨k0, k1, k2⟩ := k
  obtain ⟨l0, l1, l2⟩ := l
  obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨rfl, rfl⟩ := hl
  rw [show (⟨k0, 0, 0⟩ : E) = ofK k0 from rfl, show (⟨l0, 0, 0⟩ : E) = ofK l0 from rfl, ← LeanPcs.Field.ofK_mul]
  exact ⟨rfl, rfl⟩

/-- The value of a word is in `K`. -/
theorem InK.ofWord (i : Word) : InK (Val.ofWord i) := ⟨fun _ h => by cases h; exact ⟨rfl, rfl⟩, rfl, rfl⟩

/-- A constant whose two high limbs are zero is in `K`. -/
theorem InK.constant {v : E} (h : v.c1 = 0 ∧ v.c2 = 0) : InK (Val.constant v) := ⟨fun _ h => (nomatch h), h⟩

private theorem fromGate_inK {d : Ext} (hd : inK d) : InK (Val.fromLimbs d) :=
  ⟨fun _ h => by cases h; exact inK_iff.mp hd, rfl, rfl⟩

/-- The limbs of a value in `K` are a word and the cell zero twice. -/
theorem InK.limbs {v : Val} (hv : InK v) : ZeroKept v.limbs (fun x => x[1] = 0 ∧ x[2] = 0) := by
  obtain ⟨vc, k⟩ := v
  refine ZeroKept.imp ?_ fun _ h => inK_iff.mp h
  cases vc with
  | none => exact constants_inK hv.2
  | some x =>
    have hx : inK x := inK_iff.mpr (hv.1 x rfl)
    simp only [Val.limbs]
    split
    · exact .pure hx
    · exact (constants_inK hv.2).bind fun d hd => gate_inK hx rfl hd

/-- The sum of two values in `K` is in `K`. -/
theorem InK.add {a b : Val} (ha : InK a) (hb : InK b) : ZeroKept (a.add b) InK := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  have off := offset_add ha.2 hb.2
  cases ac <;> cases bc <;> simp only [Val.add, pure_bind]
  · exact .pure (InK.constant off)
  · exact .pure ⟨hb.1, off⟩
  · exact .pure ⟨ha.1, off⟩
  · rename_i x y
    split
    · exact .pure (InK.constant off)
    · simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      exact (gate_inK (inK_iff.mpr (ha.1 x rfl)) rfl (inK_iff.mpr (hb.1 y rfl))).bind fun d hd =>
        .pure ⟨fun _ h => by cases h; exact inK_iff.mp hd, off⟩

private theorem scale_inK {x : Ext} {k l : E} (hx : inK x) (hk : k.c1 = 0 ∧ k.c2 = 0) (hl : l.c1 = 0 ∧ l.c2 = 0) :
    ZeroKept (Val.scale x k l) InK := by
  unfold Val.scale
  split
  · exact .pure (InK.constant ⟨rfl, rfl⟩)
  split
  · exact .pure ⟨fun _ h => by cases h; exact inK_iff.mp hx, hk⟩
  exact (InK.limbs (InK.constant hl)).bind fun a ha =>
    (gate_inK hx (inK_iff.mpr ha) rfl).bind fun d hd => .pure ⟨fun _ h => by cases h; exact inK_iff.mp hd,
      offset_mul hk hl⟩

/-- The product of two values in `K` is in `K`. -/
theorem InK.mul {a b : Val} (ha : InK a) (hb : InK b) : ZeroKept (a.mul b) InK := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases ac with
  | none =>
    cases bc with
    | none => exact .pure (InK.constant (offset_mul ha.2 hb.2))
    | some y => exact scale_inK (inK_iff.mpr (hb.1 y rfl)) hb.2 ha.2
  | some x =>
    have hx := inK_iff.mpr (ha.1 x rfl)
    cases bc with
    | none => exact scale_inK hx ha.2 hb.2
    | some y =>
      have hy := inK_iff.mpr (hb.1 y rfl)
      have out {a b c : Ext} (ha : inK a) (hb : inK b) (hc : inK c) :
          ZeroKept (do return Val.fromLimbs (← gate a b c)) InK :=
        (gate_inK ha hb hc).bind fun d hd => .pure (fromGate_inK hd)
      simp only [Val.mul]
      split
      · exact out hx hy hx
      split
      · exact out hx hy hy
      refine (InK.limbs ha).bind fun x' hx' => ?_
      split
      · exact out (inK_iff.mpr hx') hy (inK_iff.mpr hx')
      exact (InK.limbs hb).bind fun y' hy' => out (inK_iff.mpr hx') (inK_iff.mpr hy') rfl

private theorem addTo_inK {entry value : Val} (he : InK entry) (hv : InK value) :
    ∀ d : List (Val × Val), (∀ p ∈ d, InK p.1 ∧ InK p.2) →
      ZeroKept (OneHot.addTo d entry value) (fun d' => ∀ p ∈ d', InK p.1 ∧ InK p.2)
  | [], _ => .pure fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨hv, he⟩
  | (v, sum) :: rest, hd => by
    have head := hd _ List.mem_cons_self
    have tail (p) (hp : p ∈ rest) := hd p (List.mem_cons_of_mem _ hp)
    rw [OneHot.addTo]
    split
    · refine (InK.add head.2 he).bind fun x hx => .pure fun p hp => ?_
      rcases List.mem_cons.mp hp with rfl | hp
      exacts [⟨head.1, hx⟩, tail p hp]
    · refine (addTo_inK he hv rest tail).bind fun r hr => .pure fun p hp => ?_
      rcases List.mem_cons.mp hp with rfl | hp
      exacts [head, hr p hp]

/-- The selection by a one-hot of values in `K`, with entries in `K`, is in `K`. -/
theorem InK.select {o : OneHot} {values : List Val} (ho : ∀ x ∈ o.entries, InK x) (hv : ∀ x ∈ values, InK x) :
    ZeroKept (o.select values) InK := by
  unfold OneHot.select
  refine (ZeroKept.guard _).bind fun _ _ => ?_
  cases values with
  | nil => exact ⟨fun _ run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩
  | cons first rest =>
    simp only
    split
    · exact .pure (hv first List.mem_cons_self)
    refine (ZeroKept.foldlM (I := fun d => ∀ p ∈ d, InK p.1 ∧ InK p.2) _ (fun d p hd hp =>
      addTo_inK (ho _ (List.of_mem_zip hp).1) (hv _ (List.of_mem_zip hp).2) d hd) [] (by simp)).bind fun d hd => ?_
    refine ZeroKept.foldlM (I := InK) _ (fun acc p hacc hp => ?_) _ (InK.constant ⟨rfl, rfl⟩)
    have hp := hd p (List.mem_of_mem_filter hp)
    exact (InK.mul hp.2 hp.1).bind fun m hm => InK.add hacc hm

private theorem word_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0) {v : Val}
    (hv : ValBound v s) (kv : InK v) :
    Replay s (do
        let limbs ← v.limbs
        let pad ← Word.constant 0
        guard (limbs[1] = pad ∧ limbs[2] = pad)
        return limbs[0])
      (fun i t => i < t.values.size ∧ t.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w t → K.ofLane (w i) = (eval w v).c0) := by
  obtain ⟨x, t, run, ht, e, hx, hread⟩ := limbs_value hs v hv
  obtain ⟨zt, k1, k2⟩ := (InK.limbs kv).run zero run
  refine ⟨x[0], t, ?_, ht, e, hx _ (by simp), zt, fun w hw => by rw [← hread w hw]; rfl⟩
  simp [StateT.run_bind, run, constant_zero zt, k1, k2]

/-- The record of a claim whose index and level are in `K` succeeds. It reads as the words of the digest, then the
first limbs of the index and of the level. -/
theorem record_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {c : Universal.Merkle.Claim} (hd : Bounded c.digest s) (hi : ValBound c.index s) (hl : ValBound c.level s)
    (ki : InK c.index) (kl : InK c.level) :
    Replay s c.record (fun r t => PackedBound r t ∧ t.constants[(0 : UInt64)]? = some 0 ∧
      ∀ w, Agrees w t → valPair w r =
        (E.ofLimbs (K.ofLane (w c.digest[0])) (K.ofLane (w c.digest[1])) (K.ofLane (w c.digest[2])),
          E.ofLimbs (K.ofLane (w c.digest[3])) (eval w c.index).c0 (eval w c.level).c0)) := by
  unfold Universal.Merkle.Claim.record
  dsimp only
  refine (word_replay hs zero hi ki).bind fun i t ht e ⟨hit, zt, ri⟩ => ?_
  refine (word_replay ht zt (hl.lift e) kl).bind fun l u hu e' ⟨hlu, zu, rl⟩ => ?_
  have d (k : ℕ) (hk : k < 4) : c.digest[k] < u.values.size :=
    (hd _ (by simp)).trans_le (e.size.trans e'.size)
  refine Replay.pure hu ⟨⟨fun x h => ?_, fun x h => ?_⟩, zu, fun w hw => ?_⟩
  · cases h
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    exacts [d 0 (by omega), d 1 (by omega), d 2 (by omega)]
  · cases h
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    exacts [d 3 (by omega), hit.trans_le e'.size, hlu]
  · simp [valPair, eval, Val.fromLimbs, readExt, ri w (e'.agrees hw), rl w hw]

private theorem kept {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop} (h : Records s f B)
    (k : PortsKept f) (zero : s.constants[(0 : UInt64)]? = some 0) :
    Records s f (fun a b => B a b ∧ b.constants[(0 : UInt64)]? = some 0) :=
  h.withRun fun _ _ run => (show KeepsPorts f from k).eq run zero

private theorem give_records {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) {c : Universal.Merkle.Claim} (hd : Bounded c.digest s) (hi : ValBound c.index s)
    (hl : ValBound c.level s) (ki : InK c.index) (kl : InK c.level) :
    Records s (p.give c) (fun p' b => b.constants[(0 : UInt64)]? = some 0 ∧
      ∃ r, p' = { p with gives := p.gives.push r } ∧ PackedBound r b) :=
  (record_replay hs zero hd hi hl ki kl).records.bind fun r _ hb _ hr => Records.pure hb ⟨hr.2.1, r, rfl, hr.1⟩

private theorem take_records {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) {c : Universal.Merkle.Claim} (hd : Bounded c.digest s) (hi : ValBound c.index s)
    (hl : ValBound c.level s) (ki : InK c.index) (kl : InK c.level) :
    Records s (p.take c) (fun p' b => b.constants[(0 : UInt64)]? = some 0 ∧
      ∃ r, p' = { p with takes := p.takes.push r } ∧ PackedBound r b) :=
  (record_replay hs zero hd hi hl ki kl).records.bind fun r _ hb _ hr => Records.pure hb ⟨hr.2.1, r, rfl, hr.1⟩

/-- `assertEqIf` succeeds where its two sides have the same offset. -/
private theorem assertEqIf_records {s : Builder} (hs : Allocated s) {sel a b : Val} (hsel : ValBound sel s)
    (ha : ValBound a s) (hb : ValBound b s) (off : a.offset = b.offset) :
    Records s (assertEqIf sel a b) (fun _ _ => True) := by
  unfold assertEqIf
  split
  · exact assertEq_records hs ha hb (.inl off)
  split
  · exact Records.pure hs trivial
  refine ((add_replay hs a b ha hb).withResult (add_offset a b)).records.bind fun d t ht st ⟨hd, od⟩ => ?_
  rw [off, CharTwo.add_self_eq_zero] at od
  split
  · rename_i nz
    have hc : d.cells.isSome := by
      obtain ⟨dc, k⟩ := d
      cases dc
      · exact absurd (by rw [show k = 0 from od]; rfl) nz
      · rfl
    refine Records.bind (P := fun _ u => u = t) ⟨_, t, rfl, ht, le_rfl, rfl⟩ fun v u _ _ hu => ?_
    subst hu
    have ne : d ≠ .constant v := fun h => by rw [h] at hc; exact absurd hc (by simp [Val.constant])
    rw [show (guard (d ≠ .constant v) : Build Unit) = pure () by simp [ne], pure_bind]
    refine ((mul_replay ht sel d (valBound_grow hsel st) hd).withResult
      (mul_offset_zero sel d (.inr od))).records.bind fun m u hu _ ⟨hm, om⟩ => ?_
    exact assertEq_records hu hm (constant_bound 0 u) (.inl om)
  · exact Records.pure ht trivial

private theorem mem_zipIdx_drop {α : Type} {l : List α} {k j : ℕ} {a : α} (h : (a, j) ∈ l.zipIdx.drop k) :
    k ≤ j ∧ a ∈ l := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop, List.getElem?_zipIdx] at hm
  cases hl : l[k + m]? with
  | none => simp [hl] at hm
  | some b =>
    simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨by omega, List.mem_of_getElem? hl⟩

/-- The words of a leaf are allocated for any path once the longest row has a word and fits in the leaf. -/
private theorem leaf_records {s : Builder} (hs : Allocated s) (path : Spec.Verifier.Compile.Opening)
    {rowWords : OneHot} {leafWords : ℕ} (hrow : OneHotBound rowWords s) (hhigh : 0 < rowWords.high)
    (hwords : rowWords.high ≤ leafWords) :
    Records s (Universal.Merkle.leaf path rowWords leafWords) (fun row b => ∀ i ∈ row, i < b.values.size) := by
  unfold Universal.Merkle.leaf
  rw [show (guard (rowWords.high ≤ leafWords) : Build Unit) = pure () by simp [hwords], pure_bind]
  refine ((mask_replay hs rowWords hrow).records.returns (mask_length rowWords)).bind
    fun kept b hb sb ⟨hk, lk⟩ => ?_
  refine (Replay.listMap _ hb (P := fun i t => i < t.values.size) (fun h e => h.trans_le e.size)
    fun p _ c hc _ => ?_).records.bind fun row d hd bd hrow' => ?_
  · split
    split
    · exact (constant_replay hc 0).imp fun _ _ _ _ h => h.1
    · exact (free_replay hc _).imp fun _ _ _ _ h => h.1
  refine (Records.loop _ PUnit.unit _ (fun _ _ _ => True) hd trivial fun pre x rest _ q hxs hq sq _ => ?_).bind
    fun _ u hu du _ => Records.pure hu fun i hi => (hrow' i hi).trans_le du
  obtain ⟨word, j⟩ := x
  obtain ⟨hj, hword⟩ := mem_zipIdx_drop (l := row) (k := leafWords - rowWords.high) (a := word) (j := j)
    (by rw [hxs]; simp)
  obtain ⟨keep, hkeep⟩ : ∃ keep, kept[leafWords - 1 - j]? = some keep :=
    ⟨_, List.getElem?_eq_getElem (by unfold OneHot.high at hhigh hwords hj; omega)⟩
  simp only [hkeep]
  refine (add_replay hq _ _ (constant_bound 1 q) (valBound_grow (hk keep (List.mem_of_getElem? hkeep))
    (by omega))).records.bind fun one c hc sc hone => ?_
  refine (assertEqIf_records hc hone (ofWord_bound hc ((hrow' word hword).trans_le (by omega)))
    (constant_bound 0 c) rfl).bind fun _ u hu _ _ => Records.pure hu ⟨_, rfl, trivial⟩

private theorem foldlM_records {α β : Type} (xs : List α) (init : β) (f : β → α → Build β)
    (I : List α → β → Builder → Prop) {s : Builder} (hs : Allocated s) (h0 : I [] init s)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      Records q (f b x) (I (pre ++ [x]))) :
    Records s (xs.foldlM f init) (I xs) := by
  suffices h : ∀ ys pre b q, xs = pre ++ ys → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      Records q (ys.foldlM f b) (I (pre ++ ys)) by simpa using h xs [] init s rfl hs le_rfl h0
  intro ys
  induction ys with
  | nil => intro pre b q _ hq _ hb; simpa using Records.pure hq hb
  | cons x ys ih =>
    intro pre b q hxs hq sq hb
    rw [List.foldlM_cons]
    refine (step pre x ys b q hxs hq sq hb).bind fun b' c hc qc hb' => ?_
    simpa using ih (pre ++ [x]) b' c (by simp [hxs]) hc (sq.trans qc) hb'

private theorem mapM_records {α β : Type} (f : α → Build β) (B : β → Builder → Prop)
    (mono : ∀ y b c, B y b → b.values.size ≤ c.values.size → B y c) (xs : List α) {s : Builder} (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ q, Allocated q → s.values.size ≤ q.values.size → Records q (f x) B) :
    Records s (xs.mapM f) (fun ys b => ys.length = xs.length ∧ ∀ y ∈ ys, B y b) := by
  induction xs generalizing s with
  | nil => exact Records.pure hs ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x List.mem_cons_self s hs le_rfl).bind fun y q hq sq hy => ?_
    refine (ih hq fun x' hx' q' hq' sq' => step x' (List.mem_cons_of_mem _ hx') q' hq' (sq.trans sq')).bind
      fun ys r hr qr ⟨hl, hys⟩ => Records.pure hr ⟨by simp [hl], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    exacts [mono _ _ _ hy qr, hys z hz]

private theorem level_some {tree depth : ℕ} (ht : tree < 2 ^ 31) (hd : depth < 64) :
    Universal.Merkle.level tree depth = some (g ^ (2 ^ 32 * tree + depth)) := by
  simp [Universal.Merkle.level, show tree < 2147483648 from ht, hd]

private theorem levels_some {tree : ℕ} (ht : tree < 2 ^ 31) : ∀ depths : List ℕ, (∀ d ∈ depths, d < 64) →
    depths.mapM (fun h => do return Val.constant (ofK (← Universal.Merkle.level tree h))) =
      some (depths.map fun h => Val.constant (ofK (g ^ (2 ^ 32 * tree + h))))
  | [], _ => rfl
  | d :: depths, hd => by
    rw [List.mapM_cons, levels_some ht depths fun x hx => hd x (List.mem_cons_of_mem _ hx)]
    simp [level_some ht (hd d List.mem_cons_self)]

/-- The state of the entry loop of an opening after `k` entries at `b`. The pool has `k` more given records, and the
state holds the index and the value of the last entry and the rows and the cells of the entries. -/
private structure Looped (pool : Universal.Merkle.Pool) (k : ℕ)
    (st : Universal.Merkle.Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) (b : Builder) :
    Prop where
  zero : b.constants[(0 : UInt64)]? = some 0
  gives : ∃ gives : List (Val × Val), st.1 = { pool with gives := pool.gives ++ gives.toArray } ∧ gives.length = k ∧
    ∀ g ∈ gives, PackedBound g b
  before : ValBound st.2.1.1 b ∧ st.2.1.1.offset = 0 ∧ ValBound st.2.1.2 b
  rows : st.2.2.1.length = k ∧ ∀ r ∈ st.2.2.1, PackedBound r b
  cells : st.2.2.2.length = k ∧
    ∀ c ∈ st.2.2.2, c.1 < b.values.size ∧ (∀ i ∈ c.2.1, i < b.values.size) ∧ ValBound c.2.2 b

/-- One entry of an opening allocates its index and its leaf, gives its claim, and appends its row and its cells. -/
private theorem entry_records {q : Builder} (hq : Allocated q) {pool : Universal.Merkle.Pool} {k : ℕ}
    {st : Universal.Merkle.Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)}
    (hst : Looped pool k st q) (x : Val × Universal.Merkle.Entry) (hrx : ValBound x.1 q) (krx : InK x.1)
    {rowWords : OneHot} {leafWords : ℕ} (hrow : OneHotBound rowWords q)
    (hwords : 0 < rowWords.high ∧ rowWords.high ≤ leafWords) {leafLevel : Val} (hll : ValBound leafLevel q)
    (kll : InK leafLevel) {fold : List Word → Build Val}
    (hfold : ∀ ws b, Allocated b → q.values.size ≤ b.values.size → b.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < b.values.size) →
      Records b (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) :
    Records q (do
        let index ← Word.free x.2.path.leafIndex.toUInt64
        let row ← Universal.Merkle.leaf x.2.path rowWords leafWords
        assertEqIf x.1 (Val.ofWord index) st.2.1.1
        let value ← mux x.1 st.2.1.2 (← fold row)
        let pool ← st.1.give ⟨← Merkle.hash row, Val.ofWord index, ← (← (Val.constant 1).add x.1).mul leafLevel⟩
        return (pool, (Val.ofWord index, value), st.2.2.1 ++ [(Val.ofWord index, value)],
          st.2.2.2 ++ [(index, row, x.1)]))
      (Looped pool (k + 1)) := by
  obtain ⟨gives, hg, lg, bg⟩ := hst.gives
  refine (kept (free_replay hq _).records (KeepsPorts.free _) hst.zero).bind
    fun index q₁ h₁ s₁ ⟨⟨hidx, _⟩, z₁⟩ => ?_
  refine (kept (leaf_records h₁ x.2.path (hrow.grow s₁) hwords.1 hwords.2) (leaf_ports _ _ _) z₁).bind
    fun row q₂ h₂ s₂ ⟨hrow₂, z₂⟩ => ?_
  refine (kept (assertEqIf_records h₂ (valBound_grow hrx (by omega))
    (ofWord_bound h₂ (Nat.lt_of_lt_of_le hidx s₂)) (valBound_grow hst.before.1 (by omega)) hst.before.2.1.symm)
    (assertEqIf_ports _ _ _) z₂).bind fun _ q₃ h₃ s₃ ⟨_, z₃⟩ => ?_
  refine (hfold row q₃ h₃ (by omega) z₃ fun i hi => (hrow₂ i hi).trans_le s₃).bind
    fun fv q₄ h₄ s₄ ⟨hfv, z₄⟩ => ?_
  refine (kept (mux_replay h₄ (valBound_grow hrx (by omega)) (valBound_grow hst.before.2.2 (by omega))
    hfv).records (mux_ports _ _ _) z₄).bind fun value q₅ h₅ s₅ ⟨hvalue, z₅⟩ => ?_
  refine (kept (hash_replay h₅ row fun i hi => (hrow₂ i hi).trans_le (s₃.trans (s₄.trans s₅))).records
    (merkleHash_ports _) z₅).bind fun digest q₆ h₆ s₆ ⟨hdig, z₆⟩ => ?_
  refine ((InK.add (InK.constant (v := 1) ⟨rfl, rfl⟩) krx).records (add_replay h₆ _ _ (constant_bound 1 _)
    (valBound_grow hrx (by omega))).records z₆).bind fun one q₇ h₇ s₇ ⟨hone, z₇, kone⟩ => ?_
  refine ((InK.mul kone kll).records (mul_replay h₇ _ _ hone (valBound_grow hll (by omega))).records z₇).bind
    fun level q₈ h₈ s₈ ⟨hlevel, z₈, klevel⟩ => ?_
  refine (give_records h₈ z₈ st.1 (fun i hi => Nat.lt_of_lt_of_le (hdig.1 i hi) (by omega))
    (ofWord_bound h₈ (Nat.lt_of_lt_of_le hidx (by omega))) hlevel (InK.ofWord _) klevel).bind
    fun pool' q₉ h₉ s₉ ⟨z₉, r, hp, hr⟩ => ?_
  refine Records.pure h₉ ⟨z₉, ⟨gives ++ [r], ?_, by simp [lg], fun g hg' => ?_⟩,
    ⟨ofWord_bound h₉ (Nat.lt_of_lt_of_le hidx (by omega)), rfl, valBound_grow hvalue (by omega)⟩,
    ⟨by simp [hst.rows.1], fun r' hr' => ?_⟩, ⟨by simp [hst.cells.1], fun c hc => ?_⟩⟩
  · rw [hp, hg]
    simp
  · rcases List.mem_append.mp hg' with hg' | hg'
    · exact (bg g hg').grow (by omega)
    · rw [List.mem_singleton.mp hg']
      exact hr
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact (hst.rows.2 r' hr').grow (by omega)
    · rw [List.mem_singleton.mp hr']
      exact ⟨ofWord_bound h₉ (Nat.lt_of_lt_of_le hidx (by omega)), valBound_grow hvalue (by omega)⟩
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c1, c2, c3⟩ := hst.cells.2 c hc
      exact ⟨Nat.lt_of_lt_of_le c1 (by omega), fun i hi => Nat.lt_of_lt_of_le (c2 i hi) (by omega),
        valBound_grow c3 (by omega)⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨Nat.lt_of_lt_of_le hidx (by omega), fun i hi => Nat.lt_of_lt_of_le (hrow₂ i hi) (by omega),
        valBound_grow hrx (by omega)⟩

/-- After the entries, an opening takes the claim of its root, moves the rows to the query slots and checks the index of
each row against the value of its slot. -/
private theorem root_records {b₄ : Builder} (h₄ : Allocated b₄) {pool : Universal.Merkle.Pool}
    {entries : List Universal.Merkle.Entry}
    {st : Universal.Merkle.Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)}
    (hst : Looped pool entries.length st b₄) {tree : Universal.Merkle.Tree} {rowWords : OneHot} {queries : List Val}
    (hq : ListBound queries b₄) (hroot : Bounded tree.root b₄) (hactive : ValBound tree.active b₄)
    (kactive : InK tree.active) (hnumber : tree.number < 2 ^ 31) (hlen : entries.length = queries.length) :
    Records b₄ (do
        let top ← liftM (Universal.Merkle.level tree.number 0)
        let pool ← st.1.take ⟨tree.root, .constant 0, ← tree.active.mul (.constant (ofK top))⟩
        let moved ← shuffle st.2.2.1 (entries.map (·.slot))
        let values ← (moved.zip queries).mapM fun x => do
          x.1.1.assertEq x.2
          return x.1.2
        return (values, { pool with openings := pool.openings.push ⟨tree, rowWords, queries, st.2.2.2⟩ }))
      (fun r b => Appended pool r.2 tree rowWords queries entries.length b ∧ ListBound r.1 b ∧
        r.1.length = queries.length ∧ b.constants[(0 : UInt64)]? = some 0) := by
  obtain ⟨z₄, ⟨gives, hg, lg, bg⟩, -, ⟨lr, br⟩, ⟨lc, bc⟩⟩ := hst
  refine Records.bind (P := fun top b => b = b₄ ∧ top = g ^ (2 ^ 32 * tree.number + 0))
    ⟨_, b₄, by rw [level_some hnumber (by omega)]; rfl, h₄, le_rfl, rfl, rfl⟩ fun top b _ _ ⟨hb, ht⟩ => ?_
  subst ht
  rw [hb]
  refine ((InK.mul kactive (InK.constant ⟨rfl, rfl⟩)).records (mul_replay h₄ _ _ hactive
    (constant_bound _ _)).records z₄).bind fun lv b₅ h₅ s₅ ⟨hlv, z₅, klv⟩ => ?_
  refine (take_records h₅ z₅ st.1 (fun i hi => Nat.lt_of_lt_of_le (hroot i hi) s₅) (constant_bound 0 _)
    hlv (InK.constant (v := 0) ⟨rfl, rfl⟩) klv).bind fun pool' b₆ h₆ s₆ ⟨z₆, take, hp, htake⟩ => ?_
  refine (kept (shuffle_records h₆ st.2.2.1 _ fun r hr => (br r hr).grow (by omega)) (shuffle_ports _ _) z₆).bind
    fun moved b₇ h₇ s₇ ⟨⟨hml, hmb, hmc⟩, z₇⟩ => ?_
  refine (kept (mapM_records _ ValBound (fun _ _ _ h sz => valBound_grow h sz) (moved.zip queries) h₇
    fun x hx q hq' sq => ?_) (by repeat port_step) z₇).bind fun values b₈ h₈ s₈ ⟨⟨hvl, hvb⟩, z₈⟩ => ?_
  · obtain ⟨hm, hqx⟩ := List.of_mem_zip hx
    exact (assertEq_records hq' (valBound_grow (hmb _ hm).1 sq) (valBound_grow (hq _ hqx) (by omega))
      (.inr (.inl (hmc _ hm).1))).bind fun _ c hc sc _ =>
        Records.pure hc (valBound_grow (hmb _ hm).2 (sq.trans sc))
  subst hp
  obtain ⟨pool₀, before, rows, cells⟩ := st
  dsimp only at hg lr br lc bc hml ⊢
  subst hg
  refine Records.pure h₈ ⟨⟨⟨gives, rfl, lg, fun g hg => (bg g hg).grow (by omega)⟩,
    ⟨take, rfl, htake.grow (by omega)⟩, rfl, rfl, ⟨cells, rfl, lc, fun c hc => ?_⟩⟩, hvb, ?_, z₈⟩
  · obtain ⟨c1, c2, c3⟩ := bc c hc
    exact ⟨Nat.lt_of_lt_of_le c1 (by omega), fun i hi => Nat.lt_of_lt_of_le (c2 i hi) (by omega),
      valBound_grow c3 (by omega)⟩
  · simp [hvl, hml, lr, hlen]

/-- The recording of one opening succeeds for any entries. It appends a given record and the cells of each entry and
the taken record of the root, and returns a bounded value for each query slot. -/
theorem opening_records {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords : ℕ) (fold : List Word → Build Val)
    (hq : ListBound queries s) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s)
    (kactive : InK tree.active) (kheight : ∀ x ∈ tree.height.entries, InK x)
    (hlen : entries.length = queries.length) (hne : queries ≠ [])
    (hnumber : tree.number < 2 ^ 31) (hdepth : 0 < tree.height.entries.length ∧ tree.height.high < 64)
    (hwords : 0 < rowWords.high ∧ rowWords.high ≤ leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Records q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) :
    Records s (Universal.Merkle.opening pool tree queries entries rowWords leafWords fold)
      (fun r b => Appended pool r.2 tree rowWords queries entries.length b ∧ ListBound r.1 b ∧
        r.1.length = queries.length ∧ b.constants[(0 : UInt64)]? = some 0) := by
  unfold Universal.Merkle.opening
  rw [show (guard (queries ≠ [] ∧ entries.length = queries.length) : Build Unit) = pure () by simp [hne, hlen],
    pure_bind]
  dsimp only
  have hlevels := levels_some hnumber (List.range' tree.height.low tree.height.entries.length) fun d hd => by
    rw [List.mem_range'_1] at hd
    unfold OneHot.high at hdepth
    omega
  refine Records.bind (P := fun levels b => b = s ∧ levels = (List.range' tree.height.low
      tree.height.entries.length).map fun h => Val.constant (ofK (g ^ (2 ^ 32 * tree.number + h))))
    ⟨_, s, by rw [hlevels]; rfl, hs, le_rfl, rfl, rfl⟩ fun levels b _ _ ⟨hb, hl⟩ => ?_
  subst hl
  rw [hb]
  have hL : ∀ v ∈ (List.range' tree.height.low tree.height.entries.length).map
      (fun h => Val.constant (ofK (g ^ (2 ^ 32 * tree.number + h)))), ValBound v s ∧ InK v := by
    intro v hv
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hv
    exact ⟨constant_bound _ s, InK.constant ⟨rfl, rfl⟩⟩
  refine ((InK.select kheight fun v hv => (hL v hv).2).records (select_replay hs tree.height _ hheight
    (fun v hv => (hL v hv).1) (by simp) (by simpa using List.ne_nil_of_length_pos hdepth.1)).records zero).bind
    fun sel b₁ h₁ s₁ ⟨hsel, z₁, ksel⟩ => ?_
  refine ((InK.mul kactive ksel).records (mul_replay h₁ _ _ (valBound_grow hactive s₁) hsel).records z₁).bind
    fun leafLevel b₂ h₂ s₂ ⟨hll, z₂, kll⟩ => ?_
  refine (kept (booleans_records h₂ _) (booleans_ports _) z₂).bind
    fun repeats b₃ h₃ s₃ ⟨⟨ids, hids, lids, hbits⟩, z₃⟩ => ?_
  subst hids
  have hrep : ∀ x ∈ (Val.constant 0 :: ids.map Val.ofWord).zip entries, ValBound x.1 b₃ ∧ InK x.1 := by
    intro x hx
    rcases List.mem_cons.mp (List.of_mem_zip hx).1 with h | h
    · rw [h]
      exact ⟨constant_bound 0 _, InK.constant (v := 0) ⟨rfl, rfl⟩⟩
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
      rw [← e]
      exact ⟨ofWord_bound h₃ (hbits i hi), InK.ofWord i⟩
  refine Records.bind (foldlM_records ((Val.constant 0 :: ids.map Val.ofWord).zip entries)
    (pool, (Val.constant 0, Val.constant 0), [], []) _ (fun pre st b => Looped pool pre.length st b) h₃ ?init
    fun pre x rest st q hxs hq sq hst => ?step) fun st b₄ h₄ s₄ hst => ?_
  case init =>
    exact ⟨z₃, ⟨[], by simp, rfl, by simp⟩, ⟨constant_bound 0 _, rfl, constant_bound 0 _⟩, ⟨rfl, by simp⟩,
      ⟨rfl, by simp⟩⟩
  case step =>
    obtain ⟨hrx, krx⟩ := hrep x (by rw [hxs]; simp)
    simpa only [List.length_append, List.length_singleton] using entry_records hq hst x (valBound_grow hrx sq) krx
      (hrow.grow (by omega)) hwords (valBound_grow hll (by omega)) kll fun ws b hb sb => hfold ws b hb (by omega)
  have hn : ((Val.constant 0 :: ids.map Val.ofWord).zip entries).length = entries.length := by
    simp only [List.length_zip, List.length_cons, List.length_map, lids, List.length_drop]
    have := List.length_pos_of_ne_nil hne
    omega
  rw [hn] at hst
  exact root_records h₄ hst (listBound_grow hq (by omega)) (fun i hi => Nat.lt_of_lt_of_le (hroot i hi) (by omega))
    (valBound_grow hactive (by omega)) kactive hnumber hlen

private theorem climbLevels_length : ∀ (height : ℕ) (nodes : List (ℕ × Digest256))
    (bytes : Spec.Verifier.Compile.Bytes) {levels : List (List (ℕ × Digest256 × Digest256))}
    {top : List (ℕ × Digest256)} {rest : Spec.Verifier.Compile.Bytes},
    Spec.Verifier.Compile.climbLevels (m := Id) keccakF1600 height nodes bytes = some (levels, top, rest) →
      levels.length = height
  | 0, _, _, _, _, _, h => by
    rw [Spec.Verifier.Compile.climbLevels] at h
    cases h
    rfl
  | height + 1, nodes, bytes, levels, top, rest, h => by
    rw [Spec.Verifier.Compile.climbLevels] at h
    dsimp only [bind] at h
    split at h
    · cases h
    split at h
    · cases h
    next levels' top' rest' hcl =>
    cases h
    rw [List.length_cons, climbLevels_length height _ _ hcl]

private theorem walk_failure {α : Type} {P : α → Prop} : WalkReturns (failure : Walk α) P :=
  ⟨fun run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

/-- Each path of the path reader has `height` siblings. -/
private theorem readPaths_siblings (sorted : List ℕ) (height row leaf : ℕ) :
    WalkReturns (Merkle.readPaths sorted height row leaf) (fun paths => ∀ p ∈ paths, p.path.length = height) := by
  unfold Merkle.readPaths
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => ?_
  dsimp only
  split
  · next levels top tail h =>
    refine WalkReturns.skip _ fun _ => (WalkReturns.mapList _ fun q _ => ?_).imp fun _ h => h
    split
    · exact WalkReturns.pure (by simp [climbLevels_length _ _ _ h])
    · exact walk_failure
  · exact walk_failure


/-- The values of the query slots in the order of `entries` are ascending. -/
private theorem sorted_pairwise (values : List ℕ) :
    ((values.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.1)).Pairwise (· ≤ ·) := by
  refine List.pairwise_map.mpr ((List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp
    fun h => ?_)
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
    omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    omega

/-- Each run of `f` keeps the builder. -/
private structure Still {α : Type} (f : Walk α) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a}, (f.run t).run s = some ((a, u), b) → b = s

private theorem Still.pure {α : Type} (a : α) : Still (Pure.pure a : Walk α) := ⟨fun run => by cases run; rfl⟩

private theorem Still.bind {α β : Type} {f : Walk α} {g : α → Walk β} (hf : Still f) (hg : ∀ a, Still (g a)) :
    Still (f >>= g) := by
  constructor
  intro s b t u c he
  change ((f.run t).run s).bind _ = _ at he
  obtain ⟨⟨⟨v, _⟩, _⟩, left, right⟩ := Option.bind_eq_some_iff.mp he
  exact ((hg v).run right).trans (hf.run left)

private theorem Still.failure {α : Type} : Still (failure : Walk α) :=
  ⟨fun run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem Still.guard (p : Prop) [Decidable p] : Still (guard p : Walk Unit) := by
  by_cases h : p
  · simpa [h] using Still.pure ()
  · simpa [h] using Still.failure (α := Unit)

private theorem Still.forIn {α β : Type} (xs : List α) (init : β) {f : α → β → Walk (ForInStep β)}
    (h : ∀ x b, Still (f x b)) : Still (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Still.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact (h x init).bind fun r => by cases r <;> first | exact Still.pure _ | exact ih _

private theorem Still.mapM {α β : Type} (xs : List α) {f : α → Walk β} (h : ∀ x, Still (f x)) :
    Still (xs.mapM f) := by
  induction xs with
  | nil => exact Still.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => Still.pure _

private theorem read_still (side : Side) (size : ℕ) : Still (Transcript.read side size) := by
  unfold Transcript.read
  exact ⟨fun run => by cases run; rfl⟩

/-- The path reader records no cell. -/
private theorem readPaths_still (sorted : List ℕ) (height row leaf : ℕ) :
    Still (Merkle.readPaths sorted height row leaf) := by
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  repeat first
    | exact Still.pure _ | exact Still.failure | exact read_still _ _ | exact Still.guard _
    | apply Still.forIn | apply Still.mapM | apply Still.bind | intro _ | split

/-- The universal path reader runs on ascending values and keeps the builder, and each path has at most `height`
siblings. -/
private theorem readPathsU_runs {sorted : List ℕ} (hsorted : sorted.Pairwise (· ≤ ·)) (height row leaf : ℕ)
    (t : Transcript) (s : Builder) :
    ∃ x, ((Universal.Merkle.readPaths sorted height row leaf).run t).run s = some (x, s) ∧
      ∀ p ∈ x.1, p.path.length ≤ height := by
  unfold Universal.Merkle.readPaths
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact ⟨_, rfl, by simp⟩
  · obtain ⟨⟨⟨paths, u⟩, b⟩, hx⟩ := readPaths_runs sorted height row leaf hsorted t s
    obtain rfl := (readPaths_still sorted height row leaf).run hx
    exact ⟨_, hx, fun p hp => ((readPaths_siblings sorted height row leaf).run hx p hp).le⟩

private theorem bind_isSome {α β : Type} {x : Option α} {f : α → Option β} (hx : x.isSome)
    (hf : ∀ a, (f a).isSome) : (x >>= f).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hx
  exact hf a

private theorem foldlM_isSome {α β : Type} {f : β → α → Option β} : ∀ (xs : List α) (init : β),
    (∀ b, ∀ x ∈ xs, (f b x).isSome) → (xs.foldlM f init).isSome
  | [], _, _ => rfl
  | x :: xs, init, h => by
    rw [List.foldlM_cons]
    exact bind_isSome (h init x List.mem_cons_self) fun b =>
      foldlM_isSome xs b fun b y hy => h b y (List.mem_cons_of_mem _ hy)

/-- The reader of the pool reads any paths of at most 64 siblings in a tree whose number has a level word. -/
private theorem read_isSome (p : Universal.Merkle.Pool) {tree : ℕ} (ht : tree < 2 ^ 31)
    (paths : List Spec.Verifier.Compile.Opening) (hp : ∀ path ∈ paths, path.path.length ≤ 64) :
    (p.read tree paths).isSome := by
  unfold Universal.Merkle.Pool.read
  refine bind_isSome (foldlM_isSome _ _ fun b path hpath => ?_) fun _ => rfl
  refine bind_isSome (foldlM_isSome _ _ fun st x hx => ?_) fun _ => rfl
  obtain ⟨nodes, places, node⟩ := st
  obtain ⟨sibling, j⟩ := x
  have hj := List.snd_lt_of_mem_zipIdx hx
  have hl := hp path hpath
  dsimp only at hj ⊢
  rw [level_some ht (by omega)]
  exact bind_isSome rfl fun _ => by split <;> rfl

private theorem runs_bind {α β : Type} {f : Walk α} {g : α → Walk β} {t : Transcript} {s : Builder}
    {Q : α × Transcript → Prop} (hf : ∃ x, (f.run t).run s = some (x, s) ∧ Q x)
    (hg : ∀ x, Q x → ∃ y, ((g x.1).run x.2).run s = some (y, s)) : ∃ y, ((f >>= g).run t).run s = some (y, s) := by
  obtain ⟨x, hx, hq⟩ := hf
  obtain ⟨y, hy⟩ := hg x hq
  refine ⟨y, ?_⟩
  rw [StateT.run_bind, StateT.run_bind, hx]
  exact hy

private theorem mapM_runs {α β : Type} {f : α → Walk β} (xs : List α) {s : Builder}
    (h : ∀ x ∈ xs, ∀ t, ∃ y, ((f x).run t).run s = some (y, s)) (t : Transcript) :
    ∃ y, ((xs.mapM f).run t).run s = some (y, s) := by
  induction xs generalizing t with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine runs_bind (Q := fun _ => True) ((h x List.mem_cons_self t).imp fun _ h => ⟨h, trivial⟩) fun y _ => ?_
    exact runs_bind (Q := fun _ => True) ((ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx')) _).imp
      fun _ h => ⟨h, trivial⟩) fun _ _ => ⟨_, rfl⟩

/-- The reading of the entries of an opening runs for any proof and any hints and keeps the builder, once the number of
the tree has a level word and the height hint is at most 64. -/
theorem entries_runs (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords leafWords : ℕ) (t : Transcript) (s : Builder) (hnumber : tree.number < 2 ^ 31)
    (hheight : tree.height.value ≤ 64) :
    ∃ r u, ((Universal.Merkle.entries pool tree queries rowWords leafWords).run t).run s = some ((r, u), s) := by
  suffices h : ∃ y, ((Universal.Merkle.entries pool tree queries rowWords leafWords).run t).run s = some (y, s) by
    obtain ⟨⟨r, u⟩, h⟩ := h
    exact ⟨r, u, h⟩
  unfold Universal.Merkle.entries
  refine runs_bind (Q := fun _ => True) ((mapM_runs queries (fun _ _ _ => ⟨_, rfl⟩) t).imp
    fun _ h => ⟨h, trivial⟩) fun x _ => ?_
  dsimp only
  refine runs_bind (readPathsU_runs (sorted_pairwise x.1) _ _ _ _ _) fun y hy => ?_
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (read_isSome pool hnumber y.1 fun p hp => (hy p hp).trans hheight)
  exact ⟨_, by rw [hq]; rfl⟩

end VerifierCircuit.Proof.LeafClaims
