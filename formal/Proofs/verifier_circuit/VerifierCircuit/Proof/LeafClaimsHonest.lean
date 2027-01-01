module

public import VerifierCircuit.Proof.LeafClaims
public import VerifierCircuit.Proof.MerkleHonestSteps
public import VerifierCircuit.Proof.WhirRunsMerkle
public import VerifierCircuit.Proof.SizesUBase
import VerifierCircuit.Proof.LeafClaimsRecords
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas
import VerifierCircuit.Proof.FinishRecording
import Mathlib.Data.List.Chain

/-!
# The honest recording of one opening of the hash pool

The honest hints of one opening of the pool (`Universal.Merkle.opening`) satisfy its constraints. The opening reads
entry by entry as `EntryReads` with the values of its entries, and it returns the fold of the leaf of each entry at the
query slot of the entry (`opening_honest`).

`HonestRuns` states of each run of a recording what `Honestly` states of the one run that it gives. The honest
direction of each step thus needs no proof that the step succeeds, and `opening_records` gives the run.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- Each run of `f` from `s` keeps the allocation and the values of `s` and gives `B`. Each assignment that agrees with
the end values and satisfies the start state and `pre` satisfies the end state and `P`. -/
def HonestRuns {α : Type} (s : Builder) (f : Build α) (B : α → Builder → Prop)
    (P : (Word → UInt64) → α → Prop) (pre : (Word → UInt64) → Prop) : Prop :=
  ∀ a b, f.run s = some (a, b) → Allocated b ∧ Keeps s b ∧ B a b ∧
    ∀ w, Agrees w b → Holds w s → pre w → Holds w b ∧ P w a

namespace HonestRuns

variable {α β : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop}
  {pre : (Word → UInt64) → Prop}

/-- A recording that is honest where it runs. -/
theorem ofRun (h : ∀ a b, f.run s = some (a, b) → Honestly s f B P pre) : HonestRuns s f B P pre := by
  intro a b run
  obtain ⟨a', b', run', hb, kb, hB, hh⟩ := h a b run
  rw [run] at run'
  cases run'
  exact ⟨hb, kb, hB, hh⟩

/-- A value with no step. -/
theorem pure (hs : Allocated s) {a : α} (hb : B a s) (hp : ∀ w, Agrees w s → pre w → P w a) :
    HonestRuns s (Pure.pure a) B P pre :=
  ofRun fun _ _ _ => Honestly.pure hs hb hp

/-- Two steps in order. The second step reads the result of the first step under `pre`. -/
theorem seq {g : α → Build β} {C : β → Builder → Prop} {R : (Word → UInt64) → β → Prop}
    (hf : HonestRuns s f B P pre)
    (hg : ∀ a t, Allocated t → Keeps s t → B a t → HonestRuns t (g a) C R (fun w => pre w ∧ P w a)) :
    HonestRuns s (f >>= g) C R pre := by
  intro c u run
  simp only [StateT.run_bind] at run
  cases ht : f.run s with
  | none => simp [ht] at run
  | some x =>
    obtain ⟨a, t⟩ := x
    simp only [ht, Option.bind_eq_bind, Option.bind_some] at run
    obtain ⟨at', kt, hb, hh⟩ := hf a t ht
    obtain ⟨au, ku, hc, hh'⟩ := hg a t at' kt hb c u run
    refine ⟨au, kt.trans ku, hc, fun w hw h hpre => ?_⟩
    obtain ⟨h', p⟩ := hh w (ku.agrees hw) h hpre
    exact hh' w hw h' ⟨hpre, p⟩

/-- A stronger condition and weaker results. -/
theorem imp {B' : α → Builder → Prop} {P' : (Word → UInt64) → α → Prop} {pre' : (Word → UInt64) → Prop}
    (h : HonestRuns s f B P pre) (hpre : ∀ w, Agrees w s → pre' w → pre w)
    (hb : ∀ a t, Allocated t → Keeps s t → B a t → B' a t)
    (hp : ∀ w a, Agrees w s → pre' w → P w a → P' w a) : HonestRuns s f B' P' pre' := by
  intro a t run
  obtain ⟨at', kt, hb', hh⟩ := h a t run
  refine ⟨at', kt, hb a t at' kt hb', fun w hw h hq => ?_⟩
  have ws := kt.agrees hw
  obtain ⟨h', p⟩ := hh w hw h (hpre w ws hq)
  exact ⟨h', hp w a ws hq p⟩

/-- An equality that holds at each honest assignment. -/
theorem assertEq (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (eq : ∀ w, Agrees w s → pre w → eval w a = eval w b) :
    HonestRuns s (a.assertEq b) (fun _ _ => True) (fun _ _ => True) pre := by
  intro u t run
  have spec := assertEq_spec hs a b ha hb
  rw [run] at spec
  refine ⟨spec.allocated, ⟨spec.size, spec.values⟩, trivial, fun w hw h hpre => ⟨?_, trivial⟩⟩
  have raw := spec.raw_write w hw h.1
  exact ⟨raw, (spec.copies w (baseWords_of spec.allocated hw).oneExt raw).mpr
    ⟨h.2, eq w (Keeps.agrees ⟨spec.size, spec.values⟩ hw) hpre⟩⟩

/-- The run of `f` with the honest direction of each run gives the honest direction. -/
theorem honestly {Q : α → Builder → Prop} (run : Records s f Q) (h : HonestRuns s f B P pre) :
    Honestly s f (fun a b => Q a b ∧ B a b) P pre := by
  obtain ⟨a, b, re, -, -, hq⟩ := run
  obtain ⟨hb, kb, hB, hh⟩ := h a b re
  exact ⟨a, b, re, hb, kb, ⟨hq, hB⟩, hh⟩

/-- A recording that keeps the builder. -/
theorem stays {Q : α → Prop} (hs : Allocated s) (h : ∀ a t, f.run s = some (a, t) → t = s ∧ Q a) :
    HonestRuns s f (fun a _ => Q a) (fun _ _ => True) pre := by
  intro a t run
  obtain ⟨rfl, q⟩ := h a t run
  exact ⟨hs, .refl t, q, fun _ _ h _ => ⟨h, trivial⟩⟩

/-- A guard gives its condition. -/
theorem guard {c : Prop} [Decidable c] (hs : Allocated s) :
    HonestRuns s (guard c : Build Unit) (fun _ _ => c) (fun _ _ => True) pre :=
  stays hs fun _ _ run => by
    by_cases hc : c
    · simp only [_root_.guard, hc, ite_true] at run
      exact ⟨(Prod.mk.inj (Option.some.inj run)).2.symm, hc⟩
    · simp [_root_.guard, hc, StateT.run_failure] at run

/-- A lifted option gives its value. -/
theorem lift {o : Option α} (hs : Allocated s) :
    HonestRuns s (liftM o : Build α) (fun a _ => o = some a) (fun _ _ => True) pre :=
  stays hs fun a t run => by
    cases o with
    | none => cases run
    | some x =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      exact ⟨rfl, rfl⟩

/-- A step with the facts of `Checked` that replays where it runs. -/
theorem ofChecked {Q : α → Builder → Prop} (hc : Checked s f B P)
    (hr : ∀ a t, f.run s = some (a, t) → Replay s f Q) : HonestRuns s f (fun a t => B a t ∧ Q a t) P pre :=
  ofRun fun a t run => Honestly.ofCheckedReplay hc (hr a t run)

/-- Weakens the result with the facts of the end builder. -/
theorem post {B' : α → Builder → Prop} {P' : (Word → UInt64) → α → Prop} (h : HonestRuns s f B P pre)
    (hb : ∀ a t, Keeps s t → B a t → B' a t ∧ ∀ w, Agrees w t → pre w → P w a → P' w a) :
    HonestRuns s f B' P' pre := by
  intro a t run
  obtain ⟨ht, kt, hB, hh⟩ := h a t run
  obtain ⟨hB', hP⟩ := hb a t kt hB
  exact ⟨ht, kt, hB', fun w hw h hp => (hh w hw h hp).imp_right (hP w hw hp)⟩

/-- A step that keeps the relation of a builder invariant. -/
theorem ports {inv : BuilderInvariant} (k : @KeepsPorts inv α f) (h : HonestRuns s f B P pre) :
    HonestRuns s f (fun a t => B a t ∧ inv.rel s t) P pre := fun a t run =>
  let ⟨ht, kt, hb, hh⟩ := h a t run
  ⟨ht, kt, ⟨hb, k.eq run⟩, hh⟩

/-- A fold whose steps keep an invariant of the done prefix and the state. -/
theorem foldlM {γ σ : Type} (xs : List γ) (init : σ) (body : σ → γ → Build σ)
    (Inv : List γ → σ → Builder → Prop) (InvP : (Word → UInt64) → List γ → σ → Prop) (hs : Allocated s)
    (h0 : Inv [] init s) (p0 : ∀ w, Agrees w s → pre w → InvP w [] init)
    (step : ∀ done x rest b q, xs = done ++ x :: rest → Allocated q → Keeps s q → Inv done b q →
      HonestRuns q (body b x) (Inv (done ++ [x])) (fun w b' => InvP w (done ++ [x]) b')
        (fun w => pre w ∧ InvP w done b)) :
    HonestRuns s (xs.foldlM body init) (Inv xs) (fun w b => InvP w xs b) pre := by
  suffices h : ∀ (ys done : List γ) (b : σ) (q : Builder), xs = done ++ ys → Allocated q → Keeps s q →
      Inv done b q → HonestRuns q (ys.foldlM body b) (Inv xs) (fun w b => InvP w xs b)
        (fun w => pre w ∧ InvP w done b) from
    (h xs [] init s rfl hs (.refl s) h0).imp (fun w hw hpre => ⟨hpre, p0 w hw hpre⟩)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  intro ys
  induction ys with
  | nil =>
    intro done b q hxs hq _ hb
    rw [List.append_nil] at hxs
    subst hxs
    exact pure hq hb fun _ _ h => h.2
  | cons x ys ih =>
    intro done b q hxs hq kq hb
    rw [List.foldlM_cons]
    refine (step done x ys b q hxs hq kq hb).seq fun b' c hc kc hb' => ?_
    exact (ih (done ++ [x]) b' c (by simp [hxs]) hc (kq.trans kc) hb').imp
      (fun _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A loop with no state whose steps each hold. -/
theorem forIn {γ : Type} (xs : List γ) (body : γ → PUnit → Build (ForInStep PUnit)) (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ q, Allocated q → Keeps s q →
      HonestRuns q (body x ⟨⟩) (fun _ _ => True) (fun _ _ => True) pre) :
    HonestRuns s (ForIn.forIn xs ⟨⟩ body) (fun _ _ => True) (fun _ _ => True) pre := by
  induction xs generalizing s with
  | nil => exact pure hs trivial fun _ _ _ => trivial
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (step x (by simp) s hs (.refl s)).seq fun r t ht kt _ => ?_
    cases r with
    | done => exact pure ht trivial fun _ _ _ => trivial
    | yield =>
      exact (ih ht fun y hy q hq kq => step y (by simp [hy]) q hq (kt.trans kq)).imp
        (fun _ _ h => h.1) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A map whose steps each give `B` and `P` for their element. -/
theorem mapM {γ δ : Type} (f : γ → Build δ) (B : γ → δ → Builder → Prop) (P : (Word → UInt64) → γ → δ → Prop)
    (grow : ∀ x y t u, B x y t → Keeps t u → B x y u) (xs : List γ) (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ q, Allocated q → Keeps s q → HonestRuns q (f x) (B x) (fun w y => P w x y) pre) :
    HonestRuns s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys)
      (fun w ys => List.Forall₂ (P w) xs ys) pre := by
  induction xs generalizing s with
  | nil => exact pure hs .nil fun _ _ _ => .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs (.refl s)).seq fun y t ht kt hy => ?_
    refine ((ih ht fun z hz q hq kq => step z (by simp [hz]) q hq (kt.trans kq)).imp (fun _ _ h => h.1)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)).seq fun ys u hu ku hys => ?_
    exact pure hu (.cons (grow x y t u hy ku) hys) fun _ _ h => .cons h.1.2 h.2

end HonestRuns

open HonestRuns in
/-- The guarded equality holds where the selector times the sum of the two values reads zero. -/
private theorem assertEqIf_runs {s : Builder} (hs : Allocated s) {sel a b : Val} {pre : (Word → UInt64) → Prop}
    (hsel : ValBound sel s) (ha : ValBound a s) (hb : ValBound b s)
    (eq : ∀ w, Agrees w s → pre w → eval w sel * (eval w a + eval w b) = 0) :
    HonestRuns s (assertEqIf sel a b) (fun _ _ => True) (fun _ _ => True) pre := by
  unfold assertEqIf
  split
  · rename_i h
    subst h
    exact assertEq hs ha hb fun w hw hp => CharTwo.add_eq_zero.mp (by simpa using eq w hw hp)
  split
  · exact pure hs trivial fun _ _ _ => trivial
  refine (ofChecked (pre := pre) (add_checked hs ha hb) fun _ _ _ => add_replay hs a b ha hb).seq
    fun d t ht kt ⟨hd, _⟩ => ?_
  split
  · refine (stays (pre := fun w => pre w ∧ eval w d = eval w a + eval w b) ht fun _ _ run => ⟨?_, trivial⟩).seq
      fun _ t₀ ht₀ kt₀ _ => ?_
    · simp only [Val.value, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at run
      exact (Prod.mk.inj (Option.some.inj run)).2.symm
    refine (guard ht₀).seq fun _ t₁ ht₁ kt₁ _ => ?_
    have kq := kt.trans (kt₀.trans kt₁)
    refine (ofChecked (mul_checked ht₁ (valBound_grow hsel kq.size) (valBound_grow hd (kt₀.trans kt₁).size))
      fun _ _ _ => mul_replay ht₁ _ _ (valBound_grow hsel kq.size) (valBound_grow hd (kt₀.trans kt₁).size)).seq
      fun m u hu ku ⟨hm, _⟩ => ?_
    refine assertEq hu hm (constant_bound 0 u) fun w hw h => ?_
    rw [h.2, h.1.1.1.2, eval_constant]
    exact eq w ((kq.trans ku).agrees hw) h.1.1.1.1
  · exact pure ht trivial fun _ _ _ => trivial

open HonestRuns in
/-- The word of a record is limb 0 of its value. -/
private theorem recordWord_runs {s : Builder} (hs : Allocated s) {v : Val} {pre : (Word → UInt64) → Prop}
    (hv : ValBound v s) :
    HonestRuns s (do
        let limbs ← v.limbs
        let pad ← Word.constant 0
        _root_.guard (limbs[1] = pad ∧ limbs[2] = pad)
        return limbs[0])
      (fun i t => i < t.values.size) (fun w i => (⟨w i⟩ : K) = (eval w v).c0) pre := by
  refine (ofChecked (limbs_checked hs hv) fun _ _ _ => limbs_replay hs v hv).seq fun d t ht kt ⟨hd, _⟩ => ?_
  refine (ofRun fun _ _ _ => Honestly.ofReplay (P := fun _ _ => True) (constant_replay ht 0)
    fun _ _ _ _ _ _ _ => trivial).seq fun _ t₀ ht₀ kt₀ _ => ?_
  refine (guard ht₀).seq fun _ t₁ ht₁ kt₁ _ => ?_
  refine pure ht₁ (Nat.lt_of_lt_of_le (hd _ (by simp)) (kt₀.trans kt₁).size) fun w _ h => ?_
  rw [← h.1.1.2]
  rfl

open HonestRuns in
/-- A record reads as the words of its digest, then limb 0 of its index and of its level. -/
private theorem record_runs {s : Builder} (hs : Allocated s) {c : Universal.Merkle.Claim}
    {pre : (Word → UInt64) → Prop} (hi : ValBound c.index s) (hl : ValBound c.level s) :
    HonestRuns s c.record (fun _ _ => True)
      (fun w r => valPair w r = (E.ofLimbs ⟨w c.digest[0]⟩ ⟨w c.digest[1]⟩ ⟨w c.digest[2]⟩,
        E.ofLimbs ⟨w c.digest[3]⟩ (eval w c.index).c0 (eval w c.level).c0)) pre := by
  unfold Universal.Merkle.Claim.record
  refine (recordWord_runs hs hi).seq fun i t ht kt hit => ?_
  refine (recordWord_runs ht (valBound_grow hl kt.size)).seq fun l u hu _ _ => ?_
  refine pure hu trivial fun w _ h => ?_
  rw [← h.1.2, ← h.2]
  simp only [valPair, Prod.map, eval, Val.fromLimbs, Option.elim, add_zero]
  rfl

/-- A leaf of the shape of `hleaf` is zero before its last `row` words. -/
private theorem leaf_zero {leaf : List K} {leafWords row j : ℕ}
    (hleaf : ∃ words : List K, words.length = row ∧ leaf = List.replicate (leafWords - row) 0 ++ words)
    (hj : j < leafWords - row) : leaf[j]? = some 0 := by
  obtain ⟨words, -, e⟩ := hleaf
  rw [e, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

/-- The words of a leaf read as its lanes where each word before `firstFree` reads zero and the leaf is zero there. -/
private theorem leaf_lanes (w : Word → UInt64) {leaf : List K} {ws : List Word} {leafWords row firstFree : ℕ}
    (hleaf : ∃ words : List K, words.length = row ∧ leaf = List.replicate (leafWords - row) 0 ++ words)
    (hfree : firstFree ≤ leafWords - row)
    (h : List.Forall₂ (fun p i => w i = if p.2 < firstFree then 0 else p.1.lane) leaf.zipIdx ws) :
    ws.map w = leaf.map K.lane := by
  refine List.ext_getElem (by simp [← h.length_eq]) fun j h₁ h₂ => ?_
  have hj := h.get (by simpa using h₂) (by simpa using h₁)
  simp only [List.get_eq_getElem, List.getElem_zipIdx, zero_add] at hj
  simp only [List.getElem_map, hj]
  split
  · have z := leaf_zero hleaf (j := j) (by omega)
    rw [List.getElem?_eq_getElem (by simpa using h₂), Option.some.injEq] at z
    rw [z]
    rfl
  · rfl

open HonestRuns in
/-- The words of a leaf read as its lanes where the leaf is zero before its last `row` words. -/
private theorem leaf_runs {s : Builder} (hs : Allocated s) (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot)
    (leafWords row : ℕ) {pre : (Word → UInt64) → Prop} (hrow : OneHotBound rowWords s)
    (hleaf : ∃ words : List K, words.length = row ∧ path.leaf = List.replicate (leafWords - row) 0 ++ words)
    (hpre : ∀ w, Agrees w s → pre w → OneHotReads w rowWords row) :
    HonestRuns s (Universal.Merkle.leaf path rowWords) (fun ws t => ∀ i ∈ ws, i < t.values.size)
      (fun w ws => ws.map w = path.leaf.map K.lane) pre := by
  unfold Universal.Merkle.leaf
  refine (guard hs).seq fun _ t₀ ht₀ kt₀ hhigh => ?_
  refine (ofChecked (oneHot_mask_reads ht₀ (hrow.grow kt₀.size)) fun _ _ _ =>
    mask_replay ht₀ _ (hrow.grow kt₀.size)).seq fun kept t₁ ht₁ kt₁ ⟨hkept, _⟩ => ?_
  refine (mapM _ (fun _ i t => i < t.values.size)
      (fun w (p : K × ℕ) i => w i = if p.2 < leafWords - rowWords.high then 0 else p.1.lane)
      (fun _ _ _ _ h (k : Keeps _ _) => Nat.lt_of_lt_of_le h k.size) path.leaf.zipIdx ht₁ fun p _ q hq _ => ?_).seq
    fun ws t₂ ht₂ kt₂ hws => ?_
  · obtain ⟨x, j⟩ := p
    dsimp only
    split
    · exact ofRun fun _ _ _ => (Honestly.ofReplay (constant_replay hq 0) fun _ _ w _ h hw _ => h.2 w hw).imp
        (fun _ _ h => h) (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h
    · exact ofRun fun _ _ _ => (Honestly.ofReplay (free_replay hq x.lane) fun _ _ w _ h hw _ => h.2 w hw).imp
        (fun _ _ h => h) (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h
  have values (w : Word → UInt64) (hw : Agrees w s) (hp : pre w)
      (h : List.Forall₂ (fun p i => w i = if p.2 < leafWords - rowWords.high then 0 else p.1.lane)
        path.leaf.zipIdx ws) : ws.map w = path.leaf.map K.lane :=
    leaf_lanes w hleaf (by have := (hpre w hw hp).high; omega) h
  have length : ws.length = path.leaf.length := by simpa using hws.length_eq.symm
  refine (forIn _ _ ht₂ fun x hx q hq kq => ?_).seq fun _ t₃ ht₃ kt₃ _ => ?_
  · obtain ⟨word, j⟩ := x
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
    simp only [List.getElem_drop, List.getElem_zipIdx, zero_add, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hj : leafWords - rowWords.high + i < ws.length := by
      simp only [List.length_drop, List.length_zipIdx] at hi
      omega
    dsimp only
    split
    · rename_i keep hk
      obtain ⟨hidx, hkeep⟩ := List.getElem?_eq_some_iff.mp hk
      have hkb : ValBound keep q := valBound_grow (hkept keep (hkeep ▸ List.getElem_mem hidx)) (kt₂.trans kq).size
      refine (ofChecked (add_checked hq (constant_bound 1 q) hkb) fun _ _ _ =>
        add_replay hq _ _ (constant_bound 1 q) hkb).seq fun sel t' ht' kt' ⟨hsel, _⟩ => ?_
      have hword : ws[leafWords - rowWords.high + i] < t'.values.size :=
        Nat.lt_of_lt_of_le ((List.forall₂_iff_get.mp hws).2 _ (by simpa [length] using hj) hj) (kq.trans kt').size
      refine (assertEqIf_runs ht' hsel (ofWord_bound ht' hword) (constant_bound 0 t') fun w hw h => ?_).seq
        fun _ u hu _ _ => pure hu trivial fun _ _ _ => trivial
      obtain ⟨⟨⟨⟨hp, -⟩, hmask⟩, hf⟩, hsv⟩ := h
      have ws_ := (((kt₀.trans kt₁).trans kt₂).trans (kq.trans kt')).agrees hw
      have hr := hpre w ws_ hp
      have le := hr.high
      have hm := List.getElem_of_eq (hmask row hr) (by simpa using hidx)
      simp only [List.getElem_map, List.getElem_range, hkeep] at hm
      have hv := List.getElem_of_eq (values w ws_ hp hf) (by simpa using hj)
      simp only [List.getElem_map] at hv
      rw [hsv, eval_constant, ofWord_eval w (base_reads ht' hw).1, eval_constant, add_zero, hm, hv]
      by_cases hc : leafWords - 1 - (leafWords - rowWords.high + i) < row
      · simp only [hc, ↓reduceIte, CharTwo.add_self_eq_zero, zero_mul]
      · have size : path.leaf.length = leafWords := by
          obtain ⟨words, hwords, e⟩ := hleaf
          rw [e]
          simp only [List.length_append, List.length_replicate, hwords]
          omega
        have z := leaf_zero hleaf (j := leafWords - rowWords.high + i) (by omega)
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at z
        simp only [hc, ↓reduceIte, add_zero, one_mul, z]
        rfl
    · intro _ _ run
      simp [StateT.run_failure] at run
  refine pure ht₃ (fun x hx => ?_) fun w hw h =>
    values w ((((kt₀.trans kt₁).trans kt₂).trans kt₃).agrees hw) h.1.1.1.1 h.1.2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Nat.lt_of_lt_of_le ((List.forall₂_iff_get.mp hws).2 j (by simpa [length] using hj) hj) kt₃.size

open HonestRuns in
/-- A given claim appends its record to the given records. -/
private theorem give_runs {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) {c : Universal.Merkle.Claim}
    {pre : (Word → UInt64) → Prop} (hi : ValBound c.index s) (hl : ValBound c.level s) :
    HonestRuns s (p.give c) (fun pool _ => pool.takes = p.takes ∧ pool.openings = p.openings)
      (fun w pool => pool.gives.toList.map (valPair w) = p.gives.toList.map (valPair w) ++
        [(E.ofLimbs ⟨w c.digest[0]⟩ ⟨w c.digest[1]⟩ ⟨w c.digest[2]⟩,
          E.ofLimbs ⟨w c.digest[3]⟩ (eval w c.index).c0 (eval w c.level).c0)]) pre := by
  unfold Universal.Merkle.Pool.give
  exact (record_runs hs hi hl).seq fun g u hu _ _ => pure hu ⟨rfl, rfl⟩ fun w _ h => by
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, h.2]

open HonestRuns in
/-- A taken claim appends its record to the taken records. -/
private theorem take_runs {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) {c : Universal.Merkle.Claim}
    {pre : (Word → UInt64) → Prop} (hi : ValBound c.index s) (hl : ValBound c.level s) :
    HonestRuns s (p.take c) (fun pool _ => pool.gives = p.gives ∧ pool.openings = p.openings)
      (fun w pool => pool.takes.toList.map (valPair w) = p.takes.toList.map (valPair w) ++
        [(E.ofLimbs ⟨w c.digest[0]⟩ ⟨w c.digest[1]⟩ ⟨w c.digest[2]⟩,
          E.ofLimbs ⟨w c.digest[3]⟩ (eval w c.index).c0 (eval w c.level).c0)]) pre := by
  unfold Universal.Merkle.Pool.take
  exact (record_runs hs hi hl).seq fun g u hu _ _ => pure hu ⟨rfl, rfl⟩ fun w _ h => by
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, h.2]

/-- The record of an entry is the record of the claim of its leaf. -/
private theorem entry_record (w : Word → UInt64) (d : Digest) (leaf : List K) (index : ℕ) (rep : Bool) (level : K)
    {i l : E} (hd : d.map w = keccak256 (leaf.flatMap K.toBytes)) (hi : i = eOfNat index)
    (hl : l = (1 + bitE rep) * ofK level) :
    (E.ofLimbs ⟨w d[0]⟩ ⟨w d[1]⟩ ⟨w d[2]⟩, E.ofLimbs ⟨w d[3]⟩ i.c0 l.c0) =
      recordOf ((EntryValue.mk index leaf rep).claim level) := by
  have hk (k : ℕ) (hk : k < 4) : w d[k] = (keccak256 (leaf.flatMap K.toBytes))[k] := by
    rw [← hd, Vector.getElem_map]
  subst hi hl
  simp only [recordOf, EntryValue.claim, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]
  cases rep
  · simp only [bitE, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul]
    rfl
  · simp only [bitE, ↓reduceIte, CharTwo.add_self_eq_zero, zero_mul]
    rfl

/-- A step that keeps the growth of the recording keeps the constant zero. -/
private theorem zero_grows {s t : Builder} (g : growthInvariant.rel s t) (zero : s.constants[(0 : UInt64)]? = some 0) :
    t.constants[(0 : UInt64)]? = some 0 :=
  RecordingGrowth.pin g 0 0 zero

open HonestRuns in
/-- One entry of an opening. Its record reads as the claim of its leaf, its row as its index with the fold of its leaf,
and its cells as its values. -/
private theorem entry_runs {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) (before : Val × Val) (rows : List (Val × Val))
    (cells : List (Word × List Word × Val)) (r : Val) (e : Universal.Merkle.Entry) (rowWords : OneHot)
    (leafWords row : ℕ) (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E) (leafLevel : Val)
    (level : K) {pre₀ pre : (Word → UInt64) → Prop}
    (hr : ValBound r s) (hb : PackedBound before s) (hl : ValBound leafLevel s) (hrow : OneHotBound rowWords s)
    (hindex : e.path.leafIndex < 2 ^ 64)
    (hleaf : ∃ words : List K, words.length = row ∧ e.path.leaf = List.replicate (leafWords - row) 0 ++ words)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Honestly q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
        (fun w v => eval w v = F w (ws.map w)) pre₀)
    (hpre : ∀ w, Agrees w s → pre w → pre₀ w ∧ OneHotReads w rowWords row ∧ eval w r = bitE e.repeat ∧
      eval w leafLevel = ofK level ∧
      (e.repeat = true → valPair w before = (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane)))) :
    HonestRuns s (do
        let index ← Word.free e.path.leafIndex.toUInt64
        let row ← Universal.Merkle.leaf e.path rowWords
        assertEqIf r (.ofWord index) before.1
        let value ← mux r before.2 (← fold row)
        let pool ← p.give ⟨← hashPrefix row rowWords, .ofWord index, ← (← (Val.constant 1).add r).mul leafLevel⟩
        return (pool, (Val.ofWord index, value), rows ++ [(Val.ofWord index, value)], cells ++ [(index, row, r)]))
      (fun out t => out.1.takes = p.takes ∧ out.1.openings = p.openings ∧ out.2.2.1 = rows ++ [out.2.1] ∧
        PackedBound out.2.1 t ∧ t.constants[(0 : UInt64)]? = some 0)
      (fun w out => out.1.gives.toList.map (valPair w) = p.gives.toList.map (valPair w) ++
          [recordOf ((EntryValue.mk e.path.leafIndex e.path.leaf e.repeat).claim level)] ∧
        valPair w out.2.1 = (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane)) ∧
        out.2.2.2.map (EntryValue.ofCells w) =
          cells.map (EntryValue.ofCells w) ++ [⟨e.path.leafIndex, e.path.leaf, e.repeat⟩]) pre := by
  refine (ports (KeepsPorts.free (inv := growthInvariant) _) (ofRun fun _ _ _ => Honestly.ofReplay
    (P := fun w i => w i = e.path.leafIndex.toUInt64) (free_replay hs _) fun _ _ w _ h hw _ => h.2 w hw)).seq
    fun index t₁ ht₁ kt₁ ⟨⟨hi, _⟩, g₁⟩ => ?_
  refine (ports (leaf_ports (inv := growthInvariant) e.path rowWords leafWords) (leaf_runs ht₁ e.path rowWords
    leafWords row (hrow.grow kt₁.size) hleaf fun w hw h => (hpre w (kt₁.agrees hw) h.1).2.1)).seq
    fun ws t₂ ht₂ kt₂ ⟨hws, g₂⟩ => ?_
  have k₂ := kt₁.trans kt₂
  have z₂ := zero_grows g₂ (zero_grows g₁ zero)
  refine (ports (assertEqIf_ports (inv := growthInvariant) _ _ _) (assertEqIf_runs ht₂ (valBound_grow hr k₂.size)
    (ofWord_bound ht₂ (Nat.lt_of_lt_of_le hi kt₂.size)) (valBound_grow hb.1 k₂.size) fun w hw h => ?_)).seq
    fun _ t₃ ht₃ kt₃ ⟨_, g₃⟩ => ?_
  · obtain ⟨-, -, hrv, -, hbv⟩ := hpre w (k₂.agrees hw) h.1.1
    rw [hrv, ofWord_eval w (base_reads ht₂ hw).1, h.1.2]
    cases hrep : e.repeat
    · simp only [bitE, Bool.false_eq_true, ↓reduceIte, zero_mul]
    · rw [(Prod.mk.inj (hbv hrep)).1]
      exact (mul_eq_zero_of_right _ (CharTwo.add_self_eq_zero _))
  have k₃ := k₂.trans kt₃
  have z₃ := zero_grows g₃ z₂
  refine (ofRun fun _ _ _ => (hfold ws t₃ ht₃ k₃.size z₃ fun i hi => Nat.lt_of_lt_of_le (hws i hi) kt₃.size).imp
    (fun w hw h => (hpre w (k₃.agrees hw) h.1.1.1).1) (fun _ _ _ _ h => h) fun _ _ _ _ h => h).seq
    fun v t₄ ht₄ kt₄ ⟨hv, z₄⟩ => ?_
  have k₄ := k₃.trans kt₄
  refine (ports (mux_ports (inv := growthInvariant) _ _ _) (ofChecked (mux_checked ht₄ (valBound_grow hr k₄.size)
    (valBound_grow hb.2 k₄.size) hv) fun _ _ _ => mux_replay ht₄ (valBound_grow hr k₄.size)
    (valBound_grow hb.2 k₄.size) hv)).seq fun value t₅ ht₅ kt₅ ⟨⟨hvalue, _⟩, g₅⟩ => ?_
  have k₅ := k₄.trans kt₅
  have hws₅ : ∀ i ∈ ws, i < t₅.values.size := fun i hi => Nat.lt_of_lt_of_le (hws i hi) (kt₃.trans (kt₄.trans kt₅)).size
  refine (ports (merkleHash_ports (inv := growthInvariant) ws) (ofRun fun _ _ _ => Honestly.ofReplay
    (P := fun w d => d.map w = keccak256 ((ws.map (hints t₅)).flatMap wordBytes)) (hash_replay ht₅ ws hws₅)
    fun _ _ w _ hd hw _ => hd.2 w hw)).seq fun d t₆ ht₆ kt₆ ⟨_, g₆⟩ => ?_
  have k₆ := k₅.trans kt₆
  refine (ports (KeepsPorts.add (inv := growthInvariant) _ _) (ofChecked (add_checked ht₆ (constant_bound 1 t₆)
    (valBound_grow hr k₆.size)) fun _ _ _ => add_replay ht₆ _ _ (constant_bound 1 t₆) (valBound_grow hr k₆.size))).seq
    fun a t₇ ht₇ kt₇ ⟨⟨ha, _⟩, g₇⟩ => ?_
  have k₇ := k₆.trans kt₇
  refine (ports (KeepsPorts.mul (inv := growthInvariant) _ _) (ofChecked (mul_checked ht₇ ha (valBound_grow hl k₇.size))
    fun _ _ _ => mul_replay ht₇ _ _ ha (valBound_grow hl k₇.size))).seq fun lv t₈ ht₈ kt₈ ⟨⟨hlv, _⟩, g₈⟩ => ?_
  have k₈ := k₇.trans kt₈
  have hi₈ : index < t₈.values.size := Nat.lt_of_lt_of_le hi (kt₂.trans (kt₃.trans (kt₄.trans (kt₅.trans
    (kt₆.trans (kt₇.trans kt₈)))))).size
  refine (ports (Pool.give_ports (inv := growthInvariant) p _) (give_runs ht₈ p (ofWord_bound ht₈ hi₈) hlv)).seq
    fun pool t₉ ht₉ kt₉ ⟨⟨htakes, hopen⟩, g₉⟩ => ?_
  have k₉ := kt₈.trans kt₉
  refine pure ht₉ ⟨htakes, hopen, rfl, ⟨ofWord_bound ht₉ (Nat.lt_of_lt_of_le hi₈ kt₉.size),
    valBound_grow hvalue (kt₆.trans (kt₇.trans k₉)).size⟩,
    zero_grows g₉ (zero_grows g₈ (zero_grows g₇ (zero_grows g₆ (zero_grows g₅ z₄))))⟩ fun w hw h => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hidx⟩, hrowv⟩, -⟩, hvv⟩, hvalv⟩, hdv⟩, hav⟩, hlvv⟩, hgives⟩ := h
  obtain ⟨-, -, hrv, hLv, hbv⟩ := hpre w ((k₈.trans kt₉).agrees hw) hp
  have hz := (base_reads ht₉ hw).1
  have hiv : eval w (.ofWord index) = eOfNat e.path.leafIndex := by rw [ofWord_eval w hz, hidx]; rfl
  have hws : ws.map (hints t₅) = ws.map w := List.map_congr_left fun i hi =>
    ((kt₆.trans (kt₇.trans k₉)).agrees hw i (hws₅ i hi)).symm
  rw [hws, hrowv, List.flatMap_map] at hdv
  rw [hrowv] at hvv
  refine ⟨?_, ?_, ?_⟩
  · rw [hgives, entry_record w d e.path.leaf e.path.leafIndex e.repeat level hdv hiv
      (by rw [hlvv, hav, hLv, hrv, eval_constant])]
  · rw [valPair, Prod.map, hiv, hvalv, hvv, hrv]
    cases hrep : e.repeat
    · simp only [bitE, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    · rw [(Prod.mk.inj (hbv hrep)).2]
      simp only [bitE, ↓reduceIte, one_mul, CharTwo.add_self_eq_zero, zero_add]
  · rw [List.map_append, List.map_singleton]
    congr
    have lanes : ws.map (K.ofLane ∘ w) = e.path.leaf := by
      rw [← List.map_map, hrowv, List.map_map]
      exact List.map_id _
    simp only [EntryValue.ofCells, hidx, hrv, lanes, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hindex]
    cases e.repeat
    · simp [bitE]
    · simp [bitE]

/-- The selector of each entry reads as its repeat bit. The first entry has the constant zero. -/
theorem repeats_read {s : Builder} (hs : Allocated s) (entries : List Universal.Merkle.Entry) (ids : List Word)
    (hfirst : ∀ e ∈ entries.head?, e.repeat = false) (hids : ∀ i ∈ ids, i < s.values.size)
    (hbits : ∀ w, Agrees w s → ids.map w = (entries.drop 1).map fun e => if e.repeat then 1 else 0) :
    ∀ p ∈ (Val.constant 0 :: ids.map Val.ofWord).zip entries, ValBound p.1 s ∧
      ∀ w, Agrees w s → eval w p.1 = bitE p.2.repeat := by
  cases entries with
  | nil => simp
  | cons e es =>
    intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨constant_bound 0 s, fun w _ => by rw [eval_constant, hfirst e rfl]; rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.getElem_map]
      have hk' : k < ids.length := by
        simp only [List.length_zip, List.length_map] at hk
        omega
      refine ⟨ofWord_bound hs (hids _ (List.getElem_mem hk')), fun w hw => ?_⟩
      have hv := List.getElem_of_eq (hbits w hw) (by simpa using hk')
      simp only [List.getElem_map, List.drop_one, List.tail_cons] at hv
      rw [ofWord_eval w (base_reads hs hw).1, hv]
      cases (es[k]'(by simp only [List.length_zip, List.length_map] at hk; omega)).repeat <;> rfl

/-- The state of the loop over the entries: a pool, the index and the value before, the rows and the cells. -/
private abbrev LoopState :=
  Universal.Merkle.Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)

open HonestRuns in
/-- The loop over the entries of an opening. It gives the record of the claim of each leaf, a row of the index and the
fold of the leaf for each entry, and the cells of each entry. -/
private theorem loop_runs {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (entries : List Universal.Merkle.Entry) (ids : List Word) (rowWords : OneHot)
    (leafWords row : ℕ) (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E) (leafLevel : Val)
    (level : K) {pre₀ pre : (Word → UInt64) → Prop} (body : LoopState → Val × Universal.Merkle.Entry → Build LoopState)
    (hbody : ∀ p before rows cells r e, body (p, before, rows, cells) (r, e) = do
      let index ← Word.free e.path.leafIndex.toUInt64
      let row ← Universal.Merkle.leaf e.path rowWords
      assertEqIf r (.ofWord index) before.1
      let value ← mux r before.2 (← fold row)
      let pool ← p.give ⟨← hashPrefix row rowWords, .ofWord index, ← (← (Val.constant 1).add r).mul leafLevel⟩
      return (pool, (Val.ofWord index, value), rows ++ [(Val.ofWord index, value)], cells ++ [(index, row, r)]))
    (hids : ∀ i ∈ ids, i < s.values.size) (hlen : ids.length = entries.length - 1)
    (hbits : ∀ w, Agrees w s → ids.map w = (entries.drop 1).map fun e => if e.repeat then 1 else 0)
    (hl : ValBound leafLevel s) (hrow : OneHotBound rowWords s)
    (hfirst : ∀ e ∈ entries.head?, e.repeat = false)
    (hrepeats : entries.IsChain fun x y => y.repeat = true →
      y.path.leafIndex = x.path.leafIndex ∧ y.path.leaf = x.path.leaf)
    (hindex : ∀ e ∈ entries, e.path.leafIndex < 2 ^ 64)
    (hleaf : ∀ e ∈ entries, ∃ words : List K, words.length = row ∧
      e.path.leaf = List.replicate (leafWords - row) 0 ++ words)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Honestly q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
        (fun w v => eval w v = F w (ws.map w)) pre₀)
    (hpre : ∀ w, Agrees w s → pre w → pre₀ w ∧ OneHotReads w rowWords row ∧ eval w leafLevel = ofK level) :
    HonestRuns s (((Val.constant 0 :: ids.map Val.ofWord).zip entries).foldlM body
        (pool, (Val.constant 0, Val.constant 0), [], []))
      (fun st t => st.1.takes = pool.takes ∧ st.1.openings = pool.openings ∧ st.2.2.1.length = entries.length ∧
        ∀ x ∈ st.2.2.1, PackedBound x t)
      (fun w st => st.1.gives.toList.map (valPair w) = pool.gives.toList.map (valPair w) ++
          entries.map (fun e => recordOf ((EntryValue.mk e.path.leafIndex e.path.leaf e.repeat).claim level)) ∧
        st.2.2.1.map (valPair w) = entries.map (fun e => (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane))) ∧
        st.2.2.2.map (EntryValue.ofCells w) = entries.map fun e => ⟨e.path.leafIndex, e.path.leaf, e.repeat⟩) pre := by
  set L := (Val.constant 0 :: ids.map Val.ofWord).zip entries with hL
  have snd : L.map Prod.snd = entries := List.map_snd_zip (by simp only [List.length_cons, List.length_map]; omega)
  have bits := repeats_read hs entries ids hfirst hids hbits
  refine (foldlM L _ body (fun done st t => st.1.takes = pool.takes ∧ st.1.openings = pool.openings ∧
      st.2.2.1.length = done.length ∧ (∀ x ∈ st.2.2.1, PackedBound x t) ∧ PackedBound st.2.1 t ∧
      t.constants[(0 : UInt64)]? = some 0)
    (fun w done st => st.1.gives.toList.map (valPair w) = pool.gives.toList.map (valPair w) ++
        (done.map Prod.snd).map
          (fun e => recordOf ((EntryValue.mk e.path.leafIndex e.path.leaf e.repeat).claim level)) ∧
      st.2.2.1.map (valPair w) =
        (done.map Prod.snd).map (fun e => (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane))) ∧
      st.2.2.2.map (EntryValue.ofCells w) =
        (done.map Prod.snd).map (fun e => ⟨e.path.leafIndex, e.path.leaf, e.repeat⟩) ∧
      ∀ e ∈ (done.map Prod.snd).getLast?, valPair w st.2.1 = (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane)))
    hs ⟨rfl, rfl, rfl, by simp, ⟨constant_bound 0 s, constant_bound 0 s⟩, zero⟩
    (fun _ _ _ => ⟨by simp, by simp, by simp, by simp⟩) ?_).imp (fun _ _ h => h)
    (fun st t _ _ h => ⟨h.1, h.2.1, by rw [h.2.2.1, ← snd, List.length_map], h.2.2.2.1⟩)
    (fun w st _ _ h => by rw [snd] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩)
  intro done x rest b q hxs hq kq ⟨htakes, hopen, hrows, hrb, hbb, zq⟩
  obtain ⟨p, before, rows, cells⟩ := b
  obtain ⟨r, e⟩ := x
  have hx : (r, e) ∈ L := by rw [hxs]; simp
  have he : e ∈ entries := snd ▸ List.mem_map_of_mem (f := Prod.snd) hx
  obtain ⟨hrb', hrv⟩ := bits _ hx
  have hent : entries = done.map Prod.snd ++ e :: rest.map Prod.snd := by rw [← snd, hxs]; simp
  have hprev (hrep : e.repeat = true) : ∃ e' ∈ (done.map Prod.snd).getLast?,
      e.path.leafIndex = e'.path.leafIndex ∧ e.path.leaf = e'.path.leaf := by
    cases hd : (done.map Prod.snd).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp hd, List.nil_append] at hent
      rw [hfirst e (by rw [hent]; rfl)] at hrep
      cases hrep
    | some e' =>
      rw [hent] at hrepeats
      exact ⟨e', rfl, (List.isChain_append.mp hrepeats).2.2 e' hd e rfl hrep⟩
  rw [hbody]
  refine (entry_runs hq zq p before rows cells r e rowWords leafWords row fold F leafLevel level (pre₀ := pre₀)
    (valBound_grow hrb' kq.size) hbb (valBound_grow hl kq.size) (hrow.grow kq.size) (hindex e he) (hleaf e he)
    (fun ws q' hq' sq zq' hws => hfold ws q' hq' (kq.size.trans sq) zq' hws) fun w hw h => ?_).post
    fun out t kt ⟨ht', ho, hr2, hpb, hz⟩ => ⟨⟨ht'.trans htakes, ho.trans hopen,
      by rw [hr2, List.length_append, hrows]; simp, fun y hy => ?_, hpb, hz⟩, fun w hw h hP => ?_⟩
  · obtain ⟨hp, -, -, -, hlast⟩ := h
    obtain ⟨h0, h1, h2⟩ := hpre w (kq.agrees hw) hp
    refine ⟨h0, h1, hrv w (kq.agrees hw), h2, fun hrep => ?_⟩
    obtain ⟨e', he', hi, hlf⟩ := hprev hrep
    rw [hlast e' he', hi, hlf]
  · rw [hr2, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (hrb y hy).grow kt.size
    · exact hpb
  · obtain ⟨-, hg, hr', hc, -⟩ := h
    obtain ⟨hg', hb', hc'⟩ := hP
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg', hg]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    · rw [hr2, List.map_append, hr', List.map_singleton, hb']
      simp only [List.map_append, List.map_cons, List.map_nil]
    · rw [hc', hc]
      simp only [List.map_append, List.map_cons, List.map_nil]
    · intro e'' he''
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.mem_def, Option.some.injEq] at he''
      subst he''
      exact hb'

/-- Each entry carries the fold of its own leaf where the value before the first entry is the fold of its leaf if it
repeats, and an entry that repeats has the leaf of the entry before it. -/
private theorem carried_eq (fold : List K → E) : ∀ (before : E) (xs : List EntryValue),
    (∀ x ∈ xs.head?, x.repeat = true → before = fold x.leaf) →
    xs.IsChain (fun x y => y.repeat = true → y.leaf = x.leaf) →
    carried fold before xs = xs.map fun x => (x.index, fold x.leaf)
  | _, [], _, _ => rfl
  | before, x :: xs, hh, hc => by
    have hv : (if x.repeat then before else fold x.leaf) = fold x.leaf := by
      split
      · exact hh x rfl ‹_›
      · rfl
    obtain ⟨hy, hc⟩ := List.isChain_cons.mp hc
    simp only [carried, hv, List.map_cons]
    rw [carried_eq fold _ xs (fun y hy' hr => by rw [hy y hy' hr]) hc]

/-- The level words that a run of the levels of a tree gives, and the bounds of their guards. -/
theorem levels_eq {n : ℕ} {depths : List ℕ} {levels : List Val}
    (run : depths.mapM (fun h => do return Val.constant (ofK (← Universal.Merkle.level n h))) = some levels) :
    (∀ h ∈ depths, h < 64 ∧ n < 2 ^ 31) ∧
      levels = depths.map fun h => Val.constant (ofK (HashPool.Encoding.field.level n h)) := by
  induction depths generalizing levels with
  | nil => cases run; simp
  | cons h depths ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v, hv, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest, hrest, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨hbs, rfl⟩ := ih hrest
    unfold Universal.Merkle.level at hv
    by_cases hg : n < 2 ^ 31 ∧ h < 64
    · simp only [hg, and_self, guard_true, pure_bind] at hv
      cases hv
      exact ⟨List.forall_mem_cons.mpr ⟨⟨hg.2, hg.1⟩, hbs⟩, rfl⟩
    · have hg' : ¬(n < 2147483648 ∧ h < 64) := hg
      simp [hg'] at hv

open HonestRuns in
/-- The index of each moved row is the value of its query slot. The opening returns the moved values. -/
private theorem values_runs {s : Builder} (hs : Allocated s) (moved : List (Val × Val)) (queries : List Val)
    {pre : (Word → UInt64) → Prop} (hm : ∀ x ∈ moved, PackedBound x s) (hq : ListBound queries s)
    (eq : ∀ w, Agrees w s → pre w → ∀ k (h₁ : k < moved.length) (h₂ : k < queries.length),
      eval w moved[k].1 = eval w queries[k]) :
    HonestRuns s ((moved.zip queries).mapM fun x => do
        x.1.1.assertEq x.2
        return x.1.2)
      (fun values _ => values = (moved.zip queries).map (·.1.2)) (fun _ _ => True) pre := by
  refine (mapM _ (fun (x : (Val × Val) × Val) y (_ : Builder) => y = x.1.2) (fun _ _ _ => True)
    (fun _ _ _ _ h _ => h) _ hs
    fun x hx q hq' kq => ?_).post fun values t _ hv => ⟨?_, fun _ _ _ _ => trivial⟩
  · obtain ⟨⟨index, value⟩, query⟩ := x
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_zip] at e
    obtain ⟨hmk, hqk⟩ := Prod.mk.inj e
    have h₁ : k < moved.length := by simp only [List.length_zip] at hk; omega
    have h₂ : k < queries.length := by simp only [List.length_zip] at hk; omega
    have hi : ValBound index q := valBound_grow (by simpa [hmk] using (hm _ (List.getElem_mem h₁)).1) kq.size
    refine (assertEq hq' hi (valBound_grow (hqk ▸ hq _ (List.getElem_mem h₂)) kq.size) fun w hw hp => ?_).seq
      fun _ u hu _ _ => pure hu rfl fun _ _ _ => trivial
    have := eq w (kq.agrees hw) hp k h₁ h₂
    rwa [hmk, hqk] at this
  · obtain ⟨hl, hv⟩ := List.forall₂_iff_get.mp hv
    refine List.ext_getElem (by simp [← hl]) fun k h₁ h₂ => ?_
    have := hv k (by simpa using h₂) h₁
    simp only [List.get_eq_getElem] at this
    simpa using this

/-- The selected level word of the height `height` among the level words of the depths `low ..< low + len`. -/
private theorem select_level (n low len height : ℕ) (h₁ : low ≤ height) (h₂ : height < low + len) :
    ((List.range' low len).map fun h => Val.constant (ofK (HashPool.Encoding.field.level n h))).getD
      (height - low) default = Val.constant (ofK (HashPool.Encoding.field.level n height)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range']; omega)]
  simp only [List.getElem_map, List.getElem_range', Option.getD_some]
  congr 4
  omega

/-- A moved row at the slot of an entry is the row of the entry. -/
private theorem moved_at {β : Type} [Inhabited β] {moved : List β} {entries : List Universal.Merkle.Entry} {n : ℕ}
    (g : Universal.Merkle.Entry → β) (hslots : (entries.map (·.slot)).Perm (List.range n)) (hlen : moved.length = n)
    (hmv : (entries.map (·.slot)).map (fun j => moved[j]!) = entries.map g) :
    ∀ e ∈ entries, moved[e.slot]? = some (g e) := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hat := List.getElem_of_eq hmv (by simpa using hj)
  simp only [List.getElem_map] at hat
  have hlt : entries[j].slot < moved.length := by
    rw [hlen, ← List.mem_range, ← hslots.mem_iff]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  rw [List.getElem?_eq_getElem hlt, ← hat, getElem!_pos moved _ hlt]

open HonestRuns in
/-- Each run of one opening holds at the honest assignment and reads entry by entry as `EntryReads`. -/
private theorem opening_runs {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords : ℕ) (fold : List Word → Build Val)
    (F : (Word → UInt64) → List UInt64 → E) (active : Bool) (height row : ℕ) (pre : (Word → UInt64) → Prop)
    (hq : ListBound queries s) (hactive : ValBound tree.active s) (hheight : OneHotBound tree.height s)
    (hrow : OneHotBound rowWords s)
    (hslots : (entries.map (·.slot)).Perm (List.range queries.length))
    (hfirst : ∀ e ∈ entries.head?, e.repeat = false)
    (hrepeats : entries.IsChain fun x y => y.repeat = true →
      y.path.leafIndex = x.path.leafIndex ∧ y.path.leaf = x.path.leaf)
    (hindex : ∀ e ∈ entries, e.path.leafIndex < 2 ^ 64)
    (hleaf : ∀ e ∈ entries, ∃ words : List K, words.length = row ∧
      e.path.leaf = List.replicate (leafWords - row) 0 ++ words)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Honestly q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
        (fun w v => eval w v = F w (ws.map w)) pre) :
    HonestRuns s (Universal.Merkle.opening pool tree queries entries rowWords fold) (fun _ _ => True)
      (fun w r => EntryReads w pool r.2 tree rowWords active height row leafWords (fun l => F w (l.map K.lane))
          queries r.1 (entries.map fun e => ⟨e.path.leafIndex, e.path.leaf, e.repeat⟩) ∧
        ∀ e ∈ entries, (r.1.map (eval w))[e.slot]? = some (F w (e.path.leaf.map K.lane)))
      (fun w => pre w ∧ eval w tree.active = (if active then 1 else 0) ∧ OneHotReads w tree.height height ∧
        OneHotReads w rowWords row ∧ ∀ e ∈ entries, ∀ q ∈ queries[e.slot]?, eval w q = eOfNat e.path.leafIndex) := by
  have hlen : entries.length = queries.length := by simpa using hslots.length_eq
  unfold Universal.Merkle.opening
  refine (ports (keepPorts_guard (inv := growthInvariant) _) (guard hs)).seq fun _ t₀ ht₀ kt₀ ⟨_, g₀⟩ => ?_
  refine (ports (keepPorts_option (inv := growthInvariant) _) (lift ht₀)).seq fun levels t₁ ht₁ kt₁ ⟨hlv, g₁⟩ => ?_
  obtain ⟨hdepth, rfl⟩ := levels_eq hlv
  have k₁ := kt₀.trans kt₁
  have hlb : ListBound ((List.range' tree.height.low tree.height.entries.length).map
      fun h => Val.constant (ofK (HashPool.Encoding.field.level tree.number h))) t₁ := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ t₁
  refine (ports (OneHot.select_ports (inv := growthInvariant) _ _) (ofChecked (oneHot_select_reads ht₁
    (hheight.grow k₁.size) hlb) fun _ _ run => select_replay ht₁ _ _ (hheight.grow k₁.size) hlb (by simp) ?_)).seq
    fun sel t₂ ht₂ kt₂ ⟨⟨hsel, _⟩, g₂⟩ => ?_
  · rintro hnil
    rw [hnil] at run
    simp [OneHot.select] at run
  have k₂ := k₁.trans kt₂
  refine (ports (KeepsPorts.mul (inv := growthInvariant) _ _) (ofChecked (mul_checked ht₂
    (valBound_grow hactive k₂.size) hsel) fun _ _ _ => mul_replay ht₂ _ _ (valBound_grow hactive k₂.size) hsel)).seq
    fun leafLevel t₃ ht₃ kt₃ ⟨⟨hll, _⟩, g₃⟩ => ?_
  refine (ports (booleans_ports (inv := growthInvariant) _) (ofRun fun _ _ _ => booleans_honest ht₃ _)).seq
    fun reps t₄ ht₄ kt₄ ⟨⟨ids, hids, hidl, hidb, hidv⟩, g₄⟩ => ?_
  subst hids
  have k₄ := k₂.trans (kt₃.trans kt₄)
  have z₄ := zero_grows g₄ (zero_grows g₃ (zero_grows g₂ (zero_grows g₁ (zero_grows g₀ zero))))
  refine (loop_runs ht₄ z₄ pool entries ids rowWords leafWords row fold F leafLevel
    (if active then HashPool.Encoding.field.level tree.number height else 0) (pre₀ := pre) _
    (fun _ _ _ _ _ _ => rfl) hidb (by simp [hidl]) (fun w hw => by rw [hidv w hw, List.map_map]; rfl)
    (valBound_grow hll kt₄.size) (hrow.grow k₄.size) hfirst hrepeats hindex hleaf
    (fun ws q hq' sq zq hws => hfold ws q hq' (k₄.size.trans sq) zq hws) fun w hw h => ?_).seq
    fun st t₅ ht₅ kt₅ ⟨htk, hop, hrl, hrb⟩ => ?_
  · obtain ⟨⟨⟨⟨⟨⟨hp, hact, hhr, hrr, -⟩, -⟩, -⟩, hselv⟩, hllv⟩, -⟩ := h
    refine ⟨hp, hrr, ?_⟩
    rw [hllv, hact, hselv height hhr, select_level _ _ _ _ hhr.1 hhr.2.1, eval_constant]
    cases active
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      rfl
    · simp only [↓reduceIte, one_mul]
  obtain ⟨p, before, rows, cells⟩ := st
  dsimp only at htk hop hrl hrb ⊢
  have k₅ := k₄.trans kt₅
  refine (lift ht₅).seq fun top t₆ ht₆ kt₆ htop => ?_
  have k₆ := k₅.trans kt₆
  refine (ofChecked (mul_checked ht₆ (valBound_grow hactive k₆.size) (constant_bound _ t₆)) fun _ _ _ =>
    mul_replay ht₆ _ _ (valBound_grow hactive k₆.size) (constant_bound _ t₆)).seq
    fun lvTop t₇ ht₇ kt₇ ⟨hlt, _⟩ => ?_
  refine (take_runs ht₇ p (constant_bound 0 t₇) hlt).seq fun p' t₈ ht₈ kt₈ ⟨hgv, hov⟩ => ?_
  have hperm : (entries.map (·.slot)).Perm (List.range rows.length) := by rw [hrl, hlen]; exact hslots
  have hrb₈ : ∀ x ∈ rows, PackedBound x t₈ := fun x hx => (hrb x hx).grow (kt₆.trans (kt₇.trans kt₈)).size
  refine (ofChecked (shuffle_checked ht₈ rows _ hrb₈) fun _ _ _ => shuffle_replay ht₈ rows _ hrb₈ hperm).seq
    fun moved t₉ ht₉ kt₉ ⟨⟨hml, hmb⟩, _, hmv⟩ => ?_
  have hat (w : Word → UInt64) (hw : Agrees w t₉) (hrowsv : rows.map (valPair w) =
      entries.map fun e => (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane))) :
      ∀ e ∈ entries, (moved.map (valPair w))[e.slot]? = some (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane)) :=
    moved_at _ hslots (by simp [hml, hrl, hlen]) ((hmv w hw).trans hrowsv)
  have hidx (w : Word → UInt64) (hw : Agrees w t₉) (hrowsv : rows.map (valPair w) =
      entries.map fun e => (eOfNat e.path.leafIndex, F w (e.path.leaf.map K.lane)))
      (hqv : ∀ e ∈ entries, ∀ q ∈ queries[e.slot]?, eval w q = eOfNat e.path.leafIndex) (k : ℕ)
      (h₁ : k < moved.length) (h₂ : k < queries.length) : eval w moved[k].1 = eval w queries[k] := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hslots.mem_iff.mpr (List.mem_range.mpr h₂))
    have hm := hat w hw hrowsv e he
    rw [List.getElem?_map, List.getElem?_eq_getElem h₁, Option.map_some, Option.some.injEq] at hm
    exact (congrArg Prod.fst hm).trans (hqv e he _ (List.getElem?_eq_getElem h₂)).symm
  have k₉ := kt₆.trans (kt₇.trans (kt₈.trans kt₉))
  refine (values_runs ht₉ moved queries hmb (listBound_grow hq (k₅.trans k₉).size) fun w hw h => ?_).seq
    fun values t₁₀ ht₁₀ kt₁₀ hvalues => pure ht₁₀ trivial fun w hw h => ?_
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -, -, -, hqv⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, hrowsv, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact hidx w hw hrowsv hqv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, hselv⟩, hllv⟩, -⟩, hgv', hrowsv, hcellv⟩, -⟩, hlvt⟩, htakev⟩, hpermv⟩, -⟩ := h
  obtain ⟨hp, hact, hhr, hrr, hqv⟩ := hA
  have w₉ := kt₁₀.agrees hw
  have hmq : moved.length = queries.length := by rw [hml, hrl, hlen]
  have hvs : values = moved.map Prod.snd := by
    rw [hvalues, show (fun x : (Val × Val) × Val => x.1.2) = Prod.snd ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  have hvm : values.map (eval w) = (moved.map (valPair w)).map Prod.snd := by
    rw [hvs, List.map_map, List.map_map]
    rfl
  have htop' : top = HashPool.Encoding.field.level tree.number 0 ∧ tree.number < 2 ^ 31 := by
    obtain ⟨hb, he⟩ := levels_eq (n := tree.number) (depths := [0]) (levels := [Val.constant (ofK top)])
      (by simp [htop])
    exact ⟨LeanVM.Parameters.ofK_injective (Val.mk.inj (List.cons.inj he).1).2, (hb 0 (List.mem_singleton_self 0)).2⟩
  refine ⟨⟨⟨cells, by rw [hov, hop], hcellv⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htop'.2, ?_⟩, ?_⟩
  · intro x hx
    rw [List.head?_map] at hx
    obtain ⟨e, he, rfl⟩ := Option.mem_map.mp hx
    exact hfirst e he
  · exact (List.isChain_map _).mpr (hrepeats.imp fun x y h hr => (h hr).1)
  · show p'.gives.toList.map (valPair w) = _
    rw [hgv, hgv', List.map_map]
    rfl
  · show p'.takes.toList.map (valPair w) = _
    rw [htakev, htk]
    congr 2
    simp only [recordOf, Vector.getElem_map, hlvt, eval_constant, hact, htop'.1]
    cases active
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      rfl
    · simp only [↓reduceIte, one_mul]
      rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hleaf e he
  · rw [carried_eq _ 0 _ (fun x hx hr => ?_) ((List.isChain_map _).mpr (hrepeats.imp fun x y h hr => (h hr).2))]
    · rw [List.map_map, List.map_map]
      refine (hrowsv ▸ hpermv).trans (List.Perm.of_eq ?_)
      refine List.ext_getElem (by simp [hvm, hmq]) fun k h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_zip]
      have hk : k < moved.length := by simpa using h₁
      rw [show valPair w moved[k] = (eval w moved[k].1, eval w moved[k].2) from rfl,
        hidx w w₉ hrowsv hqv k hk (by omega)]
      simp only [hvs, List.getElem_map]
    · rw [List.head?_map] at hx
      obtain ⟨e, he, rfl⟩ := Option.mem_map.mp hx
      rw [hfirst e he] at hr
      cases hr
  · exact ⟨by simp [hvalues, hmq], by simp [hlen]⟩
  · exact (hdepth height (List.mem_range'_1.mpr ⟨hhr.1, hhr.2.1⟩)).1
  · intro e he
    rw [hvm, List.getElem?_map, hat w w₉ hrowsv e he]
    rfl

/-- The honest recording of one opening holds. Its run appends the records and the cells of its entries, and each
assignment that agrees with the end values, satisfies the start state and reads the activity bit, the height, the row
length and the query values of the entries satisfies the end state. It reads the opening entry by entry as `EntryReads`
with the values of the entries, and the opening returns the fold of the leaf of each entry at its query slot. -/
theorem opening_honest {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords : ℕ) (fold : List Word → Build Val)
    (F : (Word → UInt64) → List UInt64 → E) (active : Bool) (height row : ℕ) (pre : (Word → UInt64) → Prop)
    (hq : ListBound queries s) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s)
    (kactive : InK tree.active) (kheight : ∀ x ∈ tree.height.entries, InK x) (hne : queries ≠ [])
    (hnumber : tree.number < 2 ^ 31) (hdepth : 0 < tree.height.entries.length ∧ tree.height.high < 64)
    (hwords : 0 < rowWords.high ∧ rowWords.high ≤ leafWords)
    (hslots : (entries.map (·.slot)).Perm (List.range queries.length))
    (hfirst : ∀ e ∈ entries.head?, e.repeat = false)
    (hrepeats : entries.IsChain fun x y => y.repeat = true →
      y.path.leafIndex = x.path.leafIndex ∧ y.path.leaf = x.path.leaf)
    (hindex : ∀ e ∈ entries, e.path.leafIndex < 2 ^ 64)
    (hleaf : ∀ e ∈ entries, ∃ words : List K, words.length = row ∧
      e.path.leaf = List.replicate (leafWords - row) 0 ++ words)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Honestly q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
        (fun w v => eval w v = F w (ws.map w)) pre) :
    Honestly s (Universal.Merkle.opening pool tree queries entries rowWords fold)
      (fun r b => Appended pool r.2 tree rowWords queries entries.length b ∧ ListBound r.1 b ∧
        r.1.length = queries.length ∧ b.constants[(0 : UInt64)]? = some 0)
      (fun w r => EntryReads w pool r.2 tree rowWords active height row leafWords (fun l => F w (l.map K.lane))
          queries r.1 (entries.map fun e => ⟨e.path.leafIndex, e.path.leaf, e.repeat⟩) ∧
        ∀ e ∈ entries, (r.1.map (eval w))[e.slot]? = some (F w (e.path.leaf.map K.lane)))
      (fun w => pre w ∧ eval w tree.active = (if active then 1 else 0) ∧ OneHotReads w tree.height height ∧
        OneHotReads w rowWords row ∧ ∀ e ∈ entries, ∀ q ∈ queries[e.slot]?, eval w q = eOfNat e.path.leafIndex) := by
  have hlen : entries.length = queries.length := by simpa using hslots.length_eq
  have run := opening_records hs zero pool tree queries entries rowWords fold hq hroot hactive hheight hrow
    kactive kheight hlen hne hnumber hdepth hwords fun ws q hq' sq zq hws =>
      let ⟨a, b, re, hb, kb, hB, _⟩ := hfold ws q hq' sq zq hws
      ⟨a, b, re, hb, kb.size, hB⟩
  exact ((opening_runs hs zero pool tree queries entries rowWords leafWords fold F active height row pre hq hactive
    hheight hrow hslots hfirst hrepeats hindex hleaf hfold).honestly run).imp (fun _ _ h => h)
    (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h

end VerifierCircuit.Proof.LeafClaims
