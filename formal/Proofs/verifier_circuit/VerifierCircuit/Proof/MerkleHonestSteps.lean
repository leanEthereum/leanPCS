module

public import VerifierCircuit.Proof.MerkleSteps
public import VerifierCircuit.Proof.MerkleHonestTree
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Find

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile

/-- The values of `s` stay in `t`. -/
structure Keeps (s t : Builder) : Prop where
  size : s.values.size ≤ t.values.size
  values : ∀ i < s.values.size, t.values[i]! = s.values[i]!

theorem Keeps.refl (s : Builder) : Keeps s s := ⟨le_rfl, fun _ _ => rfl⟩

theorem Keeps.trans {r s t : Builder} (f : Keeps r s) (g : Keeps s t) : Keeps r t :=
  ⟨f.size.trans g.size, fun i hi => (g.values i (Nat.lt_of_lt_of_le hi f.size)).trans (f.values i hi)⟩

theorem Keeps.agrees {s t : Builder} (h : Keeps s t) {w : Word → UInt64} (hw : Agrees w t) : Agrees w s :=
  fun i hi => (hw i (Nat.lt_of_lt_of_le hi h.size)).trans (h.values i hi)

theorem Extends.keeps {s t : Builder} (h : Extends s t) : Keeps s t := ⟨h.size, h.values⟩

/-- An honest recording step under the condition `pre`. It succeeds and keeps the earlier values.
Each assignment that agrees with the end values and satisfies the start state and `pre` satisfies
the end state and `P`. -/
def Honestly {α : Type} (s : Builder) (f : Build α) (B : α → Builder → Prop)
    (P : (Word → UInt64) → α → Prop) (pre : (Word → UInt64) → Prop) : Prop :=
  ∃ a b, f.run s = some (a, b) ∧ Allocated b ∧ Keeps s b ∧ B a b ∧
    ∀ w, Agrees w b → Holds w s → pre w → Holds w b ∧ P w a

theorem baseWords_of {s : Builder} (hs : Allocated s) {w : Word → UInt64} (hw : Agrees w s) :
    BaseWords w := ⟨(base_reads hs hw).2, (base_reads hs hw).1⟩

namespace Honestly

variable {α β : Type} {s : Builder} {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop}
  {pre : (Word → UInt64) → Prop}

theorem pure (hs : Allocated s) {a : α} (hb : B a s) (hp : ∀ w, Agrees w s → pre w → P w a) :
    Honestly s (Pure.pure a) B P pre :=
  ⟨a, s, rfl, hs, .refl s, hb, fun w hw h hpre => ⟨h, hp w hw hpre⟩⟩

theorem seq {f : Build α} {g : α → Build β} {C : β → Builder → Prop} {R : (Word → UInt64) → β → Prop}
    (hf : Honestly s f B P pre)
    (hg : ∀ a t, Allocated t → Keeps s t → B a t → Honestly t (g a) C R (fun w => pre w ∧ P w a)) :
    Honestly s (f >>= g) C R pre := by
  obtain ⟨a, t, ht, at', kt, hb, hh⟩ := hf
  obtain ⟨c, u, hu, au, ku, hc, hh'⟩ := hg a t at' kt hb
  refine ⟨c, u, by simp [StateT.run_bind, ht, hu], au, kt.trans ku, hc, fun w hw h hpre => ?_⟩
  obtain ⟨h', p⟩ := hh w (ku.agrees hw) h hpre
  exact hh' w hw h' ⟨hpre, p⟩

theorem imp {f : Build α} {B' : α → Builder → Prop} {P' : (Word → UInt64) → α → Prop}
    {pre' : (Word → UInt64) → Prop} (h : Honestly s f B P pre)
    (hpre : ∀ w, Agrees w s → pre' w → pre w)
    (hb : ∀ a t, Allocated t → Keeps s t → B a t → B' a t)
    (hp : ∀ w a, Agrees w s → pre' w → P w a → P' w a) : Honestly s f B' P' pre' := by
  obtain ⟨a, t, ht, at', kt, hb', hh⟩ := h
  refine ⟨a, t, ht, at', kt, hb a t at' kt hb', fun w hw h hq => ?_⟩
  have ws := kt.agrees hw
  obtain ⟨h', p⟩ := hh w hw h (hpre w ws hq)
  exact ⟨h', hp w a ws hq p⟩

theorem withRun {f : Build α} {Q : α → Prop} (h : Honestly s f B P pre)
    (q : ∀ x t, f.run s = some (x, t) → Q x) : Honestly s f (fun x t => B x t ∧ Q x) P pre := by
  obtain ⟨a, t, he, ha, kt, hb, hh⟩ := h
  exact ⟨a, t, he, ha, kt, ⟨hb, q a t he⟩, hh⟩

theorem ofReplay {f : Build α} (h : Replay s f B)
    (hp : ∀ a t w, Allocated t → B a t → Agrees w t → pre w → P w a) : Honestly s f B P pre := by
  obtain ⟨a, t, he, ht, e, hb⟩ := h
  exact ⟨a, t, he, ht, e.keeps, hb, fun w hw h hpre =>
    ⟨⟨e.raw w hw h.1, (e.copies w).mpr h.2⟩, hp a t w ht hb hw hpre⟩⟩

theorem ofChecked {f : Build α} (hc : Checked s f B P) (hr : Replay s f (fun _ _ => True)) :
    Honestly s f B P pre := by
  obtain ⟨a, t, he, ht, e, -⟩ := hr
  obtain ⟨-, -, hb, back⟩ := hc.check he
  refine ⟨a, t, he, ht, e.keeps, hb, fun w hw h _ => ?_⟩
  have hh : Holds w t := ⟨e.raw w hw h.1, (e.copies w).mpr h.2⟩
  exact ⟨hh, (back w (baseWords_of ht hw) hh).2⟩

theorem ofCheckedReplay {f : Build α} {Q : α → Builder → Prop} (hc : Checked s f B P)
    (hr : Replay s f Q) : Honestly s f (fun a t => B a t ∧ Q a t) P pre := by
  obtain ⟨a, t, he, ht, e, hq⟩ := hr
  obtain ⟨-, -, hb, back⟩ := hc.check he
  refine ⟨a, t, he, ht, e.keeps, ⟨hb, hq⟩, fun w hw h _ => ?_⟩
  have hh : Holds w t := ⟨e.raw w hw h.1, (e.copies w).mpr h.2⟩
  exact ⟨hh, (back w (baseWords_of ht hw) hh).2⟩

theorem assertEq (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (ok : ∃ w, eval w a = eval w b) (eq : ∀ w, Agrees w s → pre w → eval w a = eval w b) :
    Honestly s (a.assertEq b) (fun _ _ => True) (fun _ _ => True) pre := by
  have spec := assertEq_spec hs a b ha hb
  cases run : (a.assertEq b).run s with
  | none =>
    rw [run] at spec
    obtain ⟨w, hw⟩ := ok
    exact absurd hw (spec w)
  | some z =>
    obtain ⟨⟨⟩, t⟩ := z
    rw [run] at spec
    refine ⟨(), t, run, spec.allocated, ⟨spec.size, spec.values⟩, trivial, fun w hw h hpre => ⟨?_, trivial⟩⟩
    have raw := spec.raw_write w hw h.1
    exact ⟨raw, (spec.copies w (baseWords_of spec.allocated hw).oneExt raw).mpr
      ⟨h.2, eq w (Keeps.agrees ⟨spec.size, spec.values⟩ hw) hpre⟩⟩

end Honestly

namespace HonestWalk

variable {α β : Type} {s : Builder} {t : Transcript} {B : α → Builder → Prop}
  {P : (Word → UInt64) → α → Prop} {pre : (Word → UInt64) → Prop}

end HonestWalk

theorem add_run_offset {s t : Builder} {a b c : Val} (h : (a.add b).run s = some (c, t)) :
    c.offset = a.offset + b.offset ∧ (b.cells = none → c.cells = a.cells) := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases ac <;> cases bc <;> simp only [Val.add] at h
  · cases h; exact ⟨rfl, fun _ => rfl⟩
  · cases h; exact ⟨rfl, fun e => nomatch e⟩
  · cases h; exact ⟨rfl, fun _ => rfl⟩
  · split at h
    · cases h; exact ⟨rfl, fun e => nomatch e⟩
    · rw [StateT.run_bind] at h
      obtain ⟨⟨y, u⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ⟨rfl, fun e => nomatch e⟩

theorem scale_run_offset {s t : Builder} {x : Ext} {k l : E} {c : Val} (h : (Val.scale x k l).run s = some (c, t)) :
    c.offset = k * l := by
  unfold Val.scale at h
  split at h
  · cases h; simp_all [Val.constant]
  split at h
  · cases h; simp_all
  simp only [StateT.run_bind] at h
  obtain ⟨⟨y, u⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, v⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rfl

theorem mul_run_offset {s t : Builder} {a b c : Val} (h : (a.mul b).run s = some (c, t)) :
    c.offset = if a.cells.isSome ∧ b.cells.isSome then 0 else a.offset * b.offset := by
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases ac <;> cases bc
  · simp only [Val.mul] at h; cases h; simp [Val.constant]
  · simp only [Val.mul] at h; rw [scale_run_offset h]; simp [mul_comm]
  · simp only [Val.mul] at h; rw [scale_run_offset h]; simp
  · simp only [Val.mul, Option.isSome_some, and_self, ite_true] at h ⊢
    split at h
    · simp only [StateT.run_bind] at h
      obtain ⟨⟨y, u⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
    split at h
    · simp only [StateT.run_bind] at h
      obtain ⟨⟨y, u⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
    simp only [StateT.run_bind] at h
    obtain ⟨⟨y, u⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨⟨z, v⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
    obtain ⟨⟨z, v⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨z', v'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; rfl

theorem Replay.withRunFact {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} {Q : α → Prop}
    (h : Replay s f P) (q : ∀ x t, f.run s = some (x, t) → Q x) : Replay s f (fun x t => P x t ∧ Q x) := by
  obtain ⟨x, t, he, ht, e, hp⟩ := h
  exact ⟨x, t, he, ht, e, hp, q x t he⟩

theorem eval_zero {v : Val} (h : v.offset = 0) : eval (fun _ => 0) v = 0 := by
  obtain ⟨c, k⟩ := v
  subst h
  cases c
  · rfl
  · simp only [eval, Option.elim_some, add_zero]
    rfl

theorem gate_value {s : Builder} (hs : Allocated s) (a b c : Ext) (ha : Bounded a s) (hb : Bounded b s)
    (hc : Bounded c s) : Replay s (gate a b c) (fun d t => Bounded d t ∧
      ∀ w, Agrees w t → readExt w d = readExt w a * readExt w b + readExt w c) := by
  obtain ⟨d, t, he, ht, e, hd⟩ := gate_replay hs a b c ha hb hc
  refine ⟨d, t, he, ht, e, hd.1, fun w hw => ?_⟩
  have h := e.agrees hw
  rw [named_read hd hw, read_agrees h ha, read_agrees h hb, read_agrees h hc]

theorem constants_value {s : Builder} (hs : Allocated s) (k : E) :
    Replay s ((words k).mapM Word.constant) (fun d t => Bounded d t ∧ ∀ w, Agrees w t → readExt w d = k) :=
  (constants_replay (words k) hs).imp fun _ _ _ _ h => ⟨h.1, fun _ hw => named_read h hw⟩

theorem limbs_value {s : Builder} (hs : Allocated s) (v : Val) (hv : ValBound v s) :
    Replay s v.limbs (fun d t => Bounded d t ∧ ∀ w, Agrees w t → readExt w d = eval w v) := by
  obtain ⟨vc, k⟩ := v
  cases vc with
  | none => exact (constants_value hs k).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by simp [h.2 w hw, eval]⟩
  | some x =>
    have hx := hv x rfl
    by_cases eq : k = 0
    · simpa [Val.limbs, eq, eval] using Replay.pure (P := fun d t => Bounded d t ∧
        ∀ w, Agrees w t → readExt w d = readExt w x) hs ⟨hx, fun _ _ => rfl⟩
    · simp only [Val.limbs, ite_eq_right eq]
      refine (constants_value hs k).bind fun d t ht e hd => ?_
      refine (gate_value ht x oneExt d (hx.lift e) (base_bounds ht).1 hd.1).imp
        fun _ u hu e' h => ⟨h.1, fun w hw => ?_⟩
      rw [h.2 w hw, (baseWords_of hu hw).oneExt, mul_one, hd.2 w (e'.agrees hw)]
      rfl


theorem cells_value {d : Ext} {s : Builder} (hd : Bounded d s) (k : E) :
    ValBound ⟨some d, k⟩ s := by rintro _ ⟨⟩; exact hd

theorem add_value {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.add b) (fun c t => ValBound c t ∧ ∀ w, Agrees w t → eval w c = eval w a + eval w b) := by
  obtain ⟨a, k⟩ := a
  obtain ⟨b, l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs ⟨constant_bound _ _, fun _ _ => by simp [eval]⟩
  · exact Replay.pure hs ⟨cells_value (hb _ rfl) _, fun _ _ => by simp [eval]; ring⟩
  · exact Replay.pure hs ⟨cells_value (ha _ rfl) _, fun _ _ => by simp [eval]; ring⟩
  · rename_i a b
    by_cases eq : a = b
    · subst b
      simp only [Val.add, beq_self_eq_true, ite_true, pure_bind]
      exact Replay.pure hs ⟨constant_bound _ _, fun w _ => by
        simp only [eval, Option.elim_none, Option.elim_some]
        rw [show readExt w a + k + (readExt w a + l) = (readExt w a + readExt w a) + (k + l) by ring,
          CharTwo.add_self_eq_zero, zero_add]⟩
    · simp only [Val.add, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false]
      rw [← bind_pure_comp, bind_assoc]
      refine (gate_value hs a oneExt b (ha _ rfl) (base_bounds hs).1 (hb _ rfl)).bind fun d t ht e hd => ?_
      refine Replay.pure ht ⟨cells_value hd.1 _, fun w hw => ?_⟩
      simp only [eval, Option.elim_some, hd.2 w hw, (baseWords_of ht hw).oneExt]
      ring

theorem scale_value {s : Builder} (hs : Allocated s) {d : Ext} (hd : Bounded d s) (k l : E) :
    Replay s (Val.scale d k l) (fun c t => ValBound c t ∧ ∀ w, Agrees w t → eval w c = (readExt w d + k) * l) := by
  unfold Val.scale
  split
  · rename_i h
    exact Replay.pure hs ⟨constant_bound _ _, fun _ _ => by simp [eval, Val.constant, h]⟩
  split
  · rename_i h
    exact Replay.pure hs ⟨cells_value hd _, fun _ _ => by simp [eval, h]⟩
  refine (limbs_value hs _ (constant_bound l _)).bind fun a t ht e ha => ?_
  refine (gate_value ht d a zeroExt (hd.lift e) ha.1 (base_bounds ht).2).bind fun b u hu e' hb => ?_
  refine Replay.pure hu ⟨cells_value hb.1 _, fun w hw => ?_⟩
  simp only [eval, Option.elim_some, hb.2 w hw, ha.2 w (e'.agrees hw), (baseWords_of hu hw).zeroExt]
  simp only [Val.constant, Option.elim_none]
  ring

theorem from_gate_value {s : Builder} (hs : Allocated s) {a b c : Ext}
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    Replay s (do return Val.fromLimbs (← gate a b c)) (fun v t => ValBound v t ∧
      ∀ w, Agrees w t → eval w v = readExt w a * readExt w b + readExt w c) := by
  refine (gate_value hs a b c ha hb hc).bind fun d t ht _ hd => ?_
  exact Replay.pure ht ⟨cells_value hd.1 _, fun w hw => by simp [eval, Val.fromLimbs, hd.2 w hw]⟩

theorem mul_value {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.mul b) (fun c t => ValBound c t ∧ ∀ w, Agrees w t → eval w c = eval w a * eval w b) := by
  obtain ⟨a, k⟩ := a
  obtain ⟨b, l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs ⟨constant_bound _ _, fun _ _ => by simp [eval, Val.constant]⟩
  · exact (scale_value hs (hb _ rfl) _ _).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by
      rw [h.2 w hw]; simp [eval]; ring⟩
  · exact (scale_value hs (ha _ rfl) _ _).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by
      rw [h.2 w hw]; simp [eval]⟩
  · rename_i a b
    have ax := ha a rfl
    have bx := hb b rfl
    simp only [Val.mul]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 1 := by simpa using h
      exact (from_gate_value hs ax bx ax).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by
        rw [h.2 w hw]; simp [eval]; ring⟩
    split
    · rename_i _ h
      obtain ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 := by simpa using h
      exact (from_gate_value hs ax bx bx).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by
        rw [h.2 w hw]; simp [eval]; ring⟩
    refine (limbs_value hs _ ha).bind fun x t ht e hx => ?_
    split
    · rename_i _ _ h
      subst h
      exact (from_gate_value ht hx.1 (bx.lift e) hx.1).imp fun _ _ _ e' h => ⟨h.1, fun w hw => by
        rw [h.2 w hw, hx.2 w (e'.agrees hw)]; simp [eval]; ring⟩
    refine (limbs_value ht _ (hb.lift e)).bind fun y u hu e' hy => ?_
    exact (from_gate_value hu (hx.1.lift e') hy.1 (base_bounds hu).2).imp fun _ _ _ e'' h => ⟨h.1, fun w hw => by
      rw [h.2 w hw, hx.2 w (e'.agrees (e''.agrees hw)), hy.2 w (e''.agrees hw),
        (baseWords_of hu (e''.agrees hw)).zeroExt, add_zero]⟩


theorem forall₂_map {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => f a = g b) l₁ l₂ → l₁.map f = l₂.map g
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, List.map_cons, h, forall₂_map t]

theorem booleans_honest {s : Builder} (hs : Allocated s) (bs : List Bool) {pre : (Word → UInt64) → Prop} :
    Honestly s (booleans bs)
      (fun r t => ∃ ids : List Word, r = ids.map Val.ofWord ∧ ids.length = bs.length ∧
        (∀ i ∈ ids, i < t.values.size) ∧ ∀ w, Agrees w t → ids.map w = bs.map fun b => if b then 1 else 0)
      (fun _ _ => True) pre := by
  obtain ⟨ids, t, run, names, chk⟩ := booleans_spec hs bs
  have hv (w : Word → UInt64) (hw : Agrees w t) : ids.map w = bs.map fun b => if b then 1 else 0 :=
    (forall₂_map (names.imp fun _ _ h => (h.2 w hw).symm)).symm
  refine ⟨_, t, run, chk.allocated, ⟨chk.size, chk.values⟩,
    ⟨ids, rfl, names.length_eq.symm, fun i hi => ?_, hv⟩, fun w hw h _ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    exact (names.get (names.length_eq ▸ hj) hj).1
  · have raw := chk.forward w hw h.1
    refine ⟨⟨raw, (chk.copies w (base_reads chk.allocated hw) raw).mpr ⟨h.2, fun i hi => ?_⟩⟩, trivial⟩
    obtain ⟨b, hb, hbi⟩ : ∃ b ∈ bs, (if b then (1 : UInt64) else 0) = w i := by
      have := List.mem_map_of_mem (f := w) hi
      rw [hv w hw] at this
      obtain ⟨b, hb, e⟩ := List.mem_map.mp this
      exact ⟨b, hb, e⟩
    rw [← hbi]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem Bounded.map_hints {n : Nat} {d : Vector Word n} {s : Builder} (h : Bounded d s)
    {w : Word → UInt64} (hw : Agrees w s) : d.map (hints s) = d.map w := by
  ext i hi
  simp only [Vector.getElem_map]
  exact (hw _ (h _ (by simp))).symm

theorem Honestly.loop {α β : Type} {s : Builder} {pre : (Word → UInt64) → Prop} (xs : List α) (init : β)
    (body : α → β → Build (ForInStep β)) (B : List α → β → Builder → Prop)
    (P : (Word → UInt64) → List α → β → Prop) (hs : Allocated s) (h0 : B [] init s)
    (p0 : ∀ w, Agrees w s → pre w → P w [] init)
    (step : ∀ done x rest b q, xs = done ++ x :: rest → Allocated q → Keeps s q → B done b q →
      Honestly q (body x b) (fun r q' => ∃ b', r = .yield b' ∧ B (done ++ [x]) b' q')
        (fun w r => ∃ b', r = .yield b' ∧ P w (done ++ [x]) b') (fun w => pre w ∧ P w done b)) :
    Honestly s (forIn xs init body) (B xs) (P · xs) pre := by
  suffices h : ∀ (ys done : List α) (b : β) (q : Builder), xs = done ++ ys → Allocated q →
      Keeps s q → B done b q →
      Honestly q (forIn ys b body) (B xs) (P · xs) (fun w => pre w ∧ P w done b) by
    exact (h xs [] init s rfl hs (.refl s) h0).imp (fun w hw hpre => ⟨hpre, p0 w hw hpre⟩)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  intro ys
  induction ys with
  | nil =>
    intro done b q hxs hq _ hb
    simp only [List.append_nil] at hxs
    subst hxs
    exact Honestly.pure hq (B := B xs) (P := fun w c => P w xs c)
      (pre := fun w => pre w ∧ P w xs b) hb (fun _ _ h => h.2)
  | cons x ys ih =>
    intro done b q hxs hq kq hb
    rw [List.forIn_cons]
    refine (step done x ys b q hxs hq kq hb).seq fun r c hc kc ⟨b', hr, hb'⟩ => ?_
    subst hr
    exact (ih (done ++ [x]) b' c (by simp [hxs]) hc (kq.trans kc) hb').imp
      (fun w _ ⟨⟨hpre, _⟩, b'', e, hp⟩ => by cases e; exact ⟨hpre, hp⟩)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

private def scalar (n : Nat) := Val.constant (ofK (K.ofBits (2 ^ n)))
private def triple (l : List Word) := Val.fromLimbs #v[l.getD 0 0, l.getD 1 0, l.getD 2 0]
/-- The three limbs of a word as three adjacent bits of one lane. -/
private def collapse (x : E) : K := x.c0 + x.c1 * K.ofBits (2 ^ 1) + x.c2 * K.ofBits (2 ^ 2)

private def accumulate (start : Nat) (acc : Val) (group : List Val × Nat) : Build Val := do
  let ws ← group.1.mapM low
  acc.add (← (triple ws).mul (scalar (start + 3 * group.2)))

private def unpack (acc : Val) : Build Val := do
  let ws ← acc.limbs
  let lo ← (Val.ofWord ws[0]).add (← (Val.ofWord ws[1]).mul (scalar 1))
  lo.add (← (Val.ofWord ws[2]).mul (scalar 2))

private theorem pack_form (vs : List Val) (n : Nat) (fits : n + vs.length ≤ 64) :
    pack vs n = ((groupsOfThree vs).zipIdx.foldlM (accumulate n) (.constant 0) >>= unpack) := by
  simp only [pack, guard, ite_eq_left fits, pure_bind]
  congr 1
  have loop := List.forIn_yield_eq_foldlM (m := Build) (l := (groupsOfThree vs).zipIdx)
    (fun pair acc => accumulate n acc pair) (fun _ _ x => x) (Val.constant 0)
  simp only [id_map'] at loop
  rw [← loop]
  congr 1
  funext ⟨group, t⟩ acc
  simp only [accumulate, triple, scalar, ← bind_pure_comp, bind_assoc]
  rfl

private theorem triple_bound {s : Builder} (hs : Allocated s) (l : List Word)
    (hl : ∀ i ∈ l, i < s.values.size) : ValBound (triple l) s := by
  have k (j : Nat) : l.getD j 0 < s.values.size := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => exact Nat.lt_trans Nat.zero_lt_one hs.base
    | some i => exact hl i (List.mem_of_getElem? h)
  rintro _ ⟨⟩ i hi
  simp at hi
  rcases hi with rfl | rfl | rfl <;> apply k

private theorem triple_eq (w : Word → UInt64) (zero : w 0 = 0) (l : List Word) :
    eval w (triple l) = three (l.map fun i => K.ofLane (w i)) := by
  have z : (⟨w 0⟩ : K) = 0 := by rw [zero]; rfl
  simp [eval, triple, Val.fromLimbs, readExt, three, ← z, List.getD_eq_getElem?_getD]

private theorem collapse_group (w : Word → UInt64) (x : E) (g : List Val) (k : K) (short : g.length ≤ 3) :
    collapse (x + three (g.map fun a => (eval w a).c0) * ofK k) = collapse x + packedLimbs w g 0 * k := by
  have one : K.ofBits 1 = 1 := rfl
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, g⟩⟩⟩⟩ <;>
    simp [collapse, three, packedLimbs, one, E.mul_def, LeanPcs.Common.ofK_def] at short ⊢ <;> ring

private theorem shift (w : Word → UInt64) (g : List Val) (j m : Nat) (fits : j + m + g.length ≤ 64) :
    packedLimbs w g j * K.ofBits (2 ^ m) = packedLimbs w g (j + m) := by
  induction g generalizing j with
  | nil => simp [packedLimbs]
  | cons v g ih =>
    rw [List.length_cons] at fits
    rw [packedLimbs, packedLimbs, add_mul, mul_assoc, ofBits_two_pow_mul (by omega), ih (j + 1) (by omega),
      Nat.add_right_comm]

private theorem lows_value {s : Builder} (hs : Allocated s) (g : List Val) (hg : ∀ a ∈ g, ValBound a s) :
    Replay s (g.mapM low) (fun ws t => (∀ i ∈ ws, i < t.values.size) ∧
      ∀ w, Agrees w t → ws.map (fun i => K.ofLane (w i)) = g.map fun a => (eval w a).c0) := by
  induction g generalizing s with
  | nil => exact Replay.pure hs ⟨by simp, by simp⟩
  | cons a g ih =>
    rw [List.mapM_cons]
    simp only [List.forall_mem_cons] at hg
    have first : Replay s (low a) (fun i t => i < t.values.size ∧
        ∀ w, Agrees w t → K.ofLane (w i) = (eval w a).c0) :=
      (limbs_value hs a hg.1).bind fun d t ht _ hd =>
        Replay.pure ht ⟨hd.1 _ (by simp), fun w hw => congrArg E.c0 (hd.2 w hw)⟩
    refine first.bind fun i t ht e hi => (ih ht fun b hb => (hg.2 b hb).lift e).bind
      fun ws r hr e' h => Replay.pure hr ⟨?_, fun w hw => ?_⟩
    · simpa using ⟨Nat.lt_of_lt_of_le hi.1 e'.size, h.1⟩
    · simp [hi.2 w (e'.agrees hw), h.2 w hw]

private theorem accumulate_value {s : Builder} (hs : Allocated s) {acc : Val} (ha : ValBound acc s) (n t : Nat)
    (g : List Val) (hg : ∀ a ∈ g, ValBound a s) (short : g.length ≤ 3) (fits : n + 3 * t + g.length ≤ 64) :
    Replay s (accumulate n acc (g, t)) (fun v r => ValBound v r ∧
      ∀ w, Agrees w r → collapse (eval w v) = collapse (eval w acc) + packedLimbs w g (n + 3 * t)) := by
  refine (lows_value hs g hg).bind fun ws r hr e h => ?_
  refine (mul_value hr (triple ws) (scalar _) (triple_bound hr ws h.1) (constant_bound _ _)).bind
    fun m u hu e' hm => ?_
  refine (add_value hu acc m ((ha.lift e).lift e') hm.1).imp fun v q _ e'' hv => ⟨hv.1, fun w hw => ?_⟩
  have hw' := e''.agrees hw
  rw [hv.2 w hw, hm.2 w hw', triple_eq w (base_reads hu hw').1, h.2 w (e'.agrees hw'), scalar, eval_constant,
    collapse_group w _ g _ short, shift w g 0 _ (by simpa using fits), Nat.zero_add]

private theorem fold_value (n : Nat) : ∀ (vs : List Val) (t : Nat) {s : Builder} {acc : Val}, Allocated s →
    ValBound acc s → (∀ a ∈ vs, ValBound a s) → n + 3 * t + vs.length ≤ 64 →
    Replay s (((groupsOfThree vs).zipIdx t).foldlM (accumulate n) acc) (fun v r => ValBound v r ∧
      ∀ w, Agrees w r → collapse (eval w v) = collapse (eval w acc) + packedLimbs w vs (n + 3 * t))
  | [], _, _, _, hs, ha, _, _ => Replay.pure hs ⟨ha, fun _ _ => (add_zero _).symm⟩
  | [_], t, _, _, hs, ha, hb, fits | [_, _], t, _, _, hs, ha, hb, fits =>
    (accumulate_value hs ha n t _ hb (by simp) fits).bind fun _ _ hr _ h => Replay.pure hr h
  | a :: b :: c :: rest, t, _, _, hs, ha, hb, fits => by
    simp only [List.length_cons] at fits
    refine (accumulate_value hs ha n t [a, b, c] (fun x hx => hb x (List.mem_append_left rest hx)) (by simp)
      (by simp; omega)).bind fun v r hr e h => ?_
    refine (fold_value n rest (t + 1) hr h.1 (fun x hx => (hb x (List.mem_append_right [a, b, c] hx)).lift e)
      (by omega)).imp fun u q _ e' h' => ⟨h'.1, fun w hw => ?_⟩
    rw [h'.2 w hw, h.2 w (e'.agrees hw), show n + 3 * (t + 1) = n + 3 * t + 1 + 1 + 1 by omega]
    simp only [packedLimbs, add_zero, add_assoc]

private theorem unpack_value {s : Builder} (hs : Allocated s) {acc : Val} (ha : ValBound acc s) :
    Replay s (unpack acc) (fun v t => ValBound v t ∧
      ∀ w, Agrees w t → eval w v = ofK (collapse (eval w acc))) := by
  refine (limbs_value hs acc ha).bind fun d t ht e hd => ?_
  have word (i : Fin 3) : ValBound (.ofWord d[i]) t := triple_bound ht [d[i]] (by simpa using hd.1 _ (by simp))
  refine (mul_value ht _ (scalar 1) (word 1) (constant_bound _ _)).bind fun x u hu e1 hx => ?_
  refine (add_value hu _ x ((word 0).lift e1) hx.1).bind fun lo r hr e2 hlo => ?_
  refine (mul_value hr _ (scalar 2) (((word 2).lift e1).lift e2) (constant_bound _ _)).bind
    fun y q hq e3 hy => ?_
  refine (add_value hq lo y (hlo.1.lift e3) hy.1).imp fun v p _ e4 hv => ⟨hv.1, fun w hw => ?_⟩
  have w3 := e4.agrees hw
  have w0 := e1.agrees (e2.agrees (e3.agrees w3))
  have read (i : Word) : eval w (.ofWord i) = ofK (K.ofLane (w i)) := triple_eq w (base_reads ht w0).1 [i]
  rw [hv.2 w hw, hy.2 w w3, hlo.2 w (e3.agrees w3), hx.2 w (e2.agrees (e3.agrees w3)), ← hd.2 w w0, read, read,
    read, scalar, scalar, eval_constant, eval_constant, ← LeanPcs.Field.ofK_mul, ← LeanPcs.Field.ofK_mul,
    ← LeanPcs.Field.ofK_add, ← LeanPcs.Field.ofK_add]
  rfl

/-- The packed value holds for each assignment that agrees with the end builder. -/
theorem pack_value {s : Builder} (hs : Allocated s) (vs : List Val) (n : Nat) (fits : n + vs.length ≤ 64)
    (hb : ∀ a ∈ vs, ValBound a s) :
    Replay s (pack vs n) (fun v t => ValBound v t ∧ ∀ w, Agrees w t → eval w v = ofK (packedLimbs w vs n)) := by
  rw [pack_form vs n fits]
  refine (fold_value n vs 0 hs (constant_bound 0 s) hb (by simpa using fits)).bind fun acc t ht _ h => ?_
  refine (unpack_value ht h.1).imp fun v u _ e hv => ⟨hv.1, fun w hw => ?_⟩
  rw [hv.2 w hw, h.2 w (e.agrees hw)]
  simp [collapse]

end VerifierCircuit.Proof
