module

public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.MerkleHonestSteps
public import VerifierCircuit.Proof.SwitchChecked
import Batteries.Control.Lemmas
import LeanPcs.Field

/-! # Honest steps of the placements

A step of the placements is `Honestly` when it succeeds for any hints and, under a condition `pre` on the values of
its start, each assignment that agrees with its end and satisfies its start satisfies its end. `Honestly.stateSeq`,
`Honestly.liftSeq`, `Honestly.stateLoop`, `Honestly.stateMapM` and `Honestly.stateFold` chain the steps of a
`StateT Placements Build` program. The hints of a number read as its bits (`hints_honestly`), an assertion succeeds
where its sides are not two different constants (`assertEq_honestly`), and the check of a candidate bit holds where the
selector or the bit reads zero (`candidateBit_honestly`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

namespace Honestly

variable {α β γ : Type} {s : Builder} {pre : (Word → UInt64) → Prop}

/-- A step of the placements, then the rest at its value and its placements. -/
theorem stateSeq {P : Placements} {f : StateT Placements Build α} {g : α → StateT Placements Build β}
    {B : α × Placements → Builder → Prop} {R : (Word → UInt64) → α × Placements → Prop}
    {C : β × Placements → Builder → Prop} {S : (Word → UInt64) → β × Placements → Prop}
    (hf : Honestly s (f.run P) B R pre)
    (hg : ∀ r t, Allocated t → Keeps s t → B r t → Honestly t ((g r.1).run r.2) C S (fun w => pre w ∧ R w r)) :
    Honestly s ((f >>= g).run P) C S pre := by
  rw [StateT.run_bind]
  exact hf.seq hg

/-- A lifted build step, then the rest at its value. -/
theorem liftSeq {P : Placements} {f : Build α} {g : α → StateT Placements Build β} {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → Prop} {C : β × Placements → Builder → Prop}
    {S : (Word → UInt64) → β × Placements → Prop} (hf : Honestly s f B R pre)
    (hg : ∀ a t, Allocated t → Keeps s t → B a t → Honestly t ((g a).run P) C S (fun w => pre w ∧ R w a)) :
    Honestly s ((liftM f >>= g).run P) C S pre := by
  rw [StateT.run_bind, run_liftM, bind_assoc]
  simp only [pure_bind]
  exact hf.seq hg

/-- A lifted build step keeps the placements. -/
theorem lifted {f : Build α} {B : α → Builder → Prop} {R : (Word → UInt64) → α → Prop} (P : Placements)
    (h : Honestly s f B R pre) :
    Honestly s ((liftM f : StateT Placements Build α).run P) (fun r t => r.2 = P ∧ B r.1 t) (fun w r => R w r.1)
      pre := by
  rw [run_liftM]
  exact h.seq fun a t ht _ hb => Honestly.pure ht ⟨rfl, hb⟩ fun _ _ h => h.2

/-- A loop of steps of the placements keeps an invariant of the processed prefix. -/
theorem stateLoop (xs : List α) {P : Placements} (body : α → PUnit → StateT Placements Build (ForInStep PUnit))
    (J : List α → Placements → Builder → Prop) (hs : Allocated s) (h0 : J [] P s)
    (step : ∀ done x rest Q q, xs = done ++ x :: rest → Allocated q → Keeps s q → J done Q q →
      Honestly q ((body x PUnit.unit).run Q) (fun r q' => r.1 = .yield PUnit.unit ∧ J (done ++ [x]) r.2 q')
        (fun _ _ => True) pre) :
    Honestly s ((forIn xs PUnit.unit body).run P) (fun r t => J xs r.2 t) (fun _ _ => True) pre := by
  suffices h : ∀ (ys done : List α) (Q : Placements) (q : Builder), xs = done ++ ys → Allocated q → Keeps s q →
      J done Q q → Honestly q ((forIn ys PUnit.unit body).run Q) (fun r t => J xs r.2 t) (fun _ _ => True) pre from
    h xs [] P s rfl hs (.refl s) h0
  intro ys
  induction ys with
  | nil =>
    intro done Q q hxs hq _ hJ
    rw [List.append_nil] at hxs
    subst hxs
    exact Honestly.pure hq hJ fun _ _ _ => trivial
  | cons x ys ih =>
    intro done Q q hxs hq kq hJ
    rw [List.forIn_cons, StateT.run_bind]
    refine (step done x ys Q q hxs hq kq hJ).seq fun r c hc kc ⟨hr, hJ'⟩ => ?_
    obtain ⟨u, Q'⟩ := r
    simp only at hr
    subst hr
    exact (ih (done ++ [x]) Q' c (by simp [hxs]) hc (kq.trans kc) hJ').imp (fun _ _ h => h.1)
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h

/-- `mapM` of steps of the placements keeps an invariant `J` of the placements and bounds each output by `B`. -/
theorem stateMapM (f : α → StateT Placements Build γ) (xs : List α) {P : Placements}
    (J : Placements → Builder → Prop) (B : α → γ → Builder → Prop)
    (grow : ∀ {x y t u}, B x y t → Keeps t u → B x y u) (hs : Allocated s) (h0 : J P s)
    (step : ∀ x ∈ xs, ∀ Q t, Allocated t → Keeps s t → J Q t →
      Honestly t ((f x).run Q) (fun r u => J r.2 u ∧ B x r.1 u) (fun _ _ => True) pre) :
    Honestly s ((xs.mapM f).run P) (fun r t => J r.2 t ∧ List.Forall₂ (fun x y => B x y t) xs r.1)
      (fun _ _ => True) pre := by
  induction xs generalizing s P with
  | nil => exact Honestly.pure hs ⟨h0, .nil⟩ fun _ _ _ => trivial
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine stateSeq (step x List.mem_cons_self P s hs (.refl s) h0) fun r t ht kt ⟨hJ, hb⟩ => ?_
    refine stateSeq ((ih ht hJ fun x' hx' Q u hu ku hQ => step x' (List.mem_cons_of_mem _ hx') Q u hu (kt.trans ku)
      hQ).imp (fun _ _ h => h.1) (fun _ _ _ _ h => h) fun _ _ _ _ h => h) fun r' u hu ku ⟨hJ', hbs⟩ => ?_
    exact Honestly.pure hu ⟨hJ', .cons (grow hb ku) hbs⟩ fun _ _ _ => trivial

/-- `mapM` of steps of the placements keeps an invariant `J` of the processed inputs, their outputs, the placements and
the builder. -/
theorem stateMapMWith (f : α → StateT Placements Build γ) (xs : List α) {P : Placements}
    (J : List α → List γ → Placements → Builder → Prop) (hs : Allocated s) (h0 : J [] [] P s)
    (step : ∀ done x rest outs Q t, xs = done ++ x :: rest → Allocated t → Keeps s t → J done outs Q t →
      Honestly t ((f x).run Q) (fun r u => J (done ++ [x]) (outs ++ [r.1]) r.2 u) (fun _ _ => True) pre) :
    Honestly s ((xs.mapM f).run P) (fun r t => J xs r.1 r.2 t) (fun _ _ => True) pre := by
  suffices h : ∀ (ys done : List α) (outs : List γ) (Q : Placements) (t : Builder), xs = done ++ ys →
      Allocated t → Keeps s t → J done outs Q t →
      Honestly t ((ys.mapM f).run Q) (fun r u => J xs (outs ++ r.1) r.2 u) (fun _ _ => True) pre from
    h xs [] [] P s rfl hs (.refl s) h0
  intro ys
  induction ys with
  | nil =>
    intro done outs Q t hxs ht _ hJ
    rw [List.append_nil] at hxs
    subst hxs
    exact Honestly.pure ht (by simpa using hJ) fun _ _ _ => trivial
  | cons x ys ih =>
    intro done outs Q t hxs ht kt hJ
    rw [List.mapM_cons]
    refine stateSeq (step done x ys outs Q t hxs ht kt hJ) fun r u hu ku hJ' => ?_
    refine stateSeq ((ih (done ++ [x]) (outs ++ [r.1]) r.2 u (by simp [hxs]) hu (kt.trans ku) hJ').imp
      (fun _ _ h => h.1) (fun _ _ _ _ h => h) fun _ _ _ _ h => h) fun r' v hv _ hJ'' => ?_
    exact Honestly.pure hv (by simpa using hJ'') fun _ _ _ => trivial

/-- `mapM` of build steps bounds each output by `B` and reads it by `R`. -/
theorem mapM (f : α → Build γ) (xs : List α) (B : α → γ → Builder → Prop) (R : (Word → UInt64) → α → γ → Prop)
    (grow : ∀ {x y t u}, B x y t → Keeps t u → B x y u) (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → Keeps s t → Honestly t (f x) (B x) (fun w y => R w x y) pre) :
    Honestly s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys)
      (fun w ys => List.Forall₂ (R w) xs ys) pre := by
  induction xs generalizing s with
  | nil => exact Honestly.pure hs .nil fun _ _ _ => .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x List.mem_cons_self s hs (.refl s)).seq fun y t ht kt hb => ?_
    refine ((ih ht fun x' hx' u hu ku => step x' (List.mem_cons_of_mem _ hx') u hu (kt.trans ku)).imp
      (fun _ _ h => h.1) (fun _ _ _ _ h => h) fun _ _ _ _ h => h).seq fun ys u hu ku hbs => ?_
    exact Honestly.pure hu (.cons (grow hb ku) hbs) fun _ _ h => .cons h.1.2 h.2

/-- A step that records nothing. -/
theorem ofQuiet {f : Build α} {a : α} {B : α → Builder → Prop} {R : (Word → UInt64) → α → Prop} (hs : Allocated s)
    (run : f.run s = some (a, s)) (hb : B a s) (hr : ∀ w, Agrees w s → pre w → R w a) : Honestly s f B R pre :=
  ⟨a, s, run, hs, .refl s, hb, fun w hw h hpre => ⟨h, hr w hw hpre⟩⟩

/-- A first step of the placements that records nothing, then the rest at its value and its placements. -/
theorem stateQuiet {P P' : Placements} {f : StateT Placements Build α} {g : α → StateT Placements Build β} {a : α}
    {C : β × Placements → Builder → Prop} {S : (Word → UInt64) → β × Placements → Prop}
    (quiet : (f.run P).run s = some ((a, P'), s)) (h : Honestly s ((g a).run P') C S pre) :
    Honestly s ((f >>= g).run P) C S pre := by
  have run : ((f >>= g).run P).run s = ((g a).run P').run s := by
    rw [StateT.run_bind]
    change ((f.run P).run s).bind _ = _
    rw [quiet]
    rfl
  unfold Honestly at h ⊢
  rwa [run]

/-- `foldlM` of steps that keep the placements, with an invariant and a reading of the processed prefix. -/
theorem stateFold (xs : List α) {P : Placements} (init : γ) (body : γ → α → StateT Placements Build γ)
    (B : List α → γ → Builder → Prop) (R : (Word → UInt64) → List α → γ → Prop) (hs : Allocated s)
    (h0 : B [] init s) (r0 : ∀ w, Agrees w s → pre w → R w [] init)
    (step : ∀ done x rest b q, xs = done ++ x :: rest → Allocated q → Keeps s q → B done b q →
      Honestly q ((body b x).run P) (fun r q' => r.2 = P ∧ B (done ++ [x]) r.1 q')
        (fun w r => R w (done ++ [x]) r.1) (fun w => pre w ∧ R w done b)) :
    Honestly s ((xs.foldlM body init).run P) (fun r t => r.2 = P ∧ B xs r.1 t) (fun w r => R w xs r.1) pre := by
  suffices h : ∀ (ys done : List α) (b : γ) (q : Builder), xs = done ++ ys → Allocated q → Keeps s q →
      B done b q → Honestly q ((ys.foldlM body b).run P) (fun r t => r.2 = P ∧ B xs r.1 t) (fun w r => R w xs r.1)
        (fun w => pre w ∧ R w done b) from
    (h xs [] init s rfl hs (.refl s) h0).imp (fun w hw hpre => ⟨hpre, r0 w hw hpre⟩) (fun _ _ _ _ h => h)
      fun _ _ _ _ h => h
  intro ys
  induction ys with
  | nil =>
    intro done b q hxs hq _ hb
    rw [List.append_nil] at hxs
    subst hxs
    exact Honestly.pure hq ⟨rfl, hb⟩ fun _ _ h => h.2
  | cons x ys ih =>
    intro done b q hxs hq kq hb
    rw [List.foldlM_cons, StateT.run_bind]
    refine (step done x ys b q hxs hq kq hb).seq fun r c hc kc ⟨hr, hb'⟩ => ?_
    obtain ⟨b', Q'⟩ := r
    simp only at hr
    subst hr
    exact (ih (done ++ [x]) b' c (by simp [hxs]) hc (kq.trans kc) hb').imp (fun _ _ h => ⟨h.1.1, h.2⟩)
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h

/-- A read of the placements, then the rest at them. -/
theorem stateGet {P : Placements} {g : Placements → StateT Placements Build β} {C : β × Placements → Builder → Prop}
    {S : (Word → UInt64) → β × Placements → Prop} (h : Honestly s ((g P).run P) C S pre) :
    Honestly s ((MonadState.get >>= g).run P) C S pre :=
  h

/-- A lookup that finds its value, then the rest at it. -/
theorem stateOption {P : Placements} {o : Option α} {a : α} (e : o = some a) {g : α → StateT Placements Build β}
    {C : β × Placements → Builder → Prop} {S : (Word → UInt64) → β × Placements → Prop}
    (h : Honestly s ((g a).run P) C S pre) : Honestly s ((liftM o >>= g).run P) C S pre := by
  subst e
  exact h

/-- Reading the value of a cell records nothing. -/
theorem value (hs : Allocated s) (v : Val) : Honestly s v.value (fun _ _ => True) (fun _ _ => True) pre :=
  ⟨_, s, rfl, hs, .refl s, trivial, fun _ _ h _ => ⟨h, trivial⟩⟩

end Honestly

/-- At a number that fits, `hints` records boolean cells from `start` on and zeros below, which read as the bits of
the number. -/
theorem hints_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} (value start stop : Nat)
    (fits : value < 2 ^ stop) (aligned : value % 2 ^ start = 0) :
    Honestly s (Universal.hints value start stop)
      (fun bits t => ListBound bits t ∧ ∃ ids : List Word,
        bits = List.replicate start (.constant 0) ++ ids.map Val.ofWord ∧ ids.length = stop - start)
      (fun w bits => bits.map (eval w) = natBits value (start + (stop - start))) pre := by
  unfold Universal.hints
  simp only [fits, aligned, and_self, guard_true, pure_bind]
  refine (booleans_honest hs _).seq fun bits t ht _ ⟨ids, hbits, hlen, hids, hv⟩ => ?_
  subst hbits
  refine Honestly.pure ht ⟨fun v hv => ?_, ids, rfl, by simpa using hlen⟩ fun w hw _ => ?_
  · rcases List.mem_append.mp hv with hv | hv
    · obtain rfl := List.eq_of_mem_replicate hv
      exact constant_bound 0 t
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound ht (hids i hi)
  have reads : (ids.map Val.ofWord).map (eval w) =
      ((List.range' start (stop - start)).map value.testBit).map fun c => if c then (1 : E) else 0 := by
    have e := congrArg (List.map fun u : UInt64 => ofK ⟨u⟩) (hv w hw)
    rw [List.map_map, List.map_map] at e
    rw [List.map_map]
    refine (List.map_congr_left fun i _ => ?_).trans (e.trans (List.map_congr_left fun c _ => ?_))
    · simp only [Function.comp_apply, ofWord_eval w (base_reads ht hw).1]
    · cases c
      · exact LeanVM.Parameters.ofK_zero
      · exact LeanVM.Parameters.ofK_one
  rw [List.map_append, reads, natBits, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.ext_getElem (by simp) fun k h₁ _ => ?_
    have below : value.testBit k = false := by
      rw [List.length_map, List.length_replicate] at h₁
      have := Nat.testBit_mod_two_pow value start k
      rw [aligned, Nat.zero_testBit] at this
      simpa [h₁] using this.symm
    simp [below]
  · simp [List.range'_eq_map_range, Function.comp_def]

/-- An assertion whose sides are not two different constants succeeds, and it holds where its sides read equal. -/
theorem assertEq_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {a b : Val}
    (ha : ValBound a s) (hb : ValBound b s) (ok : a.offset = b.offset ∨ a.cells.isSome ∨ b.cells.isSome)
    (eq : ∀ w, Agrees w s → pre w → eval w a = eval w b) :
    Honestly s (a.assertEq b) (fun _ _ => True) (fun _ _ => True) pre := by
  obtain ⟨d, run⟩ : ∃ d, (a.assertEq b).run s = some ((), d) := by
    obtain ⟨ac, k⟩ := a
    obtain ⟨bc, l⟩ := b
    cases bc with
    | some y => obtain ⟨d, re, _⟩ := assertEq_cells hs ha (hb y rfl) l; exact ⟨d, re⟩
    | none =>
      cases ac with
      | some x =>
        obtain ⟨d, re, _⟩ := assertEq_cells hs hb (ha x rfl) k
        exact ⟨d, by simpa only [Val.assertEq, add_comm l k] using re⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, or_self, or_false] at ok
        subst ok
        have zero : k + k = 0 := neg_add_cancel k
        exact ⟨s, by simp [Val.assertEq, zero]⟩
  have spec := assertEq_spec hs a b ha hb
  rw [run] at spec
  refine ⟨(), d, run, spec.allocated, ⟨spec.size, spec.values⟩, trivial, fun w hw h hpre => ⟨?_, trivial⟩⟩
  have raw := spec.raw_write w hw h.1
  exact ⟨raw, (spec.copies w (baseWords_of spec.allocated hw).oneExt raw).mpr
    ⟨h.2, eq w (Keeps.agrees ⟨spec.size, spec.values⟩ hw) hpre⟩⟩

/-- The check of a candidate bit succeeds at any selector, and it holds where the selector or the bit reads zero. -/
theorem candidateBit_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {sel : Val} {i : Word}
    (hsel : ValBound sel s) (hi : i < s.values.size)
    (eq : ∀ w, Agrees w s → pre w → eval w sel * eval w (Val.ofWord i) = 0) :
    Honestly s (assertEqIf sel (Val.ofWord i) (.constant 0)) (fun _ _ => True) (fun _ _ => True) pre := by
  have hb := ofWord_bound hs hi
  unfold assertEqIf
  split
  · rename_i one
    refine assertEq_honestly hs hb (constant_bound 0 s) (.inr (.inl rfl)) fun w hw hpre => ?_
    have e := eq w hw hpre
    rw [one, eval_constant, one_mul] at e
    rw [e, eval_constant]
  split
  · exact Honestly.pure hs trivial fun _ _ _ => trivial
  refine ((Honestly.ofChecked (pre := pre) (add_checked hs hb (constant_bound 0 s)) ((add_replay hs _ _ hb
    (constant_bound 0 s)).imp fun _ _ _ _ _ => trivial)).withRun fun _ _ h => add_run_offset h).seq
    fun d t ht kt ⟨hd, od, cd⟩ => ?_
  have cells : d.cells = some #v[i, 0, 0] := cd rfl
  have other (z : E) : d ≠ .constant z := fun e => by simp [e, Val.constant] at cells
  simp only [ne_eq, other, not_false_eq_true, ite_true, guard_true, pure_bind]
  refine (Honestly.value ht d).seq fun _ u hu ku _ => ?_
  have hsu := valBound_grow hsel (kt.size.trans ku.size)
  have hdu := valBound_grow hd ku.size
  refine ((Honestly.ofChecked (mul_checked hu hsu hdu) ((mul_replay hu sel d hsu hdu).imp
    fun _ _ _ _ _ => trivial)).withRun fun _ _ h => mul_run_offset h).seq fun m r hr kr ⟨hm, om⟩ => ?_
  have m0 : m.offset = 0 := by
    rw [om, od]
    split <;> simp [Val.ofWord, Val.fromLimbs, Val.constant]
  refine Honestly.assertEq hr hm (constant_bound 0 r) ⟨fun _ => 0, by rw [eval_zero m0, eval_constant]⟩
    fun w hw ⟨⟨⟨hpre, e₁⟩, _⟩, e₂⟩ => ?_
  rw [e₂, e₁, eval_constant, add_zero]
  exact eq w ((kt.trans (ku.trans kr)).agrees hw) hpre

/-- At a constant power `x^e` with `e` below `2^stop`, `exponentBits` records nothing and gives the constant bits. -/
theorem exponentBits_constant {e : Nat} (start stop : Nat) (fits : e < 2 ^ stop) (s : Builder) :
    (exponentBits (.constant (gpow e)) e start stop).run s =
      some ((List.range stop).map fun k => .constant (if e.testBit k then 1 else 0), s) := by
  simp [exponentBits, Val.value, Val.assigned, Val.constant, fits]

/-- The test whether each power of a list is a constant reads the builder only, and it is the test of the cells. -/
theorem allConstant_run {δ : Type} (f : δ → Block) (xs : List δ) (P : Placements) (s : Builder) :
    ((xs.allM (m := StateT Placements Build) fun x => do
        let value ← liftM (f x).power.value
        pure (decide ((f x).power = Val.constant value))).run P).run s =
      some ((xs.all fun x => (f x).power.cells.isNone, P), s) := by
  induction xs with
  | nil => rw [List.allM_nil]; rfl
  | cons x xs ih =>
    rw [List.allM_cons, run_quiet_bind (a := decide ((f x).power.cells.isNone)) ?_]
    · cases e : (f x).power.cells
      · simpa [e] using ih
      · simp [e]
    · obtain ⟨c, k⟩ := (f x).power
      cases c <;> simp [Val.value, Val.assigned, Val.constant]
