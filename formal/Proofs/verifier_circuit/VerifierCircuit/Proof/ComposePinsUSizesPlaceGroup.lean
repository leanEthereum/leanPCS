module

public import VerifierCircuit.Proof.ComposePinsUSizesInput
public import VerifierCircuit.Proof.ComposePinsUSizesState
public import VerifierCircuit.Proof.ComposePinsUSizesRow
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the group of a run of blocks

The steps of the placements run on a state over the recorder (`SSteps`). Before the checks of its places, the group of
a run keeps each alone word alone. The left side of the check of a block in a run of several blocks is a new alone gate
output, since the carry selects between a power with cells and an older one. In a run of one block it is the power of
the first candidate, a new alone gate output or the constant 1, and then the power of the block is alone or a constant.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {σ α β : Type} {old : List Word} {s₀ s : Builder} {p : σ} {R : Builder → α → σ → Prop}

/-- A failure satisfies each end property. -/
theorem SSteps.failure : SSteps old s₀ s p (failure : StateT σ Build α) R := by
  intro _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run

/-- A lifted action keeps a property `J` of the state. -/
theorem SSteps.keep {f : Build α} {J : σ → Prop} {Q : Builder → α → Prop} (hp : J p) (h : BSteps old s₀ s f Q) :
    SSteps old s₀ s p (StateT.lift f) fun t x q => J q ∧ Q t x :=
  SSteps.lift (BSteps.mono h fun _ _ hx => ⟨hp,hx⟩)

/-- A lookup keeps the builder and a property `J` of the state. -/
theorem SSteps.lookup {x : Option α} {J : σ → Prop} (hp : J p) :
    SSteps old s₀ s p (StateT.lift (StateT.lift x : Build α)) fun t a q => J q ∧ x = some a ∧ t = s :=
  SSteps.option fun _ e => ⟨hp,e,rfl⟩

/-- A step whose frame holds for each frame of an older start keeps each alone word alone. -/
theorem SSteps.alone {f : StateT σ Build α} (le : s₀.parent.size ≤ s.parent.size)
    (h : ∀ (old : List Word) (s₀ : Builder), s₀.parent.size ≤ s.parent.size → SSteps old s₀ s p f R) :
    SSteps old s₀ s p f fun t x q => Reach [] s t ∧ R t x q :=
  fun x t run r => let ⟨r',le',hx⟩ := h old s₀ le x t run r
    ⟨r',le',(h [] s (Nat.le_refl _) x t run (Reach.refl r.state)).1,hx⟩

/-- A map of a list by state steps relates each input to its output and keeps an invariant. -/
theorem SSteps.forall₂ {xs : List α} {f : α → StateT σ Build β} {Q : α → β → Prop} (P : Builder → σ → Prop)
    (h0 : P s p) (step : ∀ u x p', x ∈ xs → s.parent.size ≤ u.parent.size → P u p' →
      SSteps old s₀ u p' (f x) fun t y p'' => Q x y ∧ P t p'') :
    SSteps old s₀ s p (xs.mapM f) fun t ys p' => List.Forall₂ Q xs ys ∧ P t p' := by
  induction xs generalizing s p with
  | nil => exact SSteps.pure ⟨.nil,h0⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine SSteps.bind (step s x p (by simp) (Nat.le_refl _) h0) fun u y p' le ⟨hy,hp⟩ => ?_
    exact SSteps.bind (ih hp fun u' x' p'' m le' h => step u' x' p'' (by simp [m]) (Nat.le_trans le le') h)
      fun _ ys _ _ ⟨hys,hp'⟩ => SSteps.pure ⟨.cons hy hys,hp'⟩

/-- A map of a list of one element gives one output. -/
theorem SSteps.single {a : α} {f : α → StateT σ Build β} {Q : Builder → β → σ → Prop}
    (h : SSteps old s₀ s p (f a) Q) : SSteps old s₀ s p ([a].mapM f) fun t ys q => ∃ y, ys = [y] ∧ Q t y q := by
  rw [List.mapM_cons,List.mapM_nil]
  exact SSteps.bind h fun _ y _ _ hy => SSteps.bind (SSteps.pure (R := fun t ys q => ys = [] ∧ Q t y q) ⟨rfl,hy⟩)
    fun _ _ _ _ ⟨e,hy'⟩ => SSteps.pure ⟨y,by rw [e],hy'⟩

end

section
variable {α : Type} {old : List Word} {s₀ s : Builder} {R : Builder → α → Prop}

/-- A step that keeps each alone word alone keeps the reach in each frame. -/
theorem BSteps.reach {f : Build α} (h : ∀ x t, f.run s = some (x,t) → PinState s → Reach [] s t ∧ R t x) :
    BSteps old s₀ s f R := by
  intro x t run r
  obtain ⟨r',hx⟩ := h x t run r.state
  exact ⟨r.trans (r'.weaken fun _ m => absurd m List.not_mem_nil),r'.size,hx⟩

end

/-- A hint bit or a zero. -/
def Bit (s : Builder) (b : Val) : Prop := b = .constant 0 ∨ ∃ w, b = Val.ofWord w ∧ w < s.parent.size

/-- The factor `1 + b (x^(2^k) + 1)` of a zero is the constant 1, and that of a hint bit is a new alone gate output. -/
private theorem factor_run {bit m f : Val} {k : Nat} {s u t : Builder} (hb : Bit s bit)
    (hm : (bit.mul (.constant (LeanVM.Protocol.Verifier.gpow (2 ^ k) + 1))).run s = some (m,u))
    (ha : ((Val.constant 1).add m).run u = some (f,t)) (st : PinState s) :
    Quiet s t ∧ (bit = .constant 0 ∧ f = .constant 1 ∨ GateOut s.parent.size t f) := by
  have q1 := Val.mul_quiet _ _ hm st.size
  have q2 := Val.add_quiet _ _ ha (q1.values st.size)
  refine ⟨q1.trans q2,?_⟩
  rcases hb with rfl | ⟨w,rfl,-⟩
  · rcases mul_none_left hm rfl with ⟨_,rfl,rfl⟩ | ⟨_,h,_⟩
    · obtain ⟨rfl,-⟩ := add_none_left ha rfl
      exact .inl ⟨rfl,by simp [Val.constant]⟩
    · cases h
  · rcases mul_none_right hm rfl with ⟨h,_⟩ | ⟨x,hx,hs⟩
    · cases h
    rcases scale_run hs with ⟨h,_⟩ | ⟨h,_⟩ | ⟨u',r,d,hr,hd,rfl⟩
    · exact absurd (CharTwo.add_eq_zero.mp h) (gpow_two_pow_ne_one k)
    · exact absurd (add_eq_right.mp h) (gpow_ne_zero _)
    · obtain ⟨rfl,rfl⟩ := add_none_left ha rfl
      exact .inr (GateOut.gate (Val.limbs_quiet _ hr st.size) st hd rfl)

/-- A product of the constant 1 and new alone gate outputs is the constant 1 or a new alone gate output. -/
private theorem mul_ones {n : Nat} {a b v : Val} {s t : Builder} (run : (a.mul b).run s = some (v,t))
    (st : PinState s) (le : n ≤ s.parent.size) (ha : a = .constant 1 ∨ GateOut n s a)
    (hb : b = .constant 1 ∨ GateOut n s b) :
    Quiet s t ∧ (v = .constant 1 ∨ GateOut n t v) ∧ (GateOut n s a ∨ GateOut n s b → GateOut n t v) := by
  have q := Val.mul_quiet _ _ run st.size
  refine ⟨q,?_⟩
  rcases ha with rfl | ga <;> rcases hb with rfl | gb
  · rcases mul_none_left run rfl with ⟨_,rfl,rfl⟩ | ⟨_,h,_⟩
    · exact ⟨.inl (by simp [Val.constant]),fun h => by
        rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h⟩
    · cases h
  · obtain ⟨d,hd,_⟩ := id gb
    rcases mul_none_left run rfl with ⟨h,_⟩ | ⟨y,hy,hs⟩
    · rw [hd] at h; cases h
    obtain ⟨rfl,rfl⟩ := scale_one hs
    exact ⟨.inr (gb.cells hy.symm),fun _ => gb.cells hy.symm⟩
  · obtain ⟨d,hd,_⟩ := id ga
    rcases mul_none_right run rfl with ⟨h,_⟩ | ⟨x,hx,hs⟩
    · rw [hd] at h; cases h
    obtain ⟨rfl,rfl⟩ := scale_one hs
    exact ⟨.inr (ga.cells hx.symm),fun _ => ga.cells hx.symm⟩
  · obtain ⟨d,hd,_⟩ := id ga
    obtain ⟨d',hd',_⟩ := id gb
    have g := (mul_gate run st hd hd').mono le
    exact ⟨.inr g,fun _ => g⟩

private theorem powers_fold {n : Nat} : ∀ {xs : List (Val × Nat)} {acc v : Val} {s t : Builder},
    (∀ x ∈ xs, Bit s x.1) → n ≤ s.parent.size → (acc = .constant 1 ∨ GateOut n s acc) →
    (xs.foldlM (fun (power : Val) (x : Val × Nat) => do
      power.mul (← (Val.constant 1).add (← x.1.mul (.constant (LeanVM.Protocol.Verifier.gpow (2 ^ x.2) + 1)))))
          acc).run s =
      some (v,t) → PinState s →
    Quiet s t ∧ (v = .constant 1 ∨ GateOut n t v) ∧ (GateOut n s acc ∨ (∃ x ∈ xs, x.1 ≠ .constant 0) → GateOut n t v)
  | [], _, _, _, _, _, _, ha, hrun, _ => by
    cases hrun; exact ⟨Quiet.refl _,ha,fun h => h.elim id fun ⟨_,m,_⟩ => absurd m List.not_mem_nil⟩
  | ⟨bit,k⟩ :: rest, acc, v, s, t, hb, le, ha, hrun, st => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨a,u,h1,h2⟩ := build_bind hrun
    obtain ⟨m,u1,hm,k1⟩ := build_bind h1
    obtain ⟨f,u2,hf,hmul⟩ := build_bind k1
    obtain ⟨qf,of⟩ := factor_run (hb _ (by simp)) hm hf st
    obtain ⟨qm,oa,ga⟩ := mul_ones hmul (qf.state st) (Nat.le_trans le qf.size)
      (ha.imp_right fun g => g.quiet qf) (of.imp (·.2) fun g => g.mono le)
    have qa := qf.trans qm
    obtain ⟨qr,ov,gv⟩ := powers_fold (fun x m => (hb x (.tail _ m)).elim .inl fun ⟨w,e,lt⟩ =>
      .inr ⟨w,e,Nat.lt_of_lt_of_le lt qa.size⟩) (Nat.le_trans le qa.size) oa h2 (qa.state st)
    refine ⟨qa.trans qr,ov,fun h => ?_⟩
    rcases h with g | ⟨x,mx,nx⟩
    · exact gv (.inl (ga (.inl (g.quiet qf))))
    rcases List.mem_cons.mp mx with rfl | mx
    · exact gv (.inl (ga (.inr ((of.resolve_left fun h => nx h.1).mono le))))
    · exact gv (.inr ⟨x,mx,nx⟩)

/-- The power of hint bits and zeros is the constant 1 where each is zero, else a new alone gate output. -/
theorem powerOf_run {bits : List Val} {v : Val} {s t : Builder} (hb : ∀ b ∈ bits, Bit s b)
    (run : (powerOf bits).run s = some (v,t)) (st : PinState s) :
    Quiet s t ∧ (v = .constant 1 ∨ GateOut s.parent.size t v) ∧
      ((∃ b ∈ bits, b ≠ .constant 0) → GateOut s.parent.size t v) := by
  unfold powerOf at run
  obtain ⟨q,ov,gv⟩ := powers_fold (fun x m => hb _ (List.fst_mem_of_mem_zipIdx m)) (Nat.le_refl _) (.inl rfl) run st
  refine ⟨q,ov,fun ⟨b,m,nb⟩ => gv (.inr ?_)⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨(bits[i],i),List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]),nb⟩

section
variable {old : List Word} {s₀ s : Builder} {J : Placements → Prop} {q : Placements}

/-- A candidate of a group keeps the reach. Its bits are zeros below `start`, then new words up to `stop`. -/
private theorem candidate_steps (value start stop width : Nat) (ks : List Nat) (above : List Val)
    (le : s₀.parent.size ≤ s.parent.size) (hq : J q) :
    SSteps old s₀ s q (do
      let bits ← liftM (hints value start stop)
      forIn ks PUnit.unit fun k _ => do
        let a ← liftM above[k - width]?
        let a ← liftM ((Val.constant 1).add a)
        let b ← liftM bits[k]?
        liftM (assertEqIf a b (Val.constant 0))
        pure (ForInStep.yield PUnit.unit)
      pure bits : StateT Placements Build (List Val))
      fun t bits q' => J q' ∧ value < 2 ^ stop ∧ ∃ hs, bits = List.replicate start (.constant 0) ++ hs ∧
        hs.length = stop - start ∧ ∀ h ∈ hs, ∃ w, h = Val.ofWord w ∧ s.parent.size ≤ w ∧ w < t.parent.size := by
  refine SSteps.bind (SSteps.keep hq (BSteps.reach fun _ _ run st => let h := hints_run run st; ⟨h.1,h.2⟩))
    fun u bits q' su ⟨hq',lt,hs,e,len,words⟩ => ?_
  refine SSteps.bind (SSteps.loop (R := fun _ _ q => J q) hq' fun v k _ q'' _ uv hq'' => ?_)
    fun t _ q₃ vt hq₃ => SSteps.pure ⟨hq₃,lt,hs,e,len,fun h m => let ⟨w,hw,lo,hi⟩ := words h m;
      ⟨w,hw,lo,Nat.lt_of_lt_of_le hi vt⟩⟩
  refine SSteps.bind (SSteps.lookup hq'') fun _ a _ _ ⟨hq₁,_,e₁⟩ => ?_
  subst e₁
  refine SSteps.bind (SSteps.keep hq₁ (BSteps.runs (R := fun _ _ => True) (Val.add_quiet _ _)
    fun _ _ _ _ _ => trivial)) fun v' sel _ vv ⟨hq₂,_⟩ => ?_
  refine SSteps.bind (SSteps.lookup hq₂) fun _ b _ _ ⟨hq₃,hb,e₃⟩ => ?_
  subst e₃
  refine SSteps.bind (SSteps.keep (Q := fun _ _ => True) hq₃ (assertEqIf_bsteps (fun one x t run r => ?_)
    fun _ _ => trivial)) fun _ _ _ _ ⟨hq₄,_⟩ => SSteps.pure hq₄
  have mb : b ∈ bits := List.mem_of_getElem? hb
  rw [e] at mb
  rcases List.mem_append.mp mb with z | m
  · rw [List.eq_of_mem_replicate z] at run
    exact zero_check rfl (Marked.constant 0) x t run r
  · obtain ⟨w,rfl,lo,hi⟩ := words b m
    exact zero_check rfl (ofWord_late r.state (Nat.le_trans le lo) (Nat.lt_of_lt_of_le hi (by omega))).2 x t run r

/-- The window weight `prod (1 + w (step + 1))` of window bits with cells is the constant 1 or has cells. -/
private theorem within_steps (window steps : List Val) (hw : ∀ w ∈ window, w.cells ≠ none) (hq : J q) :
    SSteps old s₀ s q (List.foldlM (fun within (x : Val × Val) => do
      let a ← liftM (x.2.add (Val.constant 1))
      let b ← liftM (x.1.mul a)
      let c ← liftM ((Val.constant 1).add b)
      liftM (within.mul c)) (Val.constant 1) (window.zip steps) : StateT Placements Build Val)
      fun _ v q' => J q' ∧ OneOr v := by
  refine SSteps.fold ⟨hq,.inl rfl⟩ fun u within x q' m _ ⟨hq',hwithin⟩ => ?_
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (hw x.1 (List.of_mem_zip m).1)
  have product (a b : Val) (u' t : Builder) (run : (x.1.mul a).run u' = some (b,t)) (st : PinState u') :
      b = .constant 0 ∨ b.cells ≠ none := by
    cases ha : a.cells with
    | some z => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := mul_run run hy ha st.size; exact .inr (by simp [Val.fromLimbs])
    | none =>
      rcases mul_none_right run ha with ⟨h,_⟩ | ⟨_,_,hs⟩
      · rw [hy] at h; cases h
      rcases scale_run hs with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩
      · exact .inl rfl
      · exact .inr (by simp)
      · exact .inr (by simp)
  have factor (b c : Val) (u' t : Builder) (run : ((Val.constant 1).add b).run u' = some (c,t))
      (hb : b = .constant 0 ∨ b.cells ≠ none) : OneOr c := by
    obtain ⟨rfl,-⟩ := add_none_left run rfl
    rcases hb with rfl | hb
    · left; simp [Val.constant]
    · exact .inr hb
  refine SSteps.bind (SSteps.keep hq' (BSteps.runs (R := fun _ _ => True) (Val.add_quiet _ _)
    fun _ _ _ _ _ => trivial)) fun _ a _ _ ⟨hq₁,_⟩ => ?_
  refine SSteps.bind (SSteps.keep hq₁ (BSteps.runs (Val.mul_quiet _ _) fun b t run st _ => product a b _ t run st))
    fun _ b _ _ ⟨hq₂,_,hb⟩ => ?_
  refine SSteps.bind (SSteps.keep hq₂ (BSteps.runs (Val.add_quiet _ _) fun c t run _ _ => factor b c _ t run hb))
    fun _ c _ _ ⟨hq₃,_,hc⟩ => ?_
  exact SSteps.keep hq₃ (BSteps.mono (BSteps.runs (Val.mul_quiet _ _) fun v _ run st _ =>
    (mul_cells_or_one run st hwithin hc).1) fun _ _ h => h.2)

end

/-- A selection by a carry with cells between a power with cells and an older power is a new alone gate output. -/
private theorem carry_mux {s t : Builder} {carry hP lP m : Val} (run : (mux carry hP lP).run s = some (m,t))
    (st : PinState s) (hc : carry.cells ≠ none) (hh : ∃ x, hP.cells = some x ∧ ∀ y, lP.cells = some y → y ≠ x)
    (hl : ∀ y, lP.cells = some y → ∀ i : Fin 3, y[i] = 0 ∨ y[i] < s.parent.size) : GateOut s.parent.size t m := by
  have one : carry ≠ .constant 1 := fun e => hc (by rw [e]; rfl)
  have zero : carry ≠ .constant 0 := fun e => hc (by rw [e]; rfl)
  unfold mux at run
  simp only [one,zero,↓reduceIte] at run
  obtain ⟨d,u1,h1,k1⟩ := build_bind run
  obtain ⟨p,u2,h2,h3⟩ := build_bind k1
  obtain ⟨x,hx,ne⟩ := hh
  have q1 := Val.add_quiet _ _ h1 st.size
  have hd : d.cells ≠ none := by
    cases hlc : lP.cells with
    | none => obtain ⟨rfl,-⟩ := add_none_right h1 hlc; simp [hx]
    | some y =>
      rcases add_run h1 hx hlc with ⟨e,_⟩ | ⟨_,d',_,h⟩
      · exact absurd e.symm (ne y hlc)
      · rw [h]; simp
  obtain ⟨dc,hdc⟩ := Option.ne_none_iff_exists'.mp hd
  obtain ⟨cc,hcc⟩ := Option.ne_none_iff_exists'.mp hc
  have q2 := Val.mul_quiet _ _ h2 (q1.values st.size)
  exact add_gate h3 ((q1.trans q2).state st) ((mul_gate h2 (q1.state st) hcc hdc).mono q1.size)
    fun z hz i => (hl z hz i).elim (fun e => e ▸ Nat.lt_trans Nat.zero_lt_one st.base) id

private theorem lhs_gate {n : Nat} {s t : Builder} {m w v : Val} (run : (m.mul w).run s = some (v,t))
    (st : PinState s) (hm : GateOut n s m) (hw : OneOr w) : GateOut n t v := by
  obtain ⟨d,hd,_⟩ := id hm
  rcases hw with rfl | hw
  · rcases mul_none_right run rfl with ⟨h,_⟩ | ⟨x,hx,hs⟩
    · rw [hd] at h; cases h
    obtain ⟨rfl,rfl⟩ := scale_one hs
    exact hm.cells hx.symm
  · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hw
    exact (mul_gate run st hd hy).mono hm.le_size

private theorem mul_one_run {s t : Builder} {a v : Val} (run : (a.mul (.constant 1)).run s = some (v,t)) :
    v = a ∧ t = s := by
  obtain ⟨c,k⟩ := a
  cases c with
  | none =>
    rcases mul_none_right run rfl with ⟨_,rfl,rfl⟩ | ⟨_,h,_⟩
    · simp [Val.constant]
    · cases h
  | some x =>
    rcases mul_none_right run rfl with ⟨h,_⟩ | ⟨x',hx,hs⟩
    · cases h
    · cases hx; exact scale_one hs

private theorem GateOut.reach {n : Nat} {s t : Builder} {v : Val} (h : GateOut n s v) (r : Reach [] s t) :
    GateOut n t v :=
  let ⟨d,hd,al,lo,nw⟩ := h; ⟨d,hd,fun i => (al i).imp_right fun ⟨a,e⟩ => ⟨r.alone _ a List.not_mem_nil,e⟩,lo,nw⟩

section
variable {old : List Word} {s₀ s : Builder} {J : Placements → Prop} {q : Placements}

/-- A grouped place. -/
def Grouped (place : Place) : Prop := ∃ g k w c, place = .grouped g k w c

/-- The check of the place of a block keeps the reach. Its left side is a new alone gate output, or the constant 1
against a constant or alone power. -/
private theorem block_steps {width carried g position : Nat} {source : Source} {steps : List Val} {hP lP : Val}
    {block : Block} (le : s₀.parent.size ≤ s.parent.size) (hq : J q)
    (power : Marked (Fenced old s₀.parent.size) s block.power)
    (sides : carried = 1 ∧ (∃ x, hP.cells = some x ∧ ∀ y, lP.cells = some y → y ≠ x) ∧
      (∀ y, lP.cells = some y → ∀ i : Fin 3, y[i] = 0 ∨ y[i] < s.parent.size) ∨
      width = 0 ∧ carried = 0 ∧ (GateOut s₀.parent.size s lP ∨
        lP = .constant 1 ∧ (block.power.cells = none ∨ AloneVal s block.power))) :
    SSteps old s₀ s q (do
      let bits ← liftM (hints position 0 (width + carried))
      let within ← List.foldlM (fun within (x : Val × Val) => do
        let a ← liftM (x.2.add (Val.constant 1))
        let b ← liftM (x.1.mul a)
        let c ← liftM ((Val.constant 1).add b)
        liftM (within.mul c)) (Val.constant 1) ((List.take width bits).zip steps)
      let m ← liftM (mux (bits.getD width (Val.constant 0)) hP lP)
      let lhs ← liftM (m.mul within)
      liftM (lhs.assertEq block.power)
      pure (Place.grouped g source (List.take width bits) (bits.getD width (Val.constant 0))) :
        StateT Placements Build Place)
      fun _ place q' => Grouped place ∧ J q' := by
  refine SSteps.bind (SSteps.keep hq (BSteps.reach (R := fun t bits => Reach [] s t ∧ ∃ hs,
      bits = List.replicate 0 (.constant 0) ++ hs ∧ hs.length = width + carried - 0 ∧
      ∀ h ∈ hs, ∃ w, h = Val.ofWord w ∧ s.parent.size ≤ w ∧ w < t.parent.size)
    fun _ _ run st => let h := hints_run run st; ⟨h.1,h.1,h.2.2⟩))
    fun u bits q' su ⟨hq',reach,hs,e,len,words⟩ => ?_
  simp only [List.replicate_zero,List.nil_append,Nat.sub_zero] at e len
  subst e
  have finish {v : Builder} {q'' : Placements} (t' : J q'') {lhs : Val}
      (safe : PinState v → AloneVal v lhs ∨ AloneVal v block.power ∨ lhs.cells = none ∧ block.power.cells = none)
      (fenced : PinState v → Marked (Fenced old s₀.parent.size) v lhs) (sv : s.parent.size ≤ v.parent.size) :
      SSteps old s₀ v q'' (do
        liftM (lhs.assertEq block.power)
        pure (Place.grouped g source (List.take width bits) (bits.getD width (Val.constant 0))) :
          StateT Placements Build Place) fun _ place q' => Grouped place ∧ J q' :=
    SSteps.bind (SSteps.keep (Q := fun _ _ => True) t' fun x t run r =>
      assert_fenced (safe r.state) (fenced r.state) (power.fenced_grow sv) x t run r)
      fun _ _ _ _ ⟨h,_⟩ => SSteps.pure ⟨⟨_,_,_,_,rfl⟩,h⟩
  rcases sides with ⟨rfl,hh,hl⟩ | ⟨rfl,rfl,single⟩
  · have hc : (bits.getD width (Val.constant 0)).cells ≠ none := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
      obtain ⟨w,hw,-⟩ := words _ (List.getElem_mem _)
      rw [hw]; simp [Val.ofWord,Val.fromLimbs]
    refine SSteps.bind (within_steps _ steps (fun w m => by
      obtain ⟨w',rfl,-⟩ := words w (List.mem_of_mem_take m); simp [Val.ofWord,Val.fromLimbs]) hq')
      fun u1 within q1 su1 ⟨hq1,hw⟩ => ?_
    refine SSteps.bind (SSteps.keep hq1 (BSteps.runs (mux_quiet _ _ _) fun m t run st _ =>
      carry_mux run st hc hh fun z hz i => (hl z hz i).imp_right fun h => Nat.lt_of_lt_of_le h (by omega)))
      fun u2 m q2 su2 ⟨hq2,_,hm⟩ => ?_
    refine SSteps.bind (SSteps.keep hq2 (BSteps.runs (Val.mul_quiet _ _) fun v t run st _ => lhs_gate run st hm hw))
      fun u3 lhs q3 su3 ⟨hq3,_,hlhs⟩ => ?_
    exact finish hq3 (fun _ => .inl hlhs.alone) (hlhs.fenced (by omega)) (by omega)
  · obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    refine SSteps.bind (SSteps.fold (R := fun t v q => J q ∧ Reach [] s t ∧ v = .constant 1) ⟨hq',reach,rfl⟩
      fun _ _ x _ m => by simp at m) fun u1 within q1 su1 ⟨hq1,r1,ew⟩ => ?_
    subst ew
    refine SSteps.bind (SSteps.keep hq1 (BSteps.runs (R := fun _ m => m = lP) (mux_quiet _ _ _)
      fun m t run _ _ => ?_)) fun u2 m q2 su2 ⟨hq2,q12,em⟩ => ?_
    · simp only [List.getD_nil,mux_zero] at run
      cases run; rfl
    subst em
    refine SSteps.bind (SSteps.keep hq2 (BSteps.runs (Val.mul_quiet _ _) fun v t run _ _ => (mul_one_run run).1))
      fun u3 lhs q3 su3 ⟨hq3,q23,el⟩ => ?_
    subst el
    have r3 := (r1.trans (Reach.of_quiet q12 r1.state)).trans (Reach.of_quiet q23 (q12.state r1.state))
    rcases single with g | ⟨rfl,power⟩
    · exact finish hq3 (fun _ => .inl (g.reach r3).alone) ((g.reach r3).fenced (Nat.le_refl _)) (by omega)
    · refine finish hq3 (fun _ => power.elim (fun none => .inr (.inr ⟨rfl,none⟩))
        fun al => .inr (.inl (AloneVal.reach al r3))) (fun _ => Marked.constant 1) (by omega)

/-- A hint bit stays a hint bit in a larger builder. -/
theorem Bit.grow {s t : Builder} {b : Val} (h : Bit s b) (le : s.parent.size ≤ t.parent.size) : Bit t b :=
  h.imp_right fun ⟨w,e,lt⟩ => ⟨w,e,Nat.lt_of_lt_of_le lt le⟩

private theorem powerOf_steps {bits : List Val} (hb : ∀ b ∈ bits, Bit s b) :
    BSteps old s₀ s (powerOf bits) fun t v => Quiet s t ∧ (v = .constant 1 ∨ GateOut s.parent.size t v) ∧
      ((∃ b ∈ bits, b ≠ .constant 0) → GateOut s.parent.size t v) :=
  BSteps.reach fun _ _ run st => let h := powerOf_run hb run st; ⟨Reach.of_quiet h.1 st,h⟩

/-- The limbs of the constant 1 or of a new alone gate output are word 0 or allocated. -/
private theorem limbs_below {n : Nat} {t : Builder} {v : Val} (h : v = .constant 1 ∨ GateOut n t v) :
    ∀ y, v.cells = some y → ∀ i : Fin 3, y[i] = 0 ∨ y[i] < t.parent.size := by
  rcases h with rfl | ⟨d,hd,al,_⟩
  · intro y hy; cases hy
  · intro y hy i
    rw [hd] at hy; cases hy
    exact (al i).imp_right fun ⟨a,_⟩ => a.bound

/-- The steps of a group after its candidates keep the reach and return grouped places. -/
private theorem tail_steps {cube width carried offset : Nat} {source : Source} {step : Val} {run : List Block}
    {low high : List Val} (le : s₀.parent.size ≤ s.parent.size) (hq : J q)
    (hJ : ∀ q' (gs : Vector (List Group) 3), J q' → J { q' with groups := gs })
    (lowBits : ∀ b ∈ low, Bit s b) (highBits : ∀ b ∈ high, Bit s b)
    (powers : ∀ b ∈ run, Marked (Fenced old s₀.parent.size) s b.power)
    (case : carried = 1 ∧ (∃ b ∈ high, b ≠ .constant 0) ∨ width = 0 ∧ carried = 0 ∧ high = [] ∧
      ∃ b, run = [b] ∧ ((∀ v ∈ low, v = .constant 0) → b.power.cells = none ∨ AloneVal s b.power)) :
    SSteps old s₀ s q (do
      let lowPower ← liftM (powerOf low)
      let highPower ← liftM (powerOf high)
      let steps ← List.foldlM (fun (x : List Val × Val) (_ : Nat) => do
        let d ← liftM (x.2.mul x.2)
        pure (x.1 ++ [x.2], d)) ([], step) (List.range width)
      let p ← get
      let groups ← liftM p.groups[cube]?
      let places ← (run.zip (List.range' offset run.length)).mapM fun x => do
        let bits ← liftM (hints x.2 0 (width + carried))
        let within ← List.foldlM (fun within (x : Val × Val) => do
          let a ← liftM (x.2.add (Val.constant 1))
          let b ← liftM (x.1.mul a)
          let c ← liftM ((Val.constant 1).add b)
          liftM (within.mul c)) (Val.constant 1) ((List.take width bits).zip steps.1)
        let m ← liftM (mux (bits.getD width (Val.constant 0)) highPower lowPower)
        let lhs ← liftM (m.mul within)
        liftM (lhs.assertEq x.1.power)
        pure (Place.grouped groups.length source (List.take width bits) (bits.getD width (Val.constant 0)))
      modify fun placements =>
        { placements with groups := placements.groups.setIfInBounds cube (groups ++ [⟨source,width,#v[low,high]⟩]) }
      pure places : StateT Placements Build (List Place))
      fun _ places q' => J q' ∧ List.Forall₂ (fun _ => Grouped) (run.zip (List.range' offset run.length)) places := by
  refine SSteps.bind (SSteps.keep hq (powerOf_steps lowBits)) fun u1 lP q1 su1 ⟨hq1,ql,ol,gl⟩ => ?_
  refine SSteps.bind (SSteps.keep hq1 (BSteps.with (R' := fun _ hP => (∃ b ∈ high, b ≠ .constant 0) →
      ∃ x, hP.cells = some x ∧ ∀ y, lP.cells = some y → y ≠ x)
    (powerOf_steps fun b m => (highBits b m).grow su1) fun hP t run st => ?_))
    fun u2 hP q2 su2 ⟨hq2,⟨qh,oh,gh⟩,apart⟩ => ?_
  · intro nz
    obtain ⟨x,hx,al,lo,_⟩ := (powerOf_run (fun b m => (highBits b m).grow su1) run st).2.2 nz
    refine ⟨x,hx,fun y hy e => ?_⟩
    subst e
    rcases limbs_below ol y hy 0 with z | lt
    · have := st.base; have e : y[0] = 0 := z; word_omega
    · have e : y[0] < u1.parent.size := lt; word_omega
  refine SSteps.bind (SSteps.fold (R := fun t _ q => J q ∧ Quiet u2 t) ⟨hq2,Quiet.refl _⟩
    fun _ _ _ q' _ _ ⟨hq',qx⟩ => SSteps.bind (SSteps.keep hq' (BSteps.runs (R := fun _ _ => True)
      (Val.mul_quiet _ _) fun _ _ _ _ _ => trivial)) fun _ _ q'' _ ⟨hq'',qd,_⟩ => SSteps.pure ⟨hq'',qx.trans qd⟩)
    fun u3 steps q3 su3 ⟨hq3,q23⟩ => ?_
  refine SSteps.get (SSteps.bind (SSteps.lookup hq3) fun u4 groups q4 su4 ⟨hq4,_,e4⟩ => ?_)
  subst e4
  have finish (places : List Place) (u : Builder) (q' : Placements) (hq' : J q')
      (h : List.Forall₂ (fun _ => Grouped) (run.zip (List.range' offset run.length)) places) :
      SSteps old s₀ u q' (do
        modify fun placements =>
          { placements with groups := placements.groups.setIfInBounds cube (groups ++ [⟨source,width,#v[low,high]⟩]) }
        pure places : StateT Placements Build (List Place))
        fun _ places q' => J q' ∧ List.Forall₂ (fun _ => Grouped) (run.zip (List.range' offset run.length)) places :=
    SSteps.bind (SSteps.modify (Q := fun _ _ q => J q) (hJ _ _ hq')) fun _ _ _ _ h' => SSteps.pure ⟨h',h⟩
  rcases case with ⟨rfl,nz⟩ | ⟨rfl,rfl,rfl,b,rfl,single⟩
  · obtain ⟨x,hx,ne⟩ := apart nz
    refine SSteps.bind (SSteps.forall₂ (Q := fun _ => Grouped) (fun _ q => J q) hq4
      fun u ⟨block,position⟩ q' m le' hq' => block_steps (by omega) hq'
        ((powers block (List.of_mem_zip m).1).fenced_grow (by omega))
        (.inl ⟨rfl,⟨x,hx,ne⟩,fun y hy i =>
          (limbs_below ol y hy i).imp_right fun h => Nat.lt_of_lt_of_le h (by omega)⟩))
      fun u5 places q5 _ ⟨h,hq5⟩ => finish places u5 q5 hq5 h
  · have qs := (ql.trans qh).trans q23
    have lowSide : GateOut s₀.parent.size u4 lP ∨ lP = .constant 1 ∧
        (b.power.cells = none ∨ AloneVal u4 b.power) := by
      rcases ol with rfl | g
      · refine .inr ⟨rfl,(single fun v m => ?_).imp_right fun al => AloneVal.quiet al qs⟩
        by_contra nz
        obtain ⟨d,hd,_⟩ := gl ⟨v,m,nz⟩
        cases hd
      · exact .inl ((g.quiet (qh.trans q23)).mono (by omega))
    exact SSteps.bind (SSteps.single (block_steps (by omega) hq4 ((powers b (by simp)).fenced_grow (by omega))
      (.inr ⟨rfl,rfl,lowSide⟩))) fun u5 places q5 _ ⟨y,e,hy,hq5⟩ => finish places u5 q5 hq5 (by
        subst e; exact .cons hy .nil)

/-- The group of a run of blocks keeps the reach and returns a grouped place for each block. The state property `J`
stays true when the group writes the groups (`hJ`). Each kappa has its least value at most its value (`lowValue`).
Else the second candidate of a run of several blocks can have zero hint bits only, its power is the constant 1, and
the left side of the check of a block is not a new gate output. The power of a run of one block is a constant or alone
(`single`), since its check can have the constant 1 on the left side. -/
theorem group_steps (cube : Nat) (run : List Block) (top : Nat) (le : s₀.parent.size ≤ s.parent.size) (hq : J q)
    (hJ : ∀ q' (gs : Vector (List Group) 3), J q' → J { q' with groups := gs })
    (lowValue : ∀ (a : Source) (k : Kappa), q.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value)
    (powers : ∀ b ∈ run, Marked (Fenced old s₀.parent.size) s b.power)
    (single : ∀ b, run = [b] → b.power.cells = none ∨ AloneVal s b.power) :
    SSteps old s₀ s q (Placements.group cube run top) fun _ places q' =>
      J q' ∧ List.Forall₂ (fun _ => Grouped) run places := by
  unfold Placements.group
  cases run with
  | nil => exact SSteps.failure
  | cons first tail =>
  dsimp only
  refine SSteps.get (SSteps.bind (SSteps.lookup hq) fun u1 kappa q1 su1 ⟨hq1,hk,e1⟩ => ?_)
  subst e1
  refine SSteps.get (SSteps.bind (SSteps.lookup hq1) fun u2 above q2 su2 ⟨hq2,_,e2⟩ => ?_)
  subst e2
  refine SSteps.bind (SSteps.alone le fun old' s₀' le' => candidate_steps (old := old') (s₀ := s₀') _ _ _ _ _ _ le' hq2)
    fun u3 low q3 su3 ⟨r3,hq3,_,hsl,el,_,wl⟩ => ?_
  have lowBits : ∀ b ∈ low, Bit u3 b := fun b m => by
    rw [el] at m
    rcases List.mem_append.mp m with z | m
    · exact .inl (List.eq_of_mem_replicate z)
    · obtain ⟨w,e,_,lt⟩ := wl b m; exact .inr ⟨w,e,lt⟩
  have zip (offset : Nat) {places : List Place}
      (h : List.Forall₂ (fun _ => Grouped) ((first :: tail).zip (List.range' offset (first :: tail).length)) places) :
      List.Forall₂ (fun _ => Grouped) (first :: tail) places := by
    rw [← List.map_fst_zip (l₁ := first :: tail) (l₂ := List.range' offset (first :: tail).length) (by simp)]
    exact List.forall₂_map_left_iff.mpr h
  split
  · refine SSteps.bind (SSteps.alone (by omega) fun old' s₀' le' =>
      candidate_steps (old := old') (s₀ := s₀') _ _ _ _ _ _ le' hq3)
      fun u4 high q4 su4 ⟨_,hq4,lt4,hsh,eh,lenh,wh⟩ => ?_
    have nz : ∃ b ∈ high, b ≠ .constant 0 := by
      have lv := lowValue _ _ hk
      rw [Nat.shiftLeft_eq] at lt4
      have big := Nat.le_mul_of_pos_left (2 ^ (kappa.oneHot.value + LeanVM.log2Ceil (first :: tail).length))
        (Nat.succ_pos (first.index >>> kappa.oneHot.value >>> LeanVM.log2Ceil (first :: tail).length))
      have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt big lt4)
      obtain ⟨h0,m0⟩ : ∃ h, h ∈ hsh := ⟨hsh[0]'(by omega),List.getElem_mem _⟩
      obtain ⟨w,rfl,-⟩ := wh h0 m0
      exact ⟨_,by rw [eh]; exact List.mem_append_right _ m0,
        fun e => by simp [Val.ofWord,Val.fromLimbs,Val.constant] at e⟩
    exact BSteps.mono (tail_steps (by omega) hq4 hJ (fun b m => (lowBits b m).grow su4) (fun b m => by
        rw [eh] at m
        rcases List.mem_append.mp m with z | m
        · exact .inl (List.eq_of_mem_replicate z)
        · obtain ⟨w,e,_,lt⟩ := wh b m; exact .inr ⟨w,e,lt⟩)
      (fun b m => (powers b m).fenced_grow (by omega)) (.inl ⟨rfl,nz⟩)) fun _ _ h => ⟨h.1,zip _ h.2⟩
  · rename_i one
    obtain rfl : tail = [] := by simpa using one
    simp only [pure_bind]
    exact BSteps.mono (tail_steps (by omega) hq3 hJ lowBits (by simp) (fun b m => (powers b m).fenced_grow (by omega))
      (.inr ⟨rfl,by simp,rfl,first,rfl,fun _ => (single first rfl).imp_right fun al => AloneVal.reach al r3⟩))
      fun _ _ h => ⟨h.1,zip _ h.2⟩

end

end VerifierCircuit.Proof.Pins.Front
