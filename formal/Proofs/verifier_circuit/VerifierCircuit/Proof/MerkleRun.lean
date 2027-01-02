module

public import VerifierCircuit.Proof.WalkChecks

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Each successful run from `s` keeps the allocation and bounds its result. Each satisfying
assignment of the end state satisfies the start state and the property. -/
structure Checked {α : Type} (s : Builder) (f : Build α) (bound : α → Builder → Prop)
    (P : (Word → UInt64) → α → Prop) : Prop where
  check : ∀ {a t}, f.run s = some (a,t) → Allocated t ∧ s.values.size ≤ t.values.size ∧
    bound a t ∧ ∀ w, BaseWords w → Holds w t → Holds w s ∧ P w a

theorem Checked.pure {α : Type} {s : Builder} (hs : Allocated s) {a : α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (hb : B a s) (hp : ∀ w, BaseWords w → P w a) :
    Checked s (Pure.pure a) B P := by
  constructor
  intro x t he
  cases he
  exact ⟨hs,Nat.le_refl _,hb,fun w base h => ⟨h,hp w base⟩⟩

theorem Checked.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {B : α → Builder → Prop} {C : β → Builder → Prop} {P : (Word → UInt64) → α → Prop}
    {Q : α → (Word → UInt64) → β → Prop} {R : (Word → UInt64) → β → Prop}
    (hf : Checked s f B P)
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t → Checked t (g a) C (Q a))
    (post : ∀ w a c, BaseWords w → P w a → Q a w c → R w c) : Checked s (f >>= g) C R := by
  constructor
  intro c u he
  simp only [StateT.run_bind] at he
  cases h₁ : f.run s with
  | none => simp [h₁] at he
  | some x =>
    obtain ⟨a,t⟩ := x
    simp only [h₁, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨ht,st,ba,rf⟩ := hf.check h₁
    obtain ⟨hu,tu,cb,rg⟩ := (hg a t ht st ba).check he
    refine ⟨hu,st.trans tu,cb,fun w base h => ?_⟩
    obtain ⟨h',q⟩ := rg w base h
    obtain ⟨h'',p⟩ := rf w base h'
    exact ⟨h'',post w a c base p q⟩

/-- Sequencing that keeps the facts of the first step as hypotheses of the second. -/
theorem Checked.seq {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {B : α → Builder → Prop} {C : β → Builder → Prop} {P : (Word → UInt64) → α → Prop}
    {R : (Word → UInt64) → β → Prop} (hf : Checked s f B P)
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t →
      Checked t (g a) C (fun w c => P w a → R w c)) : Checked s (f >>= g) C R :=
  hf.bind hg (fun _ _ _ _ p q => q p)

theorem Checked.imp {α : Type} {s : Builder} {f : Build α} {B B' : α → Builder → Prop}
    {P P' : (Word → UInt64) → α → Prop} (h : Checked s f B P)
    (hb : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t → B' a t)
    (hp : ∀ w a, BaseWords w → P w a → P' w a) : Checked s f B' P' := by
  constructor
  intro a t he
  obtain ⟨ht,st,ba,r⟩ := h.check he
  exact ⟨ht,st,hb a t ht st ba,fun w base hw => (r w base hw).imp_right (hp w a base)⟩

theorem Checked.ofReplay {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (alloc : Replay s f B)
    (reads : ∀ w, BaseWords w → Reads w f (P w)) : Checked s f B P := by
  constructor
  intro a t he
  obtain ⟨x,u,hu,hb,e,hx⟩ := alloc
  rw [hu] at he
  cases he
  refine ⟨hb,e.size,hx,fun w base hw => ?_⟩
  obtain ⟨raw,p⟩ := (reads w base).read hu hw.1
  exact ⟨⟨raw,(e.copies w).mp hw.2⟩,p⟩

theorem Checked.assertEq {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s)
    (hb : ValBound b s) :
    Checked s (a.assertEq b) (fun _ _ => True) (fun w _ => eval w a = eval w b) := by
  constructor
  intro x t he
  have spec := assertEq_spec hs a b ha hb
  rw [he] at spec
  exact ⟨spec.allocated,spec.size,True.intro,fun w base hw => assertEq_reads hs ha hb he base.oneExt hw⟩

theorem Checked.mapM {α β : Type} (f : α → Build β) (B : β → Builder → Prop)
    (P : (Word → UInt64) → α → β → Prop)
    (mono : ∀ b t u, B b t → t.values.size ≤ u.values.size → B b u) (xs : List α) {s : Builder}
    (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Checked t (f x) B (P · x)) :
    Checked s (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, B y t)
      (fun w ys => List.Forall₂ (P w) xs ys) := by
  induction xs generalizing s with
  | nil => exact Checked.pure hs ⟨rfl,by simp⟩ (fun _ _ => .nil)
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs (Nat.le_refl _)).bind (fun y t ht st hy => ?_)
      (Q := fun y w ys => P w x y → List.Forall₂ (P w) (x :: xs) ys) (fun _ _ _ _ p q => q p)
    refine (ih ht fun x' hx' u hu tu => step x' (by simp [hx']) u hu (st.trans tu)).bind
      (fun ys u hu tu ⟨hl,hb⟩ => Checked.pure hu (B := fun ys' t => ys'.length = (x :: xs).length ∧
        ∀ y ∈ ys', B y t) (P := fun w ys' => ys' = y :: ys) ⟨by simp [hl],?_⟩ (fun _ _ => rfl))
      (fun w ys zs _ p e q => e ▸ .cons q p)
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact mono _ _ _ hy tu
    · exact hb z hz

/-- A loop whose body keeps an invariant of the processed prefix and the state. -/
theorem Checked.loop {α β : Type} (xs : List α) {s : Builder} (init : β)
    (body : α → β → Build (ForInStep β)) (B : List α → β → Builder → Prop)
    (P : (Word → UInt64) → List α → β → Prop) (hs : Allocated s) (h0 : B [] init s)
    (p0 : ∀ w, BaseWords w → P w [] init)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → B pre b q →
      Checked q (body x b) (fun r q' => ∃ b', r = .yield b' ∧ B (pre ++ [x]) b' q')
        (fun w r => P w pre b → ∃ b', r = .yield b' ∧ P w (pre ++ [x]) b')) :
    Checked s (forIn xs init body) (B xs) (P · xs) := by
  suffices h : ∀ (ys pre : List α) (b : β) (q : Builder), xs = pre ++ ys → Allocated q →
      B pre b q →
      Checked q (forIn ys b body) (B (pre ++ ys)) (fun w c => P w pre b → P w (pre ++ ys) c) by
    exact (h xs [] init s rfl hs h0).imp (fun _ _ _ _ h => h) (fun w _ base h => h (p0 w base))
  intro ys
  induction ys with
  | nil =>
    intro pre b q _ hq hb
    simpa using Checked.pure hq (B := B pre) (P := fun w c => P w pre b → P w pre c) hb
      (fun _ _ h => h)
  | cons x ys ih =>
    intro pre b q hxs hq hb
    rw [List.forIn_cons]
    refine Checked.bind (Q := fun r w c => ∀ b', r = .yield b' → P w (pre ++ [x]) b' →
        P w (pre ++ x :: ys) c) (step pre x ys b q hxs hq hb)
      (fun r c hc _ ⟨b',hr,hb'⟩ => ?_) (fun w r c _ p q h => ?_)
    · subst hr
      have k := ih (pre ++ [x]) b' c (by simp [hxs]) hc hb'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at k
      exact k.imp (fun _ _ _ _ h => h) (fun w c _ h b'' e hp => by cases e; exact h hp)
    · obtain ⟨b',hr,hp⟩ := p h
      exact q b' hr hp

/-- A walk step that keeps the sponge and the front cells. -/
def Kept {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (B : α → Builder → Prop)
    (P : (Word → UInt64) → α → Prop) : Prop :=
  Checked s (f.run t) (fun (x : α × Transcript) b => x.2.sponge = t.sponge ∧
    x.2.front = t.front ∧ B x.1 b) (fun w (x : α × Transcript) => P w x.1)

theorem Kept.lift {α : Type} {s : Builder} {t : Transcript} {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) :
    Kept s t (liftM f) B P := by
  unfold Kept
  change Checked s (f >>= fun a => Pure.pure (a,t)) _ _
  exact h.bind (fun a u hu _ ba => Checked.pure hu (B := fun (x : α × Transcript) b =>
    x.2.sponge = t.sponge ∧ x.2.front = t.front ∧ B x.1 b)
    (P := fun _ (x : α × Transcript) => x.1 = a) ⟨rfl,rfl,ba⟩ (fun _ _ => rfl))
    (fun _ _ _ _ p q => q ▸ p)

theorem Kept.pure {α : Type} {s : Builder} (hs : Allocated s) (t : Transcript) {a : α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (hb : B a s)
    (hp : ∀ w, BaseWords w → P w a) : Kept s t (Pure.pure a) B P :=
  Checked.pure hs (B := fun (x : α × Transcript) b => x.2.sponge = t.sponge ∧
    x.2.front = t.front ∧ B x.1 b) (P := fun w (x : α × Transcript) => P w x.1) ⟨rfl,rfl,hb⟩ hp

theorem Kept.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {B : α → Builder → Prop} {C : β → Builder → Prop} {P : (Word → UInt64) → α → Prop}
    {Q : α → (Word → UInt64) → β → Prop} {R : (Word → UInt64) → β → Prop}
    (hf : Kept s t f B P)
    (hg : ∀ a u b, u.sponge = t.sponge → u.front = t.front → Allocated b →
      s.values.size ≤ b.values.size → B a b → Kept b u (g a) C (Q a))
    (post : ∀ w a c, BaseWords w → P w a → Q a w c → R w c) : Kept s t (f >>= g) C R := by
  unfold Kept at *
  rw [StateT.run_bind]
  refine Checked.bind hf (fun x b hb sb h => Checked.imp (hg x.1 x.2 b h.1 h.2.1 hb sb h.2.2)
    (fun y q _ _ h' => ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2⟩) (fun _ _ _ q => q))
    (fun w x y base p q => post w x.1 y.1 base p q)

theorem Kept.seq {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {B : α → Builder → Prop} {C : β → Builder → Prop} {P : (Word → UInt64) → α → Prop}
    {R : (Word → UInt64) → β → Prop} (hf : Kept s t f B P)
    (hg : ∀ a u b, u.sponge = t.sponge → u.front = t.front → Allocated b →
      s.values.size ≤ b.values.size → B a b → Kept b u (g a) C (fun w c => P w a → R w c)) :
    Kept s t (f >>= g) C R :=
  hf.bind hg (fun _ _ _ _ p q => q p)

theorem Kept.imp {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {B B' : α → Builder → Prop}
    {P P' : (Word → UInt64) → α → Prop} (h : Kept s t f B P)
    (hb : ∀ a b, Allocated b → s.values.size ≤ b.values.size → B a b → B' a b)
    (hp : ∀ w a, BaseWords w → P w a → P' w a) : Kept s t f B' P' :=
  Checked.imp h (fun _ _ hb' sb h' => ⟨h'.1,h'.2.1,hb _ _ hb' sb h'.2.2⟩) (fun w x => hp w x.1)

/-- A loop whose body keeps an invariant of the processed prefix and the state. -/
theorem Kept.loop {α β : Type} (xs : List α) {s : Builder} {t : Transcript} (init : β)
    (body : α → β → Walk (ForInStep β)) (B : List α → β → Builder → Prop)
    (P : (Word → UInt64) → List α → β → Prop) (hs : Allocated s) (h0 : B [] init s)
    (p0 : ∀ w, BaseWords w → P w [] init)
    (step : ∀ pre x rest b q u, xs = pre ++ x :: rest → Allocated q → B pre b q →
      u.sponge = t.sponge → u.front = t.front →
      Kept q u (body x b) (fun r q' => ∃ b', r = .yield b' ∧ B (pre ++ [x]) b' q')
        (fun w r => P w pre b → ∃ b', r = .yield b' ∧ P w (pre ++ [x]) b')) :
    Kept s t (forIn xs init body) (B xs) (P · xs) := by
  suffices h : ∀ (ys pre : List α) (b : β) (q : Builder) (u : Transcript), xs = pre ++ ys →
      Allocated q → B pre b q → u.sponge = t.sponge → u.front = t.front →
      Kept q u (forIn ys b body) (B (pre ++ ys)) (fun w c => P w pre b → P w (pre ++ ys) c) by
    constructor
    intro a q he
    obtain ⟨h₁,h₂,⟨h₃,h₄,h₅⟩,h₆⟩ := (h xs [] init s t rfl hs h0 rfl rfl).check he
    exact ⟨h₁,h₂,⟨h₃,h₄,h₅⟩,fun w base hw => (h₆ w base hw).imp_right (· (p0 w base))⟩
  intro ys
  induction ys with
  | nil =>
    intro pre b q u _ hq hb _ _
    simpa using Kept.pure hq u (B := B pre) (P := fun w c => P w pre b → P w pre c) hb
      (fun _ _ h => h)
  | cons x ys ih =>
    intro pre b q u hxs hq hb hus huf
    rw [List.forIn_cons]
    refine Kept.bind (Q := fun r w c => ∀ b', r = .yield b' → P w (pre ++ [x]) b' →
        P w (pre ++ x :: ys) c) (step pre x ys b q u hxs hq hb hus huf)
      (fun r v c sv fv hc _ ⟨b',hr,hb'⟩ => ?_) (fun w r c _ p q h => ?_)
    · subst hr
      have k := ih (pre ++ [x]) b' c v (by simp [hxs]) hc hb' (sv.trans hus) (fv.trans huf)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at k
      exact k.imp (fun _ _ _ _ h => h) (fun w c _ h b'' e hp => by cases e; exact h hp)
    · obtain ⟨b',hr,hp⟩ := p h
      exact q b' hr hp

theorem Kept.mapM {α β : Type} (f : α → Walk β) (B : β → Builder → Prop)
    (P : (Word → UInt64) → α → β → Prop)
    (mono : ∀ b t u, B b t → t.values.size ≤ u.values.size → B b u) (xs : List α) {s : Builder}
    {t : Transcript} (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ q u, Allocated q → s.values.size ≤ q.values.size → u.sponge = t.sponge →
      u.front = t.front → Kept q u (f x) B (P · x)) :
    Kept s t (xs.mapM f) (fun ys q => ys.length = xs.length ∧ ∀ y ∈ ys, B y q)
      (fun w ys => List.Forall₂ (P w) xs ys) := by
  induction xs generalizing s t with
  | nil => exact Kept.pure hs t ⟨rfl, by simp⟩ (fun _ _ => .nil)
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s t hs (Nat.le_refl _) rfl rfl).bind (fun y u q hu hf hq sq hy => ?_)
      (Q := fun y w ys => P w x y → List.Forall₂ (P w) (x :: xs) ys) (fun _ _ _ _ p q => q p)
    refine (ih hq fun x' hx' q' u' hq' sq' hu' hf' => step x' (by simp [hx']) q' u' hq'
      (sq.trans sq') (hu'.trans hu) (hf'.trans hf)).bind
      (fun ys v r _ _ hr rq ⟨hl,hb⟩ => Kept.pure hr v (B := fun ys' t => ys'.length = (x :: xs).length ∧
        ∀ y ∈ ys', B y t) (P := fun w ys' => ys' = y :: ys) ⟨by simp [hl], ?_⟩ (fun _ _ => rfl))
      (fun w ys zs _ p e q => e ▸ .cons q p)
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact mono _ _ _ hy rq
    · exact hb z hz

end VerifierCircuit.Proof
