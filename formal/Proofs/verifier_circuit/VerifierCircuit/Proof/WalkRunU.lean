module

public import VerifierCircuit.Proof.WalkRun

/-! # Front runs with switched steps

A switched step appends a unit `(start, stop, sel)` over its front words to `Transcript.units`. A front word is a proof
word only where the selector of each unit that holds it reads one (`activeWords`), as in the serializer of the
universal encoding. `FrontRunU` and `WalkReadsU` are `FrontRun` and `WalkReads` over these words. A walk with no
switched step keeps the units and the reads flag (`KeepsUnits`), so a present lemma carries over (`FrontRun.toU`,
`WalkReads.toU`). Each walk of the universal Spec appends front words and units over its own words (`Appends`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- No unit with a selector other than one holds the front position `j`. -/
def activeAt (w : Word → UInt64) (units : List (Nat × Nat × Val)) (j : Nat) : Bool :=
  units.all fun (start, stop, sel) => decide (j < start ∨ stop ≤ j ∨ eval w sel = 1)

/-- The words of `cells`, at the front positions from `start`, that are active. -/
def activeWords (w : Word → UInt64) (units : List (Nat × Nat × Val)) (start : Nat) (cells : List Word) :
    List Word :=
  ((cells.zipIdx start).filter fun (_, j) => activeAt w units j).map Prod.fst

theorem activeWords_nil (w : Word → UInt64) (start : Nat) (cells : List Word) :
    activeWords w [] start cells = cells := by
  simp [activeWords, activeAt, List.filter_true]

/-- Units over the first words and units after them select each part on its own. -/
theorem activeWords_append (w : Word → UInt64) {us vs : List (Nat × Nat × Val)} {start : Nat}
    {xs ys : List Word} (hu : ∀ x ∈ us, x.2.1 ≤ start + xs.length) (hv : ∀ x ∈ vs, start + xs.length ≤ x.1) :
    activeWords w (us ++ vs) start (xs ++ ys) =
      activeWords w us start xs ++ activeWords w vs (start + xs.length) ys := by
  unfold activeWords
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  · congr 1
    apply List.filter_congr
    rintro ⟨_, j⟩ mem
    have lt := (List.mem_zipIdx mem).2.1
    simp only [activeAt, List.all_append, Bool.and_eq_left_iff_imp]
    intro _
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx
    exact .inl (lt.trans_le (hv x hx))
  · congr 1
    apply List.filter_congr
    rintro ⟨_, j⟩ mem
    have le := (List.mem_zipIdx mem).1
    simp only [activeAt, List.all_append, Bool.and_eq_right_iff_imp]
    intro _
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx
    exact .inr (.inl ((hu x hx).trans le))

/-- A unit whose selector reads one keeps each word. -/
theorem activeWords_one (w : Word → UInt64) (units : List (Nat × Nat × Val)) (unit : Nat × Nat × Val)
    (one : eval w unit.2.2 = 1) (start : Nat) (cells : List Word) :
    activeWords w (units ++ [unit]) start cells = activeWords w units start cells := by
  unfold activeWords
  congr 1
  apply List.filter_congr
  rintro ⟨_, j⟩ _
  simp [activeAt, one]

/-- A unit over all words whose selector does not read one keeps no word. -/
theorem activeWords_off (w : Word → UInt64) (units : List (Nat × Nat × Val)) (start : Nat) (cells : List Word)
    (sel : Val) (off : eval w sel ≠ 1) :
    activeWords w (units ++ [(start, start + cells.length, sel)]) start cells = [] := by
  unfold activeWords
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨_, j⟩ mem
  obtain ⟨le, lt, -⟩ := List.mem_zipIdx mem
  simp [activeAt, off, Nat.not_lt.mpr le, lt]

/-- `FrontRun` over the active front words. The run appends `cells` to the front words and `units` over them. -/
def FrontRunU {β : Type} (w : Word → UInt64) (t u : Transcript) (p : VerifierProgram β) (b : β) : Prop :=
  ∃ cells units scalars, u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
    (∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size) ∧
    ∀ rest roots log, stockRun p (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest)
      roots log) = some (b, stockState w u rest roots {log with scalars := log.scalars ++ scalars})

/-- `WalkReads` over the active front words. -/
def WalkReadsU {α β : Type} (w : Word → UInt64) (f : Walk α) (p : VerifierProgram β) (value : α → β) : Prop :=
  ∀ t, Reads w (f.run t) (fun (a, u) => FrontRunU w t u p (value a))

/-- Front words appended to a transcript add their count to its size. -/
theorem front_size_append {t u : Transcript} {cells : List Word} (h : u.front.toList = t.front.toList ++ cells) :
    u.front.size = t.front.size + cells.length := by
  simpa only [Array.length_toList, List.length_append] using congrArg List.length h

theorem FrontRunU.pure {α : Type} (w : Word → UInt64) (t : Transcript) (a : α) : FrontRunU w t t (pure a) a :=
  ⟨[], [], [], by simp, by simp, by simp, fun rest roots log => by
    simp only [activeWords_nil, frontBytes, List.flatMap_nil, List.nil_append, List.append_nil]; rfl⟩

theorem FrontRunU.bind {α β : Type} {w : Word → UInt64} {t u q : Transcript} {p : VerifierProgram α}
    {k : α → VerifierProgram β} {a : α} {b : β} (hp : FrontRunU w t u p a) (hk : FrontRunU w u q (k a) b) :
    FrontRunU w t q (p >>= k) b := by
  obtain ⟨xs, us, as, hu, hus, rus, hp⟩ := hp
  obtain ⟨ys, vs, bs, hq, hvs, rvs, hk⟩ := hk
  have su := front_size_append hu
  have sq := front_size_append hq
  refine ⟨xs ++ ys, us ++ vs, as ++ bs, by simp [hq, hu], by simp [hvs, hus], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(rus x hx).1, (rus x hx).2.trans (by omega)⟩
    · exact ⟨(by omega : t.front.size ≤ u.front.size).trans (rvs x hx).1, (rvs x hx).2⟩
  intro rest roots log
  rw [activeWords_append w (fun x hx => su ▸ (rus x hx).2) (fun x hx => su ▸ (rvs x hx).1), ← su, stockRun_bind]
  simp only [frontBytes, List.flatMap_append, List.append_assoc] at hp hk ⊢
  rw [hp, Option.bind_some]
  simpa only [List.append_assoc] using hk rest roots {log with scalars := log.scalars ++ as}

/-- A present front run with the units unchanged reads every new front word. -/
theorem FrontRun.toU {β : Type} {w : Word → UInt64} {t u : Transcript} {p : VerifierProgram β} {b : β}
    (h : FrontRun w t u p b) (units : u.units = t.units) : FrontRunU w t u p b := by
  obtain ⟨cells, scalars, hu, run⟩ := h
  refine ⟨cells, [], scalars, hu, by simp [units], by simp, fun rest roots log => ?_⟩
  rw [activeWords_nil]
  exact run rest roots log

theorem WalkReadsU.lift {α β : Type} {w : Word → UInt64} {f : Build α} {value : α → β} {b : β}
    (hf : Reads w f (fun a => value a = b)) : WalkReadsU w (liftM f) (Pure.pure b) value := by
  intro t
  change Reads w (f >>= fun a => Pure.pure (a, t)) _
  apply hf.bind (fun a => Reads.pure w _ (P := (· = (a, t))) rfl)
  rintro a _ ha rfl
  rw [← ha]
  exact FrontRunU.pure w t _

/-- Each run of a walk with no switched step keeps the units and the reads flag and appends front words. -/
structure KeepsUnits {α : Type} (f : Walk α) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a : α}, (f.run t).run s = some ((a, u), b) →
    u.units = t.units ∧ u.reads = t.reads ∧ t.front.toList <+: u.front.toList

/-- A present walk lemma holds over the active front words. -/
theorem WalkReads.toU {α β : Type} {w : Word → UInt64} {f : Walk α} {p : VerifierProgram β} {value : α → β}
    (h : WalkReads w f p value) (keeps : KeepsUnits f) : WalkReadsU w f p value :=
  fun t => ⟨fun {_ _ _} run raw =>
    let ⟨back, front⟩ := (h t).read run raw
    ⟨back, front.toU (keeps.run run).1⟩⟩

/-- Each run appends front words and units, each unit over the new front words. -/
structure Appends {α : Type} (f : Walk α) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a : α}, (f.run t).run s = some ((a, u), b) →
    ∃ cells units, u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
      ∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size

theorem KeepsUnits.appends {α : Type} {f : Walk α} (h : KeepsUnits f) : Appends f := by
  constructor
  intro s b t u a run
  obtain ⟨units, -, cells, front⟩ := h.run run
  exact ⟨cells, [], front.symm, by simp [units], by simp⟩

theorem KeepsUnits.pure {α : Type} (a : α) : KeepsUnits (pure a : Walk α) := by
  constructor
  intro s b t u x run
  cases run
  exact ⟨rfl, rfl, List.prefix_refl _⟩

theorem KeepsUnits.bind {α β : Type} {f : Walk α} {g : α → Walk β} (hf : KeepsUnits f)
    (hg : ∀ a, KeepsUnits (g a)) : KeepsUnits (f >>= g) := by
  constructor
  intro s b t u y run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, v⟩, c⟩, first, last⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨u₁, r₁, f₁⟩ := hf.run first
  obtain ⟨u₂, r₂, f₂⟩ := (hg a).run last
  exact ⟨u₂.trans u₁, r₂.trans r₁, f₁.trans f₂⟩

theorem KeepsUnits.lift {α : Type} (f : Build α) : KeepsUnits (liftM f : Walk α) := by
  constructor
  intro s b t u a run
  obtain ⟨⟨x, d⟩, -, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl, rfl, List.prefix_refl _⟩

theorem KeepsUnits.mapM {α β : Type} {f : α → Walk β} (h : ∀ a, KeepsUnits (f a)) :
    ∀ xs : List α, KeepsUnits (xs.mapM f)
  | [] => KeepsUnits.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact (h x).bind fun _ => (KeepsUnits.mapM h xs).bind fun _ => KeepsUnits.pure _

theorem KeepsUnits.forIn {α β : Type} {f : α → β → Walk (ForInStep β)} (h : ∀ a b, KeepsUnits (f a b)) :
    ∀ (xs : List α) (b : β), KeepsUnits (forIn xs b f)
  | [], _ => KeepsUnits.pure _
  | x :: xs, b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun step => ?_
    cases step with
    | done => exact KeepsUnits.pure _
    | yield c => exact KeepsUnits.forIn h xs c

theorem KeepsUnits.read (side : Side) (size : Nat) : KeepsUnits (Transcript.read side size) := by
  constructor
  intro s b t u a run
  simp only [Transcript.read, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind] at run
  cases run
  exact ⟨rfl, rfl, List.prefix_refl _⟩

theorem KeepsUnits.word : KeepsUnits Transcript.word := by
  unfold Transcript.word
  refine (KeepsUnits.read _ _).bind fun bs => (KeepsUnits.lift _).bind fun i => ?_
  refine ⟨fun {s b t u a} run => ?_⟩
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at run
  cases run
  exact ⟨rfl, rfl, by simp⟩

theorem KeepsUnits.next : KeepsUnits Transcript.next := by
  unfold Transcript.next
  exact KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ => KeepsUnits.pure _

theorem KeepsUnits.observe (v : Val) : KeepsUnits (Transcript.observe v) := by
  constructor
  intro s b t u a run
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind,
    bind_assoc] at run
  obtain ⟨⟨_, _⟩, -, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl, rfl, List.prefix_refl _⟩

theorem KeepsUnits.nextScalar : KeepsUnits Transcript.nextScalar := by
  unfold Transcript.nextScalar
  exact KeepsUnits.next.bind fun v => (KeepsUnits.observe v).bind fun _ => KeepsUnits.pure _

theorem KeepsUnits.nextDigest : KeepsUnits Transcript.nextDigest := by
  unfold Transcript.nextDigest
  exact KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ =>
    KeepsUnits.word.bind fun _ => (KeepsUnits.observe _).bind fun _ => (KeepsUnits.observe _).bind fun _ =>
      KeepsUnits.pure _

theorem KeepsUnits.sample : KeepsUnits Transcript.sample := by
  constructor
  intro s b t u a run
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc] at run
  obtain ⟨⟨_, _⟩, -, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl, rfl, List.prefix_refl _⟩

theorem KeepsUnits.samples (n : Nat) : KeepsUnits (Transcript.samples n) :=
  KeepsUnits.mapM (fun _ => KeepsUnits.sample) _

theorem KeepsUnits.nextScalars (n : Nat) : KeepsUnits (Transcript.nextScalars n) :=
  KeepsUnits.mapM (fun _ => KeepsUnits.nextScalar) _

theorem KeepsUnits.map {α β : Type} {f : Walk α} (g : α → β) (h : KeepsUnits f) : KeepsUnits (g <$> f) := by
  rw [← bind_pure_comp]
  exact h.bind fun _ => KeepsUnits.pure _

theorem KeepsUnits.grindCheck (n : Nat) : KeepsUnits (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact KeepsUnits.pure _
  have bitsKept (x : Word) : KeepsUnits (discard (liftM (bits x n)) : Walk Unit) := by
    rw [discard, LawfulFunctor.map_const]
    exact (KeepsUnits.lift _).map _
  refine KeepsUnits.next.bind fun nonce => ⟨fun {s b t u a} run => ?_⟩
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨x, sp⟩, c⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  exact (bitsKept x).run (t := { t with sponge := sp }) run

theorem KeepsUnits.sumcheckRoundPoly (count : Nat) (claim : Val) (eq : Option Val) :
    KeepsUnits (Transcript.sumcheckRoundPoly count claim eq) := by
  unfold Transcript.sumcheckRoundPoly
  split
  · exact KeepsUnits.nextScalar.bind fun _ => (KeepsUnits.nextScalars _).bind fun _ =>
      (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _
  · exact (KeepsUnits.nextScalars _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

theorem KeepsUnits.sumcheck (claim : Val) (count : Nat) (eqs : List (Option Val)) :
    KeepsUnits (sumcheck claim count eqs) := by
  unfold Spec.VerifierCircuit.sumcheck
  exact (KeepsUnits.forIn (fun _ _ => (KeepsUnits.sumcheckRoundPoly _ _ _).bind fun _ =>
    KeepsUnits.sample.bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _) _ _).bind
      fun _ => KeepsUnits.pure _

theorem Appends.pure {α : Type} (a : α) : Appends (pure a : Walk α) := (KeepsUnits.pure a).appends

theorem Appends.bind {α β : Type} {f : Walk α} {g : α → Walk β} (hf : Appends f) (hg : ∀ a, Appends (g a)) :
    Appends (f >>= g) := by
  constructor
  intro s b t u y run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, v⟩, c⟩, first, last⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨xs, us, hv, hus, rus⟩ := hf.run first
  obtain ⟨ys, vs, hu, hvs, rvs⟩ := (hg a).run last
  have sv := front_size_append hv
  have su := front_size_append hu
  refine ⟨xs ++ ys, us ++ vs, by simp [hu, hv], by simp [hvs, hus], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨(rus x hx).1, (rus x hx).2.trans (by omega)⟩
  · exact ⟨(by omega : t.front.size ≤ v.front.size).trans (rvs x hx).1, (rvs x hx).2⟩

theorem Appends.forIn {α β : Type} {f : α → β → Walk (ForInStep β)} (h : ∀ a b, Appends (f a b)) :
    ∀ (xs : List α) (b : β), Appends (forIn xs b f)
  | [], _ => Appends.pure _
  | x :: xs, b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun step => ?_
    cases step with
    | done => exact Appends.pure _
    | yield c => exact Appends.forIn h xs c

end VerifierCircuit.Proof
