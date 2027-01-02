module

public import Spec.VerifierCircuit.Transcript
import Batteries.Control.Lemmas

/-!
# The sizes that a recording adds

`Counted m` grades each action of `m` with an upper bound of the gates, Keccak-f calls and shuffle records that its
runs add (`Sizes`), and with a fact of its result. A loop adds its length times the bound of its body. A run of `Build`
keeps `Balanced`, and a run of `Walk` keeps `Ready`. Each graded lemma adds a rule to `count_lemma`, and `count_auto`
finds the bound of an action without a loop whose length depends on its results.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The gates, Keccak-f calls and shuffle records of a circuit. -/
structure Sizes where
  gates : Nat := 0
  calls : Nat := 0
  records : Nat := 0

namespace Sizes

instance : Zero Sizes := ⟨{}⟩
instance : Add Sizes := ⟨fun a b ↦ ⟨a.gates + b.gates, a.calls + b.calls, a.records + b.records⟩⟩
instance : SMul Nat Sizes := ⟨fun n a ↦ ⟨n * a.gates, n * a.calls, n * a.records⟩⟩
instance : Max Sizes := ⟨fun a b ↦ ⟨max a.gates b.gates, max a.calls b.calls, max a.records b.records⟩⟩
instance : LE Sizes := ⟨fun a b ↦ a.gates ≤ b.gates ∧ a.calls ≤ b.calls ∧ a.records ≤ b.records⟩

end Sizes

/-- The sizes of the circuit of a builder. -/
def sizesOf (b : Builder) : Sizes :=
  ⟨b.circuit.gates.size, b.circuit.permutations.size, (b.circuit.shuffles.toList.map (·.src.length)).sum⟩

/-- The two sides of each shuffle of a builder have one length. -/
def Balanced (b : Builder) : Prop := ∀ s ∈ b.circuit.shuffles, s.src.length = s.dst.length

/-- The sponge of the transcript holds at most four pending values. -/
def Ready (t : Transcript) : Prop := t.sponge.pending.length ≤ 4

/-- Actions graded by an upper bound of the sizes that their runs add and by a fact of their result. -/
class Counted (m : Type → Type) [Monad m] where
  costs {α : Type} : m α → Sizes → (α → Prop) → Prop
  pure {α : Type} {x : α} {P : α → Prop} : P x → costs (pure x) 0 P
  bind {α β : Type} {f : m α} {g : α → m β} {n k : Sizes} {P : α → Prop} {Q : β → Prop} :
    costs f n P → (∀ x, P x → costs (g x) k Q) → costs (f >>= g) (n + k) Q
  mono {α : Type} {f : m α} {n k : Sizes} {P Q : α → Prop} : costs f n P → n ≤ k → (∀ x, P x → Q x) → costs f k Q

export Counted (costs)

/-- `f` adds at most `n` to the sizes. -/
abbrev Costs {m : Type → Type} [Monad m] [Counted m] {α : Type} (f : m α) (n : Sizes) : Prop := costs f n fun _ ↦ True

namespace Sizes

theorem le_def (a b : Sizes) : a ≤ b ↔ a.gates ≤ b.gates ∧ a.calls ≤ b.calls ∧ a.records ≤ b.records := .rfl
@[simp] theorem zero_gates : (0 : Sizes).gates = 0 := rfl
@[simp] theorem zero_calls : (0 : Sizes).calls = 0 := rfl
@[simp] theorem zero_records : (0 : Sizes).records = 0 := rfl
@[simp] theorem add_gates (a b : Sizes) : (a + b).gates = a.gates + b.gates := rfl
@[simp] theorem add_calls (a b : Sizes) : (a + b).calls = a.calls + b.calls := rfl
@[simp] theorem add_records (a b : Sizes) : (a + b).records = a.records + b.records := rfl
@[simp] theorem smul_gates (n : Nat) (a : Sizes) : (n • a).gates = n * a.gates := rfl
@[simp] theorem smul_calls (n : Nat) (a : Sizes) : (n • a).calls = n * a.calls := rfl
@[simp] theorem smul_records (n : Nat) (a : Sizes) : (n • a).records = n * a.records := rfl
@[simp] theorem max_gates (a b : Sizes) : (max a b).gates = max a.gates b.gates := rfl
@[simp] theorem max_calls (a b : Sizes) : (max a b).calls = max a.calls b.calls := rfl
@[simp] theorem max_records (a b : Sizes) : (max a b).records = max a.records b.records := rfl

theorem le_refl (a : Sizes) : a ≤ a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem smul_le_smul_right (a : Sizes) {k l : Nat} (h : k ≤ l) : k • a ≤ l • a :=
  ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h⟩

end Sizes

/-- Closes an inequality of sizes by `omega` on each component. -/
macro "sizes_le" : tactic => `(tactic| (
  simp only [Sizes.le_def, Sizes.zero_gates, Sizes.zero_calls, Sizes.zero_records, Sizes.add_gates, Sizes.add_calls,
    Sizes.add_records, Sizes.smul_gates, Sizes.smul_calls, Sizes.smul_records, Sizes.max_gates, Sizes.max_calls,
    Sizes.max_records, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero,
    List.length_cons, List.length_nil, List.length_map, List.length_range, List.length_range', List.length_replicate,
    List.length_reverse, List.length_zipIdx, List.length_zip, List.length_drop, List.length_take] at *
  omega))

section Generic

variable {m : Type → Type} [Monad m] [Counted m] {α β : Type}

theorem costs_pure (x : α) : Costs (pure x : m α) 0 := Counted.pure trivial

theorem costs_le {f : m α} {n k : Sizes} {P : α → Prop} (h : costs f n P) (hn : n ≤ k) : costs f k P :=
  Counted.mono h hn fun _ h ↦ h

theorem costs_forget {f : m α} {n : Sizes} {P : α → Prop} (h : costs f n P) : Costs f n :=
  Counted.mono h (Sizes.le_refl n) fun _ _ ↦ trivial

/-- A bind that drops the fact of the first action. -/
theorem costs_bind {f : m α} {g : α → m β} {n k : Sizes} {P : α → Prop} {Q : β → Prop} (hf : costs f n P)
    (hg : ∀ x, costs (g x) k Q) : costs (f >>= g) (n + k) Q :=
  Counted.bind hf fun x _ ↦ hg x

theorem costs_map [LawfulMonad m] {f : m α} {n : Sizes} {P : α → Prop} (g : α → β) (h : costs f n P) :
    Costs (g <$> f) n := by
  rw [← bind_pure_comp]; exact costs_le (costs_bind h fun _ ↦ costs_pure _) (by sizes_le)

theorem costs_discard [LawfulMonad m] {f : m α} {n : Sizes} {P : α → Prop} (h : costs f n P) :
    Costs (discard f) n := by
  rw [Functor.discard, map_const]; exact costs_map _ h

theorem costs_ite {c : Prop} [Decidable c] {f g : m α} {n k : Sizes} {P : α → Prop} (hf : costs f n P)
    (hg : costs g k P) : costs (if c then f else g) (max n k) P := by
  split
  · exact costs_le hf (by sizes_le)
  · exact costs_le hg (by sizes_le)

theorem costs_dite {c : Prop} [Decidable c] {f : c → m α} {g : ¬c → m α} {n k : Sizes} {P : α → Prop}
    (hf : ∀ h, costs (f h) n P) (hg : ∀ h, costs (g h) k P) : costs (dite c f g) (max n k) P := by
  split
  · exact costs_le (hf _) (by sizes_le)
  · exact costs_le (hg _) (by sizes_le)

/-- `mapM` adds the bound of its body once for each element, and its results have the facts of the body. -/
theorem costs_mapM [LawfulMonad m] {f : α → m β} {n : Sizes} {Q : β → Prop} (xs : List α)
    (h : ∀ x ∈ xs, costs (f x) n Q) :
    costs (xs.mapM f) (xs.length • n) fun ys ↦ ys.length = xs.length ∧ ∀ y ∈ ys, Q y := by
  induction xs with
  | nil => exact costs_le (Counted.pure (by simp)) (by sizes_le)
  | cons a xs ih =>
    rw [List.mapM_cons]
    refine costs_le (Counted.bind (h a (by simp)) fun y hy ↦ Counted.bind (ih fun x hx ↦ h x (by simp [hx]))
      fun ys hys ↦ Counted.pure ⟨by simp [hys.1], List.forall_mem_cons.mpr ⟨hy, hys.2⟩⟩)
      (by simp only [List.length_cons]; sizes_le)

theorem costs_mapM_length [LawfulMonad m] {f : α → m β} {n : Sizes} {Q : β → Prop} {k : Nat} (xs : List α)
    (hk : xs.length = k) (h : ∀ x ∈ xs, costs (f x) n Q) :
    costs (xs.mapM f) (k • n) fun ys ↦ ys.length = k ∧ ∀ y ∈ ys, Q y := by
  subst hk; exact costs_mapM xs h

/-- A fold whose body moves an invariant from the count of the elements before it to the next count. -/
theorem costs_foldlM_index {f : β → α → m β} {n : Sizes} {I : Nat → β → Prop} (xs : List α) {init : β}
    (h : ∀ i b x, i < xs.length → x ∈ xs → I i b → costs (f b x) n (I (i + 1))) (hi : I 0 init) :
    costs (xs.foldlM f init) (xs.length • n) (I xs.length) := by
  induction xs generalizing I init with
  | nil => exact costs_le (Counted.pure hi) (by sizes_le)
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact costs_le (Counted.bind (h 0 init a (by simp) (by simp) hi) fun b hb ↦ ih (I := fun j ↦ I (j + 1))
      (fun i c x hi hx hc ↦ h (i + 1) c x (Nat.succ_lt_succ hi) (List.mem_cons_of_mem a hx) hc) hb)
      (by simp only [List.length_cons]; sizes_le)

theorem costs_foldlM {f : β → α → m β} {n : Sizes} {I : β → Prop} (xs : List α) {init : β}
    (h : ∀ b, I b → ∀ x ∈ xs, costs (f b x) n I) (hi : I init) : costs (xs.foldlM f init) (xs.length • n) I :=
  costs_foldlM_index (I := fun _ ↦ I) xs (fun _ b x _ hx hb ↦ h b hb x hx) hi

theorem costs_forIn {f : α → β → m (ForInStep β)} {n : Sizes} {I : β → Prop} (xs : List α) {init : β}
    (h : ∀ x ∈ xs, ∀ b, I b → costs (f x b) n fun s ↦ I s.value) (hi : I init) :
    costs (forIn xs init f) (xs.length • n) I := by
  induction xs generalizing init with
  | nil => exact costs_le (Counted.pure hi) (by sizes_le)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine costs_le (n := n + xs.length • n) (Counted.bind (h a (by simp) init hi) fun s hs ↦ ?_)
      (by simp only [List.length_cons]; sizes_le)
    cases s with
    | done b => exact costs_le (Counted.pure hs) (by sizes_le)
    | yield b => exact ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)) hs

/-- A loop whose body yields and moves an invariant from the count of the elements before it to the next count. -/
theorem costs_forIn_index {f : α → β → m (ForInStep β)} {n : Sizes} {I : Nat → β → Prop} (xs : List α) {init : β}
    (h : ∀ i x b, i < xs.length → x ∈ xs → I i b → costs (f x b) n fun s ↦ ∃ c, s = .yield c ∧ I (i + 1) c)
    (hi : I 0 init) : costs (forIn xs init f) (xs.length • n) (I xs.length) := by
  induction xs generalizing I init with
  | nil => exact costs_le (Counted.pure hi) (by sizes_le)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine costs_le (n := n + xs.length • n) (Counted.bind (h 0 a init (by simp) (by simp) hi) fun s hs ↦ ?_)
      (by simp only [List.length_cons]; sizes_le)
    obtain ⟨b, rfl, hb⟩ := hs
    exact ih (I := fun j ↦ I (j + 1))
      (fun i x c hi hx hc ↦ h (i + 1) x c (Nat.succ_lt_succ hi) (List.mem_cons_of_mem a hx) hc) hb

theorem costs_mapM_le [LawfulMonad m] {f : α → m β} {n : Sizes} {k : Nat} (xs : List α) (hk : xs.length ≤ k)
    (h : ∀ x ∈ xs, Costs (f x) n) : Costs (xs.mapM f) (k • n) :=
  Counted.mono (costs_mapM xs h) (Sizes.smul_le_smul_right n hk) fun _ _ ↦ trivial

theorem costs_foldlM_le {f : β → α → m β} {n : Sizes} {k : Nat} (xs : List α) (init : β) (hk : xs.length ≤ k)
    (h : ∀ b, ∀ x ∈ xs, Costs (f b x) n) : Costs (xs.foldlM f init) (k • n) :=
  costs_le (costs_foldlM (I := fun _ ↦ True) xs (fun b _ x hx ↦ h b x hx) trivial) (Sizes.smul_le_smul_right n hk)

theorem costs_forIn_le {f : α → β → m (ForInStep β)} {n : Sizes} {k : Nat} (xs : List α) (init : β)
    (hk : xs.length ≤ k) (h : ∀ x ∈ xs, ∀ b, Costs (f x b) n) : Costs (forIn xs init f) (k • n) :=
  costs_le (costs_forIn (I := fun _ ↦ True) xs (fun x hx b _ ↦ h x hx b) trivial) (Sizes.smul_le_smul_right n hk)

end Generic

/-! ## The recorder -/

instance : Counted Build where
  costs f n P := ∀ ⦃s x t⦄, Balanced s → f.run s = some (x, t) → sizesOf t ≤ sizesOf s + n ∧ Balanced t ∧ P x
  pure h := by rintro s x t hs ⟨⟩; exact ⟨by sizes_le, hs, h⟩
  bind hf hg := by
    intro s y u hs run
    obtain ⟨⟨x, t⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨le₁, ht, hx⟩ := hf hs first
    obtain ⟨le₂, hu, hy⟩ := hg x hx ht rest
    exact ⟨by sizes_le, hu, hy⟩
  mono h hn hq := by
    intro s x t hs run
    obtain ⟨le, ht, hx⟩ := h hs run
    exact ⟨by sizes_le, ht, hq x hx⟩

variable {α : Type}

/-- An action that keeps the gates, the calls and the shuffles. -/
theorem build_quiet {f : Build α} {P : α → Prop}
    (h : ∀ s x t, f.run s = some (x, t) → t.circuit.gates = s.circuit.gates ∧
      t.circuit.permutations = s.circuit.permutations ∧ t.circuit.shuffles = s.circuit.shuffles ∧ P x) :
    costs f 0 P := by
  intro s x t hs run
  obtain ⟨g, p, sh, hx⟩ := h s x t run
  exact ⟨by simp only [sizesOf, g, p, sh]; sizes_le, fun r hr ↦ hs r (sh ▸ hr), hx⟩

theorem get_build : Costs (get : Build Builder) 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, trivial⟩

theorem modify_build {f : Builder → Builder} (h : ∀ b, (f b).circuit = b.circuit) :
    Costs (modify f : Build PUnit) 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨by rw [h], by rw [h], by rw [h], trivial⟩

theorem failure_costs {n : Sizes} {P : α → Prop} : costs (failure : Build α) n P := by
  intro _ _ _ _ run; simp only [StateT.run_failure] at run; cases run

theorem guard_costs (p : Prop) [Decidable p] : costs (guard p : Build Unit) 0 fun _ ↦ p := by
  unfold guard; split
  · exact Counted.pure ‹p›
  · exact failure_costs

theorem option_costs (o : Option α) : Costs (liftM o : Build α) 0 :=
  build_quiet fun _ _ _ run ↦ by cases o <;> cases run; exact ⟨rfl, rfl, rfl, trivial⟩

theorem free_costs (v : UInt64) : Costs (Word.free v) 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, trivial⟩

theorem constant_costs (v : UInt64) : Costs (Word.constant v) 0 := by
  unfold Word.constant
  refine costs_le (n := 0 + 0) (costs_bind get_build fun _ ↦ ?_) (by sizes_le)
  split
  · exact costs_pure _
  · exact costs_le (costs_bind (free_costs v) fun _ ↦ costs_bind (modify_build fun _ ↦ rfl) fun _ ↦ costs_pure _)
      (by sizes_le)

theorem value_costs (i : Word) : Costs (Word.value i) 0 := by
  unfold Word.value; exact costs_le (costs_bind get_build fun _ ↦ option_costs _) (by sizes_le)

theorem expose_costs (i : Word) : Costs (Word.expose i) 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, trivial⟩

theorem join_costs (x y : Word) : Costs (join x y) 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, trivial⟩


theorem vector_mapM {β : Type} {n : Nat} {f : α → Build β} {k : Sizes} (xs : Vector α n)
    (h : ∀ x, Costs (f x) k) : Costs (xs.mapM f) (n • k) := by
  intro s ys t hs run
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have run' : (xs.toList.mapM f).run s = some (ys.toList, t) := by
    rw [← eq]; simp only [StateT.run_map, run]; rfl
  obtain ⟨le, ht, -⟩ := costs_mapM (m := Build) xs.toList (fun x _ ↦ h x) hs run'
  exact ⟨by simpa only [Vector.length_toList] using le, ht, trivial⟩

theorem gate_costs (a b c : Ext) : Costs (gate a b c) ⟨1, 0, 0⟩ := by
  intro s x t hs run
  simp only [gate, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; exact ⟨by simp only [sizesOf, Array.size_push]; sizes_le, hs, trivial⟩
  · obtain ⟨⟨d, u⟩, alloc, last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    obtain ⟨le, hu, -⟩ := vector_mapM (words _) free_costs hs alloc
    exact ⟨by simp only [sizesOf, Array.size_push] at le ⊢; sizes_le, hu, trivial⟩

theorem keccak_costs (input : Lanes) : Costs (keccak_f input) ⟨0, 1, 0⟩ := by
  intro s x t hs run
  simp only [keccak_f, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · obtain ⟨le, ht, -⟩ := vector_mapM _ constant_costs hs run
    exact ⟨by sizes_le, ht, trivial⟩
  · obtain ⟨⟨d, u⟩, alloc, last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    obtain ⟨le, hu, -⟩ := vector_mapM _ free_costs hs alloc
    exact ⟨by simp only [sizesOf, Array.size_push] at le ⊢; sizes_le, hu, trivial⟩

/-- The push of a shuffle whose sides have one length adds its source records. -/
theorem push_costs (sh : Shuffle) (h : sh.src.length = sh.dst.length) :
    Costs (modify fun b ↦ { b with circuit.shuffles := b.circuit.shuffles.push sh } : Build PUnit)
      ⟨0, 0, sh.src.length⟩ := by
  rintro s _ _ hs ⟨⟩
  refine ⟨?_, fun r hr ↦ ?_, trivial⟩
  · simp only [sizesOf, Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    sizes_le
  · rcases Array.mem_push.mp hr with hr | rfl
    · exact hs r hr
    · exact h

/-! ## The walk -/

instance : Counted Walk where
  costs f n P := ∀ t, Ready t → costs (f.run t) n fun (x, u) ↦ Ready u ∧ P x
  pure h t ready := by rw [StateT.run_pure]; exact Counted.pure (m := Build) ⟨ready, h⟩
  bind hf hg t ready := by
    rw [StateT.run_bind]
    exact Counted.bind (hf t ready) fun ⟨x, u⟩ ⟨ru, hx⟩ ↦ hg x hx u ru
  mono h hn hq t ready := Counted.mono (h t ready) hn fun ⟨x, u⟩ ⟨ru, hx⟩ ↦ ⟨ru, hq x hx⟩

theorem lift_costs {f : Build α} {n : Sizes} {P : α → Prop} (h : costs f n P) : costs (liftM f : Walk α) n P := by
  intro t ready
  show costs ((StateT.lift f : Walk α).run t) n _
  rw [StateT.run_lift]
  exact costs_le (Counted.bind h fun x hx ↦
    Counted.pure (m := Build) (P := fun (y : α × Transcript) ↦ Ready y.2 ∧ P y.1) ⟨ready, hx⟩) (by sizes_le)

theorem get_ready : costs (get : Walk Transcript) 0 Ready := by
  intro t ready s x b hs run; cases run; exact ⟨by sizes_le, hs, ready, ready⟩

theorem get_costs : Costs (get : Walk Transcript) 0 := Counted.mono get_ready (Sizes.le_refl _) fun _ _ ↦ trivial

/-- A read of the transcript keeps `Ready` for the rest of the walk. -/
theorem get_bind {g : Transcript → Walk α} {k : Sizes} {Q : α → Prop} (h : ∀ t, Ready t → costs (g t) k Q) :
    costs (get >>= g) k Q :=
  costs_le (Counted.bind get_ready h) (by sizes_le)

theorem set_costs {t : Transcript} (h : Ready t) : Costs (set t : Walk PUnit) 0 := by
  intro _ _ s x b hs run; cases run; exact ⟨by sizes_le, hs, h, trivial⟩

theorem modify_costs {f : Transcript → Transcript} (h : ∀ t, (f t).sponge = t.sponge) :
    Costs (modify f : Walk PUnit) 0 := by
  intro u ready s x b hs run; cases run; exact ⟨by sizes_le, hs, by simp only [Ready, h]; exact ready, trivial⟩

theorem failure_walk {n : Sizes} {P : α → Prop} : costs (failure : Walk α) n P := by
  intro _ _ _ _ _ _ run; simp only [StateT.run_failure] at run; cases run

theorem guard_walk (p : Prop) [Decidable p] : costs (guard p : Walk Unit) 0 fun _ ↦ p := by
  unfold guard; split
  · exact Counted.pure ‹p›
  · exact failure_walk

/-! ## The search -/

/-- Closes `xs.length ≤ k` for a length that does not depend on the results of earlier actions. -/
macro "length_le" : tactic => `(tactic| first
  | exact Nat.le_refl _
  | (simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range,
      List.length_range', List.length_replicate, List.length_reverse, List.length_zipIdx, List.length_zip,
      List.length_take, List.length_drop, Vector.length_toList, Nat.min_self]) <;>
    first | exact Nat.le_refl _ | exact Nat.min_le_left _ _)

/-- The graded lemmas of actions. Each graded lemma adds a rule, and the latest rule is tried first. -/
syntax "count_lemma" : tactic

macro_rules | `(tactic| count_lemma) => `(tactic| first
  | with_reducible apply free_costs | with_reducible apply constant_costs | with_reducible apply value_costs
  | with_reducible apply expose_costs | with_reducible apply join_costs | with_reducible apply gate_costs
  | with_reducible apply keccak_costs | with_reducible apply get_build)

/-- One step of the search for the bound of an action. It tries a step of the monad, a graded lemma, a hypothesis and
a split of a match, in this order. -/
macro "count_step" : tactic => `(tactic| first
  | with_reducible apply get_bind | with_reducible apply costs_bind | with_reducible apply costs_pure
  | with_reducible apply costs_map | with_reducible apply costs_discard | with_reducible apply costs_ite
  | with_reducible apply costs_dite | (with_reducible apply costs_forIn_le); length_le
  | (with_reducible apply costs_foldlM_le); length_le | (with_reducible apply costs_mapM_le); length_le
  | with_reducible apply vector_mapM | with_reducible apply lift_costs | with_reducible apply get_costs
  | (with_reducible apply set_costs); assumption | (with_reducible apply modify_costs); intro _; rfl
  | (with_reducible apply modify_build); intro _; rfl
  | with_reducible apply guard_costs | with_reducible apply guard_walk | with_reducible apply option_costs
  | with_reducible exact failure_costs (n := 0) | with_reducible exact failure_walk (n := 0)
  | count_lemma | assumption | with_reducible exact trivial | with_reducible intro _ | split)

/-- Closes `Costs f n` for a stated `n`. The search finds a bound, and `omega` compares it with `n`. -/
macro "count_auto" : tactic => `(tactic| ((try dsimp only) <;> (repeat' split) <;>
  (apply Counted.mono; (repeat count_step); sizes_le; (intro _ _; trivial))))

end VerifierCircuit.Count

end
