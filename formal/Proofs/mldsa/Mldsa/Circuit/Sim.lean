-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Mldsa.Circuit.Gb
public import Membership.F0.Chi.BridgeLoops
public import Mldsa.Shake.Gadgets

@[expose] public section

/-!
# The Statement's gadgets and the proofs' builder, step by step: the simulation

The Statement's ML-DSA circuit (`Spec.Mldsa.Circuit`, `GbM`: a state `Gb` of rows from row `8` on, bit rows,
equalities, caches) and the proofs' builder (`Membership.F0.ChiCircuit.BuildM`, a state of rows from row `0`, the
anchors idle, and input rows), in which `Mldsa.Shake` (`Gb.xor`, `Gb.chi`, `Gb.keccakF`, `Gb.shake256`) states what the
rows compute. `gTr` reads a `Gb` as a builder: the `8` idle anchors, then its rows read by `rowTr`, its bit rows as
the inputs (what `Gb::finish` replays). **`SimG p q R`**: run from any `Gb`, `p` and `q` (from `gTr g`) end in states
related by `gTr` and with results related by `R`. The gadgets are simulated (`sim_row`, `sim_not`,
`sim_xor`, `sim_chi`, `sim_require`), simulations compose (`SimG.bind`), and loops simulate (`simG_forIn`,
`simG_forIn_foldlM`, `simG_foldlM`, `simG_fill`, `simG_fill2`): membership's bridge (`Membership.F0.ChiBridge`) for
the Statement's other builder, here for `GbM`, with `Membership.F0.ChiBridge`'s `srcTr`, `rowTr` and `Ow`.
-/

namespace Mldsa.Circuit

open Membership.F0
open Membership.F0.ChiBridge (srcTr rowTr Ow crun_bind crun_pure forIn_range)
open Spec.Mldsa.Circuit (Gb GbM)

/-! ## Reading a `Gb` as a builder -/

/-- A `Gb` as the proofs' builder: the idle anchors, then its rows read by `rowTr`; its bit rows the inputs. -/
def gTr (g : Gb) : ChiCircuit.Builder :=
  ⟨Array.replicate ChiCircuit.publicRows ChiCircuit.Row.idle ++ g.rows.map rowTr, g.bitRows⟩

/-- The builder's rows count is the `Gb`'s next row. -/
theorem gTr_size (g : Gb) : (gTr g).rows.size = Spec.Membership.publicRows + g.rows.size := by
  simp [gTr, ChiCircuit.publicRows, Spec.Membership.publicRows, Spec.Membership.publicWords]

/-- Run a gadget from a `Gb`. -/
def grun {α : Type} (p : GbM α) (g : Gb) : α × Gb := (p.run g).run

/-- **`q` simulates `p`**: from every `Gb`, the run of `q` from `gTr g` ends in `gTr` of the run of `p`'s state, the
two results related by `R`. -/
def SimG {α β : Type} (p : GbM α) (q : ChiCircuit.BuildM β) (R : α → β → Prop) : Prop :=
  ∀ g, R (grun p g).1 (ChiCircuit.runBuild q (gTr g)).1 ∧
    (ChiCircuit.runBuild q (gTr g)).2 = gTr (grun p g).2

theorem grun_bind {α β : Type} (p : GbM α) (f : α → GbM β) (g : Gb) :
    grun (p >>= f) g = grun (f (grun p g).1) (grun p g).2 := rfl

theorem SimG.bind {α β γ δ : Type} {p : GbM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → GbM γ} {q' : β → ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : SimG p q R) (h' : ∀ a c, R a c → SimG (p' a) (q' c) R') :
    SimG (p >>= p') (q >>= q') R' := by
  intro g
  obtain ⟨h1, h2⟩ := h g
  obtain ⟨h3, h4⟩ := h' _ _ h1 (grun p g).2
  rw [grun_bind, crun_bind, h2]
  exact ⟨h3, h4⟩

theorem SimG.pure {α β : Type} {R : α → β → Prop} {a : α} {c : β} (h : R a c) :
    SimG (Pure.pure a : GbM α) (Pure.pure c : ChiCircuit.BuildM β) R :=
  fun _ => ⟨h, rfl⟩

theorem SimG.mono {α β : Type} {p : GbM α} {q : ChiCircuit.BuildM β}
    {R R' : α → β → Prop} (h : SimG p q R) (h' : ∀ a c, R a c → R' a c) : SimG p q R' :=
  fun g => ⟨h' _ _ (h g).1, (h g).2⟩

/-- A Statement step against `pure` on the builder's side. -/
theorem SimG.bind_left {α β γ : Type} {p : GbM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → GbM γ} {R' : γ → β → Prop} (h : SimG p q R)
    (h' : ∀ a c, R a c → SimG (p' a) (Pure.pure c) R') : SimG (p >>= p') q R' := by
  rw [← bind_pure q]
  exact h.bind h'

/-- A Statement step simulated by a pure value, then the rest. -/
theorem SimG.bind_pure_left {α β γ δ : Type} {p : GbM α} {c : β}
    {R : α → β → Prop} {p' : α → GbM γ} {q : ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : SimG p (Pure.pure c) R) (h' : ∀ a, R a c → SimG (p' a) q R') :
    SimG (p >>= p') q R' := by
  intro g
  obtain ⟨h1, h2⟩ := h g
  rw [crun_pure] at h1 h2
  simp only at h1 h2
  rw [grun_bind, h2]
  exact h' _ h1 _

/-- The builder's result mapped. -/
theorem SimG.pure_map {α β γ : Type} {p : GbM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {R' : α → γ → Prop} (f : β → γ) (h : SimG p q R)
    (h' : ∀ a c, R a c → R' a (f c)) : SimG p (f <$> q) R' := by
  rw [map_eq_pure_bind, ← bind_pure p]
  exact h.bind fun a c hac => SimG.pure (h' a c hac)

/-- A simulation whose results are read by `srcTr`. -/
abbrev SimS (p : GbM Spec.Membership.Src) (q : ChiCircuit.BuildM ChiCircuit.Src) : Prop :=
  SimG p q fun a c => c = srcTr a

/-! ## The gadgets -/

/-- `Gb.row` is the builder's `row`. -/
theorem sim_row (x y c : Spec.Membership.Src) :
    SimS (Gb.row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c)) := by
  intro g
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (gTr g).rows.size = srcTr (.row (Spec.Membership.publicRows + g.rows.size))
    rw [gTr_size]
    rfl
  · show (⟨(gTr g).rows.push ⟨srcTr x, srcTr y, srcTr c⟩, g.bitRows⟩ : ChiCircuit.Builder) =
      gTr { g with rows := g.rows.push ⟨x, y, c⟩ }
    simp [gTr, Array.map_push, rowTr, Array.push_append]

/-- `Gb.not` is the builder's `notG`. -/
theorem sim_not (a : Spec.Membership.Src) : SimS (Gb.not a) (ChiCircuit.Builder.notG (srcTr a)) := by
  cases a with
  | zero => exact SimG.pure rfl
  | one => exact SimG.pure rfl
  | three => exact sim_row .zero .one .three
  | row r => exact sim_row .zero .one (.row r)
  | free => exact sim_row .zero .one .free

/-- `Gb.xor` is `Mldsa.Shake.Gb.xor` (both with the `a = b` arm). -/
theorem sim_xor (a b : Spec.Membership.Src) :
    SimS (Gb.xor a b) (Mldsa.Shake.Gb.xor (srcTr a) (srcTr b)) := by
  cases a <;> cases b
  all_goals first
    | exact SimG.pure rfl
    | exact sim_not _
    | (simp only [Gb.xor, Mldsa.Shake.Gb.xor, srcTr, Spec.Membership.Src.row.injEq, ChiCircuit.Src.row.injEq]
       split_ifs <;> first | exact SimG.pure rfl | exact sim_row _ _ _)

/-- `Gb.chi` is `Mldsa.Shake.Gb.chi`. -/
theorem sim_chi (a b c : Spec.Membership.Src) :
    SimS (Gb.chi a b c) (Mldsa.Shake.Gb.chi (srcTr a) (srcTr b) (srcTr c)) := by
  cases b <;> cases c
  all_goals first
    | exact SimG.pure rfl
    | exact sim_xor _ _
    | exact (sim_not _).bind fun _ _ h => h ▸ sim_xor _ _
    | exact sim_row _ _ _

/-- `Gb.require` changes no row: it is `pure ()`. -/
theorem sim_require (b : Bool) : SimG (Gb.require b) (Pure.pure ()) fun _ _ => True := by
  intro g
  refine ⟨trivial, ?_⟩
  unfold Gb.require
  cases b <;> rfl

/-! ## Lists of steps -/

/-- **A `for` loop simulated by a `mapM`**, through an invariant `Inv` on the results so far and the loop's state. -/
theorem simG_forIn {β γ δ : Type} (l : List δ) (F : δ → β → GbM (ForInStep β))
    (g : δ → ChiCircuit.BuildM γ) (Inv : List γ → β → Prop) :
    ∀ (acc : List γ) (init : β), Inv acc init →
      (∀ i (hi : i < l.length) (acc' : List γ) (s : β), acc'.length = acc.length + i → Inv acc' s →
        SimG (F l[i] s) (g l[i]) (fun st v => ∃ s', st = .yield s' ∧ Inv (acc' ++ [v]) s')) →
      SimG (forIn l init F) (l.mapM g) (fun s vs => Inv (acc ++ vs) s ∧ vs.length = l.length) := by
  induction l with
  | nil =>
    intro acc init hinit _
    exact SimG.pure (by simpa using hinit)
  | cons x l ih =>
    intro acc init hinit hstep
    rw [List.forIn_cons, List.mapM_cons]
    refine (hstep 0 (by simp) acc init (by simp) hinit).bind fun st v ⟨s', hst, hinv⟩ => ?_
    subst hst
    have hrest := ih (acc ++ [v]) s' hinv fun i hi acc' s hlen hs =>
      hstep (i + 1) (by simp; omega) acc' s (by simp at hlen; omega) hs
    have : SimG (forIn l s' F) (l.mapM g >>= fun vs => pure (v :: vs))
        (fun s vs => Inv (acc ++ vs) s ∧ vs.length = (x :: l).length) := by
      rw [← bind_pure (forIn l s' F)]
      exact hrest.bind fun s vs h => SimG.pure (by simpa using h)
    exact this

/-- **A `for` loop simulated by a fold**, the states related by `R`. -/
theorem simG_forIn_foldlM {β γ δ : Type} (l : List δ) (F : δ → β → GbM (ForInStep β))
    (g : γ → δ → ChiCircuit.BuildM γ) (R : β → γ → Prop) :
    ∀ (init : β) (init' : γ), R init init' →
      (∀ x ∈ l, ∀ s t, R s t → SimG (F x s) (g t x) (fun st t' => ∃ s', st = .yield s' ∧ R s' t')) →
      SimG (forIn l init F) (l.foldlM g init') R := by
  induction l with
  | nil => intro init init' h _; exact SimG.pure h
  | cons x l ih =>
    intro init init' h hstep
    rw [List.forIn_cons, List.foldlM_cons]
    refine (hstep x (List.mem_cons_self ..) init init' h).bind fun st t ⟨s', hst, hr⟩ => ?_
    subst hst
    exact ih s' t hr fun y hy => hstep y (List.mem_cons_of_mem _ hy)

/-- **A fold simulated by a fold**. -/
theorem simG_foldlM {β γ δ : Type} (l : List δ) (f : β → δ → GbM β)
    (g : γ → δ → ChiCircuit.BuildM γ) (R : β → γ → Prop) :
    ∀ (init : β) (init' : γ), R init init' →
      (∀ x ∈ l, ∀ s t, R s t → SimG (f s x) (g t x) R) →
      SimG (l.foldlM f init) (l.foldlM g init') R := by
  induction l with
  | nil => intro init init' h _; exact SimG.pure h
  | cons x l ih =>
    intro init init' h hstep
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (hstep x (List.mem_cons_self ..) init init' h).bind fun s t hr =>
      ih s t hr fun y hy => hstep y (List.mem_cons_of_mem _ hy)

/-- **Filling `n` entries from `o`**, the `z`-th the result of `body z` on the array so far. -/
theorem simG_fill (n : ℕ) (c₀ : Array Spec.Membership.Src) (o : ℕ) (ho : o + n ≤ c₀.size)
    (pos : ℕ → ℕ) (hpos : ∀ z, pos z = o + z)
    (body : ℕ → Array Spec.Membership.Src → GbM Spec.Membership.Src)
    (G : ℕ → ChiCircuit.BuildM ChiCircuit.Src)
    (hbody : ∀ z < n, ∀ acc s, acc.length = o + z → Ow c₀ acc s → SimS (body z s) (G z))
    (acc₀ : List ChiCircuit.Src) (hacc : acc₀.length = o) (s₀ : Array Spec.Membership.Src)
    (hs₀ : Ow c₀ acc₀ s₀) :
    SimG (forIn [:n] s₀ fun z s => do
        let v ← body z s
        pure (ForInStep.yield (s.set! (pos z) v)))
      ((List.range n).mapM G) (fun s vs => Ow c₀ (acc₀ ++ vs) s ∧ vs.length = n) := by
  rw [forIn_range]
  refine (simG_forIn (List.range n) _ G (Ow c₀) acc₀ s₀ hs₀ fun i hi acc s hlen hs => ?_).mono
    fun s vs h => ⟨h.1, by simpa using h.2⟩
  simp only [List.length_range] at hi
  simp only [List.getElem_range]
  refine (hbody i hi acc s (by omega) hs).bind_left fun v c hvc => SimG.pure ⟨_, rfl, ?_⟩
  subst hvc
  rw [hpos, show o + i = acc.length by omega]
  exact hs.set (by omega) v

/-- **Filling `A` blocks of `64` entries from `base`**. -/
theorem simG_fill2 (A : ℕ) (c₀ : Array Spec.Membership.Src) (base : ℕ) (hA : base + 64 * A ≤ c₀.size)
    (pos : ℕ → ℕ → ℕ) (hpos : ∀ x z, pos x z = base + (64 * x + z))
    (body : ℕ → ℕ → Array Spec.Membership.Src → GbM Spec.Membership.Src)
    (G : ℕ → ℕ → ChiCircuit.BuildM ChiCircuit.Src)
    (hbody : ∀ x < A, ∀ z < 64, ∀ acc s, acc.length = base + (64 * x + z) → Ow c₀ acc s →
      SimS (body x z s) (G x z))
    (acc₀ : List ChiCircuit.Src) (hacc : acc₀.length = base) (s₀ : Array Spec.Membership.Src)
    (hs₀ : Ow c₀ acc₀ s₀) :
    SimG (forIn [:A] s₀ fun x s => do
        let s ← forIn [:64] s fun z s => do
          let v ← body x z s
          pure (ForInStep.yield (s.set! (pos x z) v))
        pure (ForInStep.yield s))
      ((List.range A).mapM fun x => (List.range 64).mapM (G x))
      (fun s vss => Ow c₀ (acc₀ ++ vss.flatten) s ∧ vss.flatten.length = 64 * A) := by
  rw [forIn_range]
  refine (simG_forIn (List.range A) _ _
    (fun vss s => Ow c₀ (acc₀ ++ vss.flatten) s ∧ vss.flatten.length = 64 * vss.length) [] s₀
    ⟨by simpa using hs₀, by simp⟩ fun i hi acc s hlen hs => ?_).mono
    fun s vss h => ⟨by simpa using h.1.1, by simpa [h.2] using h.1.2⟩
  simp only [List.length_range] at hi
  simp only [List.length_nil, Nat.zero_add] at hlen
  simp only [List.getElem_range]
  refine (simG_fill 64 c₀ (base + 64 * i) (by
      have : i + 1 ≤ A := hi
      omega) (pos i) (fun z => by rw [hpos]; omega)
    (body i) (G i) (fun z hz acc' s' hl hs' => hbody i hi z hz acc' s' (by rw [hl]; omega) hs')
    (acc₀ ++ acc.flatten) (by simp [hacc, hs.2, hlen]) s hs.1).bind_left
    fun s' vs h => SimG.pure ⟨s', rfl, ?_, ?_⟩
  · simpa [List.append_assoc] using h.1
  · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, hs.2, h.2, hlen, List.length_singleton]
    ring

end Mldsa.Circuit

end
