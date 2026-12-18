-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the private emulation of the programming is close to the simulator's world, but for
-- a bad programming (`trueG`'s flag). After `EmulateShadow.close_both2` (static edges), here the programmed edges
-- grow along the run and the emulation keeps a log for each direction.
import ZK5End.MultiFree

/-!
# The emulation is close to the simulator's world

For a free program `Z` (`FSpec`), the simulator's world with its ghost (`trueG`, from `((E, P₀), g)`) and the private
emulation run in the simulator's model (`emulF P₀`, from `(Layer.empty, E)`) give outputs within

  `Qπ · (D · cInv) + Pr[trueG's flag]`,

both ways (**`close_core`**, **`close_emulate`**): `Qπ` the calls of `π`, `π⁻¹`, `D` bounding the programmed edges,
`cInv = 1/(2^1600 − Lmax)` (a fresh answer of the emulation may land on a programmed output; the simulator's world's
avoids them). The proof keeps an invariant (`Inv`): the two worlds' lookups agree in both directions (`fwd`, `inv`),
the logs hold the underlying answers (`lf`, `li`), and every edge of the state whose input is not one of the last
mark's or an inverse call's since is in the forward log with its output (`shadow`); `P₀ ⊆ ref`. A programming keeps it
unless one of its edges has its input an input of `ref` or of an inverse call since the mark, or its output an output
of `ref` or of the state (`badProg`, which sets the flag).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (CloseF)
open PcsQuotient.EndToEnd.Eager (forwardLookup_mem inverseLookup_mem)
open V5zCore.PlainZkTable.Emulate (cInv closeUA forwardLookup_append inverseLookup_append fl_none il_none
  permWith_fwd_some permWith_fwd_none permWith_inv_some permWith_inv_none)
open V5zCore.PlainZkTable.Emulate (fl_cons_self fl_cons_ne il_cons_self il_cons_ne fl_none_of il_none_of)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### Lookups -/

theorem fl_mem_dom {l : PE} {x y : KeccakState} (h : forwardLookup l x = some y) : x ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨_, forwardLookup_mem h, rfl⟩

theorem il_mem_rng {l : PE} {x y : KeccakState} (h : inverseLookup l y = some x) : y ∈ l.map Prod.snd :=
  List.mem_map.2 ⟨_, inverseLookup_mem h, rfl⟩

theorem fl_eq_none {l : PE} {x : KeccakState} (h : x ∉ l.map Prod.fst) : forwardLookup l x = none :=
  fl_none_of fun e he hx ↦ h (List.mem_map.2 ⟨e, he, hx⟩)

theorem il_eq_none {l : PE} {y : KeccakState} (h : y ∉ l.map Prod.snd) : inverseLookup l y = none :=
  il_none_of fun e he hy ↦ h (List.mem_map.2 ⟨e, he, hy⟩)

theorem or_eq_none {a b : Option KeccakState} (h : a.or b = none) : a = none ∧ b = none := by
  cases a <;> cases b <;> simp_all

/-! ### The invariant -/

/-- **The invariant** between the simulator's world (own edges `E`, programmed `l.V ++ P₀`, ghost `g`) and the
emulation (layer `l`, edges `E`). -/
structure Inv (P₀ E : PE) (g : Ghost) (l : Layer) : Prop where
  fwd : ∀ x, forwardLookup (E ++ (l.V ++ P₀)) x =
    (forwardLookup l.Lf x).or ((forwardLookup l.V x).or (forwardLookup (E ++ P₀) x))
  inv : ∀ y, inverseLookup (E ++ (l.V ++ P₀)) y =
    (inverseLookup l.Li y).or ((inverseLookup l.V y).or (inverseLookup (E ++ P₀) y))
  lf : ∀ e ∈ l.Lf, forwardLookup (E ++ P₀) e.1 = some e.2
  li : ∀ e ∈ l.Li, inverseLookup (E ++ P₀) e.2 = some e.1
  shadow : ∀ x, x ∉ (g.ref ++ g.invNew).map Prod.fst → forwardLookup E x = forwardLookup l.Lf x
  ref : ∀ e ∈ P₀, e ∈ g.ref

theorem inv_init (P₀ E : PE) : Inv P₀ E ⟨E ++ P₀, [], false⟩ Layer.empty where
  fwd x := by simp [Layer.empty, forwardLookup]
  inv y := by simp [Layer.empty, inverseLookup]
  lf e he := by simp [Layer.empty] at he
  li e he := by simp [Layer.empty] at he
  shadow x hx := by
    have : x ∉ E.map Prod.fst := fun h ↦ hx (by simp only [List.map_append, List.mem_append] at h ⊢; tauto)
    rw [fl_eq_none this]
    rfl
  ref e he := List.mem_append_right _ he

theorem Inv.lf_dom {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {x : KeccakState}
    (hx : x ∈ l.Lf.map Prod.fst) : x ∈ (E ++ P₀).map Prod.fst := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact fl_mem_dom (h.lf e he)

theorem Inv.li_rng {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {y : KeccakState}
    (hy : y ∈ l.Li.map Prod.snd) : y ∈ (E ++ P₀).map Prod.snd := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  exact il_mem_rng (h.li e he)

theorem Inv.invNew {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) (e : KeccakState × KeccakState) :
    Inv P₀ E { g with invNew := e :: g.invNew } l where
  fwd := h.fwd
  inv := h.inv
  lf := h.lf
  li := h.li
  shadow x hx := h.shadow x fun h' ↦ hx (by
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h' ⊢; tauto)
  ref := h.ref

theorem Inv.flag {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) (b : Bool) :
    Inv P₀ E { g with flag := b } l :=
  ⟨h.fwd, h.inv, h.lf, h.li, h.shadow, h.ref⟩

theorem Inv.mark {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) :
    Inv P₀ E { g with ref := E ++ (l.V ++ P₀), invNew := [] } l where
  fwd := h.fwd
  inv := h.inv
  lf := h.lf
  li := h.li
  shadow x hx := by
    simp only [List.append_nil] at hx
    have hE : x ∉ E.map Prod.fst := fun h' ↦ hx (by simp only [List.map_append, List.mem_append]; tauto)
    have hL : x ∉ l.Lf.map Prod.fst := fun h' ↦ hx (by
      have := h.lf_dom h'
      simp only [List.map_append, List.mem_append] at this ⊢; tauto)
    rw [fl_eq_none hE, fl_eq_none hL]
  ref e he := List.mem_append_right _ (List.mem_append_right _ he)

/-- An underlying forward answer logged. -/
theorem Inv.hitF {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {x y : KeccakState}
    (hLf : forwardLookup l.Lf x = none) (hV : forwardLookup l.V x = none)
    (hy : forwardLookup (E ++ P₀) x = some y) : Inv P₀ E g { l with Lf := (x, y) :: l.Lf } where
  fwd x' := by
    by_cases hx : x = x'
    · subst hx
      rw [h.fwd x, hLf, hV, hy, fl_cons_self]
      rfl
    · rw [h.fwd x', fl_cons_ne _ hx]
  inv := h.inv
  lf e he := by
    rcases List.mem_cons.1 he with rfl | he
    · exact hy
    · exact h.lf e he
  li := h.li
  shadow x' hx' := by
    by_cases hx : x = x'
    · subst hx
      rw [fl_cons_self]
      rw [forwardLookup_append] at hy
      cases hE : forwardLookup E x with
      | some y' => rw [hE, Option.some_or] at hy; rw [hy]
      | none =>
        rw [hE, Option.none_or] at hy
        exact absurd (by
          have := h.ref _ (forwardLookup_mem hy)
          simp only [List.map_append, List.mem_append, List.mem_map]
          exact Or.inl ⟨_, this, rfl⟩) hx'
    · rw [fl_cons_ne _ hx]
      exact h.shadow x' hx'
  ref := h.ref

/-- An underlying inverse answer logged. -/
theorem Inv.hitI {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {x y : KeccakState}
    (hLi : inverseLookup l.Li y = none) (hV : inverseLookup l.V y = none)
    (hx : inverseLookup (E ++ P₀) y = some x) : Inv P₀ E g { l with Li := (x, y) :: l.Li } where
  fwd := h.fwd
  inv y' := by
    by_cases hy : y = y'
    · subst hy
      rw [h.inv y, hLi, hV, hx, il_cons_self]
      rfl
    · rw [h.inv y', il_cons_ne _ hy]
  lf := h.lf
  li e he := by
    rcases List.mem_cons.1 he with rfl | he
    · exact hx
    · exact h.li e he
  shadow := h.shadow
  ref := h.ref

/-- A fresh forward answer outside the recorded outputs. -/
theorem Inv.freshF {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {x z : KeccakState}
    (hx : forwardLookup (E ++ (l.V ++ P₀)) x = none) (hz : z ∉ (E ++ (l.V ++ P₀)).map Prod.snd) :
    Inv P₀ ((x, z) :: E) g { l with Lf := (x, z) :: l.Lf } := by
  have h3 := h.fwd x
  rw [hx] at h3
  obtain ⟨hLf, h4⟩ := or_eq_none h3.symm
  obtain ⟨hV, hEP⟩ := or_eq_none h4
  have hzEP : z ∉ (E ++ P₀).map Prod.snd := fun h' ↦ hz (by
    simp only [List.map_append, List.mem_append] at h' ⊢; tauto)
  have hzV : z ∉ l.V.map Prod.snd := fun h' ↦ hz (by
    simp only [List.map_append, List.mem_append] at h' ⊢; tauto)
  refine ⟨fun x' ↦ ?_, fun y' ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun x' hx' ↦ ?_, h.ref⟩
  · simp only [List.cons_append]
    by_cases hxx : x = x'
    · subst hxx
      rw [fl_cons_self, fl_cons_self]
      rfl
    · rw [fl_cons_ne _ hxx, fl_cons_ne _ hxx, fl_cons_ne _ hxx]
      exact h.fwd x'
  · simp only [List.cons_append]
    by_cases hzz : z = y'
    · subst hzz
      rw [il_cons_self, il_cons_self, il_eq_none (fun h' ↦ hzEP (h.li_rng h')), il_eq_none hzV]
      rfl
    · rw [il_cons_ne _ hzz, il_cons_ne _ hzz]
      exact h.inv y'
  · simp only [List.cons_append]
    rcases List.mem_cons.1 he with rfl | he
    · exact fl_cons_self _ _ _
    · have hne : x ≠ e.1 := fun hxe ↦ by
        have := fl_mem_dom (h.lf e he)
        rw [← hxe] at this
        exact fl_none hEP _ (forwardLookup_mem (h.lf e he)) hxe.symm
      rw [fl_cons_ne _ hne]
      exact h.lf e he
  · simp only [List.cons_append]
    have hne : z ≠ e.2 := fun hze ↦ hzEP (hze ▸ h.li_rng (List.mem_map.2 ⟨e, he, rfl⟩))
    rw [il_cons_ne _ hne]
    exact h.li e he
  · by_cases hxx : x = x'
    · subst hxx
      rw [fl_cons_self, fl_cons_self]
    · rw [fl_cons_ne _ hxx, fl_cons_ne _ hxx]
      exact h.shadow x' hx'

/-- A fresh inverse answer outside the recorded inputs. -/
theorem Inv.freshI {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {y w : KeccakState}
    (hy : inverseLookup (E ++ (l.V ++ P₀)) y = none) (hw : w ∉ (E ++ (l.V ++ P₀)).map Prod.fst) :
    Inv P₀ ((w, y) :: E) { g with invNew := (w, y) :: g.invNew } { l with Li := (w, y) :: l.Li } := by
  have h3 := h.inv y
  rw [hy] at h3
  obtain ⟨hLi, h4⟩ := or_eq_none h3.symm
  obtain ⟨hV, hEP⟩ := or_eq_none h4
  have hwEP : w ∉ (E ++ P₀).map Prod.fst := fun h' ↦ hw (by
    simp only [List.map_append, List.mem_append] at h' ⊢; tauto)
  have hwV : w ∉ l.V.map Prod.fst := fun h' ↦ hw (by
    simp only [List.map_append, List.mem_append] at h' ⊢; tauto)
  refine ⟨fun x' ↦ ?_, fun y' ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun x' hx' ↦ ?_, h.ref⟩
  · simp only [List.cons_append]
    by_cases hww : w = x'
    · subst hww
      rw [fl_cons_self, fl_cons_self, fl_eq_none (fun h' ↦ hwEP (h.lf_dom h')), fl_eq_none hwV]
      rfl
    · rw [fl_cons_ne _ hww, fl_cons_ne _ hww]
      exact h.fwd x'
  · simp only [List.cons_append]
    by_cases hyy : y = y'
    · subst hyy
      rw [il_cons_self, il_cons_self, il_cons_self]
      rfl
    · rw [il_cons_ne _ hyy, il_cons_ne _ hyy, il_cons_ne _ hyy]
      exact h.inv y'
  · simp only [List.cons_append]
    have hne : w ≠ e.1 := fun hwe ↦ hwEP (hwe ▸ h.lf_dom (List.mem_map.2 ⟨e, he, rfl⟩))
    rw [fl_cons_ne _ hne]
    exact h.lf e he
  · simp only [List.cons_append]
    rcases List.mem_cons.1 he with rfl | he
    · exact il_cons_self _ _ _
    · have hne : y ≠ e.2 := fun hye ↦ il_none hEP _ (inverseLookup_mem (h.li e he)) hye.symm
      rw [il_cons_ne _ hne]
      exact h.li e he
  · have hxw : w ≠ x' := fun hwx ↦ hx' (by
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]; tauto)
    rw [fl_cons_ne _ hxw]
    exact h.shadow x' fun h' ↦ hx' (by
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h' ⊢; tauto)

/-- **A programming that is not bad keeps the invariant.** -/
theorem Inv.prog {P₀ E : PE} {g : Ghost} {l : Layer} (h : Inv P₀ E g l) {V : PE}
    (hb : ¬ badProg V g.ref g.invNew E) (b : Bool) :
    Inv P₀ E { g with flag := b } { l with V := V ++ l.V } := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, h.lf, h.li, h.shadow, h.ref⟩
  · simp only [List.append_assoc, forwardLookup_append]
    cases hVx : forwardLookup V x with
    | some v =>
      have hx : x ∉ (g.ref ++ g.invNew).map Prod.fst := fun hx ↦
        hb ⟨_, forwardLookup_mem hVx, Or.inl hx⟩
      rw [h.shadow x hx]
      cases forwardLookup l.Lf x <;> rfl
    | none =>
      have := h.fwd x
      simp only [forwardLookup_append] at this
      simpa only [Option.none_or] using this
  · simp only [List.append_assoc, inverseLookup_append]
    cases hVy : inverseLookup V y with
    | some v =>
      have hy : y ∉ (g.ref ++ E).map Prod.snd := fun hy ↦ hb ⟨_, inverseLookup_mem hVy, Or.inr hy⟩
      have hE : inverseLookup E y = none := il_eq_none fun h' ↦ hy (by
        simp only [List.map_append, List.mem_append]; tauto)
      have hLi : inverseLookup l.Li y = none := il_eq_none fun h' ↦ hy (by
        have := h.li_rng h'
        simp only [List.map_append, List.mem_append, List.mem_map] at this ⊢
        rcases this with this | ⟨e, he, rfl⟩
        · exact Or.inr this
        · exact Or.inl ⟨e, h.ref e he, rfl⟩)
      rw [hE, hLi]
      rfl
    | none =>
      have := h.inv y
      simp only [inverseLookup_append] at this
      simpa only [Option.none_or] using this


/-! ### Steps -/

section Steps

variable {γ β : Type}

theorem tsum_err (X : ProbComp γ) (a : ℝ≥0∞) (f : γ → ℝ≥0∞) :
    ∑' u, Pr{let y ← X}[y = u] * (a + f u) = a + ∑' u, Pr{let y ← X}[y = u] * f u := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **A common draw**, both ways, the continuations' errors averaged. -/
theorem close_same (X : ProbComp γ) (f₁ f₂ : γ → ProbComp β) (a : ℝ≥0∞) (fl : γ → ℝ≥0∞)
    (h : ∀ u, CloseF (f₁ u) (f₂ u) (a + fl u) ∧ CloseF (f₂ u) (f₁ u) (a + fl u)) :
    CloseF (X >>= f₁) (X >>= f₂) (a + ∑' u, Pr{let y ← X}[y = u] * fl u) ∧
      CloseF (X >>= f₂) (X >>= f₁) (a + ∑' u, Pr{let y ← X}[y = u] * fl u) := by
  rw [← tsum_err]
  exact ⟨CloseF.bind_left X _ fun u ↦ (h u).1, CloseF.bind_left X _ fun u ↦ (h u).2⟩

/-- **A fresh draw**, both ways: the simulator's world's outside `l₁`, the emulation's outside `l₂ ⊆ l₁`, the
difference in `Vout`; the continuations' errors averaged over the simulator's world's draw. -/
theorem close_fresh2 {S : Type} [DecidableEq S] [Fintype S] [SampleableType S] {l₁ l₂ Vout : List S} {Lmax : ℕ}
    (hsub : ∀ y ∈ l₂, y ∈ l₁)
    (hex : ∀ y ∈ l₁, y ∉ l₂ → y ∈ Vout) (hl₁ : l₁.length ≤ Lmax) (hl₂ : l₂.length ≤ Lmax)
    (hL : Lmax < Fintype.card S) (f₁ f₂ : S → ProbComp β) (ε : S → ℝ≥0∞)
    (h : ∀ y, y ∉ l₁ → CloseF (f₁ y) (f₂ y) (ε y) ∧ CloseF (f₂ y) (f₁ y) (ε y)) :
    CloseF (uniformAvoiding l₁ >>= f₁) (uniformAvoiding l₂ >>= f₂)
        ((∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * ε y) + Vout.length * cInv S Lmax) ∧
      CloseF (uniformAvoiding l₂ >>= f₂) (uniformAvoiding l₁ >>= f₁)
        ((∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * ε y) + Vout.length * cInv S Lmax) := by
  have hU := closeUA hsub hex hl₁ hl₂ hL
  have hfree : ∀ y, y ∈ l₁ → Pr{let z ← uniformAvoiding l₁}[z = y] = 0 := fun y hy ↦ by
    rw [V5zCore.PlainZkTable.Emulate.prEvent_uA l₁ (hl₁.trans_lt hL)]; simp [hy]
  let ε' : S → ℝ≥0∞ := fun y ↦ if y ∈ l₁ then 1 else ε y
  have he : ∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * ε' y = ∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * ε y :=
    tsum_congr fun y ↦ by
      by_cases hy : y ∈ l₁
      · simp only [ε', hy, ↓reduceIte, hfree y hy, zero_mul]
      · simp only [ε', hy, ↓reduceIte]
  have h₁ : ∀ y, CloseF (f₁ y) (f₂ y) (ε' y) := fun y ↦ by
    by_cases hy : y ∈ l₁
    · simp only [ε', hy, ↓reduceIte]; exact CloseF.of_one_le le_rfl
    · simp only [ε', hy, ↓reduceIte]; exact (h y hy).1
  have h₂ : ∀ y, CloseF (f₂ y) (f₁ y) (ε' y) := fun y ↦ by
    by_cases hy : y ∈ l₁
    · simp only [ε', hy, ↓reduceIte]; exact CloseF.of_one_le le_rfl
    · simp only [ε', hy, ↓reduceIte]; exact (h y hy).2
  constructor
  · have := (CloseF.bind_left (uniformAvoiding l₁) ε' h₁).trans (CloseF.bind_right hU.1 f₂)
    rwa [he] at this
  · have := (CloseF.bind_right hU.2 f₂).trans (CloseF.bind_left (uniformAvoiding l₁) ε' h₂)
    rw [he] at this
    exact this.mono (le_of_eq (add_comm _ _))

end Steps

/-! ### The flag stays -/

theorem flag_stays {α : Type} (Z : OracleComp FSpec α) (st : SimState × Ghost) (h : st.2.flag = true) :
    ∀ z ∈ support ((simulateQ trueG Z).run st), z.2.2.flag = true := by
  refine Common.forall_mem_support_run_of_bad trueG (fun s ↦ s.2.flag = true) ?_ Z h
  intro q s hs z hz
  rcases q with (n | (x | y)) | (V | u)
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [hs]
  · simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs

theorem prFlag_eq_one {α : Type} (Z : OracleComp FSpec α) (st : SimState × Ghost) (h : st.2.flag = true) :
    Pr{let z ← (simulateQ trueG Z).run st}[z.2.2.flag = true] = 1 := by
  rw [prEvent_congr_of_support _ _ (fun _ ↦ True) fun z hz ↦ ⟨fun _ ↦ trivial, fun _ ↦ flag_stays Z st h z hz⟩]
  exact OracleComp.prEvent_true_eq_one _

theorem run_qbF {σ β : Type} (I : QueryImpl FSpec (StateT σ ProbComp)) (q : FSpec.Domain)
    (k : FSpec.Range q → OracleComp FSpec β) (s : σ) :
    (simulateQ I (liftM (FSpec.query q) >>= k)).run s = (I q).run s >>= fun z ↦ (simulateQ I (k z.1)).run z.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    StateT.run_bind]


theorem len_mul_le {n D : ℕ} (h : n ≤ D) (c : ℝ≥0∞) : (n : ℝ≥0∞) * c ≤ D * c := by gcongr

theorem sub_one_add {Q : ℕ} (h : 1 ≤ Q) : ((Q - 1 : ℕ) : ℝ≥0∞) + 1 = Q := by
  exact_mod_cast Nat.sub_add_cancel h

theorem err_le {S v c : ℝ≥0∞} {Q : ℕ} (hQ : 1 ≤ Q) (hv : v ≤ c) : ((Q - 1 : ℕ) : ℝ≥0∞) * c + S + v ≤ Q * c + S :=
  calc ((Q - 1 : ℕ) : ℝ≥0∞) * c + S + v ≤ ((Q - 1 : ℕ) : ℝ≥0∞) * c + S + c := add_le_add_right hv _
    _ = (((Q - 1 : ℕ) : ℝ≥0∞) + 1) * c + S := by ring
    _ = Q * c + S := by rw [sub_one_add hQ]

/-! ### The two worlds -/

/-- The simulator's world's flag probability. -/
abbrev prFlag {α : Type} (Z : OracleComp FSpec α) (st : SimState × Ghost) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ trueG Z).run st}[z.2.2.flag = true]

/-- The two outputs. -/
abbrev outT {α : Type} (Z : OracleComp FSpec α) (st : SimState × Ghost) : ProbComp α :=
  Prod.fst <$> (simulateQ trueG Z).run st

abbrev outE (P₀ : PE) {α : Type} (Z : OracleComp FSpec α) (se : Layer × PE) : ProbComp α :=
  Prod.fst <$> (simulateQ (emulF P₀) Z).run se

theorem outT_qb {α : Type} (q : FSpec.Domain) (k : FSpec.Range q → OracleComp FSpec α) (st : SimState × Ghost) :
    outT (liftM (FSpec.query q) >>= k) st = (trueG q).run st >>= fun z ↦ outT (k z.1) z.2 := by
  rw [outT, run_qbF, map_bind]

theorem outE_qb (P₀ : PE) {α : Type} (q : FSpec.Domain) (k : FSpec.Range q → OracleComp FSpec α)
    (se : Layer × PE) :
    outE P₀ (liftM (FSpec.query q) >>= k) se = (emulF P₀ q).run se >>= fun z ↦ outE P₀ (k z.1) z.2 := by
  rw [outE, run_qbF, map_bind]

theorem prFlag_qb {α : Type} (q : FSpec.Domain) (k : FSpec.Range q → OracleComp FSpec α) (st : SimState × Ghost) :
    prFlag (liftM (FSpec.query q) >>= k) st =
      ∑' z, Pr{let w ← (trueG q).run st}[w = z] * prFlag (k z.1) z.2 := by
  rw [prFlag, run_qbF, prEvent_bind_eq_tsum]

theorem prFlag_map_qb {α γ : Type} (q : FSpec.Domain) (k : FSpec.Range q → OracleComp FSpec α)
    (st : SimState × Ghost) (X : ProbComp γ) (h : γ → FSpec.Range q × (SimState × Ghost))
    (hq : (trueG q).run st = h <$> X) :
    prFlag (liftM (FSpec.query q) >>= k) st = ∑' u, Pr{let w ← X}[w = u] * prFlag (k (h u).1) (h u).2 := by
  rw [prFlag, run_qbF, hq, bind_map_left, prEvent_bind_eq_tsum]

theorem prFlag_pure_qb {α : Type} (q : FSpec.Domain) (k : FSpec.Range q → OracleComp FSpec α)
    (st : SimState × Ghost) (z : FSpec.Range q × (SimState × Ghost)) (hq : (trueG q).run st = pure z) :
    prFlag (liftM (FSpec.query q) >>= k) st = prFlag (k z.1) z.2 := by
  rw [prFlag, run_qbF, hq, pure_bind]

open Classical in
/-- **The coupling.** From related states, the simulator's world and the emulation are within
`Qπ · (D · cInv) + Pr[flag]`, both ways. -/
theorem close_core (P₀ : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) (D : ℕ) {α : Type}
    (Z : OracleComp FSpec α) :
    ∀ (Qπ Pv : ℕ) (E : PE) (g : Ghost) (l : Layer),
      QueryCostAtMost Z costPiF Qπ → QueryCostAtMost Z costProgF Pv → Inv P₀ E g l → g.flag = false →
      E.length + l.V.length + P₀.length + Qπ + Pv ≤ Lmax → l.V.length + Pv ≤ D →
      CloseF (outT Z ((E, l.V ++ P₀), g)) (outE P₀ Z (l, E))
          (Qπ * (D * cInv KeccakState Lmax) + prFlag Z ((E, l.V ++ P₀), g)) ∧
        CloseF (outE P₀ Z (l, E)) (outT Z ((E, l.V ++ P₀), g))
          (Qπ * (D * cInv KeccakState Lmax) + prFlag Z ((E, l.V ++ P₀), g)) := by
  set c := D * cInv KeccakState Lmax with hc
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro Qπ Pv E g l _ _ _ _ _ _
    simp only [outT, outE, simulateQ_pure, StateT.run_pure, map_pure]
    exact ⟨(CloseF.refl _).mono bot_le, (CloseF.refl _).mono bot_le⟩
  | query_bind q k ih =>
    intro Qπ Pv E g l hQ hP hI hg hsz hD
    rw [isWeightBound_query_bind_iff] at hQ hP
    rw [outT_qb, outE_qb]
    -- the continuation at a pure step, one call spent (or none)
    have pureStep : ∀ (j : ℕ) (u : FSpec.Range q) (E' : PE) (g' : Ghost) (l' : Layer), j ≤ Qπ →
        QueryCostAtMost (k u) costPiF j → QueryCostAtMost (k u) costProgF (Pv - costProgF q) →
        Inv P₀ E' g' l' → g'.flag = false →
        E'.length + l'.V.length + P₀.length + j + (Pv - costProgF q) ≤ Lmax → l'.V.length + (Pv - costProgF q) ≤ D →
        CloseF (outT (k u) ((E', l'.V ++ P₀), g')) (outE P₀ (k u) (l', E'))
            (Qπ * c + prFlag (k u) ((E', l'.V ++ P₀), g')) ∧
          CloseF (outE P₀ (k u) (l', E')) (outT (k u) ((E', l'.V ++ P₀), g'))
            (Qπ * c + prFlag (k u) ((E', l'.V ++ P₀), g')) := by
      intro j u E' g' l' hj hQ' hP' hI' hg' hsz' hD'
      have h := ih u j (Pv - costProgF q) E' g' l' hQ' hP' hI' hg' hsz' hD'
      have hm : (j : ℝ≥0∞) * c + prFlag (k u) ((E', l'.V ++ P₀), g') ≤
          Qπ * c + prFlag (k u) ((E', l'.V ++ P₀), g') := by gcongr
      exact ⟨h.1.mono hm, h.2.mono hm⟩
    rcases q with (n | (x | y)) | (V | u)
    · -- a coin
      have hT : (trueG (.inl (.inl n))).run ((E, l.V ++ P₀), g) =
          (fun u ↦ (u, ((E, l.V ++ P₀), g))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      have hE : (emulF P₀ (.inl (.inl n))).run (l, E) =
          (fun u ↦ (u, (l, E))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      rw [prFlag_map_qb _ _ _ _ _ hT, hT, hE, bind_map_left, bind_map_left]
      refine close_same _ _ _ _ _ fun u ↦ pureStep Qπ u E g l le_rfl ?_ ?_ hI hg ?_ ?_
      · simpa [costPiF] using hQ.2 u
      · simpa [costProgF] using hP.2 u
      · simpa [costProgF] using hsz
      · simpa [costProgF] using hD
    · -- a forward call
      have hQ1 : 1 ≤ Qπ := by simpa [costPiF] using hQ.1
      have hQk : ∀ u, QueryCostAtMost (k u) costPiF (Qπ - 1) := fun u ↦ by simpa [costPiF] using hQ.2 u
      have hPk : ∀ u, QueryCostAtMost (k u) costProgF (Pv - costProgF (.inl (.inr (.forward x)))) := hP.2
      have hP0 : costProgF (.inl (.inr (.forward x)) : FSpec.Domain) = 0 := rfl
      rcases hfx : forwardLookup (E ++ (l.V ++ P₀)) x with _ | y
      · -- fresh
        have h3 := hI.fwd x
        rw [hfx] at h3
        obtain ⟨hLf, h4⟩ := or_eq_none h3.symm
        obtain ⟨hV, hEP⟩ := or_eq_none h4
        have hT : (trueG (.inl (.inr (.forward x)))).run ((E, l.V ++ P₀), g) =
            (fun z ↦ (z, (((x, z) :: E, l.V ++ P₀), g))) <$>
              uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.snd) := by
          show (fun p ↦ (p.1, ((p.2, l.V ++ P₀), g))) <$> (MerkleHide.permWith (l.V ++ P₀) (.forward x)).run E = _
          rw [permWith_fwd_none hfx, Functor.map_map]
        have hE : (emulF P₀ (.inl (.inr (.forward x)))).run (l, E) =
            (fun z ↦ (z, ({ l with Lf := (x, z) :: l.Lf }, (x, z) :: E))) <$>
              uniformAvoiding ((E ++ P₀).map Prod.snd) := by
          show (match forwardLookup l.Lf x with
            | some y => pure (y, (l, E))
            | none => match forwardLookup l.V x with
              | some y => pure (y, (l, E))
              | none => (fun p : KeccakState × PE ↦ (p.1, ({ l with Lf := (x, p.1) :: l.Lf }, p.2))) <$>
                  (MerkleHide.permWith P₀ (.forward x)).run E) = _
          rw [hLf, hV]
          dsimp only
          rw [permWith_fwd_none hEP, Functor.map_map]
        rw [prFlag_map_qb _ _ _ _ _ hT, hT, hE, bind_map_left, bind_map_left]
        have hsub : ∀ z ∈ (E ++ P₀).map Prod.snd, z ∈ (E ++ (l.V ++ P₀)).map Prod.snd := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (l.V ++ P₀)).map Prod.snd, z ∉ (E ++ P₀).map Prod.snd → z ∈ l.V.map Prod.snd := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz'
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (l.V ++ P₀)).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ P₀).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hcl := close_fresh2 hsub hex hl₁ hl₂ hL _ _
          (fun z ↦ ((Qπ - 1 : ℕ) : ℝ≥0∞) * c + prFlag (k z) (((x, z) :: E, l.V ++ P₀), g)) fun z hz ↦ by
            have := ih z (Qπ - 1) Pv ((x, z) :: E) g { l with Lf := (x, z) :: l.Lf } (hQk z)
              (by simpa [hP0] using hPk z) (hI.freshF hfx hz) hg (by simp only [List.length_cons]; omega) hD
            exact this
        rw [tsum_err] at hcl
        have hle : ((Qπ - 1 : ℕ) : ℝ≥0∞) * c +
            (∑' z, Pr{let w ← uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.snd)}[w = z] *
              prFlag (k z) (((x, z) :: E, l.V ++ P₀), g)) + (l.V.map Prod.snd).length * cInv KeccakState Lmax ≤
            Qπ * c + ∑' z, Pr{let w ← uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.snd)}[w = z] *
              prFlag (k z) (((x, z) :: E, l.V ++ P₀), g) := by
          have hVl : ((l.V.map Prod.snd).length : ℝ≥0∞) * cInv KeccakState Lmax ≤ c := by
            rw [hc, List.length_map]
            exact len_mul_le (by omega) _
          exact err_le hQ1 hVl
        exact ⟨hcl.1.mono hle, hcl.2.mono hle⟩
      · -- a known point
        have hT : (trueG (.inl (.inr (.forward x)))).run ((E, l.V ++ P₀), g) =
            pure (y, ((E, l.V ++ P₀), g)) := by
          simp only [trueG, StateT.run_mk, permWith_fwd_some hfx, map_pure]
        rw [prFlag_pure_qb _ _ _ _ hT, hT, pure_bind]
        have h3 := hI.fwd x
        rw [hfx] at h3
        rcases hLf : forwardLookup l.Lf x with _ | y'
        · rcases hV : forwardLookup l.V x with _ | y''
          · rw [hLf, hV, Option.none_or, Option.none_or] at h3
            have hE : (emulF P₀ (.inl (.inr (.forward x)))).run (l, E) =
                pure (y, ({ l with Lf := (x, y) :: l.Lf }, E)) := by
              simp only [emulF, StateT.run_mk, hLf, hV, permWith_fwd_some h3.symm, map_pure]
            rw [hE, pure_bind]
            exact pureStep (Qπ - 1) y E g _ (Nat.sub_le _ _) (hQk y) (by simpa [hP0] using hPk y)
              (hI.hitF hLf hV h3.symm) hg (by simp only [hP0]; omega) (by simpa [hP0] using hD)
          · rw [hLf, hV, Option.none_or, Option.some_or, Option.some.injEq] at h3
            subst h3
            have hE : (emulF P₀ (.inl (.inr (.forward x)))).run (l, E) = pure (y, (l, E)) := by
              simp only [emulF, StateT.run_mk, hLf, hV]
            rw [hE, pure_bind]
            exact pureStep (Qπ - 1) y E g l (Nat.sub_le _ _) (hQk y) (by simpa [hP0] using hPk y) hI hg
              (by simp only [hP0]; omega) (by simpa [hP0] using hD)
        · rw [hLf, Option.some_or, Option.some.injEq] at h3
          subst h3
          have hE : (emulF P₀ (.inl (.inr (.forward x)))).run (l, E) = pure (y, (l, E)) := by
            simp only [emulF, StateT.run_mk, hLf]
          rw [hE, pure_bind]
          exact pureStep (Qπ - 1) y E g l (Nat.sub_le _ _) (hQk y) (by simpa [hP0] using hPk y) hI hg
            (by simp only [hP0]; omega) (by simpa [hP0] using hD)
    · -- an inverse call
      have hQ1 : 1 ≤ Qπ := by simpa [costPiF] using hQ.1
      have hQk : ∀ u, QueryCostAtMost (k u) costPiF (Qπ - 1) := fun u ↦ by simpa [costPiF] using hQ.2 u
      have hPk : ∀ u, QueryCostAtMost (k u) costProgF (Pv - costProgF (.inl (.inr (.inverse y)))) := hP.2
      have hP0 : costProgF (.inl (.inr (.inverse y)) : FSpec.Domain) = 0 := rfl
      rcases hfy : inverseLookup (E ++ (l.V ++ P₀)) y with _ | x
      · -- fresh
        have h3 := hI.inv y
        rw [hfy] at h3
        obtain ⟨hLi, h4⟩ := or_eq_none h3.symm
        obtain ⟨hV, hEP⟩ := or_eq_none h4
        have hT : (trueG (.inl (.inr (.inverse y)))).run ((E, l.V ++ P₀), g) =
            (fun w ↦ (w, (((w, y) :: E, l.V ++ P₀), { g with invNew := (w, y) :: g.invNew }))) <$>
              uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.fst) := by
          show (fun p ↦ (p.1, ((p.2, l.V ++ P₀), { g with invNew := (p.1, y) :: g.invNew }))) <$>
            (MerkleHide.permWith (l.V ++ P₀) (.inverse y)).run E = _
          rw [permWith_inv_none hfy, Functor.map_map]
        have hE : (emulF P₀ (.inl (.inr (.inverse y)))).run (l, E) =
            (fun w ↦ (w, ({ l with Li := (w, y) :: l.Li }, (w, y) :: E))) <$>
              uniformAvoiding ((E ++ P₀).map Prod.fst) := by
          show (match inverseLookup l.Li y with
            | some x => pure (x, (l, E))
            | none => match inverseLookup l.V y with
              | some x => pure (x, (l, E))
              | none => (fun p : KeccakState × PE ↦ (p.1, ({ l with Li := (p.1, y) :: l.Li }, p.2))) <$>
                  (MerkleHide.permWith P₀ (.inverse y)).run E) = _
          rw [hLi, hV]
          dsimp only
          rw [permWith_inv_none hEP, Functor.map_map]
        rw [prFlag_map_qb _ _ _ _ _ hT, hT, hE, bind_map_left, bind_map_left]
        have hsub : ∀ z ∈ (E ++ P₀).map Prod.fst, z ∈ (E ++ (l.V ++ P₀)).map Prod.fst := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (l.V ++ P₀)).map Prod.fst, z ∉ (E ++ P₀).map Prod.fst → z ∈ l.V.map Prod.fst := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz'
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (l.V ++ P₀)).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ P₀).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hcl := close_fresh2 hsub hex hl₁ hl₂ hL _ _
          (fun w ↦ ((Qπ - 1 : ℕ) : ℝ≥0∞) * c +
            prFlag (k w) (((w, y) :: E, l.V ++ P₀), { g with invNew := (w, y) :: g.invNew })) fun w hw ↦ by
            have := ih w (Qπ - 1) Pv ((w, y) :: E) { g with invNew := (w, y) :: g.invNew }
              { l with Li := (w, y) :: l.Li } (hQk w)
              (by simpa [hP0] using hPk w) (hI.freshI hfy hw) hg (by simp only [List.length_cons]; omega) hD
            exact this
        rw [tsum_err] at hcl
        have hle : ((Qπ - 1 : ℕ) : ℝ≥0∞) * c +
            (∑' w, Pr{let z ← uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.fst)}[z = w] *
              prFlag (k w) (((w, y) :: E, l.V ++ P₀), { g with invNew := (w, y) :: g.invNew })) +
              (l.V.map Prod.fst).length * cInv KeccakState Lmax ≤
            Qπ * c + ∑' w, Pr{let z ← uniformAvoiding ((E ++ (l.V ++ P₀)).map Prod.fst)}[z = w] *
              prFlag (k w) (((w, y) :: E, l.V ++ P₀), { g with invNew := (w, y) :: g.invNew }) := by
          have hVl : ((l.V.map Prod.fst).length : ℝ≥0∞) * cInv KeccakState Lmax ≤ c := by
            rw [hc, List.length_map]
            exact len_mul_le (by omega) _
          exact err_le hQ1 hVl
        exact ⟨hcl.1.mono hle, hcl.2.mono hle⟩
      · -- a known point
        have hT : (trueG (.inl (.inr (.inverse y)))).run ((E, l.V ++ P₀), g) =
            pure (x, ((E, l.V ++ P₀), { g with invNew := (x, y) :: g.invNew })) := by
          simp only [trueG, StateT.run_mk, permWith_inv_some hfy, map_pure]
        rw [prFlag_pure_qb _ _ _ _ hT, hT, pure_bind]
        have hI' := hI.invNew (x, y)
        have h3 := hI.inv y
        rw [hfy] at h3
        rcases hLi : inverseLookup l.Li y with _ | x'
        · rcases hV : inverseLookup l.V y with _ | x''
          · rw [hLi, hV, Option.none_or, Option.none_or] at h3
            have hE : (emulF P₀ (.inl (.inr (.inverse y)))).run (l, E) =
                pure (x, ({ l with Li := (x, y) :: l.Li }, E)) := by
              simp only [emulF, StateT.run_mk, hLi, hV, permWith_inv_some h3.symm, map_pure]
            rw [hE, pure_bind]
            exact pureStep (Qπ - 1) x E _ _ (Nat.sub_le _ _) (hQk x) (by simpa [hP0] using hPk x)
              (hI'.hitI hLi hV h3.symm) hg (by simp only [hP0]; omega) (by simpa [hP0] using hD)
          · rw [hLi, hV, Option.none_or, Option.some_or, Option.some.injEq] at h3
            subst h3
            have hE : (emulF P₀ (.inl (.inr (.inverse y)))).run (l, E) = pure (x, (l, E)) := by
              simp only [emulF, StateT.run_mk, hLi, hV]
            rw [hE, pure_bind]
            exact pureStep (Qπ - 1) x E _ l (Nat.sub_le _ _) (hQk x) (by simpa [hP0] using hPk x) hI' hg
              (by simp only [hP0]; omega) (by simpa [hP0] using hD)
        · rw [hLi, Option.some_or, Option.some.injEq] at h3
          subst h3
          have hE : (emulF P₀ (.inl (.inr (.inverse y)))).run (l, E) = pure (x, (l, E)) := by
            simp only [emulF, StateT.run_mk, hLi]
          rw [hE, pure_bind]
          exact pureStep (Qπ - 1) x E _ l (Nat.sub_le _ _) (hQk x) (by simpa [hP0] using hPk x) hI' hg
            (by simp only [hP0]; omega) (by simpa [hP0] using hD)
    · -- a programming
      have hPV : V.length ≤ Pv := by simpa [costProgF] using hP.1
      have hQk : QueryCostAtMost (k ()) costPiF Qπ := by simpa [costPiF] using hQ.2 ()
      have hPk : QueryCostAtMost (k ()) costProgF (Pv - V.length) := by simpa [costProgF] using hP.2 ()
      have hT : (trueG (.inr (.inl V))).run ((E, l.V ++ P₀), g) =
          pure ((), ((E, V ++ (l.V ++ P₀)),
            { g with flag := g.flag || decide (badProg V g.ref g.invNew E) })) := rfl
      have hE : (emulF P₀ (.inr (.inl V))).run (l, E) = pure ((), ({ l with V := V ++ l.V }, E)) := rfl
      rw [prFlag_pure_qb _ _ _ _ hT, hT, hE, pure_bind, pure_bind]
      by_cases hb : badProg V g.ref g.invNew E
      · have h1 : prFlag (k ()) ((E, V ++ (l.V ++ P₀)),
            { g with flag := g.flag || decide (badProg V g.ref g.invNew E) }) = 1 :=
          prFlag_eq_one _ _ (by simp [hb])
        rw [h1]
        exact ⟨CloseF.of_one_le le_add_self, CloseF.of_one_le le_add_self⟩
      · have hf : (g.flag || decide (badProg V g.ref g.invNew E)) = false := by simp [hg, hb]
        have hI' := hI.prog hb (g.flag || decide (badProg V g.ref g.invNew E))
        have e : V ++ (l.V ++ P₀) = ({ l with V := V ++ l.V } : Layer).V ++ P₀ := (List.append_assoc _ _ _).symm
        rw [e]
        exact pureStep Qπ () E _ _ le_rfl hQk (by simpa [costProgF] using hPk) hI' hf
          (by simp only [List.length_append, costProgF]; omega) (by simp only [List.length_append, costProgF]; omega)
    · -- a mark
      have hQk : QueryCostAtMost (k ()) costPiF Qπ := by simpa [costPiF] using hQ.2 ()
      have hPk : QueryCostAtMost (k ()) costProgF Pv := by simpa [costProgF] using hP.2 ()
      have hT : (trueG (.inr (.inr u))).run ((E, l.V ++ P₀), g) =
          pure ((), ((E, l.V ++ P₀), { g with ref := E ++ (l.V ++ P₀), invNew := [] })) := rfl
      have hE : (emulF P₀ (.inr (.inr u))).run (l, E) = pure ((), (l, E)) := rfl
      rw [prFlag_pure_qb _ _ _ _ hT, hT, hE, pure_bind, pure_bind]
      exact pureStep Qπ () E _ l le_rfl hQk (by simpa [costProgF] using hPk) hI.mark hg
        (by simpa [costProgF] using hsz) (by simpa [costProgF] using hD)

end

end V5z.Multi
