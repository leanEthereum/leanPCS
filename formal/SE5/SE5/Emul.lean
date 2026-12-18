-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the private emulation of the experiment in knowledge soundness's experiment: its log is the record, and
-- the verifier's verdict is replayed.
import SE5.Fuse

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

theorem C2_query (q : FSpec.Domain) (l : Layer) (s : PE × LeanVM.PermutationTranscript) :
    C2 (liftM (FSpec.query q) : OracleComp FSpec (FSpec.Range q)) l s =
      (simulateQ LeanVM.loggedRandomPermutationOracles ((layerF q).run l)).run s := by
  simp [C2]

theorem fz_run (q : FSpec.Domain) (st : FS) :
    (fz q).run st = (fun z ↦ (z.1.1, (shUpd st.1 q z.1.1, z.1.2, z.2))) <$>
      (simulateQ LeanVM.loggedRandomPermutationOracles ((layerF q).run st.2.1)).run st.2.2 := by
  simp only [fz, StateT.run_mk, shadow_run, C2_map, C2_query, Functor.map_map]

/-! ### The lazily sampled permutation keeps its lookups -/

/-- **`S'` keeps the forward lookups of `S`.** -/
def Ext (S S' : PE) : Prop := ∀ a b, forwardLookup S a = some b → forwardLookup S' a = some b

theorem Ext.refl (S : PE) : Ext S S := fun _ _ h ↦ h

theorem Ext.trans {S S' S'' : PE} (h₁ : Ext S S') (h₂ : Ext S' S'') : Ext S S'' := fun a b h ↦ h₂ a b (h₁ a b h)

theorem fl_cons_ne {S : PE} {x a y : KeccakState} (h : a ≠ x) :
    forwardLookup ((x, y) :: S) a = forwardLookup S a := by
  simp [forwardLookup, Ne.symm h]

theorem fl_cons_self (S : PE) (x y : KeccakState) : forwardLookup ((x, y) :: S) x = some y := by
  simp [forwardLookup]

theorem exists_not_mem_of_length {α : Type} [Fintype α] [DecidableEq α] (l : List α)
    (h : l.length < Fintype.card α) : ∃ y, y ∉ l := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hsub : (Finset.univ : Finset α) ⊆ l.toFinset := fun y _ ↦ List.mem_toFinset.2 (hc y)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 := List.toFinset_card_le l
  omega

theorem not_mem_of_uniformAvoiding {α : Type} [Fintype α] [DecidableEq α] [SampleableType α] {l : List α}
    (h : ∃ y, y ∉ l) {a : α} (ha : a ∈ support (uniformAvoiding l)) : a ∉ l := by
  unfold uniformAvoiding at ha
  rw [dif_pos h] at ha
  simp only [support_map, Set.mem_image] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact b.2

theorem lazy_fwd (x : KeccakState) (S : PE) {a : KeccakState} {b : PE}
    (h : (a, b) ∈ support ((lazyRandomPermutation (.forward x)).run S)) :
    forwardLookup b x = some a ∧ Ext S b ∧ b.length ≤ S.length + 1 := by
  simp only [lazyRandomPermutation, StateT.run_mk] at h
  rcases h1 : forwardLookup S x with _ | y
  · rw [h1] at h
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at h
    obtain ⟨c, -, rfl, rfl⟩ := h
    refine ⟨fl_cons_self _ _ _, fun a' b' h' ↦ ?_, by simp⟩
    have hne : a' ≠ x := fun he ↦ by rw [he, h1] at h'; exact absurd h'.symm (Option.some_ne_none _)
    rw [fl_cons_ne hne]
    exact h'
  · rw [h1] at h
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1, Ext.refl _, by omega⟩

theorem lazy_inv (y : KeccakState) (S : PE) (hS : S.length < Fintype.card KeccakState) {a : KeccakState} {b : PE}
    (h : (a, b) ∈ support ((lazyRandomPermutation (.inverse y)).run S)) : Ext S b ∧ b.length ≤ S.length + 1 := by
  simp only [lazyRandomPermutation, StateT.run_mk] at h
  rcases h1 : inverseLookup S y with _ | x
  · rw [h1] at h
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    have hex := exists_not_mem_of_length (S.map Prod.fst) (by rw [List.length_map]; exact hS)
    have hnot : c ∉ S.map Prod.fst := by
      unfold uniformAvoiding at hc
      rw [dif_pos hex] at hc
      simp only [support_map, Set.mem_image] at hc
      obtain ⟨d, -, rfl⟩ := hc
      exact d.2
    refine ⟨fun a' b' h' ↦ ?_, by simp⟩
    have hne : a' ≠ c := fun he ↦ hnot (he ▸ List.mem_map.2 ⟨_, PcsQuotient.EndToEnd.Eager.forwardLookup_mem h', rfl⟩)
    rw [fl_cons_ne hne]
    exact h'
  · rw [h1] at h
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl _, by omega⟩

/-! ### The invariant of the fused run -/

/-- **The invariant**: the record's layer is the emulation's, the record's calls are the logged ones, and each
recorded forward answer is the permutation's. -/
structure FInv (st : FS) : Prop where
  lay : st.1.lay = st.2.1
  log : st.1.log = st.2.2.2
  lf : ∀ e ∈ st.2.1.Lf, forwardLookup st.2.2.1 e.1 = some e.2

theorem fInv_init (S : PE) : FInv (Sh.empty, Layer.empty, (S, [])) where
  lay := rfl
  log := rfl
  lf e he := by simp [Layer.empty] at he

/-- **A call of `π`**: the invariant kept, the lookups kept, at most one edge more; unless a programmed edge answered
it (the hit raised), its answer is the permutation's. -/
theorem fz_fwd (x : KeccakState) (st : FS) (h : FInv st) :
    ∀ z ∈ support ((fz (.inl (.inr (.forward x)))).run st),
      FInv z.2 ∧ Ext st.2.2.1 z.2.2.2.1 ∧ z.2.2.2.1.length ≤ st.2.2.1.length + 1 ∧
        (z.2.1.hit = false → st.1.hit = false ∧ forwardLookup z.2.2.2.1 x = some z.1) := by
  intro z hz
  rw [fz_run] at hz
  simp only [layerF, StateT.run_mk] at hz
  rcases h1 : forwardLookup st.2.1.Lf x with _ | y
  · have h1' : forwardLookup st.1.lay.Lf x = none := h.lay ▸ h1
    rcases h2 : forwardLookup st.2.1.V x with _ | y
    · have h2' : forwardLookup st.1.lay.V x = none := h.lay ▸ h2
      simp [h1, h2, LeanVM.loggedRandomPermutationOracles] at hz
      obtain ⟨a, b, hab, rfl⟩ := hz
      have hl := lazy_fwd x st.2.2.1 hab
      refine ⟨⟨?_, ?_, ?_⟩, hl.2.1, hl.2.2, fun hh ↦ ⟨?_, hl.1⟩⟩
      · simp [shUpd, h1, h2, h.lay]
      · simp [shUpd, h1, h2, h.lay, h.log]
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hl.1
        · exact hl.2.1 _ _ (h.lf e he)
      · simpa [shUpd, h1, h2, h.lay] using hh
    · have h2' : forwardLookup st.1.lay.V x = some y := h.lay ▸ h2
      simp [h1, h2] at hz
      subst hz
      refine ⟨⟨?_, ?_, h.lf⟩, Ext.refl _, by simp, fun hh ↦ ?_⟩
      · simp [shUpd, h1, h2, h.lay]
      · simp [shUpd, h1, h2, h.lay, h.log]
      · simp [shUpd, h1, h2, h.lay] at hh
  · have h1' : forwardLookup st.1.lay.Lf x = some y := h.lay ▸ h1
    simp [h1] at hz
    subst hz
    have e : shUpd st.1 (.inl (.inr (.forward x))) y = st.1 := by simp [shUpd, h1, h.lay]
    refine ⟨?_, Ext.refl _, by simp, fun hh ↦ ⟨?_, h.lf _ (PcsQuotient.EndToEnd.Eager.forwardLookup_mem h1)⟩⟩
    · simp only [e]
      exact h
    · simpa [e] using hh

/-- **A call of `π⁻¹`**: the invariant kept, the lookups kept (the domain not full), at most one edge more; the hit
never lowered. -/
theorem fz_inv (y : KeccakState) (st : FS) (h : FInv st) (hS : st.2.2.1.length < Fintype.card KeccakState) :
    ∀ z ∈ support ((fz (.inl (.inr (.inverse y)))).run st),
      FInv z.2 ∧ Ext st.2.2.1 z.2.2.2.1 ∧ z.2.2.2.1.length ≤ st.2.2.1.length + 1 ∧
        (z.2.1.hit = false → st.1.hit = false) := by
  intro z hz
  rw [fz_run] at hz
  simp only [layerF, StateT.run_mk] at hz
  rcases h1 : inverseLookup st.2.1.Li y with _ | x
  · have h1' : inverseLookup st.1.lay.Li y = none := h.lay ▸ h1
    rcases h2 : inverseLookup st.2.1.V y with _ | x
    · have h2' : inverseLookup st.1.lay.V y = none := h.lay ▸ h2
      simp [h1, h2, LeanVM.loggedRandomPermutationOracles] at hz
      obtain ⟨a, b, hab, rfl⟩ := hz
      have hl := lazy_inv y st.2.2.1 hS hab
      refine ⟨⟨?_, ?_, fun e he ↦ hl.1 _ _ (h.lf e he)⟩, hl.1, hl.2, fun hh ↦ ?_⟩
      · simp [shUpd, h1, h2, h.lay]
      · simp [shUpd, h1, h2, h.lay, h.log]
      · simpa [shUpd, h1, h2, h.lay] using hh
    · have h2' : inverseLookup st.1.lay.V y = some x := h.lay ▸ h2
      simp [h1, h2] at hz
      subst hz
      refine ⟨⟨?_, ?_, h.lf⟩, Ext.refl _, by simp, fun hh ↦ ?_⟩
      · simp [shUpd, h1, h2, h.lay]
      · simp [shUpd, h1, h2, h.lay, h.log]
      · simp [shUpd, h1, h2, h.lay] at hh
  · have h1' : inverseLookup st.1.lay.Li y = some x := h.lay ▸ h1
    simp [h1] at hz
    subst hz
    have e : shUpd st.1 (.inl (.inr (.inverse y))) x = st.1 := by simp [shUpd, h1, h.lay]
    refine ⟨?_, Ext.refl _, by simp, fun hh ↦ ?_⟩
    · simp only [e]
      exact h
    · simpa [e] using hh

/-- **A coin, a programming, a mark**: the invariant kept, the edges unchanged, the hit unchanged. -/
theorem fz_other (q : FSpec.Domain) (hq : costPiF q = 0) (st : FS) (h : FInv st) :
    ∀ z ∈ support ((fz q).run st), FInv z.2 ∧ z.2.2.2.1 = st.2.2.1 ∧ z.2.1.hit = st.1.hit := by
  intro z hz
  rw [fz_run] at hz
  rcases q with (n | (x | y)) | (V | u)
  · simp [layerF, LeanVM.loggedRandomPermutationOracles] at hz
    obtain ⟨a, rfl⟩ := hz
    exact ⟨⟨by simpa [shUpd] using h.lay, by simpa [shUpd] using h.log, h.lf⟩, rfl, by simp [shUpd]⟩
  · simp [costPiF] at hq
  · simp [costPiF] at hq
  · simp [layerF] at hz
    subst hz
    exact ⟨⟨by simp [shUpd, h.lay], by simpa [shUpd] using h.log, h.lf⟩, rfl, by simp [shUpd]⟩
  · simp [layerF] at hz
    subst hz
    exact ⟨⟨by simpa [shUpd] using h.lay, by simpa [shUpd] using h.log, h.lf⟩, rfl, by simp [shUpd]⟩

end

end V5z.SE
