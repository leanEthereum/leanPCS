module

public import LeanPcs.Zk.Step.M1Env

/-!
# `M1` is a guess that hits a hidden leaf, or a bad history

`m1On_hits`: on the support of the strategy's run over `quietBase` and of the end of the game, if
the last log has `M1On` for some leaves and at most `N` queries of `H`, then one of four holds.

* A query of `H` of the first log, made before the masks are drawn, is one of the leaves.
* A step of the run makes a query of `H` that hits (`leafHit`): it is one of the leaves, and the
  history before the step, which is not bad, and the move do not send it for the tree of level
  `0`.
* The end of the game makes such a query, after the whole history.
* The history turns bad (`LeafBad`).

The queries of each kind are cut at `N`, which loses none when the last log has at most `N`.
-/

@[expose] public section

namespace Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α σ : Type}

/-- **A step of the run satisfies `H`, or the run keeps `J`.** If from a state with `J` every step
the environment can take satisfies `H` or keeps `J`, then every trace of the run from a state with
`J` has a step that satisfies `H` or ends in a state with `J`. -/
theorem any_or_inv_of_mem_support (env : (q : Q) → StateT σ ProbComp (A q))
    (J : Transcript Q A → σ → Prop) (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop)
    (hstep : ∀ τ q s, J τ s → ∀ z ∈ support ((env q).run s),
      H τ q s z.1 z.2 ∨ J (τ ++ [⟨q, z.1⟩]) z.2)
    (c : Free Q A α) (s : σ) (hs : J [] s) :
    ∀ y ∈ support (c.runTrace env s),
      Trace.Any H s y.1 ∨ J (Trace.transcript y.1) (Trace.finalState s y.1) := by
  induction c generalizing J H s with
  | pure a =>
    intro y hy
    rw [runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact .inr hs
  | query q k ih =>
    intro y hy
    rw [runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map, Set.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rcases hstep [] q s hs z hz with h | h
    · exact .inl (.inl h)
    · rcases ih z.1 (fun τ ↦ J (⟨q, z.1⟩ :: τ)) (fun τ ↦ H (⟨q, z.1⟩ :: τ))
        (fun τ q' s' hJ z' hz' ↦ hstep (⟨q, z.1⟩ :: τ) q' s' hJ z' hz') z.2 h y' hy' with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'

end Rpm.Free

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Logs -/

theorem hashedOf_append (a b : List LazyEvent) : hashedOf (a ++ b) = hashedOf a ++ hashedOf b :=
  List.filterMap_append

/-- The bytes whose input of the hash a log records as a query are among its queries of `H`. -/
theorem mem_hashedOf {g : Bytes} {w : List LazyEvent} (h : LazyEvent.hashed (hKey g) ∈ w) :
    g ∈ hashedOf w :=
  List.mem_filterMap.mpr ⟨_, h, by simp only [hMsg_hKey]⟩

/-! ## The hits -/

/-- A step of a trace satisfies one of two predicates exactly when a step satisfies the first or
a step satisfies the second. -/
theorem any_or_iff {Q σ : Type} {A : Q → Type}
    {H₁ H₂ : Rpm.Free.Transcript Q A → (q : Q) → σ → A q → σ → Prop} {s : σ}
    {T : Trace Q A σ} :
    Trace.Any (fun τ q s r s' ↦ H₁ τ q s r s' ∨ H₂ τ q s r s') s T ↔
      Trace.Any H₁ s T ∨ Trace.Any H₂ s T := by
  simp only [Trace.any_iff_exists]
  constructor
  · rintro ⟨T₁, x, T₂, hT, h | h⟩
    · exact .inl ⟨T₁, x, T₂, hT, h⟩
    · exact .inr ⟨T₁, x, T₂, hT, h⟩
  · rintro (⟨T₁, x, T₂, hT, h⟩ | ⟨T₁, x, T₂, hT, h⟩)
    · exact ⟨T₁, x, T₂, hT, .inl h⟩
    · exact ⟨T₁, x, T₂, hT, .inr h⟩

/-- A step of a trace whose history before it is bad makes the history of the trace turn bad. -/
theorem everBad_of_any {Q σ : Type} {A : Q → Type} {bad : Rpm.Free.Transcript Q A → Prop} {s : σ}
    {T : Trace Q A σ} (h : Trace.Any (fun τ _ _ _ _ ↦ bad τ) s T) :
    Rpm.Free.EverBad bad (Trace.transcript T) := by
  obtain ⟨T₁, x, T₂, hT, hbad⟩ := Trace.any_iff_exists.mp h
  subst hT
  refine ⟨Trace.transcript T₁, ?_, hbad⟩
  simp only [Trace.transcript, List.map_append]
  exact List.prefix_append _ _

end LeanPcs.Zk

end
