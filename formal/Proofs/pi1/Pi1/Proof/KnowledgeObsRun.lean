module

public import Pi1.Proof.KnowledgeProg
public import Pi1.Code.Sumcheck

/-!
# Runs of channel programs, read by their results

`Outs p Q` says that every result of `p` satisfies `Q`, so `p` reads through a program on the subtype. Two
continuations that agree on such results keep the binds observationally equal (`Outs.obsEq_bind`). `nextScalars n` and
`sampleWide n` give lists of length `n`, and a `mapM` gives a list of its length (`outs_mapM`).

A loop whose steps read the same program is its reads, then a fold of them (`foldlM_reads'`). A block of π1's rounds
without a root is its reads, then the transcript (`runRoundsW_replicate`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)
open Spec.Scalar (Channel)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Results of a program -/

/-- **Every result of `p` satisfies `Q`.** -/
def Outs {α : Type} (p : ChannelM m α) (Q : α → Prop) : Prop :=
  ∃ q : ChannelM m {a // Q a}, p = Subtype.val <$> q

omit [Monad m] [LawfulMonad m] in
theorem chanM_ext {α : Type} {p q : ChannelM m α} (h : ∀ π c, runC p π c = runC q π c) : p = q :=
  ReaderT.ext fun π ↦ ExceptT.ext (StateT.ext fun c ↦ h π c)

theorem Outs.obsEq_bind {α β : Type} {p : ChannelM m α} {Q : α → Prop} (hp : Outs p Q) {f g : α → ChannelM m β}
    (h : ∀ a, Q a → ObsEq (f a) (g a)) : ObsEq (p >>= f) (p >>= g) := by
  obtain ⟨q, rfl⟩ := hp
  rw [bind_map_left, bind_map_left]
  exact ObsEq.bind_right q fun a ↦ h a.1 a.2

theorem Outs.map {α β : Type} {p : ChannelM m α} {Q : α → Prop} (hp : Outs p Q) {f : α → β} {R : β → Prop}
    (h : ∀ a, Q a → R (f a)) : Outs (f <$> p) R := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨(fun a ↦ ⟨f a.1, h a.1 a.2⟩) <$> q, by rw [Functor.map_map, Functor.map_map]⟩

theorem outs_true {α : Type} (p : ChannelM m α) : Outs p fun _ ↦ True :=
  ⟨(fun a ↦ ⟨a, trivial⟩) <$> p, by rw [Functor.map_map]; exact (id_map p).symm⟩

theorem outs_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Outs (pure a : ChannelM m α) Q :=
  ⟨pure ⟨a, h⟩, by rw [map_pure]⟩

theorem Outs.bind {α β : Type} {p : ChannelM m α} {Q : α → Prop} {f : α → ChannelM m β} {R : β → Prop}
    (hp : Outs p Q) (hf : ∀ a, Q a → Outs (f a) R) : Outs (p >>= f) R := by
  obtain ⟨q, rfl⟩ := hp
  choose g hg using fun a : {a // Q a} ↦ hf a.1 a.2
  exact ⟨q >>= g, by rw [bind_map_left, map_bind]; exact bind_congr hg⟩

theorem outs_mapM {α β : Type} (f : α → ChannelM m β) {Q : β → Prop} (hf : ∀ a, Outs (f a) Q) :
    ∀ l : List α, Outs (l.mapM f) fun bs ↦ bs.length = l.length ∧ ∀ b ∈ bs, Q b
  | [] => outs_pure ⟨rfl, nofun⟩
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b hb ↦ (outs_mapM f hf l).bind fun bs hbs ↦
      outs_pure ⟨by rw [List.length_cons, List.length_cons, hbs.1], List.forall_mem_cons.mpr ⟨hb, hbs.2⟩⟩

theorem outs_nextScalars (n : ℕ) :
    Outs (Spec.Scalar.nextScalars (S := E) (M := ChannelM m) n) fun l ↦ l.length = n := by
  obtain ⟨q, hq⟩ := outs_mapM (fun _ ↦ Channel.nextScalar (S := E) (M := ChannelM m)) (fun _ ↦ outs_true _)
    (List.range n)
  exact ⟨(fun l ↦ ⟨l.1, l.2.1.trans List.length_range⟩) <$> q, by
    rw [Functor.map_map]
    exact hq⟩

theorem outs_sampleWide (n : ℕ) :
    Outs (Channel.sampleWide (S := E) (M := ChannelM m) n) fun l ↦ l.length = n := by
  refine ⟨(fun l ↦ ⟨pad n l, length_pad n l⟩) <$> Channel.sampleWide (S := E) (M := ChannelM m) n, ?_⟩
  refine chanM_ext fun π c ↦ ?_
  rw [Functor.map_map, runC_map, runC_sampleWide, Functor.map_map]
  refine congrArg (· <$> _) (funext fun out ↦ ?_)
  simp only [Except.map, pad_of_length (by rw [List.length_map, List.length_range] :
    ((List.range n).map (Spec.Chain.challengeAt out)).length = n)]

theorem outs_draw (d : Draw) : Outs (d.run (m := m)) fun l ↦ l.length = d.count := by
  cases d with
  | plain => exact (outs_true _).map fun _ _ ↦ rfl
  | wide n => exact outs_sampleWide n

/-- Values required zero that are zero alike give the same observation. -/
theorem obsEq_requireZero_pure {α : Type} {x y : E} (h : x = 0 ↔ y = 0) {a b : α} (hab : a = b) :
    ObsEq (Channel.requireZero (S := E) (M := ChannelM m) x >>= fun _ ↦ pure a)
      (requireZeros [y] >>= fun _ ↦ pure b) := by
  intro π c
  subst hab
  have hxy : (x == 0) = (y == 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h]
  simp only [runC_bind, runC_requireZero, runC_requireZeros, pure_bind, runC_pure, map_pure, obsOf,
    List.foldl_cons, List.foldl_nil, pushZero, Array.all_push, hxy]

/-! ## Loops of reads -/

/-- **A loop whose every step reads `R`** is the reads of `R`, then the fold of their values. -/
theorem foldlM_reads' {σ α ρ : Type} (f : σ → α → ChannelM m σ) (R : ChannelM m ρ) (step : σ → ρ → σ)
    (hf : ∀ s a, f s a = (fun r ↦ step s r) <$> R) :
    ∀ (l : List α) (s : σ), l.foldlM f s = (fun rs ↦ rs.foldl step s) <$> l.mapM fun _ ↦ R
  | [], s => by simp
  | a :: l, s => by
    simp only [List.foldlM_cons, hf, bind_map_left, foldlM_reads' f R step hf l, List.mapM_cons, map_bind,
      map_pure, List.foldl_cons]
    exact bind_congr fun _ ↦ by rw [map_eq_bind_pure_comp]; rfl

/-- A read of `n + 1` scalars is a read of `n` scalars and then one more. -/
theorem nextScalars_snoc (n : ℕ) {β : Type} (f : List E → ChannelM m β) :
    (Spec.Scalar.nextScalars (S := E) (M := ChannelM m) (n + 1) >>= f) =
      (Spec.Scalar.nextScalars (S := E) (M := ChannelM m) n >>= fun l ↦
        Channel.nextScalar (S := E) (M := ChannelM m) >>= fun a ↦ f (l ++ [a])) := by
  simp only [Spec.Scalar.nextScalars, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, bind_assoc,
    pure_bind]

/-! ## π1's rounds in the chain program -/

/-- The read of a round without a root, its values and then its draw. -/
def roundRead (k : ℕ) (d : Draw) : ChannelM m (List E × List E) := do
  let vals ← Spec.Scalar.nextScalars (S := E) (M := ChannelM m) k
  let chs ← d.run (m := m)
  pure (vals, chs)

theorem outs_roundRead (k : ℕ) (d : Draw) :
    Outs (roundRead (m := m) k d) fun p ↦ p.1.length = k ∧ p.2.length = d.count :=
  (outs_nextScalars k).bind fun _ hv ↦ (outs_draw d).bind fun _ hc ↦ outs_pure ⟨hv, hc⟩

theorem readRound_root (j k ns : ℕ) :
    readRound (m := m) chainLayout j ⟨true, k, ns⟩ = (do
      let root ← Channel.nextRoot (S := E) (M := ChannelM m)
      let vals ← Spec.Scalar.nextScalars (S := E) (M := ChannelM m) k
      pure ((some root, vals) : UMsg)) := by
  simp [readRound, chainLayout, Spec.Scalar.nextScalars, map_eq_bind_pure_comp]

theorem readRound_noRoot (j k ns : ℕ) :
    readRound (m := m) chainLayout j ⟨false, k, ns⟩ =
      (fun vals ↦ ((none, vals) : UMsg)) <$> Spec.Scalar.nextScalars (S := E) (M := ChannelM m) k := by
  simp [readRound, chainLayout, Spec.Scalar.nextScalars, map_eq_bind_pure_comp]

/-- **Rounds without a root, zeros or a change of draw** are their reads, then the transcript. -/
theorem runRoundsW_replicate {α β : Type} (P : ChainProg α) (hz : ∀ d msg, P.zeros d msg = []) (k ns : ℕ)
    (d : Draw) : ∀ (l : List β) (done : Done),
      (∀ j, done.length ≤ j → j < done.length + l.length → chainLayout.draw j = d) →
      runRoundsW (m := m) P chainLayout (List.replicate l.length ⟨false, k, ns⟩) done =
        (fun rs ↦ done ++ rs.map fun p ↦ (((none, p.1) : UMsg), p.2)) <$> l.mapM fun _ ↦ roundRead k d
  | [], done, _ => by simp [runRoundsW_nil]
  | b :: l, done, hd => by
    rw [List.length_cons, List.replicate_succ, runRoundsW_cons, readRound_noRoot,
      hd done.length le_rfl (by rw [List.length_cons]; omega), List.mapM_cons]
    simp only [hz, requireZeros_nil, roundRead, bind_map_left, map_bind, bind_assoc, pure_bind]
    refine bind_congr fun vals ↦ bind_congr fun chs ↦ ?_
    rw [runRoundsW_replicate P hz k ns d l _ fun j h1 h2 ↦ hd j
      (by simp at h1; omega) (by simp at h2 ⊢; omega)]
    simp only [map_pure, List.map_cons, List.append_assoc, List.singleton_append]
    rw [map_eq_bind_pure_comp]
    rfl

theorem mapM_map_result {α β γ : Type} (f : α → ChannelM m β) (g : β → γ) :
    ∀ l : List α, l.mapM (fun a ↦ g <$> f a) = (·.map g) <$> l.mapM f
  | [] => by simp
  | a :: l => by simp only [List.mapM_cons, mapM_map_result f g l, map_bind, bind_map_left, map_pure, List.map_cons]

/-- The read of a sumcheck round, its values and then one challenge. -/
def plainRead (k : ℕ) : ChannelM m (List E × E) := do
  let vals ← Spec.Scalar.nextScalars (S := E) (M := ChannelM m) k
  let x ← Channel.sample (S := E) (M := ChannelM m)
  pure (vals, x)

theorem outs_plainRead (k : ℕ) : Outs (plainRead (m := m) k) fun p ↦ p.1.length = k :=
  (outs_nextScalars k).bind fun _ hv ↦ (outs_true _).bind fun _ _ ↦ outs_pure hv

theorem roundRead_plain (k : ℕ) : roundRead (m := m) k .plain = (fun p ↦ (p.1, [p.2])) <$> plainRead k := by
  simp only [roundRead, plainRead, Draw.run, bind_map_left, map_bind, map_pure]

/-- **Sumcheck rounds** of the chain program are their reads, then the transcript. -/
theorem runRoundsW_plain {α β : Type} (P : ChainProg α) (hz : ∀ d msg, P.zeros d msg = []) (k : ℕ)
    (l : List β) (done : Done) (hd : ∀ j, done.length ≤ j → j < done.length + l.length → chainLayout.draw j = .plain) :
    runRoundsW (m := m) P chainLayout (List.replicate l.length ⟨false, k, 0⟩) done =
      (fun rs ↦ done ++ rs.map fun p ↦ (((none, p.1) : UMsg), [p.2])) <$> l.mapM fun _ ↦ plainRead k := by
  rw [runRoundsW_replicate P hz k 0 .plain l done hd, roundRead_plain, mapM_map_result, Functor.map_map]
  simp only [List.map_map, Function.comp_def]

theorem chainLayout_draw_plain {j : ℕ} (h : 8 ≤ j) : chainLayout.draw j = .plain := by
  simp only [chainLayout, show j ≠ 0 by omega, show ¬ j < 8 by omega, ↓reduceIte]

/-- **π1's rounds** are `C1`, `C2`, six bus rounds, `a`, the row rounds with the covers and the slot rounds. -/
theorem roundsOf_eq (L : Layout) : roundsOf L = ⟨true, L.bytecode.vars + 1, 4⟩ :: ⟨true, 0, 1⟩ ::
    (List.replicate 6 ⟨false, 3, 1⟩ ++ ⟨false, 2, 0⟩ ::
      (List.replicate (L.rows + L.packs.tables.length) ⟨false, 3, 0⟩ ++ List.replicate L.slots ⟨false, 2, 0⟩)) := by
  refine List.ext_getElem (by simp [roundsOf]; omega) fun i h1 h2 ↦ ?_
  simp only [roundsOf, List.getElem_map, List.getElem_range, roundAt]
  rcases i with _ | _ | i
  · rfl
  · rfl
  simp only [List.getElem_cons_succ, List.getElem_append, List.length_replicate, List.getElem_replicate,
    List.getElem_cons]
  split_ifs <;> first | rfl | contradiction | omega

end Pi1.Proof.Knowledge

end
