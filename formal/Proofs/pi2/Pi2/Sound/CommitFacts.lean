module

public import Pi2.Sound.CommitRun
public import Pi1.Sound.Rate.Unique
import PcsUse.Honest
import PcsUse.Prefix
public import PcsUse.Sponge
import PcsUse.Basic

/-!
# An honest commitment's transcript

What the record of leanPCS's honest commitment (`LeanPcs.Prover.commit`) gives (`CommitFacts`):

* **The commitment is read off the answers** of any clean transcript the record starts
  (`honestCommitOf (answersOf T) = some c`): every hash it computes is a sponge run of the record
  (`always_recorded_commit_facts`), so a transcript's answer at its message (`PcsUse.answersOf_of_run`).
* **Its own Keccak-256 evaluations** (`keccak_eval_of_steps`): in the record alone, with no capacity-bad step, a
  Keccak-256 evaluation of a prefix is an out-of-domain input (`55` bytes with the suffix byte) or a message whose
  padding is a strict block-prefix of a leaf's, so whose first `32` bytes are a leaf's. Every entry of the record is a
  step of the sponge run of an allowed message (`StepOf`, `always_recorded_commit_facts`): a leaf, or a message of at
  most `135` bytes (one block), Keccak-tagged only at `55` bytes (the tree's nodes, `81` bytes, SHAKE-tagged; the
  out-of-domain inputs). An evaluation is a chain of the replay ending at an entry's answer; the chain of the allowed
  run through that entry ends there too, and the replay's chains have distinct capacities.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Word)
open PcsUse (leafBytes Always RunIn FwdIn SpSt CapBad FreshBad answersOf)
open Security.Frame (recorded)
open LeanPcs (pcsKit)

/-! ## Option lookups -/

/-- `mapM` returns `bs` iff `f` maps each element to the matching one of `bs`. -/
theorem mapM_option_some_iff {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM f = some bs ↔ List.Forall₂ (fun a b ↦ f a = some b) l bs
  | [], bs => by
    cases bs <;> simp
  | a :: l, bs => by
    rw [List.mapM_cons]
    cases bs with
    | nil =>
      simp only [List.forall₂_nil_right_iff, reduceCtorEq, iff_false]
      cases f a <;> cases l.mapM f <;> simp
    | cons b bs =>
      rw [List.forall₂_cons, ← mapM_option_some_iff f l bs]
      cases f a <;> cases l.mapM f <;> simp

theorem mapM_option_mono {α β : Type} {f g : α → Option β} (h : ∀ a b, f a = some b → g a = some b)
    {l : List α} {bs : List β} (hl : l.mapM f = some bs) : l.mapM g = some bs :=
  (mapM_option_some_iff g l bs).mpr (((mapM_option_some_iff f l bs).mp hl).imp fun _ _ ↦ h _ _)

section Mono

variable {A A' : Bytes → Option LeanPcs.Digest320} (hA : ∀ x v, A x = some v → A' x = some v)
include hA

theorem levelsOf_mono : ∀ (k : ℕ) (level : Array LeanPcs.Digest320) (ls : List (Array LeanPcs.Digest320)),
    levelsOf A k level = some ls → levelsOf A' k level = some ls
  | 0, _, _, h => h
  | k + 1, level, ls, h => by
    simp only [levelsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨ps, hps, rest, hrest, he⟩ := h
    exact ⟨ps, mapM_option_mono (fun _ _ ↦ hA _ _) hps, rest, levelsOf_mono k _ _ hrest, he⟩

theorem rootOf_mono {h : ℕ} {word : Word} {r : LeanPcs.Digest320} (hr : rootOf A h word = some r) :
    rootOf A' h word = some r := by
  simp only [rootOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
  obtain ⟨ls, hls, lv, hlv, he⟩ := hr
  exact ⟨ls, mapM_option_mono (fun _ _ ↦ hA _ _) hls, lv, levelsOf_mono hA _ _ _ hlv, he⟩

theorem oodPointOf_mono {shape : LeanPcs.Shape} {root : LeanPcs.Digest320} {z : List E}
    (hz : oodPointOf A shape root = some z) : oodPointOf A' shape root = some z := by
  refine mapM_option_mono (fun b e he ↦ ?_) hz
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp he
  exact Option.map_eq_some_iff.mpr ⟨d, hA _ _ hd, rfl⟩

/-- **More answers give the same commitment.** -/
theorem honestCommitOf_mono {shape : LeanPcs.Shape} {words : Vector K (2 ^ shape.n)} {c : LeanPcs.Commitment}
    (h : honestCommitOf A shape words = some c) : honestCommitOf A' shape words = some c := by
  simp only [honestCommitOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨ht, w⟩, htr, r, hr, z, hz, he⟩ := h
  exact ⟨⟨ht, w⟩, htr, r, rootOf_mono hA hr, z, oodPointOf_mono hA hz, he⟩

end Mono

/-! ## The commitment read off the answers -/

/-- **`A` answers the runs of a transcript**: every message whose padding runs through it gets the run's digest. -/
def Answers (A : Bytes → Option LeanPcs.Digest320) (T : PermutationTranscript) : Prop :=
  ∀ x t, RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad x) t → A x = some (pcsKit.digest.symm t.1.1)

theorem Answers.anti {A : Bytes → Option LeanPcs.Digest320} {T T' : PermutationTranscript}
    (h : ∀ e ∈ T, e ∈ T') (hA : Answers A T') : Answers A T :=
  fun x t hr ↦ hA x t (hr.mono fun _ hp ↦ FwdIn.mono h hp)

/-- A SHAKE256-320 hash, recorded, is answered. -/
theorem always_recorded_shake_answers (x : Bytes) :
    Always (recorded (LeanPcs.shake256_320With Rpm.queryPermutation x)) fun p ↦
      ∀ A, Answers A (LeanPcs.commitQueries p.2) → A (x ++ [LeanPcs.shakeTag]) = some p.1 :=
  (PcsUse.always_recorded_shake256_320With x).mono fun _ ⟨t, ht, he⟩ _ hA ↦ by rw [he]; exact hA _ t ht

/-- A Keccak-256 hash, recorded, is answered. -/
theorem always_recorded_keccak_answers (x : Bytes) :
    Always (recorded (KeccakHash.keccak256With Rpm.queryPermutation x)) fun p ↦
      ∀ A, Answers A (LeanPcs.commitQueries p.2) →
        ∃ d, A (x ++ [LeanPcs.keccakTag]) = some d ∧ LeanPcs.truncate256 d = p.1 :=
  (PcsUse.always_recorded_keccak256With x).mono fun _ ⟨t, ht, he⟩ _ hA ↦ ⟨_, hA _ t ht, he.symm⟩

/-- The property of a list's hashes, as `PcsUse.always_recorded_mapM` asks. -/
theorem answers_mono_prop {α β : Type} (g : (Bytes → Option LeanPcs.Digest320) → α → Option β) :
    ∀ (a : α) (b : β) (T T' : PermutationTranscript), (∀ e ∈ T, e ∈ T') →
      (∀ A, Answers A T → g A a = some b) → ∀ A, Answers A T' → g A a = some b :=
  fun _ _ _ _ h hP A hA ↦ hP A (hA.anti h)

/-- The levels of a tree, recorded, are the levels read off the answers. -/
theorem always_recorded_levelsM_answers :
    ∀ (k : ℕ) (level : Array LeanPcs.Digest320),
      Always (recorded (LeanPcs.Prover.levelsM Rpm.queryPermutation k level)) fun p ↦
        ∀ A, Answers A (LeanPcs.commitQueries p.2) → levelsOf A k level = some p.1
  | 0, level => by
    show Always (recorded (pure [level] : Rpm.Comp _)) _
    rw [PcsUse.recorded_pure]
    exact fun _ _ ↦ rfl
  | k + 1, level => by
    simp only [LeanPcs.Prover.levelsM]
    rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
    refine PcsUse.always_recorded_bind (PcsUse.always_recorded_mapM _
      (fun j b T ↦ ∀ A, Answers A T → A (LeanPcs.digestBytes (level.getD (2 * j) default) ++
        LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++ [LeanPcs.shakeTag]) = some b)
      (answers_mono_prop fun A j ↦ A (LeanPcs.digestBytes (level.getD (2 * j) default) ++
        LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++ [LeanPcs.shakeTag]))
      (fun j ↦ always_recorded_shake_answers _) _) fun p hp ↦ ?_
    simp only [Function.comp_apply, pure_bind]
    refine PcsUse.always_recorded_bind (always_recorded_levelsM_answers k _) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    refine PcsUse.always_pure fun A hA ↦ ?_
    simp only [List.append_nil] at hA
    have hA1 := hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_left
    have hA2 := hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_right
    have hps : (List.range (2 ^ k)).mapM (fun j ↦ A (LeanPcs.digestBytes (level.getD (2 * j) default) ++
        LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++ [LeanPcs.shakeTag])) = some p.1 := by
      refine (mapM_option_some_iff _ _ _).mpr ?_
      rw [← Array.toList_range]
      exact hp.imp fun _ _ h ↦ h A hA1
    simp only [levelsOf, Option.bind_eq_bind, hps, Option.bind_some, hq A hA2]
    rfl

/-- **A tree, recorded**: its root is the root read off the answers. -/
theorem always_recorded_buildTreeM_answers (height : ℕ) (word : Word) :
    Always (recorded (LeanPcs.Prover.buildTreeM Rpm.queryPermutation height word)) fun p ↦
      ∀ A, Answers A (LeanPcs.commitQueries p.2) → rootOf A height word = some p.1.root := by
  simp only [LeanPcs.Prover.buildTreeM]
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
  refine PcsUse.always_recorded_bind (PcsUse.always_recorded_mapM _
    (fun x b T ↦ ∀ A, Answers A T → A (leafBytes word x ++ [LeanPcs.shakeTag]) = some b)
    (answers_mono_prop fun A x ↦ A (leafBytes word x ++ [LeanPcs.shakeTag]))
    (fun x ↦ always_recorded_shake_answers _) _) fun p hp ↦ ?_
  simp only [Function.comp_apply, pure_bind]
  refine PcsUse.always_recorded_bind (always_recorded_levelsM_answers height _) fun q hq ↦ ?_
  rw [PcsUse.recorded_pure]
  refine PcsUse.always_pure fun A hA ↦ ?_
  simp only [List.append_nil] at hA
  have hA1 := hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_left
  have hA2 := hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_right
  have hls : (List.range (2 ^ height)).mapM (fun x ↦ A (leafBytes word x ++ [LeanPcs.shakeTag])) = some p.1 := by
    refine (mapM_option_some_iff _ _ _).mpr ?_
    rw [← Array.toList_range]
    exact hp.imp fun _ _ h ↦ h A hA1
  simp only [rootOf, Option.bind_eq_bind, hls, Option.bind_some, hq A hA2]
  rfl

/-- **The out-of-domain point, recorded**, is the point read off the answers. -/
theorem always_recorded_oodPoint_answers (shape : LeanPcs.Shape) (root : LeanPcs.Digest320) :
    Always (recorded (LeanPcs.oodPointWith Rpm.queryPermutation shape root)) fun p ↦
      ∀ A, Answers A (LeanPcs.commitQueries p.2) → oodPointOf A shape root = some p.1 := by
  rw [LeanPcs.oodPointWith_eq]
  refine (PcsUse.always_recorded_mapM _
    (fun b e T ↦ ∀ A, Answers A T → (fun d ↦ LeanPcs.oodCoordinate (LeanPcs.truncate256 d)) <$>
      A (LeanPcs.oodInput shape.n root b ++ [LeanPcs.keccakTag]) = some e)
    (answers_mono_prop fun A b ↦ (fun d ↦ LeanPcs.oodCoordinate (LeanPcs.truncate256 d)) <$>
      A (LeanPcs.oodInput shape.n root b ++ [LeanPcs.keccakTag]))
    (fun b ↦ ?_) _).mono fun p hp A hA ↦ (mapM_option_some_iff _ _ _).mpr (hp.imp fun _ _ h ↦ h A hA)
  rw [PcsUse.recorded_bind]
  refine PcsUse.always_bind (always_recorded_keccak_answers _) fun q hq ↦ ?_
  rw [PcsUse.recorded_pure]
  intro A hA
  simp only [List.append_nil] at hA
  obtain ⟨d, hd, he⟩ := hq A hA
  rw [hd, ← he]
  rfl

/-! ## Every entry a step of an allowed run -/

/-- **Every entry of a transcript is a step of the sponge run of a message with `P`**: a forward query absorbing a
block of the message's padding into the state the blocks before it reach in the transcript. -/
def StepOf (P : Bytes → Prop) (T : PermutationTranscript) : Prop :=
  ∀ e ∈ T.map pcsKit.entryTo, ∃ M, P M ∧ ∃ pre B, pre ++ [B] <+: pcsKit.pad.pad M ∧
    ∃ s0, RunIn (FwdIn T) pcsKit.iv pre s0 ∧ e.1 = .forward (Common.absorb s0 B)

theorem StepOf.mono {P P' : Bytes → Prop} (h : ∀ M, P M → P' M) {T : PermutationTranscript}
    (hs : StepOf P T) : StepOf P' T := fun e he ↦ by
  obtain ⟨M, hM, rest⟩ := hs e he
  exact ⟨M, h M hM, rest⟩

theorem StepOf.append {P : Bytes → Prop} {T₁ T₂ : PermutationTranscript} (h₁ : StepOf P T₁)
    (h₂ : StepOf P T₂) : StepOf P (T₁ ++ T₂) := fun e he ↦ by
  rw [List.map_append, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨M, hM, pre, B, hpre, s0, hr, hq⟩ := h₁ e he
    exact ⟨M, hM, pre, B, hpre, s0, hr.mono fun _ hp ↦ FwdIn.mono (fun _ h ↦ List.mem_append_left _ h) hp, hq⟩
  · obtain ⟨M, hM, pre, B, hpre, s0, hr, hq⟩ := h₂ e he
    exact ⟨M, hM, pre, B, hpre, s0, hr.mono fun _ hp ↦ FwdIn.mono (fun _ h ↦ List.mem_append_right _ h) hp, hq⟩

theorem stepOf_nil (P : Bytes → Prop) : StepOf P [] := fun e he ↦ by simp at he

/-- A run, one more step. -/
theorem runIn_snoc {P : SpSt × SpSt → Prop} {s t y : SpSt}
    {bs : List (Common.DigestBytes320 × Common.KRest320)} {B : Common.DigestBytes320 × Common.KRest320}
    (h : RunIn P s bs t) (hp : P (Common.absorb t B, y)) : RunIn P s (bs ++ [B]) y := by
  induction h with
  | nil s => exact .cons s B [] y y hp (.nil y)
  | cons s B' bs y' t hp' _ ih => exact .cons s B' (bs ++ [B]) y' y hp' (ih hp)

/-- **An absorbing, recorded, is steps of its run**: every entry of its record absorbs a block of the blocks into the
state the blocks before it reach. -/
theorem always_recorded_absorbAll_steps :
    ∀ (bs : List (Common.DigestBytes320 × Common.KRest320)) (s : SpSt)
      (pre0 : List (Common.DigestBytes320 × Common.KRest320)),
      Always (recorded (Common.absorbAll PcsUse.splitPerm s bs)) fun p ↦
        ∀ T : PermutationTranscript, (∀ e ∈ LeanPcs.commitQueries p.2, e ∈ T) →
          RunIn (FwdIn T) pcsKit.iv pre0 s →
          ∀ e ∈ (LeanPcs.commitQueries p.2).map pcsKit.entryTo, ∃ pre B, pre ++ [B] <+: pre0 ++ bs ∧
            ∃ s0, RunIn (FwdIn T) pcsKit.iv pre s0 ∧ e.1 = .forward (Common.absorb s0 B)
  | [], s, pre0 => by
    show Always (recorded (pure s : Rpm.Comp SpSt)) _
    rw [PcsUse.recorded_pure]
    intro T _ _ e he
    simp [LeanPcs.commitQueries] at he
  | B :: bs, s, pre0 => by
    have e : Common.absorbAll PcsUse.splitPerm s (B :: bs) =
        Rpm.Free.ask (.permutation (.forward (pcsKit.state.symm (Common.absorb s B)))) >>=
          fun a ↦ Common.absorbAll PcsUse.splitPerm (pcsKit.state a) bs := by
      show PcsUse.splitPerm (Common.absorb s B) >>= _ = _
      rw [PcsUse.splitPerm, bind_map_left]
      rfl
    rw [e, PcsUse.recorded_ask_bind]
    intro a
    refine PcsUse.always_map ((always_recorded_absorbAll_steps bs (pcsKit.state a) (pre0 ++ [B])).mono
      fun p hp ↦ ?_)
    intro T hT hrun e he
    have hcq : LeanPcs.commitQueries ([⟨.permutation (.forward (pcsKit.state.symm (Common.absorb s B))), a⟩] ++
        p.2) = (.forward (pcsKit.state.symm (Common.absorb s B)), a) :: LeanPcs.commitQueries p.2 := by
      simp [LeanPcs.commitQueries]
    have hfirst : FwdIn T (Common.absorb s B, pcsKit.state a) := by
      refine List.mem_map.mpr ⟨_, hT _ (by rw [hcq]; exact List.mem_cons_self), ?_⟩
      simp [LeanVM.RpmVcv.SpongeKit.entryTo, LeanVM.RpmVcv.mapQ]
    rw [hcq, List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨pre0, B, ⟨bs, by simp⟩, s, hrun, by simp [LeanVM.RpmVcv.SpongeKit.entryTo, LeanVM.RpmVcv.mapQ]⟩
    · obtain ⟨pre, B', hpre, s0, hr, hq⟩ := hp T (fun e' he' ↦ hT e' (by rw [hcq]; exact List.mem_cons_of_mem _ he'))
        (runIn_snoc hrun hfirst) e he
      exact ⟨pre, B', by simpa using hpre, s0, hr, hq⟩

/-- **A hash, recorded, is steps of its run.** -/
theorem always_recorded_pcsHash_steps (x : Bytes) :
    Always (recorded (LeanPcs.pcsHashWith Rpm.queryPermutation x)) fun p ↦
      StepOf (· = x) (LeanPcs.commitQueries p.2) := by
  rw [LeanPcs.pcsHashWith_eq_kit, LeanVM.RpmVcv.SpongeKit.hashWith, Common.spongeWith, PcsUse.recorded_map, PcsUse.recorded_map]
  refine PcsUse.always_map (PcsUse.always_map ((always_recorded_absorbAll_steps _ _ []).mono fun p hp e he ↦ ?_))
  obtain ⟨pre, B, hpre, s0, hr, hq⟩ := hp _ (fun _ h ↦ h) (RunIn.nil _) e he
  exact ⟨x, rfl, pre, B, by simpa using hpre, s0, hr, hq⟩

theorem always_recorded_shake_steps (x : Bytes) :
    Always (recorded (LeanPcs.shake256_320With Rpm.queryPermutation x)) fun p ↦
      StepOf (· = x ++ [LeanPcs.shakeTag]) (LeanPcs.commitQueries p.2) := by
  rw [← LeanPcs.pcsHashWith_shake]
  exact always_recorded_pcsHash_steps _

theorem always_recorded_keccak_steps (x : Bytes) :
    Always (recorded (KeccakHash.keccak256With Rpm.queryPermutation x)) fun p ↦
      StepOf (· = x ++ [LeanPcs.keccakTag]) (LeanPcs.commitQueries p.2) := by
  rw [← LeanPcs.pcsHashWith_keccak, PcsUse.recorded_map]
  exact PcsUse.always_map (always_recorded_pcsHash_steps _)

/-- **A list of computations, recorded, is steps** where each is. -/
theorem always_recorded_mapM_steps {α β : Type} {P : Bytes → Prop} (f : α → Rpm.Comp β) :
    ∀ l : List α, (∀ a ∈ l, Always (recorded (f a)) fun p ↦ StepOf P (LeanPcs.commitQueries p.2)) →
      Always (recorded (l.mapM f)) fun p ↦ StepOf P (LeanPcs.commitQueries p.2)
  | [], _ => by
    rw [List.mapM_nil, PcsUse.recorded_pure]
    exact stepOf_nil P
  | a :: l, h => by
    rw [List.mapM_cons]
    refine PcsUse.always_recorded_bind (h a List.mem_cons_self) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_mapM_steps f l fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
      fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    show StepOf P (LeanPcs.commitQueries (p.2 ++ (q.2 ++ [])))
    rw [List.append_nil, PcsUse.commitQueries_append]
    exact hp.append hq

/-- **The messages an honest commitment hashes**: its leaves, and messages of one block (at most `135` bytes),
Keccak-tagged only at `55` bytes (the nodes, the out-of-domain inputs). -/
def Allowed (h : ℕ) (word : Word) (M : Bytes) : Prop :=
  (∃ x < 2 ^ h, M = leafBytes word x ++ [LeanPcs.shakeTag]) ∨
    (M.length ≤ 135 ∧ (M.getLast? = some LeanPcs.keccakTag → M.length = 55))

theorem allowed_node (h : ℕ) (word : Word) (l r : LeanPcs.Digest320) :
    Allowed h word (LeanPcs.digestBytes l ++ LeanPcs.digestBytes r ++ [LeanPcs.shakeTag]) := by
  refine Or.inr ⟨by simp [LeanPcs.length_digestBytes], fun hk ↦ ?_⟩
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hk
  exact absurd hk (by decide)

theorem allowed_ood (h : ℕ) (word : Word) (n : ℕ) (root : LeanPcs.Digest320) (b : ℕ) :
    Allowed h word (LeanPcs.oodInput n root b ++ [LeanPcs.keccakTag]) :=
  Or.inr ⟨by simp [LeanPcs.length_oodInput], fun _ ↦ by simp [LeanPcs.length_oodInput]⟩

/-- The levels of a tree, recorded, are steps of allowed runs. -/
theorem always_recorded_levelsM_steps (h : ℕ) (word : Word) :
    ∀ (k : ℕ) (level : Array LeanPcs.Digest320),
      Always (recorded (LeanPcs.Prover.levelsM Rpm.queryPermutation k level)) fun p ↦
        StepOf (Allowed h word) (LeanPcs.commitQueries p.2)
  | 0, level => by
    show Always (recorded (pure [level] : Rpm.Comp _)) _
    rw [PcsUse.recorded_pure]
    exact stepOf_nil _
  | k + 1, level => by
    simp only [LeanPcs.Prover.levelsM]
    rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
    refine PcsUse.always_recorded_bind (always_recorded_mapM_steps _ _ fun j _ ↦
      (always_recorded_shake_steps _).mono fun _ hp ↦ hp.mono fun M hM ↦ hM ▸ allowed_node h word _ _)
      fun p hp ↦ ?_
    simp only [Function.comp_apply, pure_bind]
    refine PcsUse.always_recorded_bind (always_recorded_levelsM_steps h word k _) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    show StepOf _ (LeanPcs.commitQueries (p.2 ++ (q.2 ++ [])))
    rw [List.append_nil, PcsUse.commitQueries_append]
    exact hp.append hq

/-- A tree, recorded, is steps of allowed runs. -/
theorem always_recorded_buildTreeM_steps (height : ℕ) (word : Word) :
    Always (recorded (LeanPcs.Prover.buildTreeM Rpm.queryPermutation height word)) fun p ↦
      StepOf (Allowed height word) (LeanPcs.commitQueries p.2) := by
  simp only [LeanPcs.Prover.buildTreeM]
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
  refine PcsUse.always_recorded_bind (always_recorded_mapM_steps _ _ fun x hx ↦
    (always_recorded_shake_steps (leafBytes word x)).mono fun _ hp ↦ hp.mono fun M hM ↦
      (Or.inl ⟨x, by simpa using hx, hM⟩ : Allowed height word M)) fun p hp ↦ ?_
  simp only [Function.comp_apply, pure_bind]
  refine PcsUse.always_recorded_bind (always_recorded_levelsM_steps height word height _) fun q hq ↦ ?_
  rw [PcsUse.recorded_pure]
  show StepOf _ (LeanPcs.commitQueries (p.2 ++ (q.2 ++ [])))
  rw [List.append_nil, PcsUse.commitQueries_append]
  exact hp.append hq

/-- The out-of-domain point, recorded, is steps of allowed runs. -/
theorem always_recorded_oodPoint_steps (h : ℕ) (word : Word) (shape : LeanPcs.Shape) (root : LeanPcs.Digest320) :
    Always (recorded (LeanPcs.oodPointWith Rpm.queryPermutation shape root)) fun p ↦
      StepOf (Allowed h word) (LeanPcs.commitQueries p.2) := by
  rw [LeanPcs.oodPointWith_eq]
  refine always_recorded_mapM_steps _ _ fun b _ ↦ ?_
  rw [PcsUse.recorded_bind]
  refine PcsUse.always_bind (always_recorded_keccak_steps _) fun q hq ↦ ?_
  rw [PcsUse.recorded_pure]
  show StepOf _ (LeanPcs.commitQueries (q.2 ++ []))
  rw [List.append_nil]
  exact hq.mono fun M hM ↦ hM ▸ allowed_ood h word _ _ _

/-! ## The honest commitment's record -/

/-- **An honest commitment, recorded**: its commitment is read off the answers of its runs, and its entries are steps
of allowed runs. -/
theorem always_recorded_commit_facts (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (LeanPcs.Prover.commit Rpm.queryPermutation shape words)) fun p ↦
      ∀ cm, p.1 = some cm →
        (∀ A, Answers A (LeanPcs.commitQueries p.2) → honestCommitOf A shape words = some cm.commitment) ∧
        ∃ h word, treeOf shape words = some (h, word) ∧ StepOf (Allowed h word) (LeanPcs.commitQueries p.2) := by
  unfold LeanPcs.Prover.commit
  split
  · rename_i first rest hl
    refine PcsUse.always_recorded_bind (PcsUse.Honest.always_and (always_recorded_buildTreeM_answers _ _)
      (always_recorded_buildTreeM_steps _ _)) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (PcsUse.Honest.always_and (always_recorded_oodPoint_answers shape p.1.root)
      (always_recorded_oodPoint_steps (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir)
        (LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray) shape p.1.root)) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    intro cm hcm
    simp only [Option.some.injEq] at hcm
    subst hcm
    have htree : treeOf shape words = some (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir,
        LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray) := by
      simp [treeOf, hl]
    refine ⟨fun A hA ↦ ?_, _, _, htree, ?_⟩
    · simp only [List.append_nil] at hA
      have hr := hp.1 A (hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_left)
      have hz := hq.1 A (hA.anti fun _ ↦ PcsUse.mem_commitQueries_append_right)
      simp only [honestCommitOf, htree, Option.bind_eq_bind, Option.bind_some, hr, hz]
      rfl
    · show StepOf _ (LeanPcs.commitQueries (p.2 ++ (q.2 ++ [])))
      rw [List.append_nil, PcsUse.commitQueries_append]
      exact hp.2.append hq.2
  · rw [PcsUse.recorded_pure]
    intro cm hcm
    cases hcm

/-! ## The commitment's own Keccak-256 evaluations -/

/-- The replay's chains only grow. -/
theorem chains_replay_append (L : PcsUse.SimLog) :
    ∀ (L₂ : PcsUse.SimLog) c, c ∈ (Common.replay pcsKit.iv L).chains →
      c ∈ (Common.replay pcsKit.iv (L ++ L₂)).chains := by
  intro L₂
  induction L₂ using List.reverseRecOn with
  | nil => intro c hc; simpa using hc
  | append_singleton L₂ e ih =>
    intro c hc
    rw [← List.append_assoc, PcsUse.replay_append]
    exact Pi1.Sound.Rate.chains_replayStep _ e c (ih c hc)

/-- **A chain of the replay** is the initial one or ends at a forward entry's answer. -/
theorem chain_origin (L : PcsUse.SimLog) :
    ∀ c ∈ (Common.replay pcsKit.iv L).chains, c = (pcsKit.iv, []) ∨ ∃ x, (.forward x, c.1) ∈ L := by
  induction L using List.reverseRecOn with
  | nil =>
    intro c hc
    left
    simpa [Common.replay, Common.SimState.init] using hc
  | append_singleton L e ih =>
    intro c hc
    rw [PcsUse.replay_append] at hc
    have lift : (c = (pcsKit.iv, []) ∨ ∃ x, (Common.PermutationQuery.forward x, c.1) ∈ L) →
        c = (pcsKit.iv, []) ∨ ∃ x, (Common.PermutationQuery.forward x, c.1) ∈ L ++ [e] := fun h ↦
      h.imp_right fun ⟨x, hx⟩ ↦ ⟨x, List.mem_append_left _ hx⟩
    obtain ⟨q, a⟩ := e
    cases q with
    | forward x =>
      simp only [Common.replayStep] at hc
      split at hc
      · exact lift (ih c hc)
      · split at hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inr ⟨x, by simp⟩
          · exact lift (ih c hc)
        · exact lift (ih c hc)
    | inverse y =>
      simp only [Common.replayStep] at hc
      split at hc <;> exact lift (ih c hc)

/-- An input whose last byte is a suffix byte and its padding's first `32` bytes. -/
theorem take_padBytes {y : Bytes} {s : UInt8} (hy : 32 ≤ y.length) :
    (Common.padBytesWith s y).take 32 = y.take 32 := by
  unfold Common.padBytesWith
  split_ifs <;> simp [List.take_append_of_le_length hy, List.append_assoc]

/-- **The padding's bytes are a prefix** where its blocks are. -/
theorem tagPadBytes_prefix {m M : Bytes} (h : pcsKit.pad.pad m <+: pcsKit.pad.pad M) :
    Common.tagPadBytes m <+: Common.tagPadBytes M := by
  have e : ∀ x : Bytes, Common.tagPadBytes x =
      Common.blocksToBytes ((pcsKit.pad.pad x).map Common.regroup.symm) := fun x ↦ by
    show _ = Common.blocksToBytes ((Common.padding320.pad x).map Common.regroup.symm)
    rw [Common.padding320_pad, List.map_map]
    simp only [Equiv.symm_comp_self, List.map_id]
    rw [Common.blocksToBytes_toBlocks _ (by rw [Common.tagPadBytes_length]; omega)]
  rw [e, e]
  obtain ⟨r, hr⟩ := h
  refine ⟨Common.blocksToBytes (r.map Common.regroup.symm), ?_⟩
  rw [← hr, List.map_append]
  simp [Common.blocksToBytes]

/-- **A Keccak-256 message whose padding begins an allowed message's** is an out-of-domain input or begins a leaf. -/
theorem keccak_prefix_allowed {h : ℕ} {word : Word} {m M : Bytes} (hM : Allowed h word M)
    (hk : m.getLast? = some LeanPcs.keccakTag) (hp : pcsKit.pad.pad m <+: pcsKit.pad.pad M) :
    m.length = 55 ∨ (33 ≤ m.length → ∃ x < 2 ^ h, m.take 32 = (leafBytes word x).take 32) := by
  by_cases heq : pcsKit.pad.pad m = pcsKit.pad.pad M
  · have hmM : M = m := by
      have := (pcsKit.pad.unpad_eq_some_iff (pcsKit.pad.pad M) m).mpr heq
      rw [Common.Padding.unpad_pad] at this
      exact Option.some.inj this
    subst hmM
    rcases hM with ⟨x, -, rfl⟩ | ⟨-, h55⟩
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hk
      exact absurd hk (by decide)
    · exact Or.inl (h55 hk)
  · right
    intro h33
    have hlt : (pcsKit.pad.pad m).length < (pcsKit.pad.pad M).length :=
      lt_of_le_of_ne hp.length_le fun hl ↦ heq (hp.eq_of_length hl)
    have hpos : 0 < (pcsKit.pad.pad m).length :=
      List.length_pos_iff.mpr (pcsKit.pad.pad_ne_nil m)
    have hML : (pcsKit.pad.pad M).length = (Common.tagSplit M).1.length / 136 + 1 :=
      Common.padding320_pad_length M
    have hsplit : (Common.tagSplit M).1.length ≤ M.length := by
      unfold Common.tagSplit
      split
      · split <;> simp
      · exact le_rfl
    rcases hM with ⟨x, hx, rfl⟩ | ⟨h135, -⟩
    · refine ⟨x, hx, ?_⟩
      obtain ⟨y, rfl⟩ := List.getLast?_eq_some_iff.mp hk
      have hy : 32 ≤ y.length := by simp at h33; omega
      have hleaf : 32 ≤ (leafBytes word x).length := by simp at hsplit; omega
      have hb := tagPadBytes_prefix hp
      rw [Common.tagPadBytes, Common.tagPadBytes, Common.tagSplit_concat (by decide),
        Common.tagSplit_concat (by decide)] at hb
      obtain ⟨r, hr⟩ := hb
      have h1 : (Common.padBytesWith LeanPcs.keccakTag y).take 32 =
          (Common.padBytesWith LeanPcs.shakeTag (leafBytes word x)).take 32 := by
        rw [← hr, List.take_append_of_le_length (by rw [Common.padBytesWith_length]; omega)]
      rw [take_padBytes hy, take_padBytes hleaf] at h1
      rw [List.take_append_of_le_length hy, h1]
    · omega

/-- **The record's Keccak-256 evaluations**: with every entry a step of an allowed run and no capacity-bad step, a
Keccak-256 evaluation of a prefix is an out-of-domain input or begins a leaf. -/
theorem keccak_eval_of_steps {h : ℕ} {word : Word} {Tc : PermutationTranscript} (hcap : ¬ CapBad Tc)
    (hst : StepOf (Allowed h word) Tc) {t : ℕ} {m : Bytes} {d : LeanPcs.Digest320}
    (hm : (m, d) ∈ LeanPcs.pcsEvaluations (Tc.take t)) (hk : m.getLast? = some LeanPcs.keccakTag) :
    m.length = 55 ∨ (33 ≤ m.length → ∃ x < 2 ^ h, m.take 32 = (leafBytes word x).take 32) := by
  rw [PcsUse.pcsEvaluations_eq] at hm
  obtain ⟨⟨m', dg⟩, hq, he⟩ := List.mem_map.mp hm
  obtain ⟨c, hc, hcm⟩ := List.mem_filterMap.mp hq
  obtain ⟨m'', hun, hmm⟩ := Option.map_eq_some_iff.mp hcm
  simp only [Prod.mk.injEq] at hmm he
  obtain ⟨rfl, -⟩ := hmm
  obtain ⟨rfl, -⟩ := he
  have hpad : pcsKit.pad.pad m'' = c.2 := (pcsKit.pad.unpad_eq_some_iff _ _).mp hun
  have hcT : c ∈ (Common.replay pcsKit.iv (Tc.map pcsKit.entryTo)).chains := by
    have := chains_replay_append ((Tc.take t).map pcsKit.entryTo) ((Tc.drop t).map pcsKit.entryTo) c hc
    rwa [← List.map_append, List.take_append_drop] at this
  rcases chain_origin _ c hc with hc0 | ⟨x, hx⟩
  · exact absurd (hpad.trans (by rw [hc0])) (pcsKit.pad.pad_ne_nil m'')
  have hxT : (Common.PermutationQuery.forward x, c.1) ∈ Tc.map pcsKit.entryTo := by
    rw [List.map_take] at hx
    exact List.mem_of_mem_take hx
  obtain ⟨M, hM, pre, B, hpre, s0, hr, hq'⟩ := hst _ hxT
  simp only [Common.PermutationQuery.forward.injEq] at hq'
  have hrun : RunIn (FwdIn Tc) pcsKit.iv (pre ++ [B]) c.1 := runIn_snoc hr (by rw [← hq']; exact hxT)
  have hcf : PcsUse.CapFree (Tc.map pcsKit.entryTo) := not_not.mp hcap
  have hσ := PcsUse.replayInv_of_capFree hcf
  have hch := PcsUse.chain_of_run hσ (hrun.mono fun _ hp ↦ PcsUse.edge_of_capFree hcf hp) [] hσ.init
  rw [List.nil_append] at hch
  have hcc : c = (c.1, pre ++ [B]) := List.inj_on_of_nodup_map hσ.nodup hcT hch rfl
  have hp : pcsKit.pad.pad m'' <+: pcsKit.pad.pad M := by
    rw [hpad, hcc]
    exact hpre
  exact keccak_prefix_allowed hM hk hp

/-! ## The facts -/

/-- **What an honest commitment's record gives**: the commitment read off the answers of any clean transcript it
starts; in the record alone, Keccak-256 evaluations that are out-of-domain inputs or begin a leaf. -/
def CommitFacts (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) (c : LeanPcs.Commitment)
    (Tc : PermutationTranscript) : Prop :=
  (∀ (T : PermutationTranscript) (Bad : PcsUse.BadSet), Tc <+: T → ¬ CapBad T → ¬ FreshBad Bad T →
      honestCommitOf (answersOf T) shape words = some c) ∧
    (¬ CapBad Tc → ∀ t m d, (m, d) ∈ LeanPcs.pcsEvaluations (Tc.take t) →
      m.getLast? = some LeanPcs.keccakTag → m.length = 55 ∨ (33 ≤ m.length → m.take 32 ∈ leafHeads shape words))

/-- **An honest commitment in the model, recorded, has its facts.** -/
theorem always_honestCommitment_facts (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (Security.Frame.honestCommitment shape words) fun p ↦
      ∀ c, p.1 = some c → CommitFacts shape words c (LeanPcs.commitQueries p.2) := by
  unfold Security.Frame.honestCommitment
  rw [PcsUse.recorded_map]
  refine PcsUse.always_map ((always_recorded_commit_facts shape words).mono fun p hp c hc ↦ ?_)
  obtain ⟨cm, hcm, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨ha, h, word, htree, hst⟩ := hp cm hcm
  refine ⟨fun T Bad hpre hcap hf ↦ ha _ fun x t hr ↦ PcsUse.answersOf_of_run hcap hf
    (hr.mono fun _ hq ↦ FwdIn.mono (fun e he ↦ hpre.subset he) hq), fun hcap t m d hm hk ↦ ?_⟩
  rcases keccak_eval_of_steps hcap hst hm hk with h55 | hl
  · exact Or.inl h55
  · refine Or.inr fun h33 ↦ ?_
    obtain ⟨x, hx, he⟩ := hl h33
    simp only [leafHeads, htree, List.mem_map, List.mem_range]
    exact ⟨x, hx, he.symm⟩

/-- **The leaves' heads are at most `2^64`.** -/
theorem length_leafHeads_le (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    (leafHeads shape words).length ≤ 2 ^ 64 := by
  unfold leafHeads treeOf
  split
  · rename_i h word hl
    split at hl
    · rename_i first rest hlad
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      rw [List.length_map, List.length_range]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hfr : first.whir.logInvRate = shape.logInvRate ∧ shape.Valid := by
        unfold LeanPcs.ladder at hlad
        split_ifs at hlad with hv
        refine ⟨?_, hv⟩
        revert hlad
        generalize (LeanPcs.queryTable.getD (shape.logInvRate - 1) []).getD (shape.n - LeanPcs.minVariables) [] = qs
        generalize (LeanPcs.foldGrindingTable.getD (shape.logInvRate - 1) []).getD
          (shape.n - LeanPcs.minVariables) [] = gs
        intro hlad
        rcases qs with _ | ⟨q, qs⟩ <;> rcases gs with _ | ⟨g, gs⟩ <;>
          simp only [LeanPcs.ladderShape, List.length_cons, List.length_nil, Nat.add_eq_zero_iff,
            List.length_eq_zero_iff, one_ne_zero, and_false, and_self, false_and, Nat.add_right_cancel_iff,
            List.zip_cons_cons, List.zipWith_cons_cons, Option.ite_none_right_eq_some, Option.some.injEq,
            List.cons.injEq, ↓reduceIte, reduceCtorEq] at hlad
        obtain ⟨-, rfl, -⟩ := hlad
        rfl
      obtain ⟨hr, hv⟩ := hfr
      have := hv.2.1
      have := hv.2.2.2
      simp only [LeanVM.Protocol.Verifier.levelHeight, hr]
      unfold LeanPcs.maxVariables at *
      omega
    · cases hl
  · simp

end Pi2.Sound

/-- info: 'Pi2.Sound.honestCommitOf_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.honestCommitOf_mono

/-- info: 'Pi2.Sound.always_recorded_commit_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.always_recorded_commit_facts

/-- info: 'Pi2.Sound.keccak_eval_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.keccak_eval_of_steps

/-- info: 'Pi2.Sound.always_honestCommitment_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.always_honestCommitment_facts

/-- info: 'Pi2.Sound.length_leafHeads_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.length_leafHeads_le

end
