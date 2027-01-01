module

public import PcsUse.Sponge

/-!
# Extraction from a prefix of a log

An honest commitment's record holds its root: the root is a SHAKE256-320 run of the record's transcript
(`ShakeRun`): `always_recorded_commit`, from the tree's levels (`always_recorded_levelsM`,
`always_recorded_buildTreeM`).

**`pcsExtractor_prefix`**: where a prefix of a log holds a commitment's root (`CommitKnown`), leanPCS's extractor
reads the same words from the whole log as from the prefix, unless the log's transcript has a bad step (`CapBad`) or
a new answer in `stableBad` or a changed answer (`FreshBad stableBad`): the word under the root is fixed when the root
is known (`wordUnder_take_eq`). The commitments of a game's setup are extracted from the whole log as from the
setup's.
-/

@[expose] public section

open Security

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace PcsUse

open LeanPcs Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
  LeanVM.Protocol
  LeanVM.Prover LeanPcs.Protocol.Rpm
open Security.Frame (recorded)

/-! ## Runs held by a transcript -/

/-- **A SHAKE256-320 result of a transcript**: a message's padding, with the suffix byte `0x1F`, runs through the
transcript to a state whose digest part is `d`. -/
def ShakeRun (T : LeanVM.PermutationTranscript) (d : Digest320) : Prop :=
  ∃ x t, RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x ++ [shakeTag])) t ∧ d = pcsKit.digest.symm t.1.1

/-- **What a commitment's record holds**: its root, a SHAKE256-320 result. -/
def CommitKnown (c : Spec.LeanPcs.Commitment) (T : LeanVM.PermutationTranscript) : Prop := ShakeRun T c.root

theorem ShakeRun.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {d : Digest320}
    (hd : ShakeRun T d) : ShakeRun T' d := by
  obtain ⟨x, t, hr, he⟩ := hd
  exact ⟨x, t, hr.mono fun _ hp ↦ FwdIn.mono h hp, he⟩

theorem CommitKnown.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Spec.LeanPcs.Commitment}
    (hc : CommitKnown c T) : CommitKnown c T' :=
  ShakeRun.mono h hc

/-! ## An honest commitment's record -/

/-- **A list of computations, recorded**: what each computation's record gives of its input and value, on the whole
record, for a property kept by more queries. -/
theorem always_recorded_mapM {α β : Type} (f : α → Rpm.Comp β) (P : α → β → LeanVM.PermutationTranscript → Prop)
    (hP : ∀ a b T T', (∀ e ∈ T, e ∈ T') → P a b T → P a b T')
    (hf : ∀ a, Always (recorded (f a)) fun p ↦ P a p.1 (commitQueries p.2)) :
    ∀ l : List α, Always (recorded (l.mapM f)) fun p ↦ List.Forall₂ (fun a b ↦ P a b (commitQueries p.2)) l p.1
  | [] => by
    rw [List.mapM_nil, recorded_pure]
    exact List.Forall₂.nil
  | a :: l => by
    rw [List.mapM_cons]
    refine always_recorded_bind (hf a) fun p hp ↦ ?_
    refine always_recorded_bind (always_recorded_mapM f P hP hf l) fun q hq ↦ ?_
    rw [recorded_pure]
    refine List.Forall₂.cons ?_ ?_
    · exact hP _ _ _ _ (fun e he ↦ by
        simp only [List.append_nil, commitQueries_append]; exact List.mem_append_left _ he) hp
    · exact hq.imp fun a b h ↦ hP _ _ _ _ (fun e he ↦ by
        simp only [List.append_nil, commitQueries_append]; exact List.mem_append_right _ he) h

/-- A leaf or a node: a SHAKE256-320 result of its record. -/
theorem always_recorded_shake (x : Bytes) :
    Always (recorded (shake256_320With Rpm.queryPermutation x)) fun p ↦ ShakeRun (commitQueries p.2) p.1 :=
  (always_recorded_shake256_320With x).mono fun _ ⟨t, hr, he⟩ ↦ ⟨x, t, hr, he⟩

/-- **The top of a tree's levels is a SHAKE256-320 result** of the records of its hashes: the first level's node when
no level is added above it, else the last level's own. -/
theorem shakeRun_top {k : ℕ} {p : List Digest320 × Rpm.Log} {q : List (Array Digest320) × Rpm.Log}
    (hp : List.Forall₂ (fun _ b ↦ ShakeRun (commitQueries p.2) b) (Array.range (2 ^ k)).toList p.1)
    (hq : k = 0 ∧ q.1 = [p.1.toArray] ∨ ShakeRun (commitQueries q.2) ((q.1.getD k #[]).getD 0 default)) :
    ShakeRun (commitQueries (p.2 ++ₕ q.2)) ((q.1.getD k #[]).getD 0 default) := by
  rcases hq with ⟨rfl, hq⟩ | hq
  · rw [hq]
    have hlen := hp.length_eq
    simp only [Array.toList_range, List.length_range, pow_zero] at hlen
    obtain ⟨b, hb⟩ : ∃ b, p.1 = [b] := List.length_eq_one_iff.mp hlen.symm
    have hfa := hp
    rw [hb] at hfa
    simp only [Array.toList_range, pow_zero, List.range_one, List.forall₂_cons, List.Forall₂.nil,
      and_true] at hfa
    rw [hb]
    simpa using hfa.mono fun _ ↦ mem_commitQueries_append_left
  · exact hq.mono fun _ ↦ mem_commitQueries_append_right

/-- **The levels of a tree, recorded**: with no level above the given one, the given one; else the last level's
first node is a SHAKE256-320 result. -/
theorem always_recorded_levelsM :
    ∀ (k : ℕ) (level : Array Digest320),
      Always (recorded (Spec.LeanPcs.Prover.levelsM Rpm.queryPermutation k level)) fun p ↦
        (k = 0 ∧ p.1 = [level]) ∨ ShakeRun (commitQueries p.2) ((p.1.getD k #[]).getD 0 default)
  | 0, level => by
    show Always (recorded (pure [level] : Rpm.Comp _)) _
    rw [recorded_pure]
    exact Or.inl ⟨rfl, rfl⟩
  | k + 1, level => by
    simp only [Spec.LeanPcs.Prover.levelsM]
    rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
    refine always_recorded_bind (always_recorded_mapM _ (fun _ b T ↦ ShakeRun T b)
      (fun _ _ _ _ h hb ↦ hb.mono h) (fun _ ↦ always_recorded_shake _) _) fun p hp ↦ ?_
    simp only [Function.comp_apply, pure_bind]
    refine always_recorded_bind (always_recorded_levelsM k _) fun q hq ↦ ?_
    rw [recorded_pure]
    refine always_pure (Or.inr ?_)
    dsimp only
    rw [List.append_nil, List.getD_cons_succ]
    exact shakeRun_top hp hq

/-- **A tree, recorded**: its root is a SHAKE256-320 result of its record. -/
theorem always_recorded_buildTreeM (height : ℕ) (word : Word) :
    Always (recorded (Spec.LeanPcs.Prover.buildTreeM Rpm.queryPermutation height word)) fun p ↦
      ShakeRun (commitQueries p.2) p.1.root := by
  simp only [Spec.LeanPcs.Prover.buildTreeM]
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, bind_assoc]
  refine always_recorded_bind (always_recorded_mapM _ (fun _ b T ↦ ShakeRun T b)
    (fun _ _ _ _ h hb ↦ hb.mono h) (fun _ ↦ always_recorded_shake _) _) fun p hp ↦ ?_
  simp only [Function.comp_apply, pure_bind]
  refine always_recorded_bind (always_recorded_levelsM height _) fun q hq ↦ ?_
  rw [recorded_pure]
  refine always_pure ?_
  dsimp only
  rw [List.append_nil]
  have hr : ∀ l : List (Array Digest320), (Spec.LeanPcs.Prover.Tree.root ⟨height, word, l.toArray⟩) =
      (l.getD height #[]).getD 0 default := fun l ↦ by
    simp [Spec.LeanPcs.Prover.Tree.root, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [hr]
  exact shakeRun_top hp hq

/-- **An honest commitment, recorded**: its record holds its root. -/
theorem always_recorded_commit (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape words)) fun p ↦
      ∀ cm, p.1 = some cm → CommitKnown cm.commitment (commitQueries p.2) := by
  unfold Spec.LeanPcs.Prover.commit
  split
  · refine always_recorded_bind (always_recorded_buildTreeM _ _) fun p hp ↦ ?_
    rw [recorded_pure]
    intro cm hcm
    cases hcm
    simp only [List.append_nil]
    exact hp
  · rw [recorded_pure]
    intro cm hcm
    cases hcm

/-- **An honest commitment in the model, recorded**: its log holds its root. -/
theorem always_honestCommitment (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (Security.Frame.honestCommitment shape words) fun p ↦
      ∀ c, p.1 = some c → CommitKnown c (commitQueries p.2) := by
  unfold Security.Frame.honestCommitment
  rw [recorded_map]
  refine always_map ((always_recorded_commit shape words).mono fun p hp c hc ↦ ?_)
  obtain ⟨cm, hcm, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact hp cm hcm

/-! ## The extractor on a prefix -/

/-- A prefix of a capacity-fresh transcript is capacity-fresh. -/
theorem not_capBad_take {T : LeanVM.PermutationTranscript} (h : ¬ CapBad T) (t : ℕ) : ¬ CapBad (T.take t) := by
  unfold CapBad at h ⊢
  rw [not_not] at h ⊢
  intro i hi
  have hit : i < t := by simp at hi; omega
  have hi' : i < (T.map pcsKit.entryTo).length := by simp at hi ⊢; omega
  have e1 : List.take i (List.take t T) = List.take i T := by rw [List.take_take, Nat.min_eq_left hit.le]
  have e2 : (List.map pcsKit.entryTo (List.take t T))[i] = (List.map pcsKit.entryTo T)[i]'hi' := by simp
  have := h i hi'
  rw [← List.map_take] at this
  rw [← List.map_take, e1, e2]
  exact this

/-- A prefix of a transcript with no fresh bad answer has none. -/
theorem not_freshBad_take {Bad : BadSet} {T : LeanVM.PermutationTranscript} (h : ¬ FreshBad Bad T) (t : ℕ) :
    ¬ FreshBad Bad (T.take t) := by
  rintro ⟨i, hi, m, d, h1, h2⟩
  rw [List.length_take] at hi
  rw [List.take_take, Nat.min_eq_left (by omega)] at h1
  rw [List.take_take, Nat.min_eq_left (by omega)] at h2
  exact h ⟨i, by omega, m, d, h1, h2⟩

/-- **A SHAKE256-320 result of a clean transcript is its answer.** -/
theorem shakeAt_of_run {T : LeanVM.PermutationTranscript} (hcap : ¬ CapBad T) (hf : ¬ FreshBad stableBad T)
    {d : Digest320} (h : ShakeRun T d) : ∃ x, shakeAt T x = some d := by
  obtain ⟨x, t, hr, rfl⟩ := h
  exact ⟨x, answersOf_of_run hcap hf hr⟩

/-- **The extractor reads the same words from a log as from a prefix holding the commitment's root**, unless the
log's transcript has a bad step or a fresh answer in `stableBad` (or a changed answer). -/
theorem pcsExtractor_prefix {shape : Spec.LeanPcs.Shape} {c : Spec.LeanPcs.Commitment} {log : Rpm.Log} {k : ℕ}
    (hcap : ¬ CapBad (commitQueries log)) (hf : ¬ FreshBad stableBad (commitQueries log))
    (hk : CommitKnown c (commitQueries (log.take k))) :
    pcsExtractor shape c log = pcsExtractor shape c (log.take k) := by
  obtain ⟨t, ht, he⟩ := commitQueries_take log k
  rw [he] at hk
  have hcap' := not_capBad_take hcap t
  have hf' := not_freshBad_take hf t
  obtain ⟨z, hz⟩ := shakeAt_of_run hcap' hf' hk
  have hw := wordUnder_take_eq hf ht shape hz
  unfold pcsExtractor extractOn
  change extractAt _ _ _ (wordUnder (answersOf (commitQueries log)) shape c.root) =
    extractAt _ _ _ (wordUnder (answersOf (commitQueries (log.take k))) shape c.root)
  rw [he, hw]

end PcsUse

end
