module

public import PcsUse.Frame
public import PcsUse.Sponge

/-!
# The frame's binding in the random-permutation model

`pcs_statement` computed over the model's `π` (`Spec.Frame.pcsStatementWith Rpm.queryPermutation`, as
`Security.Frame.idealPcsStatement` and membership's PIOP contract compute it) is a function of the
Keccak-256 runs of the transcript (`always_recorded_pcsStatementWith`: its result is `pcsStatementOf kec`
of the claims, `kec` the runs' outputs, `KecRun`). Two statements computed in one game, of different
claims, are equal only if the transcript has a capacity collision (`PcsUse.Sponge.CapBad`) or a
Keccak-256 collision among its evaluations (`FreshBad keccakBad`) (`pcsStatementOf_inj`): with
`capBad_le` and `keccakCollision_le`, probability at most
`Q · 2Q / 2^512 + Q · Q · 2^64 / 2^320 + 2 Q² / 2^508` (`statementCollision_le`).
-/

@[expose] public section

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanPcs
open Security.Frame (recorded)

/-! ## Keccak-256 runs and `pcs_statement` of their outputs -/

/-- **A Keccak-256 run of the transcript**: the sponge run of `x`'s padding with the suffix byte
`0x01`, its output's 32 bytes `r`. -/
def KecRun (T : PermutationTranscript) (x r : Spec.Bytes) : Prop :=
  ∃ t, RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag])) t ∧
    r = KeccakHash.digestBytes (truncate256 (pcsKit.digest.symm t.1.1))

/-- A run of a transcript is one of every transcript holding its entries. -/
theorem KecRun.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x r : Spec.Bytes}
    (hr : KecRun T x r) : KecRun T' x r :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ FwdIn.mono h hp, he⟩

/-- **`h40` by runs of the transcript**: `h` is the first run's 32 bytes, then 8 of the second's. -/
def H40Run (T : PermutationTranscript) (tag x h : Spec.Bytes) : Prop :=
  ∃ r₀ r₁, KecRun T (Spec.Frame.tag32 tag ++ x ++ [0]) r₀ ∧ KecRun T (Spec.Frame.tag32 tag ++ x ++ [1]) r₁ ∧
    h = r₀ ++ r₁.take 8

/-- **`pcs_statement` by runs of the transcript**: each claim's hash, then the statement of the
hashes. -/
def StatementRun (T : PermutationTranscript) (claims : List Spec.Bytes) (statement : Spec.Bytes) :
    Prop :=
  ∃ hashes, List.Forall₂ (H40Run T Spec.Frame.claimTag) claims hashes ∧
    H40Run T Spec.Frame.statementTag hashes.flatten statement

theorem H40Run.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {tag x r : Spec.Bytes}
    (hr : H40Run T tag x r) : H40Run T' tag x r :=
  let ⟨r₀, r₁, h₀, h₁, he⟩ := hr
  ⟨r₀, r₁, h₀.mono h, h₁.mono h, he⟩

theorem StatementRun.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T')
    {claims : List Spec.Bytes} {s : Spec.Bytes} (hs : StatementRun T claims s) :
    StatementRun T' claims s :=
  let ⟨hashes, hh, hst⟩ := hs
  ⟨hashes, hh.imp fun _ _ ↦ H40Run.mono h, hst.mono h⟩

/-! ## Computed in a game -/

/-- The permutation queries of two logs one after the other. -/
theorem commitQueries_append (l₁ l₂ : Rpm.Log) :
    commitQueries (l₁ ++ l₂) = commitQueries l₁ ++ commitQueries l₂ :=
  List.filterMap_append

/-- An entry of a log's part is one of the whole log's. -/
theorem mem_commitQueries_append_left {l₁ l₂ : Rpm.Log} {e} (he : e ∈ commitQueries l₁) :
    e ∈ commitQueries (l₁ ++ l₂) := by
  rw [commitQueries_append]
  exact List.mem_append_left _ he

/-- A query of the second log is a query of the appended log. -/
theorem mem_commitQueries_append_right {l₁ l₂ : Rpm.Log} {e} (he : e ∈ commitQueries l₂) :
    e ∈ commitQueries (l₁ ++ l₂) := by
  rw [commitQueries_append]
  exact List.mem_append_right _ he

/-- Keccak-256 as bytes, computed in a game, is a run of its transcript. -/
theorem always_recorded_keccak256Bytes (x : Spec.Bytes) :
    Always (recorded (Spec.keccak256With Rpm.queryPermutation x)) fun p ↦
      KecRun (commitQueries p.2) x p.1 := by
  rw [Spec.keccak256With, recorded_map]
  exact always_map ((always_recorded_keccak256With x).mono fun _ ⟨t, ht, he⟩ ↦
    ⟨t, ht, by rw [he]⟩)

/-- **`h40` computed in a game is `h40` by runs of its transcript.** -/
theorem always_recorded_h40With (tag x : Spec.Bytes) :
    Always (recorded (Spec.Frame.h40With Rpm.queryPermutation tag x)) fun p ↦
      H40Run (commitQueries p.2) tag x p.1 := by
  unfold Spec.Frame.h40With Spec.Frame.k320With
  refine always_recorded_bind (always_recorded_keccak256Bytes _) fun p hp ↦ ?_
  refine always_recorded_bind (always_recorded_keccak256Bytes _) fun p' hp' ↦ ?_
  rw [recorded_pure]
  refine ⟨p.1, p'.1, hp.mono fun e he ↦ ?_, hp'.mono fun e he ↦ ?_, rfl⟩
  · exact mem_commitQueries_append_left he
  · exact mem_commitQueries_append_right (mem_commitQueries_append_left he)

/-- The claims' hashes computed in a game are their hashes by runs of its transcript. -/
theorem always_recorded_mapM_claimHashWith :
    ∀ claims : List Spec.Bytes,
      Always (recorded (claims.mapM (Spec.Frame.claimHashWith Rpm.queryPermutation))) fun p ↦
        List.Forall₂ (H40Run (commitQueries p.2) Spec.Frame.claimTag) claims p.1
  | [] => by
    show Always (recorded (pure [] : Rpm.Comp (List Spec.Bytes))) _
    rw [recorded_pure]
    exact List.Forall₂.nil
  | c :: cs => by
    rw [List.mapM_cons]
    refine always_recorded_bind (always_recorded_h40With _ c) fun p hp ↦ ?_
    refine always_recorded_bind (always_recorded_mapM_claimHashWith cs) fun p' hp' ↦ ?_
    rw [recorded_pure]
    refine List.Forall₂.cons (hp.mono fun e he ↦ ?_) (hp'.imp fun _ _ h ↦ h.mono fun e he ↦ ?_)
    · exact mem_commitQueries_append_left he
    · exact mem_commitQueries_append_right (mem_commitQueries_append_left he)

/-- **`pcs_statement` computed in a game over the model's `π` is `pcs_statement` by runs of its
transcript.** -/
theorem always_recorded_pcsStatementWith (claims : List Spec.Bytes) :
    Always (recorded (Spec.Frame.pcsStatementWith Rpm.queryPermutation claims)) fun p ↦
      StatementRun (commitQueries p.2) claims p.1 := by
  unfold Spec.Frame.pcsStatementWith
  refine always_recorded_bind (always_recorded_mapM_claimHashWith claims) fun p hp ↦ ?_
  refine (always_recorded_h40With _ _).mono fun p' hp' ↦ ⟨p.1, hp.imp fun _ _ h ↦ h.mono fun e he ↦ ?_,
    hp'.mono fun e he ↦ ?_⟩
  · exact mem_commitQueries_append_right he
  · exact mem_commitQueries_append_left he

/-! ## Binding -/

/-- An element on the right of a related pair of lists is related to one on the left. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => by cases hb
  | a :: _, _ :: _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right hs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

section Binding

variable {T : PermutationTranscript} (hcap : ¬ CapBad T) (hk : ¬ FreshBad keccakBad T)
include hcap hk

/-- **Two Keccak-256 runs with one output are runs of one input.** -/
theorem kecRun_inj {x y r : Spec.Bytes} (hx : KecRun T x r) (hy : KecRun T y r) : x = y := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', he⟩ := hy
  exact keccak_eq_of_runs hcap hk ht ht' (KeccakHash.digestBytes_injective he)

omit hcap hk in
theorem length_kecRun {x r : Spec.Bytes} (h : KecRun T x r) : r.length = 32 := by
  obtain ⟨t, -, rfl⟩ := h
  exact KeccakHash.digestBytes_length _

omit hcap hk in
theorem length_h40Run {tag x h : Spec.Bytes} (hr : H40Run T tag x h) : h.length = 40 := by
  obtain ⟨r₀, r₁, h₀, h₁, rfl⟩ := hr
  rw [List.length_append, length_kecRun h₀, List.length_take, length_kecRun h₁]
  rfl

/-- **Two `h40` runs with one output are runs of one input.** -/
theorem h40Run_inj {tag x y h : Spec.Bytes} (hx : H40Run T tag x h) (hy : H40Run T tag y h) :
    x = y := by
  obtain ⟨r₀, r₁, h₀, h₁, rfl⟩ := hx
  obtain ⟨r₀', r₁', h₀', h₁', he⟩ := hy
  have h32 := congrArg (List.take 32) he
  rw [List.take_left' (length_kecRun h₀), List.take_left' (length_kecRun h₀')] at h32
  subst h32
  have := kecRun_inj hcap hk h₀ h₀'
  simpa using this

/-- Claims of one list of hashes by runs are one list. -/
theorem forall₂_h40Run_inj {tag : Spec.Bytes} :
    ∀ {L L' H : List Spec.Bytes}, List.Forall₂ (H40Run T tag) L H →
      List.Forall₂ (H40Run T tag) L' H → L = L'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, h' => by cases h; cases h'
  | _ :: _, [], _, h, h' => by cases h; cases h'
  | c :: L, c' :: L', _ :: H, .cons hc hL, .cons hc' hL' => by
    rw [h40Run_inj hcap hk hc hc', forall₂_h40Run_inj hL hL']

/-- **Two `pcs_statement` runs with one statement are runs of one list of claims.** -/
theorem statementRun_inj {L L' : List Spec.Bytes} {s : Spec.Bytes} (h : StatementRun T L s)
    (h' : StatementRun T L' s) : L = L' := by
  obtain ⟨H, hH, hs⟩ := h
  obtain ⟨H', hH', hs'⟩ := h'
  have hflat := h40Run_inj hcap hk hs hs'
  have hlen : ∀ {L H : List Spec.Bytes}, List.Forall₂ (H40Run T Spec.Frame.claimTag) L H →
      ∀ x ∈ H, x.length = 40 := fun hLH x hx ↦ by
    obtain ⟨c, -, hc⟩ := forall₂_mem_right hLH x hx
    exact length_h40Run hc
  have hHH := flatten_inj (n := 40) (by decide) (hlen hH) (hlen hH') hflat
  subst hHH
  exact forall₂_h40Run_inj hcap hk hH hH'

end Binding

/-- **Two lists of claims of one `pcs_statement` by runs of the transcript.** -/
def CollidingStatements (T : PermutationTranscript) : Prop :=
  ∃ L L' s, L ≠ L' ∧ StatementRun T L s ∧ StatementRun T L' s

/-- A collision of statements is a capacity collision or a Keccak-256 collision. -/
theorem collidingStatements_imp {T : PermutationTranscript} (h : CollidingStatements T) :
    CapBad T ∨ FreshBad keccakBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨L, L', s, hne, hs, hs'⟩ := h
  exact hne (statementRun_inj hno.1 hno.2 hs hs')

/-- **The frame's binding in the random-permutation model**: in a recorded game of at most `Q`
calls of `π`, `π⁻¹`, two lists of claims of one `pcs_statement`, both computed in the game over the
model's `π` (`always_recorded_pcsStatementWith`), have probability at most
`Q · 2Q / 2^512 + Q · Q · 2^64 / 2^320 + 2 Q² / 2^508`. -/
theorem statementCollision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ CollidingStatements (commitQueries p.2)) ≤
      ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
        ((Q : ℚ) * ((Q * 2 ^ 64 : ℕ) : ℚ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508) :=
  (Pr_run_mono _ fun _ h ↦ collidingStatements_imp h).trans
    ((Pr_run_or_le _ _ _).trans (add_le_add (capBad_le G hG) (keccakCollision_le G hG)))

end PcsUse

/-- info: 'PcsUse.statementCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.statementCollision_le

/-- info: 'PcsUse.always_recorded_pcsStatementWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.always_recorded_pcsStatementWith

end
