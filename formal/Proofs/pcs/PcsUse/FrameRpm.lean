module

public import PcsUse.Frame
public import PcsUse.Sponge

/-!
# The frame's binding in the random-permutation model

`pcs_statement` computed over the model's `π` (`Spec.Frame.pcsStatementWith Rpm.queryPermutation`, as
`Security.Frame.idealPcsStatement` and membership's PIOP contract compute it) is a function of the
SHAKE256-320 runs of the transcript (`always_recorded_pcsStatementWith`: each `h40` a run, `H40Run`, the statement
`StatementRun`). Two statements computed in one game, of different claims, are equal only if the transcript has a
capacity collision (`PcsUse.CapBad`) or a SHAKE256-320 collision among its evaluations (`FreshBad shakeBad`)
(`collidingStatements_imp`, from `statementRun_inj`): with `capBad_le` and `shakeCollision_le`, probability at most
`Q · 2Q / 2^512 + Q · Q / 2^320 + 2 Q² / 2^508` (`statementCollision_le`).
-/

@[expose] public section

open Security

namespace PcsUse

open LeanPcs LeanPcs.Protocol LeanPcs.Field LeanVM.Parameters LeanVM.Protocol
open LeanPcs.Protocol.Compile
open Security.Frame (recorded)

/-! ## `h40` runs and `pcs_statement` of their outputs -/

/-- **`h40` by a run of the transcript**: the sponge run of `tag32 ‖ x`'s padding with the suffix byte `0x1F`
(SHAKE256), `h` the 40 bytes of its end's digest part. -/
def H40Run (T : LeanVM.PermutationTranscript) (tag x h : Spec.Bytes) : Prop :=
  ∃ t, RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (Spec.Frame.tag32 tag ++ x ++ [shakeTag])) t ∧
    h = Spec.LeanPcs.digestBytes (pcsKit.digest.symm t.1.1)

/-- **`pcs_statement` by runs of the transcript**: each claim's hash, then the statement of the
hashes and their count (`Spec.Frame.statementInput`). -/
def StatementRun (T : LeanVM.PermutationTranscript) (claims : List Spec.Bytes) (statement : Spec.Bytes) :
    Prop :=
  ∃ hashes, List.Forall₂ (H40Run T Spec.Frame.claimTag) claims hashes ∧
    H40Run T Spec.Frame.statementTag (Spec.Frame.statementInput hashes) statement

/-- A run of a transcript is one of every transcript holding its entries. -/
theorem H40Run.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {tag x r : Spec.Bytes}
    (hr : H40Run T tag x r) : H40Run T' tag x r :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ FwdIn.mono h hp, he⟩

theorem StatementRun.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T')
    {claims : List Spec.Bytes} {s : Spec.Bytes} (hs : StatementRun T claims s) :
    StatementRun T' claims s :=
  let ⟨hashes, hh, hst⟩ := hs
  ⟨hashes, hh.imp fun _ _ ↦ H40Run.mono h, hst.mono h⟩

/-! ## Computed in a game -/

/-- **`h40` computed in a game is `h40` by a run of its transcript.** -/
theorem always_recorded_h40With (tag x : Spec.Bytes) :
    Always (recorded (Spec.Frame.h40With Rpm.queryPermutation tag x)) fun p ↦
      H40Run (commitQueries p.2) tag x p.1 := by
  rw [Spec.Frame.h40With, recorded_map]
  exact always_map ((always_recorded_shake256_320With _).mono fun _ ⟨t, ht, he⟩ ↦ ⟨t, ht, by rw [he]⟩)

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

variable {T : LeanVM.PermutationTranscript} (hcap : ¬ CapBad T) (hk : ¬ FreshBad shakeBad T)
include hcap hk

omit hcap hk in
theorem length_h40Run {tag x h : Spec.Bytes} (hr : H40Run T tag x h) : h.length = 40 := by
  obtain ⟨t, -, rfl⟩ := hr
  exact LeanPcs.digestBytes_length _

/-- **Two `h40` runs with one output are runs of one input.** -/
theorem h40Run_inj {tag x y h : Spec.Bytes} (hx : H40Run T tag x h) (hy : H40Run T tag y h) :
    x = y := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', he⟩ := hy
  exact List.append_cancel_left (shake_eq_of_runs hcap hk ht ht' (LeanPcs.digestBytes_injective he))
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
  -- One input: the count byte is its last, so the hashes' concatenations are one.
  have hflat := List.append_inj_left' (h40Run_inj hcap hk hs hs') rfl
  have hlen : ∀ {L H : List Spec.Bytes}, List.Forall₂ (H40Run T Spec.Frame.claimTag) L H →
      ∀ x ∈ H, x.length = 40 := fun hLH x hx ↦ by
    obtain ⟨c, -, hc⟩ := forall₂_mem_right hLH x hx
    exact length_h40Run hc
  have hHH := flatten_inj (n := 40) (by decide) (hlen hH) (hlen hH') hflat
  subst hHH
  exact forall₂_h40Run_inj hcap hk hH hH'

end Binding

/-- **Two lists of claims of one `pcs_statement` by runs of the transcript.** -/
def CollidingStatements (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ L L' s, L ≠ L' ∧ StatementRun T L s ∧ StatementRun T L' s

/-- A collision of statements is a capacity collision or a SHAKE256-320 collision. -/
theorem collidingStatements_imp {T : LeanVM.PermutationTranscript} (h : CollidingStatements T) :
    CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨L, L', s, hne, hs, hs'⟩ := h
  exact hne (statementRun_inj hno.1 hno.2 hs hs')

/-- The bound of a capacity or SHAKE256-320 collision in a recorded game of at most `Q` calls (`capBad_le`,
`shakeCollision_le`). -/
def collisionBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
    ((Q : ℚ) * (Q : ℕ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508)

/-- An event implying a capacity or SHAKE256-320 collision of the transcript has probability at most
`collisionBound Q` in a recorded game of at most `Q` calls. -/
theorem collision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (E : LeanVM.PermutationTranscript → Prop) (hE : ∀ T, E T → CapBad T ∨ FreshBad shakeBad T) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ E (commitQueries p.2)) ≤ collisionBound Q :=
  (Pr_run_mono _ fun _ h ↦ hE _ h).trans
    ((Pr_run_or_le _ _ _).trans (add_le_add (capBad_le G hG) (shakeCollision_le G hG)))

/-- **The frame's binding in the random-permutation model**: in a recorded game of at most `Q`
calls of `π`, `π⁻¹`, two lists of claims of one `pcs_statement`, both computed in the game over the
model's `π` (`always_recorded_pcsStatementWith`), have probability at most
`Q · 2Q / 2^512 + Q · Q / 2^320 + 2 Q² / 2^508` (`collisionBound Q`): a SHAKE256-320 collision, about `Q² / 2^320`. -/
theorem statementCollision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ CollidingStatements (commitQueries p.2)) ≤
      ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
        ((Q : ℚ) * (Q : ℕ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508) :=
  collision_le G hG _ fun _ ↦ collidingStatements_imp

end PcsUse

end
