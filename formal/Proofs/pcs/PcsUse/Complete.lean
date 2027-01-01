module

public import PcsUse.Multi
public import PcsUse.Sponge
public import LeanPcs.Complete.Theorem
public import LeanPcs.Zk.Alg.Layout
public import LeanPcs.Zk.Alg.Count

/-!
# Honest openings in a protocol's run

leanPCS's completeness (`Security.LeanPcs.Completeness`, `LeanPcs.Complete.completeness_holds`) is about an
opening verified right after it is made. A protocol's honest prover commits, goes on (other
commitments, Fiat–Shamir), opens, goes on again (other openings, the frame), and the block verifies
the opening later. `honestOpening_accepted`: in such a run (`honestOpeningGame`), the opening is
rejected, or none is made, with probability at most `completenessBound (Qpre + Qmid)`, the calls
before the commitment and between it and the opening; the same when `pre`'s value chooses the shape
(`honestOpeningGameD`, `honestOpeningD_accepted`). What comes after the opening changes
nothing: an honest opening that is made is accepted by the verifier at every permutation
(`LeanPcs.Complete.verifyFoldsWith_prove`), and the lazily sampled permutation only grows, so the
verification, however late, reads the commitment's and the opening's answers
(`LeanPcs.Complete.lazy_evalK`); the opening fails only when the prover makes none, which the
completeness experiment of the same commitment and point bounds.

For `k` openings, each is matched to `honestOpeningGame` (the run before its commitment as `pre`,
between its commitment and its point as `mid`, …) and the bounds add (`Pr_run_exists_lt_le`).
The verdict is `Spec.LeanPcs.verifyWith` on the commitment, `Committed.claimAt` and the proof; a frame's
`verifyBytesWith` on the claim's bytes is it once the bytes decode to that claim.

`honest_extracted`: **an honest commitment extracts to its words** (the setups' commitments). In a
game that commits honestly to `words b` after `pre` and runs `cont` on the commitment
(`honestCommitGame`), recorded, leanPCS's extractor reads other words, or none, from the game's
log with probability at most
`completenessBound (Qpre + Qcont) + extractionBound (Qpre + 2^40 + Qcont + 2^60) + n / 2^192`, the
commitment's and the opening's `2^40` and `2^60` calls replaced by tighter counts in `honest_extracted_of`.
The proof commits, as an extraction adversary, when the game ends (`honestAdversary`): it opens the
honest commitment at a uniform point (`uniformPoint`); the opening is accepted
(`honestOpening_accepted`), its claim holds of the extracted words (`LeanPcs.extraction_holds`),
and other words agree with the honest ones at the point with probability at most `n / 2^192`
(Schwartz–Zippel, `card_multilinearEval_eq_le`, from leanPCS's `LeanPcs.ZkAlg.card_mle_eq_zero`).
-/

open LeanPCS

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec.Verifier LeanPcs.Field
open LeanPCS.Security.Frame (recorded)
open LeanPcs.Complete (lazy_bind_le lazy_evalK ext_of_support Ext gOf gOf_agrees evalK
  evalK_commit evalK_proveLog evalK_verifyWith qc_simulate fwdOnly_simulate)

/-! ## Budgets -/

/-- A budget can grow. -/
theorem queryCostAtMost_mono {Q' : Type} {A : Q' → Type} {α : Type} (cost : Q' → ℕ) :
    ∀ {c : Rpm.Free Q' A α} {a b : ℕ}, c.QueryCostAtMost cost a → a ≤ b → c.QueryCostAtMost cost b
  | .pure _, _, _, _, _ => trivial
  | .query _ k, _, _, h, hab => ⟨by have := h.1; omega, fun r ↦
      queryCostAtMost_mono cost (c := k r) (h.2 r) (by omega)⟩

/-- A computation within `Q`, then a value: within `Q + R` before a continuation that is within
any `r ≥ R`. -/
theorem queryCostWithin_bind_pure {Q' : Type} {A : Q' → Type} {α β : Type} (cost : Q' → ℕ)
    {next : β → ℕ → Prop} {R : ℕ} (x : α → β) (hx : ∀ a r, R ≤ r → next (x a) r) :
    ∀ {c : Rpm.Free Q' A α} {Q : ℕ}, c.QueryCostAtMost cost Q →
      (c >>= fun a ↦ pure (x a)).QueryCostWithin cost (Q + R) next
  | .pure a, Q, _ => hx a _ (Nat.le_add_left _ _)
  | .query q k, Q, hc => ⟨by have := hc.1; omega, fun r ↦ by
      have := queryCostWithin_bind_pure cost x hx (hc.2 r)
      rwa [show Q - cost q + R = Q + R - cost q by have := hc.1; omega] at this⟩

/-! ## An honest opening in a protocol's run -/

section Opening

variable {β γ δ ε : Type} (shape : Spec.LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : β → Vector K (2 ^ shape.n))
  (mid : β → Spec.LeanPcs.Commitment → Rpm.Comp (γ × Vector E shape.n))
  (post : β → γ → Option (List UInt8) → Rpm.Comp δ)
  (after : β → γ → δ → Bool → Rpm.Comp ε)

/-- The verifier on the honest opening, if one was made. -/
def honestVerdict (c : Spec.LeanPcs.Prover.Committed shape) (z : Vector E shape.n) :
    Option (List UInt8) → Rpm.Comp Bool
  | none => pure false
  | some proof => Spec.LeanPcs.verifyWith Rpm.queryPermutation shape c.commitment (c.claimAt z) proof

/-- **An honest opening in a protocol's run**: `pre`; the honest commitment to `words b`; `mid`, from
the commitment, gives a value and the point; the honest opening there; `post`, from the opening;
the verifier on it; `after`. The outcome is `none` if no commitment was made, else the values and
the verdict. -/
def honestOpeningGame : Rpm.Comp (Option (γ × δ × Bool × ε)) :=
  pre >>= fun b ↦ Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape (words b) >>= fun cm ↦
    match cm with
    | none => pure none
    | some c =>
      mid b c.commitment >>= fun p ↦ Spec.LeanPcs.Prover.prove Rpm.queryPermutation c p.2 >>= fun pf ↦
        post b p.1 pf >>= fun d ↦ honestVerdict shape c p.2 pf >>= fun v ↦
          after b p.1 d v >>= fun e ↦ pure (some (p.1, d, v, e))

/-- **The opening is rejected**, or none was made. -/
def OpeningRejected : Option (γ × δ × Bool × ε) → Prop
  | none => True
  | some (_, _, v, _) => v = false

/-- **The completeness adversary of the opening**: `pre`, then the words and, from the
commitment, `mid`'s point. -/
def completenessAdversary : Security.LeanPcs.CompletenessAdversary :=
  pre >>= fun b ↦ pure ⟨shape, words b, fun c ↦ Prod.snd <$> mid b c⟩

theorem completenessExperiment_adversary :
    Security.LeanPcs.completenessExperiment (completenessAdversary shape pre words mid) =
      pre >>= fun b ↦ Security.LeanPcs.honestOpening shape (words b) (fun c ↦ Prod.snd <$> mid b c) >>=
        fun o ↦ match o with
          | none => pure (decide shape.Valid, false)
          | some (commitment, claim, proof) =>
            Spec.LeanPcs.verifyWith Rpm.queryPermutation shape commitment claim proof >>= fun acc ↦
              pure (decide shape.Valid, acc) := by
  simp only [Security.LeanPcs.completenessExperiment, completenessAdversary, bind_assoc, pure_bind]
  refine bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_, _, _⟩ <;> rfl

end Opening

/-! ### Its shape chosen by the run -/

section OpeningD

variable {β γ δ ε : Type} (shape : β → Spec.LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : ∀ b, Vector K (2 ^ (shape b).n))
  (mid : ∀ b, Spec.LeanPcs.Commitment → Rpm.Comp (γ × Vector E (shape b).n))
  (post : β → γ → Option (List UInt8) → Rpm.Comp δ)
  (after : β → γ → δ → Bool → Rpm.Comp ε)

/-- **An honest opening in a protocol's run, its shape `pre`'s choice**. -/
def honestOpeningGameD : Rpm.Comp (Option (γ × δ × Bool × ε)) :=
  pre >>= fun b ↦ Spec.LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b) >>= fun cm ↦
    match cm with
    | none => pure none
    | some c =>
      mid b c.commitment >>= fun p ↦ Spec.LeanPcs.Prover.prove Rpm.queryPermutation c p.2 >>= fun pf ↦
        post b p.1 pf >>= fun d ↦ honestVerdict (shape b) c p.2 pf >>= fun v ↦
          after b p.1 d v >>= fun e ↦ pure (some (p.1, d, v, e))

/-- **The completeness adversary of the opening**: `pre`, then the shape, the words and, from the commitment,
`mid`'s point. -/
def completenessAdversaryD : Security.LeanPcs.CompletenessAdversary :=
  pre >>= fun b ↦ pure ⟨shape b, words b, fun c ↦ Prod.snd <$> mid b c⟩

theorem completenessExperiment_adversaryD :
    Security.LeanPcs.completenessExperiment (completenessAdversaryD shape pre words mid) =
      pre >>= fun b ↦ Security.LeanPcs.honestOpening (shape b) (words b) (fun c ↦ Prod.snd <$> mid b c) >>=
        fun o ↦ match o with
          | none => pure (decide (shape b).Valid, false)
          | some (commitment, claim, proof) =>
            Spec.LeanPcs.verifyWith Rpm.queryPermutation (shape b) commitment claim proof >>= fun acc ↦
              pure (decide (shape b).Valid, acc) := by
  simp only [Security.LeanPcs.completenessExperiment, completenessAdversaryD, bind_assoc, pure_bind]
  refine bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_, _, _⟩ <;> rfl

/-- **The honest proof verifies**: under a permutation `g` that committed `words` and made the opening at `pt`,
`verifyWith`'s folds succeed. -/
theorem verifyFolds_honest (g : KeccakState → KeccakState) {sh : Spec.LeanPcs.Shape} (hs : sh.Valid)
    (words : Vector K (2 ^ sh.n)) {c : Spec.LeanPcs.Prover.Committed sh}
    (hc : Spec.LeanPcs.Prover.commit (M := Id) g sh words = some c) (pt : Vector E sh.n) {pf}
    (hp : (LeanPcs.Complete.proveLog (M := Id) g c pt Spec.Prover.grindTries).1 = some pf) :
    (Spec.LeanPcs.verifyFoldsWith (M := Id) g sh c.commitment (c.claimAt pt) pf).isSome = true := by
  have hprove : Spec.LeanPcs.Prover.prove (M := Id) g c pt = some pf := by
    rw [← LeanPcs.Complete.fst_proveLog]
    exact hp
  obtain ⟨folds, hfolds⟩ := LeanPcs.Complete.verifyFoldsWith_prove g hs words hc pt hprove
  rw [hfolds]
  rfl

/-- **An honest opening is rejected at most as often as in leanPCS's completeness experiment.** -/
theorem honestOpeningD_le (hv : Always pre fun b ↦ (shape b).Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGameD shape pre words mid post after)) OpeningRejected ≤
      Rpm.Pr (Rpm.run (Security.LeanPcs.completenessExperiment (completenessAdversaryD shape pre words mid)))
        (fun o ↦ o.1 = true ∧ o.2 = false) := by
  rw [Pr_run_le_Pr_run_iff, completenessExperiment_adversaryD]
  unfold honestOpeningGameD Common.runWithRandomPermutation
  simp only [Rpm.toOracleComp_bind]
  refine lazy_bind_le _ _ _ _ _ [] fun r1 hr1 ↦ ?_
  obtain ⟨-, hl1⟩ := ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 hpre) []
    (by simp; omega) r1 hr1
  have hs : r1.1 ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp pre)).run' []) := by
    rw [StateT.run'_eq, support_map]; exact ⟨r1, hr1, rfl⟩
  have hvb : (shape r1.1).Valid := mem_support_of_always hv r1.1 (support_simulateQ_run'_subset _ _ _ hs)
  simp only [Security.LeanPcs.honestOpening, Rpm.toOracleComp_bind, bind_assoc,
    LeanPcs.Complete.toOracleComp_commit]
  refine lazy_bind_le _ _ _ _ _ _ fun r2 hr2 ↦ ?_
  simp only [List.length_nil, Nat.zero_add] at hl1
  obtain ⟨hx2, hl2⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_commit (shape r1.1) (words r1.1)))
    _ (by omega) r2 hr2
  rcases r2 with ⟨_ | c, E2⟩
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hvb, LeanPcs.Complete.toOracleComp_free_pure]
  dsimp only at hx2 hl2 ⊢
  simp only [Rpm.toOracleComp_bind, bind_map_left, bind_assoc]
  refine lazy_bind_le _ _ _ _ _ _ fun r3 hr3 ↦ ?_
  obtain ⟨hx3, hl3⟩ := ext_of_support
    ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hmid r1.1 c.commitment)) _ (by omega)
    r3 hr3
  rw [← LeanPcs.Complete.fst_proveLog, Rpm.toOracleComp_map, LeanPcs.Complete.toOracleComp_proveLog]
  simp only [bind_map_left]
  refine lazy_bind_le _ _ _ _ _ _ fun r4 hr4 ↦ ?_
  obtain ⟨hx4, hl4⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_proveLog c r3.1.2
    (by norm_num [Spec.Prover.grindTries]))) _ (by omega) r4 hr4
  rcases hpf : r4.1.1 with _ | pf
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hvb, LeanPcs.Complete.toOracleComp_free_pure]
  refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦ ?_) zero_le
  simp only [StateT.run'_eq, support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨r5, hr5, r6, hr6, r7, -, hz⟩ := hz
  simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  have hz' : z.1 = some (r3.1.1, r5.1, r6.1, r7.1) := by rw [hz]
  rw [hz']
  show ¬ r6.1 = false
  have hr6' : r6 ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation (Spec.LeanPcs.verifyWith callKeccakF1600 (shape r1.1)
        c.commitment (c.claimAt r3.1.2) pf))).run r5.2) := by
    simpa only [honestVerdict, LeanPcs.Complete.toOracleComp_verifyWith] using hr6
  have hx5 := (ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (hpost _ _ _)) _ (by omega) r5 hr5).1
  have hx6 := LeanPcs.Complete.fwdOnly_ext (fwdOnly_simulate _) _ r6 hr6'
  have hg2 : ∀ x y, Common.forwardLookup E2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y (hx4 x y (hx3 x y h))))
  have hg4 : ∀ x y, Common.forwardLookup r4.2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y h))
  have hc := lazy_evalK _ (gOf r6.2) r1.2 (some c, E2) hr2 hg2
  rw [evalK_commit] at hc
  have hp := lazy_evalK _ (gOf r6.2) r3.2 r4 hr4 hg4
  rw [evalK_proveLog] at hp
  have hv6 := lazy_evalK _ (gOf r6.2) r5.2 r6 hr6' (gOf_agrees _)
  rw [evalK_verifyWith] at hv6
  rw [← hv6]
  change ¬ (Spec.LeanPcs.verifyFoldsWith (M := Id) (gOf r6.2) (shape r1.1) c.commitment (c.claimAt r3.1.2)
    pf).isSome = false
  rw [verifyFolds_honest (gOf r6.2) hvb (words r1.1) hc r3.1.2 (by rw [hp]; exact hpf)]
  simp

/-- The completeness adversary makes `pre`'s calls, then `mid`'s. -/
theorem completenessAdversaryD_callsAtMost {Qpre Qmid : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid) :
    (completenessAdversaryD shape pre words mid).CallsAtMost (Qpre + Qmid) :=
  queryCostWithin_bind_pure _ _ (fun b _ hr c ↦
    queryCostAtMost_mono _ ((LeanPcs.queryCostAtMost_map _ _ _ _).2 (hmid b c)) hr) hpre

/-- **An honest opening whose shape the run chooses is accepted**, however late the verifier reads it: rejected, or
none made, with probability at most `completenessBound (Qpre + Qmid)`. -/
theorem honestOpeningD_accepted (hv : Always pre fun b ↦ (shape b).Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGameD shape pre words mid post after)) OpeningRejected ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) :=
  (honestOpeningD_le shape pre words mid post after hv hpre hmid hpost hQ).trans
    (LeanPcs.Complete.completeness_holds _ _
      (completenessAdversaryD_callsAtMost shape pre words mid hpre hmid))

end OpeningD

section Opening

variable {β γ δ ε : Type} (shape : Spec.LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : β → Vector K (2 ^ shape.n))
  (mid : β → Spec.LeanPcs.Commitment → Rpm.Comp (γ × Vector E shape.n))
  (post : β → γ → Option (List UInt8) → Rpm.Comp δ)
  (after : β → γ → δ → Bool → Rpm.Comp ε)

/-- `honestOpeningGame` is `honestOpeningGameD` at a constant shape. -/
theorem honestOpeningGame_eq :
    honestOpeningGame shape pre words mid post after = honestOpeningGameD (fun _ ↦ shape) pre words mid post after := by
  unfold honestOpeningGame honestOpeningGameD
  refine bind_congr fun _ ↦ bind_congr fun cm ↦ ?_
  rcases cm with _ | _ <;> rfl

/-- **An honest opening is rejected at most as often as in leanPCS's completeness experiment**: `honestOpeningD_le`
at a constant shape. -/
theorem honestOpening_le (hv : shape.Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGame shape pre words mid post after)) OpeningRejected ≤
      Rpm.Pr (Rpm.run (Security.LeanPcs.completenessExperiment (completenessAdversary shape pre words mid)))
        (fun o ↦ o.1 = true ∧ o.2 = false) := by
  rw [honestOpeningGame_eq]
  exact honestOpeningD_le (fun _ ↦ shape) pre words mid post after ((always_true pre).mono fun _ _ ↦ hv) hpre hmid
    hpost hQ

/-- The completeness adversary makes `pre`'s calls, then `mid`'s. -/
theorem completenessAdversary_callsAtMost {Qpre Qmid : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid) :
    (completenessAdversary shape pre words mid).CallsAtMost (Qpre + Qmid) :=
  completenessAdversaryD_callsAtMost (fun _ ↦ shape) pre words mid hpre hmid

/-- **An honest opening in a protocol's run is accepted**, however late the verifier reads it: at
a valid shape, with at most `Qpre` calls before the commitment, `Qmid` between the commitment and
the point, and `Qpost` between the opening and its verification, it is rejected, or none is made,
with probability at most leanPCS's `completenessBound (Qpre + Qmid)`. -/
theorem honestOpening_accepted (hv : shape.Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGame shape pre words mid post after)) OpeningRejected ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) :=
  (honestOpening_le shape pre words mid post after hv hpre hmid hpost hQ).trans
    (LeanPcs.Complete.completeness_holds _ _
      (completenessAdversary_callsAtMost shape pre words mid hpre hmid))

end Opening

/-! ## Schwartz–Zippel for the words' extension -/

section SZ

open LeanPcs.ZkAlg LeanPcs.Protocol.Whir

/-- The words' extension at a point is that of their table on the cube. -/
theorem multilinearEval_eq_mleK {n : ℕ} (W : Vector K (2 ^ n)) (p : Fin n → E) :
    multilinearEval (W.toList.map ofK) (List.ofFn p) =
      mleK (fun x ↦ W.toList.getD (bitsToNat x) 0) p := by
  have h := LeanPcs.Zk.multilinearEval_split (r := n) (s := 0) W.toList (by simp) p Fin.elim0
  rw [List.ofFn_zero, List.append_nil] at h
  rw [h, Fintype.sum_unique]
  have hb : ∀ y : Fin 0 → Bool, bitsToNat y = 0 := fun y ↦ by simp [bitsToNat]
  simp [cubeEq, hb]

/-- **Two different tables have equal extensions at no more than `n |E|^(n-1)` points.** -/
theorem card_multilinearEval_eq_le {n : ℕ} {W W' : Vector K (2 ^ n)} (hW : W ≠ W') :
    (Finset.univ.filter fun p : Fin n → E ↦
        multilinearEval (W.toList.map ofK) (List.ofFn p) =
          multilinearEval (W'.toList.map ofK) (List.ofFn p)).card * Fintype.card E ≤
      n * Fintype.card E ^ n := by
  classical
  set G : (Fin n → Bool) → E := fun x ↦
    algebraMap K E (W.toList.getD (bitsToNat x) 0) - algebraMap K E (W'.toList.getD (bitsToNat x) 0)
  have hG : G ≠ 0 := by
    intro h0
    refine hW (Vector.ext fun i hi ↦ ?_)
    have hx := congrFun h0 ((bitsEquiv n).symm ⟨i, hi⟩)
    have hbits : bitsToNat ((bitsEquiv n).symm ⟨i, hi⟩) = i := by
      rw [← bitsEquiv_val, Equiv.apply_symm_apply]
    simp only [G, hbits, Pi.zero_apply, sub_eq_zero] at hx
    have hx' := (algebraMap K E).injective hx
    rwa [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
      Vector.getElem_toList, Vector.getElem_toList] at hx'
  have hfilter : (Finset.univ.filter fun p : Fin n → E ↦
      multilinearEval (W.toList.map ofK) (List.ofFn p) =
        multilinearEval (W'.toList.map ofK) (List.ofFn p)) =
      Finset.univ.filter fun p ↦ mle G p = 0 := by
    refine Finset.filter_congr fun p _ ↦ ?_
    rw [multilinearEval_eq_mleK, multilinearEval_eq_mleK, ← sub_eq_zero]
    simp only [mleK, mle, G, sub_mul, Finset.sum_sub_distrib]
  rw [hfilter]
  exact card_mle_eq_zero G hG

end SZ

/-! ## A uniform point -/

/-- The points of `E^n` are as many as some coin's answers. -/
theorem card_points_eq (n : ℕ) : Fintype.card (Fin n → E) - 1 + 1 = Fintype.card (Fin n → E) :=
  Nat.sub_add_cancel Fintype.card_pos

/-- **A uniform point of `E^n`**, from one coin. -/
noncomputable def uniformPoint (n : ℕ) : Rpm.Coins (Vector E n) :=
  (fun i ↦ Vector.ofFn ((Fintype.equivFin (Fin n → E)).symm (Fin.cast (card_points_eq n) i))) <$>
    Rpm.coin (Fintype.card (Fin n → E) - 1)

open Classical in
/-- **An event of the uniform point** has the share of the points it holds at. -/
theorem prEvent_uniformPoint_le (n k : ℕ) (P : Vector E n → Prop)
    (hP : (Finset.univ.filter fun p : Fin n → E ↦ P (Vector.ofFn p)).card * Fintype.card E ≤
      k * Fintype.card E ^ n) :
    Pr{let z ← (uniformPoint n).toProbComp}[P z] ≤ (k : ℝ≥0∞) / Fintype.card E := by
  classical
  rw [uniformPoint, Rpm.Coins.toProbComp_map, Rpm.toProbComp_coin, prEvent_map,
    ProbComp.prEvent_uniformFin]
  set e : Fin (Fintype.card (Fin n → E) - 1 + 1) ≃ (Fin n → E) :=
    (finCongr (card_points_eq n)).trans (Fintype.equivFin (Fin n → E)).symm
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n → E) - 1 + 1) ↦
      P (Vector.ofFn ((Fintype.equivFin (Fin n → E)).symm (Fin.cast (card_points_eq n) i)))).card =
      (Finset.univ.filter fun p : Fin n → E ↦ P (Vector.ofFn p)).card := by
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa [e] using hi)
      (fun i _ j _ h ↦ e.injective h) (fun p hp ↦ ⟨e.symm p, by simpa [e] using hp, by simp⟩)
  rw [hcard, show ((Fintype.card (Fin n → E) - 1 : ℕ) : ℝ≥0∞) + 1 = Fintype.card (Fin n → E) by
    exact_mod_cast card_points_eq n, Fintype.card_fun, Fintype.card_fin]
  have hE : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hN : ((Fintype.card E ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pow_ne_zero _ Fintype.card_ne_zero
  rw [ENNReal.div_le_iff hN (ENNReal.natCast_ne_top _)]
  calc _ = ((Finset.univ.filter fun p : Fin n → E ↦ P (Vector.ofFn p)).card : ℝ≥0∞) *
          Fintype.card E / Fintype.card E :=
        (ENNReal.mul_div_cancel_right hE (ENNReal.natCast_ne_top _)).symm
    _ ≤ (k * (Fintype.card E ^ n : ℕ) : ℝ≥0∞) / Fintype.card E :=
        ENNReal.div_le_div_right (by exact_mod_cast hP) _
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- **Two different tables agree at a uniform point** with probability at most `n / |E|`. -/
theorem prEvent_uniformPoint_eq_le {n : ℕ} {W W' : Vector K (2 ^ n)} (hW : W ≠ W') :
    Pr{let z ← (uniformPoint n).toProbComp}[
        Spec.Verifier.multilinearEval (W.toList.map ofK) z.toList =
          Spec.Verifier.multilinearEval (W'.toList.map ofK) z.toList] ≤
      (n : ℝ≥0∞) / Fintype.card E :=
  prEvent_uniformPoint_le n n _ (by convert card_multilinearEval_eq_le hW using 4; rw [Vector.toList_ofFn])

/-- Coins in the model leave the edges, their value of the coins' law. -/
theorem run_liftCoins {γ : Type} :
    ∀ (c : Rpm.Coins γ) (E : Edges), (simulateQ Common.lazyRandomPermutationOracles
      (Rpm.toOracleComp (Rpm.liftCoins c))).run E = (fun z ↦ (z, E)) <$> c.toProbComp
  | .pure a, E => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.pure a : Rpm.Coins γ)) = pure a := rfl
    rw [this]
    simp
  | .query n k, E => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.query n k : Rpm.Coins γ)) =
        liftM (Common.RandomPermutationOracles.query (.inl n)) >>= fun u ↦
          Rpm.toOracleComp (Rpm.liftCoins (k u)) := rfl
    rw [this, Rpm.Coins.toProbComp_query]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    simp only [Common.lazyRandomPermutationOracles]
    simp [run_liftCoins]
    rfl

/-- **A draw of coins first**: an event that the continuation never has outside `P` of the coins
has at most `P`'s probability. -/
theorem Pr_runFrom_liftCoins_bind_le {γ δ : Type} (c : Rpm.Coins γ) (f : γ → Rpm.Comp δ)
    (E : Edges) (P : γ → Prop) (q : δ → Prop)
    (h : ∀ z E', ¬ P z → Pr{let y ← runFrom (f z) E'}[q y] = 0) :
    Pr{let y ← runFrom (Rpm.liftCoins c >>= f) E}[q y] ≤ Pr{let z ← c.toProbComp}[P z] := by
  rw [runFrom_bind, run_liftCoins, bind_map_left]
  exact prEvent_bind_le_prEvent_of_support _ _ _ _ fun z _ hz ↦ h z E hz

/-! ## Honest commitments extract to their words -/

/-- **The honest commitment holds the words it was given**, in a form that shows it. -/
theorem commit_words {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    (shape : Spec.LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    Spec.LeanPcs.Prover.commit π shape w =
      Option.map (fun c : Spec.LeanPcs.Prover.Committed shape ↦ ⟨w, c.commitment, c.tree⟩) <$>
        Spec.LeanPcs.Prover.commit π shape w := by
  unfold Spec.LeanPcs.Prover.commit
  split
  · simp only [map_bind, map_pure, Option.map_some]
  · simp

/-- **A game's probability is at most that of the game followed by a continuation** that, after an
outcome of the event, has the second event with probability one. -/
theorem Pr_run_le_bind {γ δ : Type} (c : Rpm.Comp γ) (f : γ → Rpm.Comp δ) (p : γ → Prop)
    (q : γ × δ → Prop) (h : ∀ a, p a → ∀ E, Pr{let y ← runFrom (f a) E}[q (a, y)] = 1) :
    Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run (c >>= fun a ↦ (fun o ↦ (a, o)) <$> f a)) q := by
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  rw [runFrom_bind]
  have e : runFrom c [] = Prod.fst <$>
      (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run [] := rfl
  rw [e, prEvent_map]
  refine prEvent_le_prEvent_bind_of_support _ _ _ _ fun x _ hx ↦ ?_
  rw [runFrom_map, prEvent_map]
  exact h x.1 hx x.2

section Honest

variable {β α : Type} (shape : Spec.LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : β → Vector K (2 ^ shape.n)) (cont : β → Option Spec.LeanPcs.Commitment → Rpm.Comp α)

/-- **A game with an honest commitment**: `pre`; the honest commitment to `words b`; `cont` on the
commitment. Its outcome holds `pre`'s value, the commitment (none if the shape has no levels) and
`cont`'s value. -/
def honestCommitGame : Rpm.Comp (β × Option Spec.LeanPcs.Commitment × α) :=
  pre >>= fun b ↦ Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape (words b) >>= fun cm ↦
    cont b (cm.map (·.commitment)) >>= fun a ↦ pure (b, cm.map (·.commitment), a)

/-- **The honest commitment's words are not extracted**: leanPCS's extractor, from the log, does
not read the words under the commitment. -/
def NotExtracted (z : (β × Option Spec.LeanPcs.Commitment × α) × Rpm.Log) : Prop :=
  ∃ c, z.1.2.1 = some c ∧ LeanPcs.pcsExtractor shape c z.2 ≠ some (words z.1.1)

/-- The honest prover's state, its words those it was given. -/
def withWords (b : β) (c : Spec.LeanPcs.Prover.Committed shape) : Spec.LeanPcs.Prover.Committed shape :=
  ⟨words b, c.commitment, c.tree⟩

/-- The game, keeping the prover's state. -/
def committedGame : Rpm.Comp (β × Option (Spec.LeanPcs.Prover.Committed shape) × α) :=
  pre >>= fun b ↦ Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape (words b) >>= fun cm ↦
    cont b (cm.map (·.commitment)) >>= fun a ↦ pure (b, cm.map (withWords shape words b), a)

/-- The claim of the words at a point. -/
def claimOf (b : β) (z : Vector E shape.n) : Spec.LeanPcs.PcsClaim shape.n :=
  ⟨z, Spec.Verifier.multilinearEval ((words b).toList.map ofK) z.toList⟩

/-- After the game: a uniform point, the honest opening there, the verifier. -/
noncomputable def checkOpening (q : β × Option (Spec.LeanPcs.Prover.Committed shape) × α) :
    Rpm.Comp (Option (Vector E shape.n × Option (List UInt8) × Bool)) :=
  match q.2.1 with
  | none => pure none
  | some c =>
    Rpm.liftCoins (uniformPoint shape.n) >>= fun z ↦
      Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z >>= fun pf ↦
        Spec.LeanPcs.verifyWith Rpm.queryPermutation shape c.commitment (claimOf shape words q.1 z)
          (pf.getD []) >>= fun v ↦ pure (some (z, pf, v))

/-- The game recorded, then the check. -/
noncomputable def checkGame : Rpm.Comp (((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool)) :=
  recorded (committedGame shape pre words cont) >>= fun p ↦
    (fun o ↦ (p, o)) <$> checkOpening shape words p.1

theorem honestCommitGame_eq :
    honestCommitGame shape pre words cont =
      (fun q ↦ (q.1, q.2.1.map (·.commitment), q.2.2)) <$> committedGame shape pre words cont := by
  unfold honestCommitGame committedGame
  simp only [map_bind, map_pure, Option.map_map]
  rfl

/-! ### The events of the check -/

/-- The words under the commitment are not extracted, and the check ran. -/
def CheckNotExtracted (z : ((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool)) : Prop :=
  ∃ c t, z.1.1.2.1 = some c ∧ z.2 = some t ∧
    LeanPcs.pcsExtractor shape c.commitment z.1.2 ≠ some (words z.1.1.1)

/-- The honest opening is rejected, or none is made. -/
def CheckRejected (z : ((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool)) : Prop :=
  ∃ t pf v, z.2 = some (t, pf, v) ∧ (pf = none ∨ v = false)

/-- The opening is accepted and its claim does not hold of the extracted words. -/
def CheckBroken (z : ((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool)) : Prop :=
  ∃ c t pf, z.1.1.2.1 = some c ∧ z.2 = some (t, pf, true) ∧
    ¬ ∃ W, LeanPcs.pcsExtractor shape c.commitment z.1.2 = some W ∧
      (claimOf shape words z.1.1.1 t).Holds W

/-- Other words are extracted, and their extension agrees with the words' at the point. -/
def CheckCollides (z : ((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool)) : Prop :=
  ∃ c t pf v W, z.1.1.2.1 = some c ∧ z.2 = some (t, pf, v) ∧
    LeanPcs.pcsExtractor shape c.commitment z.1.2 = some W ∧ W ≠ words z.1.1.1 ∧
      (claimOf shape words z.1.1.1 t).Holds W

/-- The words not extracted: the opening rejected, a break of extraction, or a collision. -/
theorem checkNotExtracted_imp (z : ((β × Option (Spec.LeanPcs.Prover.Committed shape) × α) × Rpm.Log) ×
    Option (Vector E shape.n × Option (List UInt8) × Bool))
    (h : CheckNotExtracted shape words z) :
    CheckRejected shape z ∨ CheckBroken shape words z ∨ CheckCollides shape words z := by
  obtain ⟨c, ⟨t, pf, v⟩, hc, ht, hne⟩ := h
  by_cases hr : pf = none ∨ v = false
  · exact Or.inl ⟨t, pf, v, ht, hr⟩
  have hv : v = true := by simpa using (not_or.mp hr).2
  subst hv
  by_cases hb : ∃ W, LeanPcs.pcsExtractor shape c.commitment z.1.2 = some W ∧
      (claimOf shape words z.1.1.1 t).Holds W
  · obtain ⟨W, hW, hH⟩ := hb
    exact Or.inr (Or.inr ⟨c, t, pf, true, W, hc, ht, hW, fun he ↦ hne (he ▸ hW), hH⟩)
  · exact Or.inr (Or.inl ⟨c, t, pf, hc, ht, hb⟩)

/-- **The words not extracted, in the game, have at most the probability they have in the
check.** -/
theorem Pr_notExtracted_le :
    Rpm.Pr (Rpm.run (recorded (honestCommitGame shape pre words cont)))
        (NotExtracted shape words) ≤
      Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (CheckNotExtracted shape words) := by
  rw [honestCommitGame_eq, recorded_map, Pr_run_map]
  refine Pr_run_le_bind _ _ _ _ fun p hp E ↦ ?_
  obtain ⟨c0, hc0, hne⟩ := hp
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc0
  unfold checkOpening
  rw [hc]
  dsimp only
  have e : (Rpm.liftCoins (uniformPoint shape.n) >>= fun z ↦
      Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z >>= fun pf ↦
        Spec.LeanPcs.verifyWith Rpm.queryPermutation shape c.commitment (claimOf shape words p.1.1 z)
          (pf.getD []) >>= fun v ↦ (pure (some (z, pf, v)) : Rpm.Comp _)) =
      some <$> (Rpm.liftCoins (uniformPoint shape.n) >>= fun z ↦
        Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z >>= fun pf ↦
          Spec.LeanPcs.verifyWith Rpm.queryPermutation shape c.commitment (claimOf shape words p.1.1 z)
            (pf.getD []) >>= fun v ↦ pure (z, pf, v)) := by
    simp only [map_bind, map_pure]
  rw [e, runFrom_map, prEvent_map]
  exact prEvent_eq_one_of_forall_mem_support _ _ fun x _ ↦ ⟨c, x, hc, rfl, hne⟩

/-! ### The opening rejected -/

/-- The point drawn after `cont`, as `honestOpeningGame`'s `mid`. -/
noncomputable def midOf (b : β) (c : Spec.LeanPcs.Commitment) : Rpm.Comp (α × Vector E shape.n) :=
  cont b (some c) >>= fun a ↦ (fun z ↦ (a, z)) <$> Rpm.liftCoins (uniformPoint shape.n)

/-- **The check's opening is rejected at most as often as an honest opening in a run.** -/
theorem Pr_checkRejected_le :
    Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (CheckRejected shape) ≤
      Rpm.Pr (Rpm.run (honestOpeningGame shape pre words (midOf shape cont)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        OpeningRejected := by
  have e : Prod.snd <$> checkGame shape pre words cont =
      committedGame shape pre words cont >>= checkOpening shape words := by
    rw [checkGame, map_bind]
    simp only [Functor.map_map, id_map']
    conv_rhs => rw [← fst_recorded (committedGame shape pre words cont), bind_map_left]
  have h1 := Pr_run_map Prod.snd (checkGame shape pre words cont)
    (fun o ↦ ∃ t pf v, o = some (t, pf, v) ∧ (pf = none ∨ v = false))
  rw [e] at h1
  refine le_of_eq_of_le (h1.symm.trans rfl) (Pr_run_le_of_runFrom _ _ _ _ ?_)
  unfold committedGame honestOpeningGame
  simp only [bind_assoc, pure_bind]
  refine Pr_runFrom_bind_mono _ _ _ _ _ (fun b E ↦ ?_) []
  rw [commit_words, bind_map_left, bind_map_left]
  refine Pr_runFrom_bind_mono _ _ _ _ _ (fun cm E ↦ ?_) E
  rcases cm with _ | c
  · refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun a E ↦ ?_) E) zero_le
    exact Pr_runFrom_pure_of_not E fun ⟨_, _, _, h, _⟩ ↦ by cases h
  · simp only [Option.map_some, checkOpening, midOf, bind_assoc, bind_map_left]
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun a E ↦ ?_) E
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun z E ↦ ?_) E
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun pf E ↦ ?_) E
    rcases pf with _ | pf
    · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
      simp only [honestVerdict, pure_bind]
      exact Pr_runFrom_pure_of E (rfl : false = false)
    · simp only [honestVerdict, Option.getD_some]
      refine Pr_runFrom_bind_mono _ _ _ _ _ (fun v E ↦ le_of_eq ?_) E
      rw [Pr_runFrom_pure, Pr_runFrom_pure]
      congr 1
      exact propext ⟨fun ⟨_, _, _, h, h'⟩ ↦ by
        cases h
        exact (show v = false by simpa using h'), fun h ↦ ⟨z, some pf, v, rfl, Or.inr h⟩⟩

/-! ### Extraction -/

/-- **The extraction adversary**: it commits when the game ends to the honest commitment, then
opens it at a uniform point with the honest prover. -/
noncomputable def commitAtEnd (q : β × Option (Spec.LeanPcs.Prover.Committed shape) × α) :
    Security.LeanPcs.CommitmentAndOpening :=
  match q.2.1 with
  | none => ⟨0, default, pure (⟨#v[], 0⟩, [])⟩
  | some c => ⟨shape.n, c.commitment, Rpm.liftCoins (uniformPoint shape.n) >>= fun z ↦
      Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z >>= fun pf ↦
        pure (claimOf shape words q.1 z, pf.getD [])⟩

/-- The extraction adversary of the game. -/
noncomputable def honestAdversary : Security.LeanPcs.ExtractionAdversary :=
  commitAtEnd shape words <$> committedGame shape pre words cont

/-- **The check's break is a break of extraction by `honestAdversary`.** -/
theorem Pr_checkBroken_le :
    Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (CheckBroken shape words) ≤
      Rpm.Pr (Rpm.run (Security.LeanPcs.extractionExperiment shape.logInvRate
        (honestAdversary shape pre words cont))) (Security.LeanPcs.BreaksExtraction LeanPcs.pcsExtractor) := by
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold Security.LeanPcs.extractionExperiment honestAdversary checkGame
  rw [show ((commitAtEnd shape words <$> committedGame shape pre words cont).interp
    Rpm.recordQuery).run [] = recorded (commitAtEnd shape words <$> committedGame shape pre words
      cont) from rfl, recorded_map, bind_map_left]
  refine Pr_runFrom_bind_mono _ _ _ _ _ (fun p E ↦ ?_) []
  rw [Pr_runFrom_map]
  rcases hc : p.1.2.1 with _ | c
  · refine le_of_eq_of_le ?_ zero_le
    unfold checkOpening
    rw [hc]
    exact Pr_runFrom_pure_of_not E fun ⟨_, _, _, _, h, _⟩ ↦ by cases h
  · unfold checkOpening commitAtEnd
    rw [hc]
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun z E ↦ ?_) E
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun pf E ↦ ?_) E
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun v E ↦ ?_) E
    by_cases hb : Security.LeanPcs.BreaksExtraction LeanPcs.pcsExtractor
        ⟨⟨shape.n, shape.logInvRate⟩, c.commitment, p.2, claimOf shape words p.1.1 z, pf.getD [], v⟩
    · rw [Pr_runFrom_pure_of E hb]
      exact prEvent_le_one _
    · refine le_of_eq_of_le (Pr_runFrom_pure_of_not E ?_) zero_le
      rintro ⟨c', t, pf', hc', ht, hno⟩
      rw [hc] at hc'
      cases hc'
      cases ht
      exact hb ⟨rfl, hno⟩

/-- The honest commitment makes at most `2^40` calls. -/
theorem commit_cost (w : Vector K (2 ^ shape.n)) :
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape w).QueryCostAtMost Rpm.permutationCallCost
      (2 ^ 40) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, LeanPcs.Complete.toOracleComp_commit]
  exact qc_simulate (LeanPcs.Complete.qc_commit _ _)

/-- The honest opening makes at most `2^60` calls. -/
theorem prove_cost (c : Spec.LeanPcs.Prover.Committed shape) (z : Vector E shape.n) :
    (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost
      (2 ^ 60) := by
  rw [← LeanPcs.Complete.fst_proveLog, LeanPcs.queryCostAtMost_map,
    Rpm.queryCostAtMost_permutationCallCost_iff, LeanPcs.Complete.toOracleComp_proveLog]
  exact qc_simulate (LeanPcs.Complete.qc_proveLog _ _ (by norm_num [Spec.Prover.grindTries]))

/-- **The extraction adversary's calls**: `pre`'s, the commitment's (at most `Ccommit`), `cont`'s and the opening's
(at most `Copen`). -/
theorem honestAdversary_callsAtMost_of {Qpre Qcont Ccommit Copen : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hcont : ∀ b c, (cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont)
    (hcommit : ∀ b, (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape (words b)).QueryCostAtMost
      Rpm.permutationCallCost Ccommit)
    (hprove : ∀ (c : Spec.LeanPcs.Prover.Committed shape) z,
      (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost Copen) :
    (honestAdversary shape pre words cont).CallsAtMost (Qpre + (Ccommit + (Qcont + Copen))) := by
  rw [Security.LeanPcs.ExtractionAdversary.CallsAtMost, LeanPcs.queryCostWithin_iff, honestAdversary,
    bind_map_left]
  simp only [committedGame, bind_assoc, pure_bind]
  refine LeanPcs.Complete.free_bind _ hpre fun b ↦ ?_
  refine LeanPcs.Complete.free_bind _ (hcommit b) fun cm ↦ ?_
  refine LeanPcs.Complete.free_bind _ (hcont _ _) fun a ↦ ?_
  rw [LeanPcs.queryCostAtMost_map]
  rcases cm with _ | c
  · exact trivial
  · refine LeanPcs.Complete.liftCoins_bind _ (fun _ ↦ rfl) _ _ _ fun z ↦ ?_
    rw [← Nat.add_zero Copen]
    exact LeanPcs.Complete.free_bind _ (hprove _ _) fun _ ↦ trivial

/-! ### The collision -/

/-- **Other words agree with the words at the uniform point** with probability at most
`n / 2^192`. -/
theorem Pr_checkCollides_le :
    Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (CheckCollides shape words) ≤
      (shape.n : ℚ) / 2 ^ 192 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_natCast]
  rw [← runFrom_nil, checkGame, runFrom_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun r ↦ ?_
  rw [Pr_runFrom_map]
  rcases hc : r.1.1.2.1 with _ | c
  · refine le_of_eq_of_le ?_ zero_le
    unfold checkOpening
    rw [hc]
    exact Pr_runFrom_pure_of_not _ fun ⟨_, _, _, _, _, _, h, _⟩ ↦ by cases h
  unfold checkOpening
  rw [hc]
  dsimp only
  refine (Pr_runFrom_liftCoins_bind_le _ _ _ (fun z ↦ ∃ W,
    LeanPcs.pcsExtractor shape c.commitment r.1.2 = some W ∧ W ≠ words r.1.1.1 ∧
      (claimOf shape words r.1.1.1 z).Holds W) _ fun z E' hz ↦ ?_).trans ?_
  · refine Pr_runFrom_bind_eq_zero _ _ _ (fun pf E ↦ ?_) E'
    refine Pr_runFrom_bind_eq_zero _ _ _ (fun v E ↦ ?_) E
    refine Pr_runFrom_pure_of_not E ?_
    rintro ⟨c', t, pf', v', W, hc', ht, hW, hne, hH⟩
    rw [hc] at hc'
    cases hc'
    cases ht
    exact hz ⟨W, hW, hne, hH⟩
  · rcases hW : LeanPcs.pcsExtractor shape c.commitment r.1.2 with _ | W
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z ⟨W, h, _⟩ ↦ by cases h) zero_le
    by_cases hne : W = words r.1.1.1
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z ⟨W', h, hne', _⟩ ↦ ?_) zero_le
      cases h
      exact hne' hne
    refine (prEvent_mono _ _ _ fun z ⟨W', h, _, hH⟩ ↦ ?_).trans
      ((prEvent_uniformPoint_eq_le hne).trans (le_of_eq ?_))
    · rw [Spec.Field.E.card, ENNReal.div_eq_inv_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    · cases h
      exact hH

/-! ### Honest commitments extract to their words -/

/-- **An honest commitment extracts to its words.** In a game of at most `Qpre` calls before an
honest commitment to `words b` at a valid shape and `Qcont` after it, the commitment within `Ccommit` calls
and an honest opening within `Copen`, leanPCS's extractor, from the game's log, does not read the words
under the commitment with probability at most
`completenessBound (Qpre + Qcont) + extractionBound (Qpre + Ccommit + Qcont + Copen) + n / 2^192`. -/
theorem honest_extracted_of (hv : shape.Valid) {Qpre Qcont Ccommit Copen : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hcont : ∀ b c, (cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont)
    (hcommit : ∀ b, (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape (words b)).QueryCostAtMost
      Rpm.permutationCallCost Ccommit)
    (hprove : ∀ (c : Spec.LeanPcs.Prover.Committed shape) z,
      (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost Copen)
    (hQ : Qpre + Qcont < 2 ^ 250) :
    Rpm.Pr (Rpm.run (recorded (honestCommitGame shape pre words cont))) (NotExtracted shape words) ≤
      Security.LeanPcs.completenessBound (Qpre + Qcont) +
        Security.LeanPcs.extractionBound (Qpre + (Ccommit + (Qcont + Copen))) + (shape.n : ℚ) / 2 ^ 192 := by
  have hmid : ∀ b c, (midOf shape cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont :=
    fun b c ↦ by
      rw [show Qcont = Qcont + 0 from rfl]
      refine LeanPcs.Complete.free_bind _ (hcont _ _) fun a ↦ ?_
      rw [map_eq_bind_pure_comp]
      exact LeanPcs.Complete.liftCoins_bind _ (fun _ ↦ rfl) _ _ _ fun _ ↦ trivial
  calc _ ≤ _ := Pr_notExtracted_le shape pre words cont
    _ ≤ Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (fun z ↦
          (CheckRejected shape z ∨ CheckBroken shape words z) ∨ CheckCollides shape words z) :=
        Pr_run_mono _ fun z h ↦ (checkNotExtracted_imp shape words z h).elim
          (fun h ↦ Or.inl (Or.inl h)) fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
    _ ≤ _ := (Pr_run_or_le _ _ _).trans (add_le_add (Pr_run_or_le _ _ _) le_rfl)
    _ ≤ _ := by
      refine add_le_add (add_le_add ?_ ?_) (Pr_checkCollides_le shape pre words cont)
      · exact (Pr_checkRejected_le shape pre words cont).trans
          (honestOpening_accepted shape pre words (midOf shape cont) _ _ hv hpre hmid
            (Qpost := 0) (fun _ _ _ ↦ trivial) (by omega))
      · exact (Pr_checkBroken_le shape pre words cont).trans
          (LeanPcs.extraction_holds _ _ _
            (honestAdversary_callsAtMost_of shape pre words cont hpre hcont hcommit hprove))

/-- **An honest commitment extracts to its words** (`honest_extracted_of` at the commitment's `2^40` calls and the
opening's `2^60`): with probability at most
`completenessBound (Qpre + Qcont) + extractionBound (Qpre + 2^40 + Qcont + 2^60) + n / 2^192`. -/
theorem honest_extracted (hv : shape.Valid) {Qpre Qcont : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hcont : ∀ b c, (cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont)
    (hQ : Qpre + Qcont < 2 ^ 250) :
    Rpm.Pr (Rpm.run (recorded (honestCommitGame shape pre words cont))) (NotExtracted shape words) ≤
      Security.LeanPcs.completenessBound (Qpre + Qcont) +
        Security.LeanPcs.extractionBound (Qpre + (2 ^ 40 + (Qcont + 2 ^ 60))) + (shape.n : ℚ) / 2 ^ 192 :=
  honest_extracted_of shape pre words cont hv hpre hcont (fun _ ↦ commit_cost shape _) (prove_cost shape) hQ

end Honest

/-- leanPCS's completeness bound grows with the calls. -/
theorem completenessBound_mono {a b : ℕ} (h : a ≤ b) :
    Security.LeanPcs.completenessBound a ≤ Security.LeanPcs.completenessBound b := by
  unfold Security.LeanPcs.completenessBound
  have : (a : ℚ) ≤ b := by exact_mod_cast h
  gcongr

end PcsUse

end
