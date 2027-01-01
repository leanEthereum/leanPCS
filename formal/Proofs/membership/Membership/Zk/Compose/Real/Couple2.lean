-- New here: the deployed prover's reports, off the second report, show in the masked prover's flags.
module

public import Membership.Zk.Compose.Real.Causes
public import Membership.Completeness.Hits
public import Membership.Completeness.Accept

/-!
# The reports in the masked prover's flags

At functions for the oracles (a permutation fixed from the start, SHAKE256-320 over it), the second reporting prover
on uniform tables (`proveCellsHFG2` with `unifWTbl`, `unifTTbl`) and the masked prover's flagged run (`maskedFl`) are
coupled so that a report is the second report or a flag (**`unifFlags_at`**), step by step as `unifCoupling_at`:

* `T`'s data missing: the second report;
* an opening's point that does not hide the data: the verifier's `t` is `1` (the second report, `tOneOf`) or its `s`,
  the prover's (`verifyWith_spec`), is in `sNear` (`hides_of_claimsAt`), `sn`;
* an opening at a point that hides the data, with a fold challenge in `K` or no fold values: the stopped opening
  gives none (`zkProveStopH_none_of_bad`), `ws` or `ts`.
-/

open LeanPCS

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak
  Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open LeanPCS.Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

section First

variable {L : ZkLayout} (h : List UInt8 → Id Digest320) (π : KeccakState → Id KeccakState)

/-- **The stopped opening gives none** where the honest opening's report holds at a point that hides the data. -/
theorem zkProveStopH_none_of_bad {n l : Nat} (hv : L.Valid n l) (c : Committed ⟨n + 2, l⟩) (q : Vector E n)
    (fuel : Nat) {proof : Spec.Bytes} (hh : L.hides q = wHides q)
    (hp : (proveH h π c (L.point q) fuel).run = some proof)
    (hb : (openBad h π c (L.point q) q proof).run = true) (hw : wHides q = true) :
    (zkProveStopH L h π c q fuel).run = none := by
  rw [Id.run, ← zkProveH_eq_stop h π hv c q fuel]
  have hb' : (!wHides q || match (verifyFoldsH h π ⟨n + 2, l⟩ c.commitment (c.claimAt (L.point q)) proof :
      Option (List E)) with
    | none => true
    | some folds => !((folds.take Spec.Verifier.Whir.initialFold).all fun x ↦ !inK x)) = true := hb
  rw [hw] at hb'
  unfold maskedProveH
  rw [hh, hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (proveH h π c (L.point q) fuel : Option Spec.Bytes) = some proof from hp]
  simp only [bind, pure]
  cases hf : (verifyFoldsH h π ⟨n + 2, l⟩ c.commitment (c.claimAt (L.point q)) proof : Option (List E)) with
  | none => rfl
  | some folds =>
    rw [hf] at hb'
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hb'
    simp [hb']

/-- `W`'s stopped opening gives none at a report on a point that hides the data. -/
theorem wStop_none (c : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (q : Vector E wDataVars) {proof : Spec.Bytes}
    (hp : (proveH h π c (wZkLayout.point q) grindTries).run = some proof)
    (hb : (openBad h π c (wZkLayout.point q) q proof).run = true) (hw : wHides q = true) :
    (zkProveStopH wZkLayout h π c q grindTries).run = none :=
  zkProveStopH_none_of_bad (L := wZkLayout) (n := wDataVars) h π ⟨rfl, rfl⟩ c q grindTries rfl hp hb hw

/-- `T`'s stopped opening gives none at a report on a point that hides the data. -/
theorem tStop_none (c : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (q : Vector E tDataVars) {proof : Spec.Bytes}
    (hp : (proveH h π c (tZkLayout.point q) grindTries).run = some proof)
    (hb : (openBad h π c (tZkLayout.point q) q proof).run = true) (hw : wHides q = true) :
    (zkProveStopH tZkLayout h π c q grindTries).run = none :=
  zkProveStopH_none_of_bad (L := tZkLayout) (n := tDataVars) h π ⟨rfl, rfl⟩ c q grindTries rfl hp hb hw

end First

/-! ## Couplings with a flag -/

section Rel

variable {α β : Type}

/-- **Anything is coupled with anything** when the relation holds of every pair of outputs. -/
theorem relTriple_all {x : ProbComp α} {y : ProbComp β} {R : α → β → Prop} (h : ∀ a b, R a b) : RelTriple x y R :=
  relTriple_post_mono (relTriple_true x y) fun a b _ ↦ h a b

/-- The relation of the flags' coupling. -/
def FlagRel (pb : (Option Proof × Bool) × Bool) (fl : KFlags) : Prop := pb.1.2 = true → fl.any = true ∨ pb.2 = true

/-- A pure value on the right coupled with anything where the relation holds of it. -/
theorem relTriple_pure_right_all {x : ProbComp α} {b : β} {R : α → β → Prop} (h : ∀ a, R a b) :
    RelTriple x (pure b : ProbComp β) R := by
  have := relTriple_bind (R := fun _ _ ↦ True) (relTriple_true x (pure () : ProbComp Unit))
    (fun a _ _ ↦ relTriple_pure_pure (spec₁ := unifSpec) (spec₂ := unifSpec) (h a))
  simpa only [pure_bind, bind_pure] using this

/-- A raised flag answers every report. -/
theorem flagRel_of_any {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : fl.any = true) : FlagRel pb fl :=
  fun _ ↦ Or.inl h

/-- A second report answers every report. -/
theorem flagRel_of_snd {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : pb.2 = true) : FlagRel pb fl :=
  fun _ ↦ Or.inr h

/-- No report needs no answer. -/
theorem flagRel_of_not {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : pb.1.2 = false) : FlagRel pb fl :=
  fun h' ↦ by rw [h] at h'; cases h'

/-- Two values with no report. -/
theorem flag_pure_not {v : (Option Proof × Bool) × Bool} {w : KFlags} (h : v.1.2 = false) :
    RelTriple (pure v : ProbComp _) (pure w : ProbComp KFlags) FlagRel :=
  relTriple_pure_pure (flagRel_of_not h)

end Rel

/-! ## Wrappers -/

section Wrap

variable {α : Type}

/-- A flag (`get`, `set`) not raised (`false || ·`) leaves the flags. -/
theorem map_flag_false (y : ProbComp KFlags) (set : KFlags → Bool → KFlags) (get : KFlags → Bool)
    (h : ∀ f, set f (get f) = f) : (fun f ↦ set f (false || get f)) <$> y = y := by
  simp only [Bool.false_or, h]
  exact id_map' y

/-- Anything beside `sn` raised. -/
theorem relTriple_sn (x : ProbComp ((Option Proof × Bool) × Bool)) (y : ProbComp KFlags) :
    RelTriple x ((fun f ↦ { f with sn := true || f.sn }) <$> y) FlagRel := by
  rw [← id_map x]
  exact relTriple_map (relTriple_all fun _ _ ↦ flagRel_of_any (by simp [KFlags.any]))

end Wrap

/-! ## The claims -/

/-- Where the witness claim's data point has no coordinate `1`, the verifier's `t` is not `1`. -/
theorem t_ne_one_of_tOneOf {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (hcl : claimsAt logRows words α s t r x c sum nU nV = some cl) (h : tOneOf cl = false) : t ≠ 1 := by
  rintro rfl
  obtain ⟨hw, -⟩ := claimsAt_points hcl
  unfold tOneOf at h
  rw [hw, wPointOf_embed] at h
  generalize hA : [((1 : E) + s) * (1 + 1 + s)⁻¹] ++ (pts s).drop 1 = A at h
  have hA1 : A.length = 23 := by rw [← hA]; simp [length_pts]
  have h' : (toPoint wDataVars (A ++ [1])).toList.all (· != 1) = true := by simpa using h
  have h23 := getD_toPoint (n := wDataVars) (A ++ [1]) (i := 23) (by decide)
  have hlast : (A ++ [1]).getD 23 0 = 1 := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA1]
    rfl
  have hlen : 23 < (toPoint wDataVars (A ++ [1])).toList.length := by
    rw [Vector.length_toList]
    decide
  have hmem : (toPoint wDataVars (A ++ [1])).toList.getD 23 0 ∈ (toPoint wDataVars (A ++ [1])).toList := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  rw [h23, hlast] at hmem
  have := List.all_eq_true.mp h' 1 hmem
  simp at this

/-! ## The coupling -/

/-- **The tails coupled**: after `T`'s commitment, at a permutation `p` and any hash `H` (SHAKE256-320 over `p` in
`unifFlags_at`), the second reporting prover's tail (`tailHFG2`) and the masked prover's (`tailFl`), the chain after
`α` its. -/
theorem tail_flags (H : Spec.Bytes → Digest320) (p : KeccakState → KeccakState) (index : Index)
    (hlog : index.circuit.logRows = logRows)
    (st : Statement) (ic : Committed ⟨index.vars, Spec.Frame.logInvRate⟩)
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨wDataVars + 4, Spec.Frame.logInvRate⟩)
    (cols : Columns) (alpha : E) (ch : Chain)
    (hch : (Chain.sampleWith (m := Id) p ((Chain.initWith (m := Id) p (label ic.commitment st)).run.absorb
        (Spec.LeanPcs.digestBytes wC.commitment.root))).run = (alpha, ch)) :
    RelTriple
      (tailHFG2 (m := ProbComp) (fun x ↦ pure (H x))
        (fun x ↦ pure (p x)) index st ic wC tC cols.uC cols.vC ch)
      (tailFl (m := ProbComp) (fun x ↦ pure (H x)) (fun x ↦ pure (p x))
        index st (some ic) cols wC tC ch) FlagRel := by
  unfold tailHFG2 tailFl
  simp only [Completeness.sampleWith_pure, Completeness.verifyWith_pure, zkProveStopH_pure, indexOpenG_pure,
    pure_bind, indexComOfG_some, streamOf]
  by_cases hsn : (Chain.sampleWith (m := Id) p (ch.absorb (Spec.LeanPcs.digestBytes tC.commitment.root))).run.1 ∈ sNear
  · simp only [hsn, decide_true]
    exact relTriple_sn _ _
  simp only [hsn, decide_false]
  rw [map_flag_false _ (fun f b ↦ { f with sn := b }) KFlags.sn fun _ ↦ rfl]
  split
  next cm cl hV =>
    simp only [hV]
    -- the claims at the prover's challenges
    obtain ⟨x, c, sum, nU, nV, hrev⟩ := _root_.Membership.Completeness.revealedAt_five index cols.uC cols.vC
      (Chain.sampleWith (m := Id) p (ch.absorb (Spec.LeanPcs.digestBytes tC.commitment.root))).run.1
    rw [hrev, hlog] at hV
    obtain ⟨-, wR, tR, hwR, htR, hcl, -⟩ :=
      _root_.Membership.Completeness.verifyWith_spec p ic.commitment st _ _ _ _ x c sum nU nV hV
    obtain rfl := Option.some.inj (hwR.symm.trans (Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)))
    obtain rfl := Option.some.inj (htR.symm.trans (Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)))
    dsimp only at hcl
    rw [hch] at hcl
    dsimp only at hcl
    obtain ⟨hwp, htp⟩ := claimsAt_layoutPoints hcl
    have hhides : tOneOf cl = false →
        wHides (wPointOf cl.witness.point) = true ∧ wHides (tPointOf cl.copy.point) = true := fun h1 ↦
      hides_of_claimsAt (by rw [_root_.Membership.Completeness.logRows_circuit]; exact hcl) hsn
        (t_ne_one_of_tOneOf hcl h1)
    have keyW : ∀ wO, (proveH (M := Id) H p wC
          (toPoint (wDataVars + 2) cl.witness.point) grindTries).run = some wO →
        (openBad (m := Id) H p wC
          (toPoint (wDataVars + 2) cl.witness.point) (wPointOf cl.witness.point) wO).run = true →
        tOneOf cl = false →
        (zkProveStopH wZkLayout (M := Id) H p wC
          (wPointOf cl.witness.point) grindTries).run = none ∧ wHides (wPointOf cl.witness.point) = true :=
      fun wO hwo hb h1 ↦ ⟨wStop_none _ p wC (wPointOf cl.witness.point)
        (by rw [hwp]; exact hwo) (by rw [hwp]; exact hb) (hhides h1).1, (hhides h1).1⟩
    have keyT : ∀ tO, (proveH (M := Id) H p tC
          (toPoint (wDataVars + 4) cl.copy.point) grindTries).run = some tO →
        (openBad (m := Id) H p tC
          (toPoint (wDataVars + 4) cl.copy.point) (tPointOf cl.copy.point) tO).run = true →
        tOneOf cl = false →
        (zkProveStopH tZkLayout (M := Id) H p tC
          (tPointOf cl.copy.point) grindTries).run = none ∧ wHides (tPointOf cl.copy.point) = true :=
      fun tO hto hb h1 ↦ ⟨tStop_none _ p tC (tPointOf cl.copy.point)
        (by rw [htp]; exact hto) (by rw [htp]; exact hb) (hhides h1).2, (hhides h1).2⟩
    unfold openingsHFG
    simp only [proveH_pure, openBad_pure, pure_bind]
    rw [zkProveStopH_pure (L := tZkLayout) (n := tDataVars) (logInvRate := Spec.Frame.logInvRate)
      H p tC]
    simp only [pure_bind]
    split
    next wO hwo =>
      -- `T`'s opening made (a report of `W`'s or `T`'s), or not (a report of `W`'s)
      split
      on_goal 1 => split
      all_goals
        simp only [map_pure]
        refine relTriple_pure_pure ?_
        intro hrep
        cases h1 : tOneOf cl
        case true => exact Or.inr rfl
        left
        dsimp only at hrep
      · rename_i tO hto
        rcases Bool.or_eq_true_iff.mp hrep with hb | hb
        · obtain ⟨hz, hw⟩ := keyW wO hwo hb h1
          simp only [KFlags.any, hw, Bool.true_and, Bool.false_or, Bool.or_eq_true, Option.isNone_iff_eq_none]
          exact Or.inl hz
        · obtain ⟨hz, hw⟩ := keyT tO hto hb h1
          simp only [KFlags.any, hw, Bool.true_and, Bool.false_or, Bool.or_eq_true, Option.isNone_iff_eq_none]
          exact Or.inr hz
      all_goals
        obtain ⟨hz, hw⟩ := keyW wO hwo (by simpa using hrep) h1
        simp only [KFlags.any, hw, Bool.true_and, Bool.false_or, Bool.or_eq_true, Option.isNone_iff_eq_none]
        exact Or.inl hz
    next =>
      simp only [map_pure]
      exact flag_pure_not rfl
  next hV =>
    split
    · exact flag_pure_not rfl
    · next cm' cl' hV' => exact absurd hV' (hV cm' cl')

/-- **The flags' coupling at any index** of `2^22` rows and a valid shape, at a permutation `p` and SHAKE256-320 over
it: the second reporting prover on uniform tables and `maskedFl`. -/
theorem unifFlags_at (σ : Equiv.Perm KeccakState) (p : KeccakState → KeccakState) (index : Index)
    (hlog : index.circuit.logRows = logRows)
    (hvI : (⟨index.vars, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) (st : Statement) (cells : Array K) :
    RelTriple
      (proveCellsHFG2 (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) p x).run) (fun x ↦ pure (p x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ) wDataVars
        index st cells)
      (maskedFl (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) p x).run) (fun x ↦ pure (p x))
        (fun c ↦ atPerm σ c) index st cells) FlagRel := by
  have hvW : (⟨wDataVars + 2, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by decide
  have hvT : (⟨wDataVars + 4, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by decide
  unfold proveCellsHFG2 maskedFl prefixG
  simp only [commitH_pure, Completeness.initWith_pure, Completeness.sampleWith_pure,
    maskedCommitH_pure, alphaWith_pure, pure_bind, bind_assoc]
  -- the index's commitment
  split
  next ic hI =>
    simp only [hI, indexComOfG_some, alphaWith_run, columnsG, tDataAtG, wDataOf]
    -- the padding: the same draw
    refine relTriple_bind (relTriple_refl _) fun pad _ hp ↦ ?_
    obtain rfl := hp
    -- `W`'s mask table: the deployed prover's draw is the masked prover's
    simp only [unifWTbl_eq, atPerm_liftCoins, bind_map_left]
    refine relTriple_bind (relTriple_refl _) fun a _ ha ↦ ?_
    obtain rfl := ha
    rw [wTable_layout _ (wData_size hlog cells pad.toArray) a,
      maskedCommitH_eq (L := wZkLayout) _ (n := wDataVars) ⟨rfl, rfl⟩]
    -- `W`'s commitment
    split
    next wC hW =>
      simp only [hW]
      -- `T`'s data, the second report where none
      split
      rotate_left
      · exact relTriple_pure_left_all fun _ ↦ flagRel_of_snd rfl
      next data hD =>
      rw [hD]
      -- `T`'s mask table and commitment, as `W`'s
      simp only [unifTTbl_eq, bind_map_left]
      refine relTriple_bind (relTriple_refl _) fun a' _ ha ↦ ?_
      obtain rfl := ha
      rw [tTable_eq, maskedCommitH_eq (L := tZkLayout) _ (n := tDataVars) ⟨rfl, rfl⟩]
      split
      next tC hTc =>
        have hmT : (commitH (M := Id) (fun x ↦ (Spec.LeanPcs.shake256_320With (M := Id) p x).run)
            ⟨tDataVars + 2, Spec.Frame.logInvRate⟩
            (tZkLayout.table (n := tDataVars) (tWordsOf (some data)) a')).run = some tC := hTc
        rw [hmT]
        dsimp only
        have H := tail_flags (fun x ↦ (Spec.LeanPcs.shake256_320With (M := Id) p x).run) p index hlog st ic wC tC
          ⟨(columnsOf index cells pad.toArray).1, (columnsOf index cells pad.toArray).2,
            coefficients (wDataVars - 1) 0 (columnsOf index cells pad.toArray).1,
            coefficients (wDataVars - 1) 0 (columnsOf index cells pad.toArray).2⟩
          (Chain.sampleWith (m := Id) p ((Chain.initWith (m := Id) p (label ic.commitment st)).run.absorb
              (Spec.LeanPcs.digestBytes wC.commitment.root))).run.1
          (Chain.sampleWith (m := Id) p ((Chain.initWith (m := Id) p (label ic.commitment st)).run.absorb
              (Spec.LeanPcs.digestBytes wC.commitment.root))).run.2
          Prod.mk.eta.symm
        dsimp only at H
        exact H
      next hTc =>
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (PcsUse.commitH_id_isSome hvT p _)
        exact absurd hc (hTc c)
    next hW =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (PcsUse.commitH_id_isSome hvW p _)
      exact absurd hc (hW c)
  next hI =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (PcsUse.commitH_id_isSome hvI p (toWords index.vars index.table))
    exact absurd hc (hI c)

end Membership.Zk.Compose

end
