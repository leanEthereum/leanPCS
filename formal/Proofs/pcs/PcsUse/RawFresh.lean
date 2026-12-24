-- New here: fresh answers of the permutation at the states of a duplex, after `PcsUse.Fs` and `PcsUse.Sponge`.
module

public import PcsUse.Sponge

/-!
# Fresh answers of the permutation along a duplex

A duplex (leanVM's Fiat–Shamir sponge) calls `π` at states that keep lanes `16..24` of the previous answer: a
non-final block away from it (`LeanPcs.pcsKit_laws.keep`). From the initial state such calls are a sponge run whose
blocks are all non-final (`pcsKit.NF`), which no padded message ends with, so the indifferentiability simulator
answers each new call with its fresh `F` answer, uniform: its digest part falls in a set of `b` digest parts with
probability `b / 2^320`.

* `RawStep`, `RawFreshBad`: a step of the transcript is a new forward query at a rooted state, by a non-final block,
  answered with a digest part in `Bad`.
* **`rawFresh_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, that has probability at most
  `Q · b / 2^320 + Q² / 2^508` (`prEvent_rawStep_le`, then the transfer as for `fresh_le`).
* **`rawFreshBad_of_run`**: on a transcript with no bad capacity step (`CapBad`), the end of a run from the initial
  state by non-final blocks, with its digest part in `Bad`, is such a step: the run is a chain of the replay
  (`chain_of_run`), and every chain but the initial one was rooted by a new forward query (`chain_born`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs
open Security.Frame (recorded)

/-! ## The bad steps -/

/-- **A new forward query at a rooted state, by a non-final block, answered with a digest part in `Bad`**,
replayed from the simulator's state `σ`. -/
def RawStep (Bad : Common.DigestBytes320 → Prop) (σ : SimSt) (e : SpQuery × SpSt) : Prop :=
  ∃ x y s β, e = (Common.PermutationQuery.forward x, y) ∧ Common.forwardLookup σ.edges x = none ∧
    Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.NF (Common.blockTo s x) ∧ Bad y.1.1

/-- **A fresh forward query from a rooted state, by a non-final block, answered with a digest part in `Bad`**, at some
step of the transcript. -/
def RawFreshBad (Bad : Common.DigestBytes320 → Prop) (T : PermutationTranscript) : Prop :=
  ∃ k, ∃ hk : k < T.length,
    RawStep Bad (Common.replay pcsKit.iv ((T.take k).map pcsKit.entryTo)) (pcsKit.entryTo T[k])

/-! ## One step of the simulator -/

/-- **A uniform state's digest part falls in a set of `b` digest parts with probability `b / 2^320`.** -/
theorem prEvent_uniform_digest_le (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ}
    (hb : (Finset.univ.filter Bad).card ≤ b) :
    Pr{let u ← $ᵗ SpSt}[Bad u.1.1] ≤ (b : ℝ≥0∞) / 2 ^ 320 := by
  have h1 : Pr{let u ← $ᵗ SpSt}[Bad u.1.1] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[Bad z.1] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ Bad z.1
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[Bad z.1] =
      Pr{let d ← $ᵗ Common.DigestBytes320}[Bad d] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320) Bad
  rw [h1, h2, SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div (by exact_mod_cast hb) (le_of_eq ?_)
  rw [card_digestBytes320, Nat.cast_pow, Nat.cast_ofNat]

/-- **A step of the simulator is a bad raw step with probability at most `b / 2^320`**, from a state whose `F` holds
only edge inputs: a new query at a rooted state by a non-final block completes no message, so `F` answers it. -/
theorem prEvent_rawStep_le (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ}
    (hb : (Finset.univ.filter Bad).card ≤ b) (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache) (hF : FDom σ c) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        RawStep Bad σ (q, v.1.1)] ≤ (b : ℝ≥0∞) / 2 ^ 320 := by
  by_cases hP : ∃ x s β, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.NF (Common.blockTo s x)
  · obtain ⟨x, s, β, rfl, hx, hch, hnf⟩ := hP
    have e := Common.simulator2_fwd_run pcsKit.pad x (σ, c)
    have h1 : Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (.forward x)).run σ)).run c}[RawStep Bad σ (.forward x, v.1.1)] =
        Pr{let z ← Common.fwdStep2 pcsKit.pad x (σ, c)}[RawStep Bad σ (.forward x, z.1)] := by
      rw [← e, prEvent_map]
    rw [h1]
    refine le_trans (prEvent_mono _ _
      (fun z : SpSt × Common.FState Bytes Common.DigestBytes320 Common.KRest320 Common.KCap ↦ Bad z.1.1.1)
      fun z hz ↦ ?_) ?_
    · obtain ⟨x', y, s', β', he, -, -, -, hbad⟩ := hz
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      exact hbad
    have hun : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = none := by
      rcases h : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
      · rfl
      · exact absurd hnf (Common.not_nf_of_unpad pcsKit.pad pcsKit_laws.final (by rw [h]; rfl))
    have hcx : c (.inr x) = none := by
      by_contra hne
      exact (Common.fwdLookup_eq_none_iff.mp hx) (hF x hne)
    unfold Common.fwdStep2
    simp only [hx, hch, hun]
    unfold Common.fStep
    rw [prEvent_map, Common.roStep_of_none hcx, bind_pure_comp, prEvent_map]
    exact prEvent_uniform_digest_le Bad hb
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ ?_) zero_le
    obtain ⟨x, y, s, β, he, hx, hch, hnf, -⟩ := hv
    exact hP ⟨x, s, β, (Prod.mk.inj he).1, hx, hch, hnf⟩

/-! ## The simulated run -/

/-- **The run has a bad raw step with probability at most `Q · b / 2^320`**, for an adversary of at most `Q`
queries, from a state with the invariants. -/
theorem prEvent_simRun_rawStep_le (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ}
    (hb : (Finset.univ.filter Bad).card ≤ b) {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s → FDom s.1.1 s.2 →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        RawStep Bad (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤
        Q * ((b : ℝ≥0∞) / 2 ^ 320) := by
  induction A using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s _ _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ⟨t, ht, h, _⟩ ↦ ?_)
      zero_le
    simp only [simRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact absurd h (by simp; omega)
  | query_bind q k ih =>
    intro Q hA s hs hF
    rw [isTotalQueryBound_query_bind_iff] at hA
    obtain ⟨hQ, hk⟩ := hA
    rw [simRun_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun v ↦ RawStep Bad s.1.1 (mapQ pcsKit.state q, v.1.1)) _ (ε := ((Q - 1 : ℕ) : ℝ≥0∞) *
        ((b : ℝ≥0∞) / 2 ^ 320)) fun v hv hnot ↦ ?_).trans ?_
    · have hs' := simInv_step hs _ hv
      refine (prEvent_mono_of_support _ _ _ fun w hw ⟨t, ht, h, hbad⟩ ↦ ?_).trans
        (ih _ (Q - 1) (hk _) _ hs' (fDom_step hF _ hv))
      obtain ⟨L, hL⟩ := log_prefix_simRun _ _ w hw
      rcases Nat.lt_or_ge t (s.1.2.length + 1) with hlt | hge
      · exfalso
        have ht' : t = s.1.2.length := by omega
        subst ht'
        refine hnot ?_
        have hw' : w.2.1.2 = s.1.2 ++ (mapQ pcsKit.state q, v.1.1) :: L := by
          rw [← hL]
          simp
        simp only [hw', List.take_left', List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hbad
        rwa [← hs.1] at hbad
      · exact ⟨t, by simpa using hge, h, hbad⟩
    · have h1 := prEvent_rawStep_le Bad hb (mapQ pcsKit.state q) s.1.1 s.2 hF
      calc _ ≤ (b : ℝ≥0∞) / 2 ^ 320 + ((Q - 1 : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 320) :=
            add_le_add h1 le_rfl
        _ = _ := add_mul_pred_eq hQ _

/-- A bad raw step of a log read on lanes is a bad step of the simulator's log. -/
theorem rawFreshBad_map_entryOf {Bad : Common.DigestBytes320 → Prop} {L : SimLog}
    (h : RawFreshBad Bad (L.map pcsKit.entryOf)) :
    ∃ t, 0 ≤ t ∧ ∃ h : t < L.length, RawStep Bad (Common.replay pcsKit.iv (L.take t)) L[t] := by
  obtain ⟨k, hk, hs⟩ := h
  have e : (L.map pcsKit.entryOf).map pcsKit.entryTo = L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e
  rw [List.length_map] at hk
  refine ⟨k, Nat.zero_le _, hk, ?_⟩
  rw [List.map_take, e, List.getElem_map, pcsKit.entryTo_entryOf] at hs
  exact hs

/-- **The simulated run of an adversary of at most `Q` queries has a bad raw step with probability at most
`Q · b / 2^320`.** -/
theorem prEvent_simRun_rawFreshBad_le (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ}
    (hb : (Finset.univ.filter Bad).card ≤ b) {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        RawFreshBad Bad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * ((b : ℝ≥0∞) / 2 ^ 320) :=
  (prEvent_mono_of_support _ _ _ fun _ _ h ↦ rawFreshBad_map_entryOf h).trans
    (prEvent_simRun_rawStep_le Bad hb A Q hA ((Common.SimState.init pcsKit.iv, []), ∅)
      ⟨rfl, fun m d hd ↦ by simp at hd, simPaths_init, length_simPaths_init.le⟩
      (fun x hx ↦ by simp at hx))

/-- **A deterministic adversary of at most `Q` queries has a bad raw step with probability at most
`Q · b / 2^320 + rpmError Q`**, in the random-permutation model. -/
theorem prEvent_detRun_rawFreshBad_le (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ}
    (hb : (Finset.univ.filter Bad).card ≤ b) {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[RawFreshBad Bad p.2.2] ≤
      Q * ((b : ℝ≥0∞) / 2 ^ 320) + rpmError Q := by
  have hA' : ((simulateQ recordPerm A).run []).IsTotalQueryBound Q := by
    have h := isTotalQueryBound_recordPerm (fun a ↦ (pure a : OracleComp PermSpec α)) A [] Q
      (by simpa using hA)
    rw [← isTotalQueryBound_map_iff _ Prod.fst]
    simpa [map_eq_bind_pure_comp] using h
  have e : pcsDetRun ((simulateQ recordPerm A).run []) noPost =
      (fun p ↦ ((p.1, p.2.2), ())) <$> (simulateQ loggedPermDet A).run ([], []) := by
    rw [pcsDetRun, loggedPermDet_recordPerm A [] []]
    simp [noPost]
  have h1 : Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[RawFreshBad Bad p.2.2] =
      Pr{let z ← pcsDetRun ((simulateQ recordPerm A).run []) noPost}[RawFreshBad Bad z.1.2] := by
    rw [e, prEvent_map]
  have h2 := pcsKit.detRun_le_romGame pcsKit_laws ((simulateQ recordPerm A).run []) noPost
    (fun _ ↦ trivial) hA' (fun _ ↦ Common.isWeightBound_pure _ _ 0) (fun z ↦ RawFreshBad Bad z.1.2)
  rw [romGame_recordPerm, prEvent_map, ← pcsDetRun_eq, Nat.add_zero] at h2
  rw [h1]
  exact h2.trans (add_le_add (prEvent_simRun_rawFreshBad_le Bad hb hA) le_rfl)

/-! ## In the random-permutation model -/

/-- **Fresh answers along a duplex, in the random-permutation model.** A recorded game of at most `Q` calls of `π`,
`π⁻¹`: some new forward query at a rooted state, by a non-final block, is answered with a digest part in a set of at
most `b`, with probability at most `Q · b / 2^320 + Q² / 2^508`. -/
theorem rawFresh_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : Common.DigestBytes320 → Prop) [DecidablePred Bad] {b : ℕ} (hb : (Finset.univ.filter Bad).card ≤ b) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ RawFreshBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ofReal_freshBound]
  have h1 : Rpm.toOracleComp (recorded G) =
      (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
        (simulateQ Common.loggedOracles (Rpm.toOracleComp G)).run [] :=
    toOracleComp_run_interp_recordQuery G [] [] rfl
  have hl := congrArg (fun X ↦ Pr{let w ← X}[RawFreshBad Bad w.2.2])
    (logged_run (Rpm.toOracleComp G) [] [])
  simp only [prEvent_map, permutationQueriesVcv_nil] at hl
  rw [h1, Common.runWithRandomPermutation_map, prEvent_map, Common.runWithRandomPermutation,
    StateT.run'_eq, prEvent_map]
  simp only [commitQueries_transcriptOfVcv]
  rw [hl]
  obtain ⟨A, hA, hle⟩ := exists_det_rpm (fun p ↦ pure p) (fun y ↦ RawFreshBad Bad y.2.2)
    ((Rpm.queryCostAtMost_permutationCallCost_iff G Q).1 hG)
  simp only [bind_pure] at hle
  exact hle.trans (prEvent_detRun_rawFreshBad_le Bad hb hA)

/-! ## The chains of a replay -/

/-- **Every chain of a replay but the initial one was rooted by a new forward query**: at some step `k`, a query at
`x` with no edge yet, whose capacity found the chain `(s, β)`, answered by the chain's state, its path `β` and the
block from `s` to `x`. -/
theorem chain_born : ∀ (L : SimLog), ∀ c ∈ (Common.replay pcsKit.iv L).chains, c = (pcsKit.iv, []) ∨
    ∃ k, ∃ hk : k < L.length, ∃ x s β, L[k] = (Common.PermutationQuery.forward x, c.1) ∧
      Common.forwardLookup (Common.replay pcsKit.iv (L.take k)).edges x = none ∧
      Common.chainOf (Common.replay pcsKit.iv (L.take k)).chains x = some (s, β) ∧
      c.2 = β ++ [Common.blockTo s x] := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro c hc
    left
    simpa [Common.replay, Common.SimState.init] using hc
  | append_singleton L e ih =>
    have lift : ∀ c ∈ (Common.replay pcsKit.iv L).chains, c = (pcsKit.iv, []) ∨
        ∃ k, ∃ hk : k < (L ++ [e]).length, ∃ x s β,
          (L ++ [e])[k] = (Common.PermutationQuery.forward x, c.1) ∧
          Common.forwardLookup (Common.replay pcsKit.iv ((L ++ [e]).take k)).edges x = none ∧
          Common.chainOf (Common.replay pcsKit.iv ((L ++ [e]).take k)).chains x = some (s, β) ∧
          c.2 = β ++ [Common.blockTo s x] := fun c hc ↦ by
      rcases ih c hc with h | ⟨k, hk, x, s, β, h1, h2, h3, h4⟩
      · exact Or.inl h
      · refine Or.inr ⟨k, by simp; omega, x, s, β, ?_, ?_, ?_, h4⟩
        · rw [List.getElem_append_left hk]; exact h1
        · rw [List.take_append_of_le_length hk.le]; exact h2
        · rw [List.take_append_of_le_length hk.le]; exact h3
    intro c hc
    rw [replay_append] at hc
    obtain ⟨q, y⟩ := e
    cases q with
    | inverse y' =>
      rw [replayStep_inverse_chains] at hc
      exact lift c hc
    | forward x =>
      rcases hx : Common.forwardLookup (Common.replay pcsKit.iv L).edges x with _ | z
      · rcases hch : Common.chainOf (Common.replay pcsKit.iv L).chains x with _ | ⟨s, β⟩
        · rw [replayStep_forward_unrooted y hx hch] at hc
          exact lift c hc
        · rw [replayStep_forward_rooted y hx hch] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · refine Or.inr ⟨L.length, by simp, x, s, β, ?_, ?_, ?_, rfl⟩
            · simp
            · rw [List.take_left']
              · exact hx
              · rfl
            · rw [List.take_left']
              · exact hch
              · rfl
          · exact lift c hc
      · rw [replayStep_forward_some y hx] at hc
        exact lift c hc

/-- **The end of a run from the initial state by non-final blocks, with its digest part in `Bad`, is a bad raw step
of the transcript**, unless the transcript has a bad capacity step. -/
theorem rawFreshBad_of_run {Bad : Common.DigestBytes320 → Prop} {T : PermutationTranscript} (hc : ¬ CapBad T)
    {bs : List (Common.DigestBytes320 × Common.KRest320)} {t : SpSt} (hr : RunIn (FwdIn T) pcsKit.iv bs t)
    (hne : bs ≠ []) (hnf : ∀ B ∈ bs, pcsKit.NF B) (hb : Bad t.1.1) : RawFreshBad Bad T := by
  have hfree : CapFree (T.map pcsKit.entryTo) := not_not.mp hc
  have hσ := replayInv_of_capFree hfree
  have hch := chain_of_run hσ (hr.mono fun p hp ↦ edge_of_capFree hfree hp) [] hσ.init
  rw [List.nil_append] at hch
  rcases chain_born _ _ hch with h0 | ⟨k, hk, x, s, β, he, hx, hc', hbs⟩
  · exact absurd (congrArg Prod.snd h0) hne
  · rw [List.length_map] at hk
    refine ⟨k, hk, x, t, s, β, ?_, ?_, ?_, hnf _ ?_, hb⟩
    · rw [List.getElem_map] at he
      exact he
    · rw [List.map_take]; exact hx
    · rw [List.map_take]; exact hc'
    · simp only at hbs
      rw [hbs]
      simp

end PcsUse

/-- info: 'PcsUse.rawFresh_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.rawFresh_le

/-- info: 'PcsUse.rawFreshBad_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.rawFreshBad_of_run

end
