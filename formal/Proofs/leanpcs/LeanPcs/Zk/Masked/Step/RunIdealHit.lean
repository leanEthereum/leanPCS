module

public import LeanPcs.Zk.Masked.Step.RunIdealSteps
public import LeanPcs.Zk.Masked.Step.LazyCosts
public import LeanPcs.Zk.Step.RunIdealHit

/-!
# No edge holds the first round message

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.RunIdealHit`'s, which this module imports.

`hit_le_proved`, step S3 of the run against the ideal opening (`RunIdealSteps.lean`):
the masks drawn, the run of the strategy of the honest table has an edge of the simulator that
holds the first round message's coefficient of `X²` once the commitment is announced (`Hit`)
with probability at most `hitErr N Q₂`.

* **The moves of the environment in the two random oracles** (`gameEnv_run`), their costs in
  entries of the states (`plantMove_cost`, `announceMove_cost`) and the size
  they leave (`sized_gameEnv`).
* **The histories before the announcement** (`PreOpen`): no move of the script, at most one
  answer to `plant` and none to `announce`. The masks give a first coefficient on such histories
  only (`preOpen_of_firstCoeff`).
* The bound, by `LeanPcs.Common.Interactive.prEvent_any_le_potential`: the guesses are the edges after
  the announcement, each a hit with probability `1 / |E|` (`firstCoeffHit_le`), and they are at most
  the size of the states then.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanPCS.Spec.Prover (grindTries)

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Prover Spec.Verifier LeanPcs.Protocol.Rpm
open LeanPcs.Zk.Calls (HashCost cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves of the environment -/

/-- **A move of the environment is the run of the game's move in the two random oracles.** -/
theorem gameEnv_run (choice : EnvChoice L) (q : GMove choice.n) (st : GState choice.n) :
    (gameEnv plainBase choice q).run st =
      (fun r ↦ (r.1.1.1, (r.1.1.2, (r.1.2, r.2)))) <$>
        runS ((gameMove choice q).run st.1) st.2.1 st.2.2 := by
  rw [gameEnv, inRomS_run, inRom_run, Functor.map_map]

/-- **A move of cost at most `M` takes states of size `N` to states of size `N + M`.** -/
theorem sized_gameEnv {choice : EnvChoice L} (q : GMove choice.n) (st : GState choice.n)
    {N M : Nat} (hc : Common.QueryCostAtMost ((gameMove choice q).run st.1) callCost M)
    (hs : Sized N st.2.1 st.2.2) :
    ∀ z ∈ support ((gameEnv plainBase choice q).run st), Sized (N + M) z.2.2.1 z.2.2.2 := by
  intro z hz
  rw [gameEnv_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact sized_of_mem_support_runS _ hc hs r hr

/-- **`plant` costs at most `plantCost`** on an admitted layout. -/
theorem plantMove_cost {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice .plant).run g) callCost plantCost := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hvalid.zk
  have hh : zkHeight choice.n choice.logInvRate = choice.n - 4 + choice.logInvRate := by
    simp only [zkHeight, zkLevels, hl, Option.getD_some, List.head?_cons, Option.map_some]
    exact levelHeight_first hvalid.zk hl
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hvalid.zk
  dsimp only at h2 h4
  unfold Spec.LeanPcs.maxVariables at h2
  have hn : choice.n + 2 ≤ 32 := h2
  have hp : 2 ^ zkHeight choice.n choice.logInvRate ≤ 2 ^ 30 := by
    rw [hh]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [gameMove_plant_run]
  refine cost_bind (a := 2 ^ 30) (b := 0) ?_ (fun _ ↦ cost_pure _ 0)
    (by unfold plantCost; norm_num)
  exact (plantLevels_callCost _).mono hp

/-- **`announce` costs at most the environment's calls and `openCost`** on an admitted
layout. -/
theorem announceMove_cost {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) {Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
    (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice .announce).run g) callCost (Q₂ + openCost) := by
  rw [gameMove_announce_run]
  refine cost_bind (hcalls _) (fun pd ↦ ?_) le_rfl
  split_ifs
  · refine cost_bind (a := 8) (b := 0) ?_ (fun _ ↦ cost_pure _ 0) (by unfold openCost; norm_num)
    unfold openStep
    exact (Calls.claimSeedWith_cost hashCost_callCost _ _ _).mono (Calls.claimSeed_le hvalid.zk.1)
  · exact cost_pure _ _

/-! ## The histories before the announcement -/

/-- **The masks give a first coefficient only on a history of one answer to `plant`.** -/
theorem preOpen_of_firstCoeff {n : Nat} (data : Vector K (L.dataLen n))
    (l : Vector K (2 ^ (n + 2))) (τ : GHistory n) (pv : Vector E n × E) (g : E)
    (h : firstCoeff L data l τ pv = some g) : PreOpen τ := by
  unfold firstCoeff at h
  split at h
  · exact ⟨rfl, le_rfl, rfl⟩
  · exact nomatch h

/-! ## The bound -/

/-- An answer to `plant` adds `plantCost` to the size after a history. -/
theorem sizeAfter_snoc_plant {n N : Nat} (τ : GHistory n) (z : (GMove.plant (n := n)).Answer) :
    sizeAfter N (τ ++ [⟨GMove.plant, z⟩]) = sizeAfter N τ + plantCost := by
  simp only [sizeAfter, countP_snoc]
  have e1 : isPlant (⟨GMove.plant, z⟩ : (q : GMove n) × q.Answer) = true := rfl
  simp only [e1, ↓reduceIte, Nat.add_mul, one_mul]
  omega

/-- After a history before the announcement and the announcement, the size is at most
`N + Q₂ + 2 ^ 34 - 1`. -/
theorem sizeAfter_le {n N : Nat} (Q₂ : Nat) {τ : GHistory n} (hpre : PreOpen τ) :
    sizeAfter N τ + (Q₂ + openCost) + 1 ≤ N + Q₂ + 2 ^ 34 := by
  obtain ⟨-, hp2, -⟩ := hpre
  simp only [sizeAfter, plantCost, openCost]
  have a1 := Nat.mul_le_mul_right (2 ^ 32) hp2
  omega

open Classical in
/-- **The cost of a step for `Hit`**: after a history before the announcement, the announcement
costs the simulator's edges after it over `|E|`; any other step costs nothing. -/
noncomputable def hitCost {n : Nat} (τ : GHistory n) (q : GMove n) (_ : GState n) (r : q.Answer)
    (st' : GState n) : ℝ≥0∞ :=
  if PreOpen τ ∧ (announceOf q r).isSome = true then
    (st'.2.1.edges.length : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹ else 0

open Classical in
/-- **The potential for `Hit`**: before the announcement, `hitErr N Q₂` while the states keep
their size, `⊤` otherwise; nothing after it. -/
noncomputable def hitPotential {n : Nat} (N Q₂ : Nat) (τ : GHistory n) (st : GState n) : ℝ≥0∞ :=
  if PreOpen τ then
    (if Sized (sizeAfter N τ) st.2.1 st.2.2 then ENNReal.ofReal (hitErr N Q₂) else ⊤) else 0

/-- **A step hits with probability at most its cost**: the first round message at the point the
announcement gives is guessed by one of the edges, each with probability `1 / |E|`
(`firstCoeffHit_le`); after a history not before the announcement, the masks give no first
coefficient. -/
theorem prEvent_hit_le_cost [ZkLayoutFacts L] {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate)
    (τ : GHistory choice.n) (q : GMove choice.n) (st : GState choice.n) (r : q.Answer)
    (st' : GState choice.n) :
    Pr{let l ← masksLaw (choice.n + 2)}[
      (gameStrategy L (realPick L choice.n choice.data) choice.logInvRate l).Reaches τ q ∧
        Hit L choice.data l τ q st r st'] ≤
      hitCost τ q st r st' * Pr{let l ← masksLaw (choice.n + 2)}[
        (gameStrategy L (realPick L choice.n choice.data) choice.logInvRate l).Reaches τ q] := by
  classical
  by_cases hcond : PreOpen τ ∧ (announceOf q r).isSome = true
  · rw [hitCost, ite_eq_left hcond]
    obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp hcond.2
    refine (prEvent_mono _ _ (fun l ↦ ∃ guess ∈ st'.2.1.edges.map (fun e ↦ (pv, secondOf e.1)),
      (gameStrategy L (realPick L choice.n choice.data) choice.logInvRate l).Reaches τ q ∧
        FirstCoeffHit L choice.data l τ q guess) fun l hl ↦ ?_).trans ?_
    · obtain ⟨hr, pv', hpv', e, he, hfc⟩ := hl
      obtain rfl : pv' = pv := Option.some.inj (hpv'.symm.trans hpv)
      exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hr, hfc⟩
    · refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _ fun guess _ ↦
        firstCoeffHit_le hvalid choice.data τ q guess).trans (le_of_eq ?_)
      rw [List.length_map, mul_assoc]
  · rw [hitCost, ite_eq_right hcond, zero_mul]
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun l _ hh ↦ hcond ?_)
    obtain ⟨-, pv, hpv, e, -, -, -, hfc⟩ := hh
    exact ⟨preOpen_of_firstCoeff choice.data l τ pv _ hfc, by rw [hpv]; rfl⟩

/-- **The potential pays the steps**: a step's cost and the potential after it are at most the
potential before it. Before the announcement, `plant` keeps the size (`sized_gameEnv`), and the
announcement costs the edges after it, at most the size, over `|E|`, which is `hitErr`. -/
theorem hitPotential_step {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) {N Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
    (τ : GHistory choice.n) (q : GMove choice.n) (st : GState choice.n)
    (z : q.Answer × GState choice.n) (hz : z ∈ support ((gameEnv plainBase choice q).run st)) :
    hitCost τ q st z.1 z.2 + hitPotential N Q₂ (τ ++ [⟨q, z.1⟩]) z.2 ≤
      hitPotential N Q₂ τ st := by
  classical
  unfold hitCost hitPotential
  by_cases hpre : PreOpen τ
  swap
  · have hpre' : ¬PreOpen (τ ++ [⟨q, z.1⟩]) := fun h ↦ hpre h.of_snoc
    simp only [hpre, hpre', false_and, ↓reduceIte, add_zero, le_refl]
  by_cases hsz : Sized (sizeAfter N τ) st.2.1 st.2.2
  swap
  · simp only [hpre, hsz, ↓reduceIte, le_top]
  simp only [hpre, hsz, ↓reduceIte, true_and]
  cases q with
  | plant =>
    rw [ite_eq_right (by simp [announceOf]), zero_add]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ?_ h2
      rw [sizeAfter_snoc_plant]
      exact sized_gameEnv .plant st (plantMove_cost hvalid st.1) hsz z hz
    · exact zero_le
  | announce =>
    have hpost : ¬PreOpen (τ ++ [⟨GMove.announce, z.1⟩]) := by
      rintro ⟨-, -, h⟩
      rw [countP_snoc] at h
      have e1 : isAnnounce (⟨GMove.announce, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
      rw [e1] at h
      simp at h
    rw [ite_eq_right hpost, add_zero]
    split_ifs with hsome
    · have hsz' := sized_gameEnv .announce st (announceMove_cost hvalid hcalls st.1) hsz z hz
      have hedges : z.2.2.1.edges.length ≤ N + Q₂ + 2 ^ 34 :=
        hsz'.1.trans (by have := sizeAfter_le (N := N) Q₂ hpre; omega)
      rw [E.card, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
      refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hedges) _).trans (le_of_eq ?_)
      rw [natCast_div_two_pow, hitErr]
      exact congrArg ENNReal.ofReal (by push_cast; ring)
    · exact zero_le
  | iop mv =>
    have hpost : ¬PreOpen (τ ++ [⟨GMove.iop mv, z.1⟩]) := by
      rintro ⟨h, -, -⟩
      rw [countP_snoc] at h
      have e1 : isIop (⟨GMove.iop mv, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
      rw [e1] at h
      simp at h
    rw [ite_eq_right hpost, add_zero, ite_eq_right (by simp [announceOf])]
    exact zero_le

/-- **No edge holds the first round message once the commitment is announced**, the masks
drawn: from states of size `N`, for an environment that chooses its point in at most `Q₂` calls,
the run of the strategy of the honest table has a step with `Hit` with probability at most
`hitErr N Q₂`: a potential argument (`prEvent_any_le_potential`) with `hitCost` and
`hitPotential`. -/
theorem hit_le_proved [ZkLayoutFacts L] {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) {N Q₂ : Nat} (s : RomSim) (c : RomCache)
    (hs : Sized3 N s c)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let b ← masksLaw (choice.n + 2) >>= fun l ↦
        (fun y ↦ Security.Rpm.Free.Trace.Any (Hit L choice.data l) (GameState.start choice.n, (s, c)) y.1) <$>
          (gameStrategy L (realPick L choice.n choice.data) choice.logInvRate l).runTrace
            (gameEnv plainBase choice) (GameState.start choice.n, (s, c))}[b] ≤
      ENNReal.ofReal (hitErr N Q₂) := by
  have h := Common.Interactive.prEvent_any_le_potential (masksLaw (choice.n + 2))
    (fun l ↦ gameStrategy L (realPick L choice.n choice.data) choice.logInvRate l)
    (gameEnv plainBase choice) (fun l ↦ Hit L choice.data l) hitCost (hitPotential N Q₂)
    (prEvent_hit_le_cost hvalid) (hitPotential_step hvalid hcalls)
    (GameState.start choice.n, (s, c))
  refine h.trans (le_of_eq ?_)
  have h0 : PreOpen ([] : GHistory choice.n) := ⟨rfl, Nat.zero_le _, rfl⟩
  have hs0 : Sized (sizeAfter N ([] : GHistory choice.n)) s c := by
    simpa [sizeAfter] using hs.1
  simp only [hitPotential, h0, hs0, ↓reduceIte]

end LeanPcs.Zk.Masked

end
