-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`): `EndToEnd/ZK/PcsFresh.lean`'s closeness of the real and the ideal runs
-- (`close`) for any answer function with a local closeness bound, instantiated at the simulator's `π` (the lazily
-- sampled permutation with programmed edges behind its own, `MerkleHide.permWith`); the WHIR prover's run
-- (leanerVM `mumbai` 6175f1a0, MIT OR Apache-2.0, `Statement/Prover/Run.lean`'s `runFrom`) with only its sponge
-- tracked.
import ZK5End.ProverStartRest

/-!
# The real run against the ideal one, at the simulator's `π`

* **`closeWith`**: for any answer function `P` whose call is within `c s x` of the ideal answer (`idealPerm`, a
  uniform state recorded as an edge), a program run with `P` is within `badBW c prog s` of the ideal run, the
  tracked calls' local costs expected along the ideal run (`PcsFresh.close` at `P = edgePerm`, `c = εq`).
* **`close_query_sim`**: the simulator's `π` from `s` is within `εS s x` of the ideal answer: `1` if `x` is an
  input of the run's or the programmed edges, plus `|edges| / |S|`.
* **`runG`**: mumbai's `runFrom` with **only the sponge tracked** (the duplexings and the nonce search): the Merkle
  trees of the committed words and the repeated proof-of-work step are black-box steps of `P`. Its inputs repeat
  only by a bad event (a capacity, nine lanes of a fresh answer, on an earlier input), while a tree's may repeat
  legitimately (equal rows, equal siblings). **`interpWith_runG`**: run with `P` it is `runFrom P`.
  **`restG`**, **`restRun_eq_G`**: the opening after `λ` in this form.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile (Sponge)
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (CloseF idealPerm rDraw uState prEvent_uState_mem uniform_le_uniformAvoiding)
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Tracked

open PcsQuotient.EndToEnd.FProg

noncomputable section

/-! ### Closeness for any answer function -/

section Generic

variable {A : Type}

/-- **The cost of a program** for the local cost `c`: the tracked calls' costs expected along the ideal run. -/
def badBW {α : Type} (c : (Edges × A) → KeccakState → ℝ≥0∞) :
    PcsQuotient.EndToEnd.FProg A α → (Edges × A) → ℝ≥0∞
  | .ret _, _ => 0
  | .step m k, s => ∑' p, Pr{let y ← m.run s}[y = p] * badBW c (k p.1) p.2
  | .q x k, s => c s x + ∑' p, Pr{let y ← (idealPerm x).run s}[y = p] * badBW c (k p.1) p.2
  | .r k, s => ∑' p, Pr{let y ← (rDraw (A := A)).run s}[y = p] * badBW c (k p.1) p.2

/-- **A program run with `P` is within its cost of the ideal run**, when each call of `P` is within `c` of the
ideal answer. -/
theorem closeWith {α : Type} (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)
    (c : (Edges × A) → KeccakState → ℝ≥0∞)
    (hP : ∀ x s, CloseF ((P x).run s) ((idealPerm x).run s) (c s x))
    (prog : PcsQuotient.EndToEnd.FProg A α) (s : Edges × A) :
    CloseF ((interpWith P prog).run s) ((interpWith idealPerm prog).run s) (badBW c prog s) := by
  induction prog generalizing s with
  | ret a => exact CloseF.refl _
  | step m k ih =>
    have e1 : (interpWith P (.step m k)).run s = m.run s >>= fun p ↦ (interpWith P (k p.1)).run p.2 :=
      StateT.run_bind _ _ _
    have e2 : (interpWith idealPerm (.step m k)).run s =
        m.run s >>= fun p ↦ (interpWith idealPerm (k p.1)).run p.2 := StateT.run_bind _ _ _
    have e3 : badBW c (.step m k) s = ∑' p, Pr{let y ← m.run s}[y = p] * badBW c (k p.1) p.2 := by
      rw [badBW]
    rw [e1, e2, e3]
    exact CloseF.bind_left (m.run s) (fun p ↦ badBW c (k p.1) p.2) fun p ↦ ih p.1 p.2
  | q x k ih =>
    have e1 : (interpWith P (.q x k)).run s = (P x).run s >>= fun p ↦ (interpWith P (k p.1)).run p.2 :=
      StateT.run_bind _ _ _
    have e2 : (interpWith idealPerm (.q x k)).run s =
        (idealPerm x).run s >>= fun p ↦ (interpWith idealPerm (k p.1)).run p.2 := StateT.run_bind _ _ _
    have e3 : badBW c (.q x k) s =
        c s x + ∑' p, Pr{let y ← (idealPerm x).run s}[y = p] * badBW c (k p.1) p.2 := by
      rw [badBW]
    rw [e1, e2, e3]
    exact ((hP x s).bind_right _).trans
      (CloseF.bind_left ((idealPerm x).run s) (fun p ↦ badBW c (k p.1) p.2) fun p ↦ ih p.1 p.2)
  | r k ih =>
    have e1 : (interpWith P (.r k)).run s = (rDraw (A := A)).run s >>= fun p ↦ (interpWith P (k p.1)).run p.2 :=
      StateT.run_bind _ _ _
    have e2 : (interpWith idealPerm (.r k)).run s =
        (rDraw (A := A)).run s >>= fun p ↦ (interpWith idealPerm (k p.1)).run p.2 := StateT.run_bind _ _ _
    have e3 : badBW c (.r k) s = ∑' p, Pr{let y ← (rDraw (A := A)).run s}[y = p] * badBW c (k p.1) p.2 := by
      rw [badBW]
    rw [e1, e2, e3]
    exact CloseF.bind_left ((rDraw (A := A)).run s) (fun p ↦ badBW c (k p.1) p.2) fun p ↦ ih p.1 p.2

end Generic

/-! ### The simulator's `π` -/

/-- **The local cost of the simulator's `π`** at `s`: `1` if `x` is an input of the run's or the programmed
edges, plus the fraction of states that are their answers. -/
def εS (s : SimState) (x : KeccakState) : ℝ≥0∞ :=
  (if (forwardLookup (s.1 ++ s.2) x).isSome then 1 else 0) +
    ((s.1 ++ s.2).length : ℝ≥0∞) * (Fintype.card KeccakState : ℝ≥0∞)⁻¹

theorem simPerm_run' (x : KeccakState) (s : SimState) :
    (V5z.simPerm x).run s =
      (fun q ↦ (q.1, (q.2, s.2))) <$> (MerkleHide.permWith s.2 (.forward x)).run s.1 := by
  simp [V5z.simPerm, queryPermutation, V5z.progOracle]

/-- **One call of the simulator's `π` is close to its ideal answer.** -/
theorem close_query_sim (x : KeccakState) (s : SimState) :
    CloseF ((V5z.simPerm x).run s) ((idealPerm x).run s) (εS s x) := by
  cases hx : forwardLookup (s.1 ++ s.2) x with
  | some y =>
    refine CloseF.of_one_le ?_
    simp only [εS, hx, Option.isSome_some, ite_true]
    exact le_self_add
  | none =>
    have h0 : εS s x = ((s.1 ++ s.2).length : ℝ≥0∞) * (Fintype.card KeccakState : ℝ≥0∞)⁻¹ := by
      simp only [εS, hx, Option.isSome_none, Bool.false_eq_true, ite_false, zero_add]
    rw [h0]
    have hR : (V5z.simPerm x).run s =
        (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uniformAvoiding ((s.1 ++ s.2).map Prod.snd) := by
      rw [simPerm_run']
      simp only [MerkleHide.permWith, StateT.run_mk, hx, Functor.map_map]
    have hI : (idealPerm (A := PermutationEdges KeccakState) x).run s =
        (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState := rfl
    have hinj : Function.Injective fun y : KeccakState ↦ (y, ((x, y) :: s.1, s.2)) :=
      fun a b h ↦ (Prod.ext_iff.1 h).1
    refine CloseF.of_dom (fun o ↦ o.1 ∉ (s.1 ++ s.2).map Prod.snd) ?_ ?_
    · rintro ⟨y, s'⟩ hy
      rw [hR, hI]
      by_cases hs : s' = ((x, y) :: s.1, s.2)
      · subst hs
        rw [prEvent_map_injective _ hinj, prEvent_map_injective _ hinj]
        exact uniform_le_uniformAvoiding _ _ hy
      · rw [(prEvent_eq_zero_iff _ _).2 fun z hz h ↦ ?_]
        · exact zero_le
        · rw [support_map] at hz
          obtain ⟨y', -, rfl⟩ := hz
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hs rfl
    · rw [hI]
      calc ∑' o, (if o.1 ∉ (s.1 ++ s.2).map Prod.snd then 0
              else Pr{let z ← (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState}[z = o])
          = Pr{let z ← (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState}[z.1 ∈ (s.1 ++ s.2).map Prod.snd] := by
            rw [prEvent_eq_tsum_ite]
            refine tsum_congr fun o ↦ ?_
            by_cases h : o.1 ∈ (s.1 ++ s.2).map Prod.snd <;>
              simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
        _ = Pr{let z ← uState}[z ∈ (s.1 ++ s.2).map Prod.snd] := by rw [prEvent_map]
        _ ≤ _ := (prEvent_uState_mem _).trans_eq (by rw [List.length_map]; rfl)

/-- **A program run with the simulator's `π` is within its cost of the ideal run.** -/
theorem close_sim {α : Type} (prog : PcsQuotient.EndToEnd.FProg (PermutationEdges KeccakState) α) (s : SimState) :
    CloseF ((interpWith V5z.simPerm prog).run s) ((interpWith idealPerm prog).run s) (badBW εS prog s) :=
  closeWith V5z.simPerm εS close_query_sim prog s

/-! ### The run with only its sponge tracked -/

section RunG

variable {A : Type} (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

/-- **mumbai's `runFrom` with only the sponge tracked**: the duplexings and the nonce search are tracked queries;
the Merkle trees of the committed words and the proof-of-work step repeated after a successful search are
black-box steps of `P`. -/
def runG (fuel : ℕ) {α β : Type} :
    Compile.Prog α → Option (Script β) → Sponge → List Tree →
      PcsQuotient.EndToEnd.FProg A (Option (List E × List Compile.Opening))
  | .ret _, _, _, _ => .ret (some ([], []))
  | .fail, _, _, _ => .ret (some ([], []))
  | .read k, S, sp, cs =>
    (absorbSF sp (Script.msgOf S) Compile.dsObserve).bind fun sp' ↦
      (runG fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs).bind fun r ↦
        .ret (r.map fun t ↦ (Script.msgOf S :: t.1, t.2))
  | .sample k, S, sp, cs =>
    (squeezeSF sp).bind fun r ↦ runG fuel (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs =>
    (findNonceF bits sp fuel).bind fun o ↦
      match o with
      | none => .ret none
      | some n =>
        (if bits = 0 then powStepF sp n else .step (powStepM P sp n) .ret).bind fun r ↦
          (runG fuel k (Script.afterGrind S) r.2 cs).bind fun t ↦ .ret (t.map fun t ↦ (n :: t.1, t.2))
  | .commit ht _ k, S, sp, cs =>
    .step (buildTreeM P ht (Script.wordOf S)) fun tree ↦
      (absorbSF sp (digestScalars tree.root).1 Compile.dsObserve).bind fun sp0 ↦
        (absorbSF sp0 (digestScalars tree.root).2 Compile.dsObserve).bind fun sp1 ↦
          (runG fuel k (Script.afterCommit S) sp1 (cs ++ [tree])).bind fun r ↦
            .ret (r.map fun t ↦ ((digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2))
  | .query i ps k, S, sp, cs =>
    match cs[i]? with
    | none => .ret (some ([], []))
    | some tree =>
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      (runG fuel (k rows) (Script.afterQuery rows S) sp cs).bind fun r ↦
        .ret (r.map fun t ↦ (t.1, ps.map tree.opening ++ t.2))

/-- **The run with only its sponge tracked is `runFrom`**, run with the same `P`. -/
theorem interpWith_runG (fuel : ℕ) {α β : Type} :
    ∀ (prog : Compile.Prog α) (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      interpWith P (runG P fuel prog S sp cs) = runFrom P fuel prog S sp cs
  | .ret _, _, _, _ => by simp [runG, runFrom, PcsQuotient.EndToEnd.FProg.interpWith]
  | .fail, _, _, _ => by simp [runG, runFrom, PcsQuotient.EndToEnd.FProg.interpWith]
  | .read k, S, sp, cs => by
    simp only [runG, runFrom, interpWith_bind, interpWith_absorbSF, PcsQuotient.EndToEnd.FProg.interpWith]
    refine bind_congr fun sp' ↦ ?_
    rw [interpWith_runG fuel (k _) _ sp' cs]
  | .sample k, S, sp, cs => by
    simp only [runG, runFrom, interpWith_bind, interpWith_squeezeSF]
    refine bind_congr fun r ↦ ?_
    exact interpWith_runG fuel (k r.1) _ r.2 cs
  | .grind bits k, S, sp, cs => by
    simp only [runG, runFrom, interpWith_bind, interpWith_findNonceF]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | n
    · simp [PcsQuotient.EndToEnd.FProg.interpWith]
    · simp only [interpWith_bind]
      have hp : interpWith P (if bits = 0 then powStepF sp n else .step (powStepM P sp n) .ret) =
          powStepM P sp n := by
        split_ifs
        · exact interpWith_powStepF P sp n
        · simp [PcsQuotient.EndToEnd.FProg.interpWith]
      rw [hp]
      refine bind_congr fun r ↦ ?_
      rw [interpWith_runG fuel k _ r.2 cs]
      simp [PcsQuotient.EndToEnd.FProg.interpWith]
  | .commit ht _ k, S, sp, cs => by
    simp only [runG, runFrom, interpWith_bind, interpWith_absorbSF, PcsQuotient.EndToEnd.FProg.interpWith]
    refine bind_congr fun tree ↦ bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ?_
    rw [interpWith_runG fuel k _ sp1 _]
  | .query i ps k, S, sp, cs => by
    simp only [runG, runFrom]
    rcases cs[i]? with _ | tree
    · simp [PcsQuotient.EndToEnd.FProg.interpWith]
    · simp only [interpWith_bind]
      rw [interpWith_runG fuel (k _) _ sp cs]
      simp [PcsQuotient.EndToEnd.FProg.interpWith]

/-- **The opening after `λ`, only its sponge tracked.** -/
def restG (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (pre : Sponge × List E × E) : PcsQuotient.EndToEnd.FProg A (Option Compile.Proof) :=
  (runG P fuel (progAfter pre.2.1 c claim pre.2.2) (scriptAfter table pre.2.1 c claim pre.2.2) pre.1 [tree]).bind
    fun r ↦ .ret (r.map fun t ↦ ⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2⟩)

theorem interpWith_restG_eq (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (pre : Sponge × List E × E) :
    interpWith P (restG P fuel tree table c claim pre) = interpWith P (restF P fuel tree table c claim pre) := by
  simp only [restG, restF, interpWith_bind, interpWith_runG, interpWith_runF]

end RunG

end

end V5z.Tracked

namespace V5z.StepWT.GlueW

open PcsQuotient.EndToEnd (idealPerm)

/-- **The rest, only its sponge tracked.** -/
theorem restRun_eq_G (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (table : Array K) :
    restRun th cT clT pre table =
      interpWith simPerm (V5z.Tracked.restG simPerm nonceFuel (treeT th table) table cT clT pre) :=
  (V5z.Tracked.interpWith_restG_eq simPerm nonceFuel _ table cT clT pre).symm

/-! ### `RestStartT` from the ideal run and the cost -/

noncomputable section

/-- **The rest run ideally**: the sponge's tracked calls answered by independent uniform states (recorded as edges),
the Merkle trees and the repeated proof of work still the simulator's `π`. -/
def idealRest (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (table : Array K) :
    StateT SimState ProbComp (Option Compile.Proof) :=
  interpWith idealPerm (V5z.Tracked.restG simPerm nonceFuel (treeT th table) table cT clT pre)

/-- **The rest's cost** on the mask draw `r`: its tracked calls' local costs (`εS`: an input already an edge's,
`|edges| / |S|`) expected along the ideal run. -/
def costRest (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (s : SimState)
    (r : Fin tLayout.maskDim → K) : ℝ≥0∞ :=
  V5z.Tracked.badBW V5z.Tracked.εS
    (V5z.Tracked.restG simPerm nonceFuel (treeT th (tabT th cT clT r)) (tabT th cT clT r) cT clT pre) s

/-- **The rest's tracked calls are fresh** (the first hypothesis left): averaged over the fake table's mask, the
cost of the rest from any good start and any state of at most `Lb` edges is at most `δc Lb`. -/
def RestCostT (δc : ℕ → ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (s : SimState) (Lb : ℕ),
    GoodPre th cT clT pre → (s.1 ++ s.2).length ≤ Lb →
    ∑' r, Pr{let x ← wordsDist tLayout.maskDim}[x = r] * costRest th cT clT pre s r ≤ δc Lb

/-- **The ideal rest does not make an opened leaf's first input** (the second hypothesis left): `RestEvent` in the
ideal run, the mask drawn first, has probability at most `δi Lb`. -/
def RestIdealT (δi : ℕ → ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (s : SimState) (Lb : ℕ),
    GoodPre th cT clT pre → (s.1 ++ s.2).length ≤ Lb →
    Pr{let rz ← (do
        let r ← wordsDist tLayout.maskDim
        let z ← (idealRest th cT clT pre (tabT th cT clT r)).run s
        pure (r, z))}[RestEvent th cT clT s Lb rz.1 rz.2] ≤ δi Lb

/-- An event of a draw and a run on it, as the draw's average. -/
theorem prEvent_draw_run {α β : Type} (D : ProbComp α) (F : α → ProbComp β) (P : α → β → Prop) :
    Pr{let rz ← (do let r ← D; let z ← F r; pure (r, z))}[P rz.1 rz.2] =
      ∑' r, Pr{let x ← D}[x = r] * Pr{let z ← F r}[P r z] := by
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun r ↦ ?_
  have e : (F r >>= fun z ↦ (pure (r, z) : ProbComp (α × β))) = (fun z ↦ (r, z)) <$> F r :=
    by rw [map_eq_bind_pure_comp]; rfl
  have h2 : Pr{let rz ← F r >>= fun z ↦ (pure (r, z) : ProbComp (α × β))}[P rz.1 rz.2] =
      Pr{let z ← F r}[P r z] := by
    rw [e, prEvent_map]
  rw [h2]

/-- **`RestStartT` from the cost and the ideal run**: the real rest is within its cost of the ideal one
(`close_sim`), on every mask. -/
theorem restStartT_of {δc δi : ℕ → ℝ≥0∞} (hc : RestCostT δc) (hi : RestIdealT δi) :
    RestStartT fun Lb ↦ δi Lb + δc Lb := by
  intro th cT clT pre s Lb hpre hs
  rw [prEvent_draw_run]
  have hI := hi th cT clT pre s Lb hpre hs
  rw [prEvent_draw_run] at hI
  have hC := hc th cT clT pre s Lb hpre hs
  calc ∑' r, Pr{let x ← wordsDist tLayout.maskDim}[x = r] *
        Pr{let z ← (restRun th cT clT pre (tabT th cT clT r)).run s}[RestEvent th cT clT s Lb r z]
      ≤ ∑' r, Pr{let x ← wordsDist tLayout.maskDim}[x = r] *
          (Pr{let z ← (idealRest th cT clT pre (tabT th cT clT r)).run s}[RestEvent th cT clT s Lb r z] +
            costRest th cT clT pre s r) := by
        refine ENNReal.tsum_le_tsum fun r ↦ ?_
        gcongr
        rw [restRun_eq_G]
        exact (V5z.Tracked.close_sim _ s).prEvent_le _
    _ = ∑' r, Pr{let x ← wordsDist tLayout.maskDim}[x = r] *
          Pr{let z ← (idealRest th cT clT pre (tabT th cT clT r)).run s}[RestEvent th cT clT s Lb r z] +
        ∑' r, Pr{let x ← wordsDist tLayout.maskDim}[x = r] * costRest th cT clT pre s r := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun r ↦ mul_add _ _ _
    _ ≤ δi Lb + δc Lb := add_le_add hI hC

/-- **`ProverStartT'` from the cost and the ideal run.** -/
theorem proverStartT_of_ideal {δc δi : ℕ → ℝ≥0∞} (hc : RestCostT δc) (hi : RestIdealT δi) :
    ProverStartT' (δP fun Lb ↦ δi Lb + δc Lb) :=
  proverStartT_of_rest (restStartT_of hc hi)

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.proverStartT_of_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.proverStartT_of_ideal

/-- info: 'V5z.Tracked.close_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Tracked.close_sim

/-- info: 'V5z.StepWT.GlueW.restRun_eq_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.restRun_eq_G
