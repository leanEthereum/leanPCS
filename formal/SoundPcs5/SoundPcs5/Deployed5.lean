-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/SoundPcs/SoundPcs/Deployed.lean` of this repository (the deployed run with each opening's
-- stage logged, each opening's doom and the binding events bounded) to v5c: the chain `ComposePcs5.chainWith5`, the
-- claims of `PcsQuotient5.claimsAt5` (v5c: the witness claim on the conic), three openings at `26` (`W`), `24` (the index) and `28` (`T`) variables.
import SoundPcs.Deployed
import ComposePcs5.Defs
import PcsQuotient5.Reduction

/-!
# v5c's deployed verifier of the EIP's PCS claims, and its doomed openings

As `SoundPcs.Deployed` (whose generic pieces are reused: `OpenSpec`, `setupPcs` (the index, `24` variables),
`Rest`, `stage`, `mkIn`, `gate`, `StageDoom`, `BindBadC`), for v5c:

1. the setup, then the adversary, given the index commitment (`withSetup5`), outputs the reduction's proof
   (`ComposePcs5.RootProof5`, its index commitment overwritten by the setup's) and the three openings' proofs;
2. the chain over Keccak-256 (`ComposePcs5.chainWith5`) gives the challenges (`DA5`);
3. the claims: `PcsQuotient5.claimsAt5` at `2^22` rows (`claimsD5`);
4. the three openings, in the Rust's order: the witness claim on `W` (`26` variables), the wiring claim on the index
   (`24`), the copy claim on `T` (`28`); each run only if the claims exist, its point has the commitment's number of
   variables and every earlier opening accepted.

**Each opening's doom** (`EW5`, `Eσ5`, `ET5`) is bounded by `OpenSpec.sound`; **the binding events** (`EBn5 n`,
`n = 26` for `W`, `28` for `T`) by `ood_binding_coords` on the whole run (`prEvent_EBn5_le`).
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace ComposePcs5

open Compose QuotientRpm LeanVM LeanVM.Protocol

/-- The chain asks five queries (`label`, `W`, `T`, the values, the state of `r`); bounded by six, the `N₀` of
`SoundPcs.Final`, which every protocol's bound shares. -/
theorem chain5_queryBound_kc {K : Type} [Field K] [DecidableEq K] [Algebra K LeanVM.Parameters.E]
    {P : V5zCore.Kc5.Params K} (W : Wire5 P LeanVM.Parameters.E) (π : RootProof5 LeanVM.Parameters.E) :
    IsTotalQueryBound (chainWith5 W hash256 π) 6 := by
  simp only [chainWith5, hash256, callKeccak256, bind_assoc, pure_bind]
  repeat' (first | trivial | refine isTotalQueryBound_query_bind_iff.mpr ⟨by norm_num, fun _ => ?_⟩)

end ComposePcs5

namespace SoundPcs5

open Compose ComposePcs ComposePcs5 SoundPcs QuotientRpm LeanVM LeanVM.Protocol
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd WhirBridge
open WhirBridge.Pcs

/-! ## The adversary, the chain -/

/-- **The setup, then the adversary**: the adversary is given the index commitment (root and out-of-domain answer),
and the proof the verifier reads carries it, whatever the adversary put there. -/
def withSetup5 (setup : OracleComp KeccakCalls (Bytes32 × E))
    (A : Bytes32 × E → OracleComp KeccakCalls (RootProof5 E × Rest)) :
    OracleComp KeccakCalls (RootProof5 E × Rest) :=
  setup >>= fun c => (fun po => ({ po.1 with ir := c.1, io := c.2 }, po.2)) <$> A c

theorem isTotalQueryBound_withSetup5 (setup : OracleComp KeccakCalls (Bytes32 × E))
    (A : Bytes32 × E → OracleComp KeccakCalls (RootProof5 E × Rest)) (QS Q : ℕ)
    (hS : IsTotalQueryBound setup QS) (hA : ∀ c, IsTotalQueryBound (A c) Q) :
    IsTotalQueryBound (withSetup5 setup A) (QS + Q) :=
  isTotalQueryBound_bind hS fun c => (isQueryBound_map_iff _ _ _ _ _).mpr (hA c)

/-- The protocol up to the openings: the proof, the rest, the adversary's Keccak-256 transcript, the
challenges. -/
structure S05 where
  π : RootProof5 E
  rest : Rest
  tA : Transcript
  ch : Chals5 E

variable {K : Type} [Field K] [DecidableEq K] [Algebra K E] {P : V5zCore.Kc5.Params K} (W : Wire5 P E)

/-- **The adversary, its log, and the chain.** -/
def DA5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) : OracleComp KeccakCalls S05 :=
  loggedKC A >>= fun pt => chainWith5 W hash256 pt.1.1 >>= fun ch => pure ⟨pt.1.1, pt.1.2, pt.2, ch⟩

theorem isTotalQueryBound_DA5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ)
    (hQ : IsTotalQueryBound A Q) : IsTotalQueryBound (DA5 W A) (Q + 6) := by
  have h : ∀ pt : (RootProof5 E × Rest) × Transcript, IsTotalQueryBound
      (chainWith5 W hash256 pt.1.1 >>= fun ch =>
        (pure ⟨pt.1.1, pt.1.2, pt.2, ch⟩ : OracleComp KeccakCalls S05)) (6 + 0) :=
    fun pt => isTotalQueryBound_bind (chain5_queryBound_kc W pt.1.1) fun ch =>
      (trivial : IsTotalQueryBound (pure ⟨pt.1.1, pt.1.2, pt.2, ch⟩ : OracleComp KeccakCalls S05) 0)
  have := isTotalQueryBound_bind (isTotalQueryBound_loggedKC_run A Q [] hQ) h
  rwa [Nat.add_zero] at this

/-! ## The claims -/

/-- **The claims** (`reduce5` after its transcript, `PcsQuotient5.claimsAt5` at `2^22` rows) at the chain's
challenges and the proof's values; `none` when a denominator vanishes. -/
def claimsD5 (a : S05) : Option PcsQuotient.Claims :=
  PcsQuotient5.claimsAt5 22 (stmtOf a.π.stmt) a.ch.α a.ch.s a.ch.t a.ch.r a.π.v.1 a.π.v.2.1 a.π.v.2.2

-- The claims are field arithmetic: kept folded, so that no unification evaluates them.
attribute [irreducible] claimsD5

/-- The witness opening's input: `W`'s commitment, the witness claim (`26` variables). -/
def inW5 (a : S05) : Option (Claim1 26 × Proof) :=
  (claimsD5 a).bind fun cl => mkIn 26 a.π.rW a.π.oW cl.witness a.rest.oW

/-- The wiring opening's input: the index commitment (the setup's), the wiring claim (`24` variables). -/
def inσ5 (a : S05) : Option (Claim1 24 × Proof) :=
  (claimsD5 a).bind fun cl => mkIn 24 a.π.ir a.π.io cl.wiring a.rest.oσ

/-- `T`'s opening, the copy claim (`28` variables). -/
def inT5 (a : S05) : Option (Claim1 28 × Proof) :=
  (claimsD5 a).bind fun cl => mkIn 28 a.π.rT a.π.oT cl.copy a.rest.oT

/-! ## The stages -/

/-- The run through the witness opening. -/
abbrev Z1 : Type := (S05 × Bool) × Transcript
/-- Through the wiring opening. -/
abbrev Z2 : Type := (Z1 × Bool) × Transcript
/-- Through `T`'s: the whole run. -/
abbrev Z3 : Type := (Z2 × Bool) × Transcript

/-- The protocol up to the openings, in each stage. -/
def Z1.s (x : Z1) : S05 := x.1.1
def Z2.s (x : Z2) : S05 := Z1.s x.1.1
def Z3.s (x : Z3) : S05 := Z2.s x.1.1

/-- Every opening so far accepted. -/
def Z1.ok (x : Z1) : Bool := x.1.2
def Z2.ok (x : Z2) : Bool := Z1.ok x.1.1 && x.1.2
def Z3.ok (x : Z3) : Bool := Z2.ok x.1.1 && x.1.2

variable (O : OpenSpec)

/-- The run through the witness opening. -/
def e1 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) : OracleComp KeccakCalls Z1 :=
  stage (DA5 W A) fun a => optV (O.V 26) (inW5 a)

/-- Through the wiring opening. -/
def e2 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) : OracleComp KeccakCalls Z2 :=
  stage (e1 W O A) fun x => optV (O.V 24) (gate x.ok (inσ5 x.s))

/-- **v5c's deployed run**: the setup and the adversary, the chain, the claims, the three openings, each stage
logged from the start. -/
def dExp5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) : OracleComp KeccakCalls Z3 :=
  stage (e2 W O A) fun x => optV (O.V 28) (gate x.ok (inT5 x.s))

/-! ## Query bounds -/

theorem qb_e1 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ) (hQ : IsTotalQueryBound A Q) :
    IsTotalQueryBound (e1 W O A) (Q + 6 + O.QO) := by
  unfold e1
  exact isTotalQueryBound_stage_optV (DA5 W A) inW5 (O.V 26) (Q + 6) O.QO (isTotalQueryBound_DA5 W A Q hQ)
    (O.queryBound 26)

theorem qb_e2 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ) (hQ : IsTotalQueryBound A Q) :
    IsTotalQueryBound (e2 W O A) (Q + 6 + O.QO + O.QO) := by
  unfold e2
  exact isTotalQueryBound_stage (e1 W O A) (fun x => optV (O.V 24) (gate x.ok (inσ5 x.s)))
    (Q + 6 + O.QO) O.QO (qb_e1 W O A Q hQ)
    fun x => isTotalQueryBound_optV (O.V 24) O.QO (O.queryBound 24) (gate x.ok (inσ5 x.s))

theorem qb_dExp5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ) (hQ : IsTotalQueryBound A Q) :
    IsTotalQueryBound (dExp5 W O A) (Q + 6 + O.QO + O.QO + O.QO) := by
  unfold dExp5
  exact isTotalQueryBound_stage (e2 W O A) (fun x => optV (O.V 28) (gate x.ok (inT5 x.s)))
    (Q + 6 + O.QO + O.QO) O.QO (qb_e2 W O A Q hQ)
    fun x => isTotalQueryBound_optV (O.V 28) O.QO (O.queryBound 28) (gate x.ok (inT5 x.s))

/-! ## The events -/

/-- The witness opening accepts while doomed. -/
def EW5 (z : Z3) : Prop := StageDoom O 26 inW5 z.1.1.1.1
/-- The wiring opening. -/
def Eσ5 (z : Z3) : Prop := StageDoom O 24 (fun x : Z1 => gate x.ok (inσ5 x.s)) z.1.1
/-- `T`'s opening. -/
def ET5 (z : Z3) : Prop := StageDoom O 28 (fun x : Z2 => gate x.ok (inT5 x.s)) z

/-- **The binding event at `n` variables**: at the end of the run, some root on `n` variables whose out-of-domain
inputs were all asked has a list not separated at its point. -/
def EBn5 (n : ℕ) (z : Z3) : Prop := BindBadC n (cacheOfTr z.2)

/-- **The deployed verifier accepts**: all three openings accept. -/
def AccD5 (z : Z3) : Prop := z.ok = true

variable (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ) (hQ : IsTotalQueryBound A Q)
include hQ

theorem prEvent_EW5_le :
    Pr{let z ← (simulateQ randomOracle (dExp5 W O A)).run' ∅}[EW5 O z] ≤ openingBound (Q + 6) := by
  unfold EW5 dExp5
  refine keep_le (e2 W O A) (fun x => optV (O.V 28) (gate x.ok (inT5 x.s)))
    (fun w : Z2 => StageDoom O 26 inW5 w.1.1) ?_
  unfold e2
  refine keep_le (e1 W O A) (fun x => optV (O.V 24) (gate x.ok (inσ5 x.s)))
    (fun w : Z1 => StageDoom O 26 inW5 w) ?_
  exact prEvent_stageDoom_le O _ _ (isTotalQueryBound_DA5 W A Q hQ) 26 (by decide) (by decide) inW5

theorem prEvent_Eσ5_le :
    Pr{let z ← (simulateQ randomOracle (dExp5 W O A)).run' ∅}[Eσ5 O z] ≤ openingBound (Q + 6 + O.QO) := by
  unfold Eσ5 dExp5
  refine keep_le (e2 W O A) (fun x => optV (O.V 28) (gate x.ok (inT5 x.s)))
    (fun w : Z2 => StageDoom O 24 (fun x : Z1 => gate x.ok (inσ5 x.s)) w) ?_
  exact prEvent_stageDoom_le O _ _ (qb_e1 W O A Q hQ) 24 (by decide) (by decide)
    (fun x : Z1 => gate x.ok (inσ5 x.s))

theorem prEvent_ET5_le :
    Pr{let z ← (simulateQ randomOracle (dExp5 W O A)).run' ∅}[ET5 O z] ≤
      openingBound (Q + 6 + O.QO + O.QO) := by
  unfold ET5 dExp5
  exact prEvent_stageDoom_le O _ _ (qb_e2 W O A Q hQ) 28 (by decide) (by decide)
    (fun x : Z2 => gate x.ok (inT5 x.s))

/-- **The binding term at `n` variables**: `ood_binding_coords` on the whole run. -/
theorem prEvent_EBn5_le (n : ℕ) (hw : Whir.Admissible n logInvRate) :
    Pr{let z ← (simulateQ randomOracle (dExp5 W O A)).run' ∅}[EBn5 n z] ≤
      ((Q + 6 + O.QO + O.QO + O.QO : ℕ) : ℝ≥0∞) * δc n +
        (((Q + 6 + O.QO + O.QO + O.QO) * (Q + 6 + O.QO + O.QO + O.QO + 1) : ℕ) : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ 256 := by
  set v := e2 W O A >>= fun x => (x, ·) <$> optV (O.V 28) (gate x.ok (inT5 x.s)) with hvdef
  have hV : ∀ x : Z2, IsTotalQueryBound ((x, ·) <$> optV (O.V 28) (gate x.ok (inT5 x.s))) O.QO :=
    fun x => by
      generalize gate x.ok (inT5 x.s) = o
      exact (isQueryBound_map_iff _ (fun b => (x, b)) _ _ _).mpr
        (isTotalQueryBound_optV (O.V 28) O.QO (O.queryBound 28) o)
  have hv : IsTotalQueryBound v (Q + 6 + O.QO + O.QO + O.QO) :=
    isTotalQueryBound_bind (qb_e2 W O A Q hQ) hV
  have hE : ∀ c c' : KeccakCalls.QueryCache, (∀ x, c (.inl x) = c' (.inl x)) →
      (BindBadC n c ↔ BindBadC n c') := fun c c' h => by
    unfold BindBadC
    have hc : (fun x => c (.inl x)) = fun x => c' (.inl x) := funext h
    rw [hc]
  have h1 := prEvent_logged_cache v (BindBadC n) hE
  have h2 := ood_binding_coords hw v _ hv
  unfold EBn5 dExp5 stage
  refine h1.trans_le ?_
  exact h2

end SoundPcs5
