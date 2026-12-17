-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsDExp.lean` of this repository (`verS`, `map_stage_gate`,
-- `map_stage_first`, `map_dExp`, `contD`, `setc`, `le_dExp`) to v5z's deployed run (`SoundPcs5.dExp5`: the openings
-- at `26`, `24`, `28` variables); `stage_bind`, the transfer's game (`gLG`, `BreaksCG`) are today's.
import Soundness.PcsDExp
import SoundPcs5.Deployed5

/-!
# The two-oracle game is bounded by v5z's deployed run

* `verS5`, **`map_dExp5`**: what an event on the protocol state and the verdict reads of `dExp5`'s outcome
  (`projD5`) is the adversary's run, logged, the chain, then the three gated openings, the stages' logs dropped;
* **`le_dExp5`**: for any event `Bk` on the protocol state and the verdict, given, for every outcome of the setup
  and the adversary and every cache it may leave, that the verifier's event from that cache is at most as likely as
  `Bk` after the chain and the openings on the converted proof (`contD5`), the transfer's game is bounded by
  `dExp5`'s `Bk ∘ projD5` (`SoundPcs5.BreaksD5` is such an event).
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace PcsKS5

open Compose ComposePcs ComposePcs5 QuotientRpm QuotientSecurity LeanVM LeanVM.Protocol LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Parameters WhirBridge WhirBridge.Pcs SoundPcs SoundPcs5

variable {K : Type} [Field K] [DecidableEq K] [Algebra K E] {P : V5zCore.Kc5.Params K} (W : Wire5 P E)
  (O : OpenSpec)

/-! ## The three gated openings -/

/-- **The three openings**, each run only if the ones before accepted (`dExp5`'s stages, logs dropped). -/
def verS5 (a : S05) : OracleComp KeccakCalls Bool :=
  optV (O.V 26) (inW5 a) >>= fun b1 =>
  optV (O.V 24) (SoundPcs.gate b1 (inσ5 a)) >>= fun b2 =>
  optV (O.V 28) (SoundPcs.gate (b1 && b2) (inT5 a)) >>= fun b3 =>
  pure ((b1 && b2) && b3)

/-- What an event on `dExp5`'s outcome reads: the protocol state and the verdict. -/
def projD5 (z : Z3) : S05 × Bool := (Z3.s z, Z3.ok z)

/-- One more gated opening, as a stage, its log dropped. -/
theorem map_stage_gate5 {α : Type} (e : OracleComp KeccakCalls α) (s : α → S05) (ok : α → Bool) (n : ℕ)
    (inp : S05 → Option (Claim1 n × Proof)) :
    (fun z : (α × Bool) × Transcript => (s z.1.1, ok z.1.1 && z.1.2)) <$>
        stage e (fun x => optV (O.V n) (SoundPcs.gate (ok x) (inp (s x)))) =
      ((fun x => (s x, ok x)) <$> e) >>= fun p =>
        (fun b => (p.1, p.2 && b)) <$> optV (O.V n) (SoundPcs.gate p.2 (inp p.1)) := by
  rw [map_eq_bind_pure_comp]
  change (stage e _ >>= fun z => (fun w : α × Bool =>
    (pure (s w.1, ok w.1 && w.2) : OracleComp KeccakCalls (S05 × Bool))) z.1) = _
  rw [PcsKS.stage_bind e _ (fun w : α × Bool =>
    (pure (s w.1, ok w.1 && w.2) : OracleComp KeccakCalls (S05 × Bool))), bind_map_left]
  refine bind_congr fun x => ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- The first opening, as a stage, its log dropped. -/
theorem map_stage_first5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) :
    (fun z : Z1 => (Z1.s z, Z1.ok z)) <$> SoundPcs5.e1 W O A =
      DA5 W A >>= fun a => (fun b => (a, b)) <$> optV (O.V 26) (inW5 a) := by
  unfold SoundPcs5.e1
  rw [map_eq_bind_pure_comp]
  change (stage (DA5 W A) _ >>= fun z => (fun w : S05 × Bool =>
    (pure (w.1, w.2) : OracleComp KeccakCalls (S05 × Bool))) z.1) = _
  rw [PcsKS.stage_bind]
  refine bind_congr fun a => ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- **The stages' logs past the adversary's are not read**: what an event reads of `dExp5` is the adversary and
the chain (`DA5`), then the three gated openings. -/
theorem map_dExp5 (A : OracleComp KeccakCalls (RootProof5 E × Rest)) :
    projD5 <$> dExp5 W O A = DA5 W A >>= fun a => (fun ok => (a, ok)) <$> verS5 O a := by
  have h3 := map_stage_gate5 O (SoundPcs5.e2 W O A) Z2.s Z2.ok 28 inT5
  have h2 := map_stage_gate5 O (SoundPcs5.e1 W O A) Z1.s Z1.ok 24 inσ5
  have h1 := map_stage_first5 W O A
  have e3 : projD5 <$> dExp5 W O A = (fun z : Z3 => (Z2.s z.1.1, Z2.ok z.1.1 && z.1.2)) <$>
      stage (SoundPcs5.e2 W O A) (fun x => optV (O.V 28) (SoundPcs.gate (Z2.ok x) (inT5 (Z2.s x)))) := rfl
  have e2' : (fun x : Z2 => (Z2.s x, Z2.ok x)) <$> SoundPcs5.e2 W O A =
      (fun z : Z2 => (Z1.s z.1.1, Z1.ok z.1.1 && z.1.2)) <$>
        stage (SoundPcs5.e1 W O A) (fun x => optV (O.V 24) (SoundPcs.gate (Z1.ok x) (inσ5 (Z1.s x)))) := rfl
  rw [e3, h3, e2', h2, h1]
  simp only [verS5, bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]

/-! ## The bound -/

/-- The protocol state after the chain, and the three gated openings, on a proof and a log. -/
def contD5 (po : RootProof5 E × Rest) (tA : Transcript) : OracleComp KeccakCalls (S05 × Bool) :=
  chainWith5 W hash256 po.1 >>= fun ch =>
    (fun ok => ((⟨po.1, po.2, tA, ch⟩ : S05), ok)) <$> verS5 O ⟨po.1, po.2, tA, ch⟩

/-- The proof the verifier reads: the adversary's, with the setup's commitment. -/
def setc5 (c : Bytes32 × E) (po : RootProof5 E × Rest) : RootProof5 E × Rest :=
  ({ po.1 with ir := c.1, io := c.2 }, po.2)

theorem DA5_bind {γ : Type} (A : OracleComp KeccakCalls (RootProof5 E × Rest))
    (k : S05 → OracleComp KeccakCalls γ) :
    DA5 W A >>= k = loggedKC A >>= fun pt =>
      chainWith5 W hash256 pt.1.1 >>= fun ch => k ⟨pt.1.1, pt.1.2, pt.2, ch⟩ := by
  simp only [DA5, bind_assoc, pure_bind]

variable {σ₀ α : Type}

/-- **The two-oracle game is bounded by v5z's deployed run**: for a setup `S` whose output `setupPcs q₀` reads
(`hS`), an adversary `A'` whose output `conv0` converts, an event `Bk` on the protocol state and the verdict, and a
verifier `V` whose event from any cache is at most as likely as `Bk` after the chain and the openings on the
converted proof with the setup's commitment, any transcript of that cache as the adversary's log (`hcmp`). -/
theorem le_dExp5 (Bk : S05 × Bool → Prop) (S : OracleComp KeccakCalls σ₀) (φ : σ₀ → Bytes32 × E)
    (q₀ : Column 24) (hS : setupPcs q₀ = φ <$> S) (conv0 : α → RootProof5 E × Rest)
    (A' : OracleComp KeccakCalls α) (V : σ₀ → α → OracleComp KeccakCalls Bool)
    (Ev : σ₀ → α → Bool → Transcript → Prop)
    (hcmp : ∀ x a (c : KeccakCalls.QueryCache) (tA : Transcript), Consistent tA c →
      Pr{let v ← (simulateQ randomOracle (V x a)).run' c}[Ev x a v tA] ≤
        Pr{let z ← (simulateQ randomOracle (contD5 W O (setc5 (φ x) (conv0 a)) tA)).run' c}[Bk z]) :
    Pr{let y ← (simulateQ randomOracle (S >>= fun x => (x, ·) <$> A')).run ∅ >>= PcsKS.gLG V}[
        PcsKS.BreaksCG Ev y] ≤
      Pr{let z ← (simulateQ randomOracle
          (dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅}[Bk (projD5 z)] := by
  set X := S >>= fun x => (x, ·) <$> A' with hX
  have hA : withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A') =
      (fun p : σ₀ × α => setc5 (φ p.1) (conv0 p.2)) <$> X := by
    rw [withSetup5, hS, hX, bind_map_left, map_bind]
    refine bind_congr fun x => ?_
    simp only [Functor.map_map]
    rfl
  have hR : Pr{let z ← (simulateQ randomOracle
      (dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅}[Bk (projD5 z)] =
      Pr{let z ← (simulateQ randomOracle (loggedKC X)).run ∅ >>= fun q =>
        (simulateQ randomOracle (contD5 W O (setc5 (φ q.1.1.1) (conv0 q.1.1.2)) q.1.2)).run' q.2}[Bk z] := by
    have e1 : Pr{let z ← (simulateQ randomOracle
        (dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅}[Bk (projD5 z)] =
        Pr{let z ← (simulateQ randomOracle (projD5 <$>
          dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅}[Bk z] := by
      have h : (simulateQ randomOracle (projD5 <$>
          dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅ =
          projD5 <$> (simulateQ randomOracle
            (dExp5 W O (withSetup5 (setupPcs q₀) (fun _ => conv0 <$> A')))).run' ∅ := by
        rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map,
          Functor.map_map]
      rw [h, prEvent_map]
    rw [e1, map_dExp5, DA5_bind, hA, Soundness.loggedKC_map, bind_map_left, simulateQ_bind,
      StateT.run'_eq, StateT.run_bind, map_bind]
    simp only [StateT.run'_eq]
    rfl
  have hL : (simulateQ randomOracle X).run ∅ >>= PcsKS.gLG V =
      (simulateQ randomOracle (loggedKC X)).run ∅ >>= fun q => PcsKS.gLG V (q.1.1, q.2) := by
    rw [← map_run_loggedKC X [] ∅, bind_map_left]
    rfl
  rw [hR, hL]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun q hq => ?_
  have hcons : Consistent q.1.2 q.2 := consistent_run_loggedKC X [] ∅ consistent_nil q hq
  rw [PcsKS.gLG, prEvent_map]
  exact (prEvent_mono _ _ _ fun v hv => hv q.1.2 hcons).trans (hcmp _ _ _ _ hcons)

end PcsKS5
