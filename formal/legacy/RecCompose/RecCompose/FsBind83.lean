-- π2v8: `FsBind7.lean` ported (the chain, setup and openings of `FsDefs8`; nothing else changes).
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md; conventions: see AGENTS.md. `Q`'s two claims on one
-- root: `formal/WhirBridge/WhirBridge/PcsBindingCoords.lean`'s `ood_binding_coords` (the out-of-domain answer binds a
-- root whose list is separated at its point, the point read off Keccak-256) in the composed game, after
-- `formal/Compose/Compose/GOps.lean`'s `prEvent_doomFG_le_union` (the event at the run's end read off the cache,
-- `expLG_replayF`).
import RecCompose.FsOps83

/-!
# π2v8's openings: the composition's, charged (`Q`'s one claim needs no binding)

**Changes from `FsBind.lean`.** π2v8 has one claim on `Q`, so `qOp` is `qIdOp.gop` and the composition's openings run
the six single openings (π1's three, `W`, the setup, `Q`) with the first four's verdicts and-ed (`mergeB`): the
doom of the composition's openings is exactly `DoomH 3 p2Pcs` (no `BindBadC 28` case). The bound keeps `FsBind`'s shape
with the six openings' `60900` queries (`bndU (QX + 60900) + δBind (QX + 60900)`, `δBind` a slack term, kept so that the
numbers' lemma `le_pi2BoundE` ports with the one change `71050 → 60900`); `qOodBinding` and its helpers are kept.

(The original's text follows.) π2's contract opens `Q`'s two claims (the identity's, the pushes') separately, each the EIP's PCS claim on `Q`'s
commitment `(root, ood)` (`qIdOp`, `qPushOp`), each reading `Q`'s out-of-domain point off Keccak-256
(`RecStatement.pcsOpenKO`, `pcsOpenCO`: `28` queries `oodInput 28 root j`). The chain's composition needs one candidate
of `Q`'s root satisfying both (`p2Good 1`): it opens them as one (`qOp`, whose claims are the two on one stack). Its
doom is π2's four single openings' (charged once, `prEvent_doomH_le`, after π1's three declared claims, whose queries
count: each opening's PCS claim's two claims, the point read off the final cache), or **`Q`'s root's list is not
separated at its out-of-domain point** (`WhirBridge.Pcs.BindBadC 28`): two single openings that accept and are not
doomed have candidates with the same answer `ood` at `z`, the point read off the final cache (all of whose coordinates
the accepting openings asked: `PcsOp.present`), one candidate when the list is separated there. π1's three declared
claims are opened with `W`'s as one (`wOpM`, whose claim is `W`'s): its doom is `W`'s.

* `expLG_p2Ops`: the run with `wOpM`, `qOp` is the run with the seven single openings (`p2Ops7`), verdicts and-ed
  (`mergeB`);
* `doomFG_p2Ops_cases`: its doom is π2's four's (`DoomH 3 p2Pcs`) or `BindBadC 28` at the final cache;
* **`qOodBinding`**: `BindBadC 28` at the end of a computation of `QA` queries has probability at most
  `δBind QA = QA · δc 28 + QA (QA + 1) / 2^256` (`WhirBridge.Pcs.ood_binding_coords`; `δc 28 = C(L_Q, 2) / 2^192 ≤
  2^-160`, `L_Q = 3564`), the point being read off the permutation the model idealizes;
* **`prEvent_doomFG_p2Ops_le`**: at most `bndU (QX + 71050) + δBind (QX + 71050)` for a run before the openings of
  `QX` queries (seven openings of `10150` queries).
-/

set_option linter.unusedSectionVars false

namespace RecCompose.V83

open RecCompose

open RecStatement Compose QuotientRpm LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd WhirBridge
open OracleSpec OracleComp
open scoped ENNReal

attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState

/-! ## The binding -/

/-- **The binding's bound** (`WhirBridge.Pcs.ood_binding_coords` at `28` variables). -/
noncomputable def δBind (QA : ℕ) : ℝ≥0∞ :=
  (QA : ℝ≥0∞) * Pcs.δc 28 + ((QA * (QA + 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256

/-- **The out-of-domain answer binds a commitment of `28` variables**, the point read off Keccak-256: a computation of
at most `QA` queries of Keccak-256 and Keccak-f[1600] ends with a root all of whose `28` out-of-domain coordinates it
asked and whose list (read off the final Keccak-256 answers) is not separated at the point they give with
probability at most `δBind QA`. -/
theorem qOodBinding {α : Type} (A : OracleComp KeccakCalls α) (QA : ℕ) (hA : IsTotalQueryBound A QA) :
    Pr{let z ← (simulateQ randomOracle A).run ∅}[Pcs.BindBadC 28 z.2] ≤ δBind QA :=
  Pcs.ood_binding_coords (Pcs.admissible_v1 28 (by decide) (by decide)) A QA hA

/-- `δc 28 ≤ 2^-160`. -/
theorem δc_28_le : Pcs.δc 28 ≤ (2 : ℝ≥0∞)⁻¹ ^ 160 := Pcs.δc_le (by decide) (by decide)

/-! ## The run with `Q`'s three as one -/

/-- The run's outcome with `Q`'s three verdicts and-ed. -/
def remapO (z : OutK P2Pf E (List Bool) × Transcript) : OutK P2Pf E (List Bool) × Transcript :=
  (((z.1.1.1, (z.1.1.2.1, mergeB z.1.1.2.2)), z.1.2), z.2)

/-- **The run with `wOpM` and the setup's and `Q`'s is the run with the six single openings**, verdicts merged. -/
theorem expLG_p2Ops (X : OracleComp KeccakCalls (PreK P2Pf E)) :
    expLG p2View X p2Ops = remapO <$> expLG p2View X p2OpsAll := by
  unfold expLG
  have e : (X >>= fun x => opsOut x <$> gopsRun p2View p2Ops x.1 x.2.1) =
      (fun o : OutK P2Pf E (List Bool) => ((o.1.1, (o.1.2.1, mergeB o.1.2.2)), o.2)) <$>
        (X >>= fun x => opsOut x <$> gopsRun p2View p2OpsAll x.1 x.2.1) := by
    simp only [gopsRun_p2Ops, map_bind, Functor.map_map]
    rfl
  rw [e, simulateQ_map, StateT.run_map]
  rfl

/-- The root `Q`'s openings read. -/
noncomputable def qRoot (π : P2Pf) : Digest := ofB (GOp.root p2View qIdOp.gop π)

/-- **An accepting opening at `W`'s or `Q`'s size asked its root's out-of-domain point**: a run that returns `true` from the
cache `c` without changing it finds every coordinate's input in `c`. -/
theorem PcsOp.present (o : PcsOp) (hs : RecStatement.oodRead o.n = true) (π : P2Pf) (ch : List (List E))
    (c : KeccakCalls.QueryCache) (h : (simulateQ randomOracle (GOp.run p2View o.gop π ch)).run c = pure (true, c)) :
    ∀ j < o.n, c (.inl (Pcs.oodInput o.n (ofB (o.rootB π)) j)) ≠ none := by
  have hmem : ((true, c) : Bool × KeccakCalls.QueryCache) ∈
      support ((simulateQ randomOracle (GOp.run p2View o.gop π ch)).run c) := by
    rw [h]
    simp
  unfold GOp.run at hmem
  rw [PcsOp.root_gop] at hmem
  change (true, c) ∈ support ((simulateQ randomOracle (o.ver (ofB (o.rootB π)) π ch)).run c) at hmem
  unfold PcsOp.ver at hmem
  rcases hc : o.cl π ch with _ | ⟨ood, pt, v⟩
  · rw [hc] at hmem
    simp at hmem
  · rw [hc] at hmem
    dsimp only at hmem
    rw [ite_eq_left hs] at hmem
    unfold pcsOpenCO at hmem
    by_cases hl : pt.length = o.n
    · rw [dite_eq_left hl] at hmem
      exact Pcs.UnionO.verifierO_present_of Pcs.UnionO.grows_randomOracle _ c (true, c) hmem rfl
    · rw [dite_eq_right hl] at hmem
      simp at hmem

/-- With every coordinate asked, the point read off the answers is `zOfH`. -/
theorem oodPointOf_eq_zOfH (H : Bytes → Option Digest) (n : ℕ) (r : Digest)
    (h : ∀ j < n, H (Pcs.oodInput n r j) ≠ none) : Pcs.oodPointOf H n r = some (zOfH H n r) := by
  have hs : ∀ j : Fin n, (H (Pcs.oodInput n r j)).isSome := fun j => Option.isSome_iff_ne_none.mpr (h j j.isLt)
  unfold Pcs.oodPointOf
  rw [dite_eq_left hs, Option.some.injEq]
  unfold zOfH
  refine congrArg Vector.ofFn (funext fun j => ?_)
  rw [Option.get_eq_getD (fallback := default)]
  rfl

/-- A `Q` opening not doomed has a candidate of `Q`'s root on which its two claims hold, the point read off `H`. -/
theorem cand_of_not_doomedH (o : PcsOp) (π : P2Pf) (ch : List (List E)) (H : Bytes → Option Digest)
    (h : ¬ o.DoomedH π ch H) :
    ∃ q ∈ Candidates o.n logInvRate (code₀ o.n logInvRate).thr
        (Rom.extract H (ofB (o.rootB π)) (rootHeight o.n logInvRate) (2 ^ laneFold)),
      ∃ ood pt v, o.cl π ch = some (ood, pt, v) ∧ pt.length = o.n ∧
        Pcs.colEval q (ptAt o.n H (ofB (o.rootB π))).toList = ood ∧ Pcs.colEval q pt = v := by
  unfold PcsOp.DoomedH at h
  push Not at h
  exact h

/-- **`wOpM`'s, the setup's and `Q`'s doom is π2v8's three's**, at the end of the run with the six single
openings (the outcome `p.1`, the final cache `p.2`). -/
theorem doomFG_p2Ops_cases (X : OracleComp KeccakCalls (PreK P2Pf E))
    (p : (OutK P2Pf E (List Bool) × Transcript) × KeccakCalls.QueryCache)
    (hp : p ∈ support ((simulateQ randomOracle (expLG p2View X p2OpsAll)).run ∅))
    (hd : DoomFG p2View p2Ops (remapO p.1)) :
    DoomH 3 p2Pcs p.1 (fun x ↦ p.2 (.inl x)) := by
  classical
  obtain ⟨hcons, hrep⟩ := expLG_replayF p2View X p2OpsAll p hp
  have hc : (fun x ↦ p.2 (.inl x)) = fun x ↦ cacheOfTr p.1.2 (.inl x) :=
    funext fun x ↦ (hcons x).trans (cacheOfTr_inl _ _).symm
  obtain ⟨k, hk, hacc, hdoom⟩ := hd
  have hdoom' : GDoomed p2View p2Ops[k] p.1.1.1.1 p.1.1.1.2.1 p.2 := by
    have h' : GDoomed p2View p2Ops[k] p.1.1.1.1 p.1.1.1.2.1 (cacheOfTr p.1.2) := hdoom
    unfold GDoomed at h' ⊢
    rw [hc]
    exact h'
  have hk3 : k < 3 := by simpa [p2Ops] using hk
  set bs := p.1.1.1.2.2 with hbs
  have hacc' : (mergeB bs).getD k false = true := hacc
  interval_cases k
  · have hacc0 : (bs.getD 0 false && (bs.getD 1 false && (bs.getD 2 false && bs.getD 3 false))) = true := hacc'
    simp only [Bool.and_eq_true] at hacc0
    exact ⟨0, by simp [p2Pcs], hacc0.2.2.2, PcsOp.doomedH_of_gDoomed wPcs _ _ _ hdoom'⟩
  · exact ⟨1, by simp [p2Pcs], hacc', PcsOp.doomedH_of_gDoomed sPcs _ _ _ hdoom'⟩
  · exact ⟨2, by simp [p2Pcs], hacc', PcsOp.doomedH_of_gDoomed qIdOp _ _ _ hdoom'⟩

/-! ## The doom, charged -/

/-- The six openings' query counts. -/
theorem sumQO_p2OpsAll : (p2OpsAll.map fun o => o.QO).sum = 60900 := by
  simp [p2OpsAll, p2Pcs, PcsOp.gop, declOp]

/-- **The composition's openings' doom, charged**: π2v8's three single openings once, after π1's three
(`prEvent_doomH_le`), as `bndU (QX + 60900)` (plus `δBind`'s slack, which π2v8 does not need). -/
theorem prEvent_doomFG_p2Ops_le (X : OracleComp KeccakCalls (PreK P2Pf E)) (QX : ℕ)
    (hX : IsTotalQueryBound X QX) :
    Pr{let z ← (simulateQ randomOracle (expLG p2View X p2Ops)).run' ∅}[DoomFG p2View p2Ops z] ≤
      bndU (QX + 60900) + δBind (QX + 60900) := by
  rw [expLG_p2Ops, run'_simulateQ_map, prEvent_map, StateT.run'_eq, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun p hp hd => doomFG_p2Ops_cases X p hp hd).trans
    (le_self_add.trans' ?_)
  have h := prEvent_doomH_le [declOp 0, declOp 1, declOp 2] p2Pcs X QX hX
  change _ ≤ bndU (QX + (p2OpsAll.map fun o => o.QO).sum) at h
  rwa [sumQO_p2OpsAll] at h

end RecCompose.V83

/-- info: 'RecCompose.V83.qOodBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.V83.qOodBinding

/-- info: 'RecCompose.V83.prEvent_doomFG_p2Ops_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.V83.prEvent_doomFG_p2Ops_le
