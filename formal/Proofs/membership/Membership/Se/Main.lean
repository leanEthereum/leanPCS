-- New here: simulation-extractability's experiment against knowledge soundness's in the simulator's world.
module

public import Membership.Se.Reduction

/-!
# The two experiments coupled

The simulation-extractability experiment and knowledge soundness's in the simulator's world with the reduction
(`reduction`), run side by side: the same setup; then the adversary's queries, the reduction's copy of the
simulator's state the first experiment's own, the second experiment's simulator's state its public part (`Inv`),
coupled query by query (`PcsUse.Pr_interp_le`); then the frame check, coupled until a call reads what a proof
programmed, which the first experiment's win excludes. The recorded calls differ by coins and the setup's calls asked
again, which the extractor ignores (**`se_le_ideal`**).
-/

@[expose] public section

set_option warningAsError false -- WIP

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose
open Spec.Membership (Statement Proof)
open Security.Membership (SeQuery SeAdversary SeState SeOutcome Simulable seModel seAnswer seExperiment
  BreaksSimExtractability BreaksKnowledgeSoundness)
open Security.Frame (recorded)
open Rpm.Free (AllLeaves AllQueries)

/-! ## Paths -/

theorem allLeaves_true {Q : Type} {A : Q → Type} {α : Type} :
    ∀ c : Rpm.Free Q A α, c.AllLeaves fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => fun r ↦ allLeaves_true (k r)

theorem allLeaves_and {Q : Type} {A : Q → Type} {α : Type} {P P' : α → Prop} :
    ∀ {c : Rpm.Free Q A α}, c.AllLeaves P → c.AllLeaves P' → c.AllLeaves fun a ↦ P a ∧ P' a
  | .pure _, h, h' => ⟨h, h'⟩
  | .query _ k, h, h' => fun r ↦ allLeaves_and (c := k r) (h r) (h' r)

/-- What every path of coins ends in, every path of their record ends in. -/
theorem allLeaves_coinLog_fst {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Coins α}, c.AllLeaves P → (PcsUse.coinLog c).AllLeaves fun z ↦ P z.1
  | .pure _, h => h
  | .query _ k, h => fun r ↦ Rpm.Free.allLeaves_map (allLeaves_coinLog_fst (c := k r) (h r))

theorem allLeaves_coin {n : Nat} {P : Fin (n + 1) → Prop} (h : ∀ r, P r) : (Rpm.coin n).AllLeaves P := h

/-! ## The two experiments' answers -/

/-- A call from the proofs, in the experiment's state, is one by `FromProofs`. -/
theorem fromProofs_perm (s : SeState simulator) (q : Rpm.PermutationQuery) :
    s.fromProofs (.permutation q) = true ↔ FromProofs s.proofs s.sim q := by
  simp [SeState.fromProofs, FromProofs, List.any_eq_true]

theorem rFromProofs (b : RState) (q : Rpm.PermutationQuery) :
    b.fromProofs q = true ↔ FromProofs b.proofs b.world q := by
  simp [RState.fromProofs, FromProofs, List.any_eq_true]

theorem handle_coin (n : Nat) (w : MemWorld) :
    (simulator.handle (.coin n)).run w = (fun r ↦ (r, w)) <$> Rpm.coin n := rfl

theorem handle_perm (q : Rpm.PermutationQuery) (w : MemWorld) :
    (simulator.handle (.permutation q)).run w =
      (fun a ↦ (LeanPcs.state320Equiv.symm a, stepW w (toLanes q) a)) <$>
        Rpm.Coins.ofProbComp (drawW w (toLanes q)) :=
  answer_eq fakeProof w q

theorem seModel_coin (n : Nat) (s : SeState simulator) :
    (seModel simulator (.coin n)).run s = (fun r ↦ (r, { s with log := s.log ++ [⟨.coin n, r⟩] })) <$> Rpm.coin n :=
  rfl

theorem seModel_from {q : Rpm.PermutationQuery} {s : SeState simulator} (h : s.fromProofs (.permutation q) = true) :
    (seModel simulator (.permutation q)).run s =
      (fun r ↦ (r.1, { s with sim := r.2, touched := true })) <$> simulator.answer s.sim q := by
  show (fun r ↦ (r.1, if s.fromProofs (.permutation q) then { s with sim := r.2, touched := true }
    else { s with sim := r.2, log := s.log ++ [⟨.permutation q, r.1⟩] })) <$> simulator.answer s.sim q = _
  simp only [h, ↓reduceIte]

theorem seModel_pub {q : Rpm.PermutationQuery} {s : SeState simulator} (h : s.fromProofs (.permutation q) = false) :
    (seModel simulator (.permutation q)).run s =
      (fun r ↦ (r.1, { s with sim := r.2, log := s.log ++ [⟨.permutation q, r.1⟩] })) <$>
        simulator.answer s.sim q := by
  show (fun r ↦ (r.1, if s.fromProofs (.permutation q) then { s with sim := r.2, touched := true }
    else { s with sim := r.2, log := s.log ++ [⟨.permutation q, r.1⟩] })) <$> simulator.answer s.sim q = _
  simp only [h, Bool.false_eq_true, ↓reduceIte]

open Classical in
theorem seAnswer_sim {st : Statement} (h : Simulable st) (s : SeState simulator) :
    (seAnswer simulator (.simulate st)).run s =
      (fun r ↦ (r.1, { s with sim := r.2, proofs := s.proofs ++ [(s.sim, r.2)] })) <$> simulator.prove s.sim st := by
  simp only [seAnswer, h, ↓reduceIte]
  rfl

open Classical in
theorem seAnswer_not_sim {st : Statement} (h : ¬ Simulable st) (s : SeState simulator) :
    (seAnswer simulator (.simulate st)).run s = pure (none, s) := by
  simp only [seAnswer, h, ↓reduceIte]
  rfl

/-- The reduction's answers, recorded, then run in the simulator's world. -/
noncomputable abbrev ksAnswer := PcsUse.composeAnswer rAnswer simulator.handle

theorem ksAnswer_coin (n : Nat) (t : RState × Rpm.Log × MemWorld) :
    (ksAnswer (.model (.coin n))).run t = (fun r ↦ (r, (t.1, t.2.1 ++ [⟨.coin n, r⟩], t.2.2))) <$> Rpm.coin n := by
  have e : (rAnswer (.model (.coin n))).run t.1 =
      (fun r ↦ (r, t.1)) <$> (Rpm.Free.ask (Rpm.Query.coin n) : Rpm.Comp (Fin (n + 1))) := rfl
  show (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((rAnswer _).run t.1).interp Rpm.recordQuery).run t.2.1).interp simulator.handle).run t.2.2 = _
  rw [e]
  simp only [Rpm.Free.interp_map, StateT.run_map, Rpm.Free.interp_ask, PcsUse.run_recordQuery, Functor.map_map]
  rfl

theorem ksAnswer_from {q : Rpm.PermutationQuery} {t : RState × Rpm.Log × MemWorld} (h : t.1.fromProofs q = true) :
    (ksAnswer (.model (.permutation q))).run t =
      (fun z ↦ (z.1.1, ({ t.1 with world := z.1.2 }, t.2.1 ++ z.2, t.2.2))) <$>
        PcsUse.coinLog (simulator.answer t.1.world q) := by
  have e : (rAnswer (.model (.permutation q))).run t.1 =
      (fun r ↦ (r.1, { t.1 with world := r.2 })) <$> Rpm.liftCoins (simulator.answer t.1.world q) := by
    show (if t.1.fromProofs q then _ else _) = _
    rw [if_pos h]
  show (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((rAnswer _).run t.1).interp Rpm.recordQuery).run t.2.1).interp simulator.handle).run t.2.2 = _
  rw [e]
  simp only [Rpm.Free.interp_map, StateT.run_map, PcsUse.run_liftCoins_recorded simulator.handle (fun n s ↦ rfl),
    Functor.map_map]

theorem ksAnswer_pub {q : Rpm.PermutationQuery} {t : RState × Rpm.Log × MemWorld} (h : t.1.fromProofs q = false) :
    (ksAnswer (.model (.permutation q))).run t =
      (fun r ↦ (r.1, ({ t.1 with world := stepW t.1.world (toLanes q) (LeanPcs.state320Equiv r.1) },
        t.2.1 ++ [⟨.permutation q, r.1⟩], r.2))) <$> simulator.answer t.2.2 q := by
  have e : (rAnswer (.model (.permutation q))).run t.1 =
      (fun a ↦ (a, { t.1 with world := stepW t.1.world (toLanes q) (LeanPcs.state320Equiv a) })) <$>
        (Rpm.Free.ask (Rpm.Query.permutation q) : Rpm.Comp LeanVM.Semantics.KeccakState) := by
    show (if t.1.fromProofs q then _ else _) = _
    rw [if_neg (by simp [h])]
  show (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((rAnswer _).run t.1).interp Rpm.recordQuery).run t.2.1).interp simulator.handle).run t.2.2 = _
  rw [e]
  simp only [Rpm.Free.interp_map, StateT.run_map, Rpm.Free.interp_ask]
  erw [PcsUse.run_recordQuery]
  simp only [Rpm.Free.interp_map, StateT.run_map, Rpm.Free.interp_ask, Functor.map_map]
  rfl

open Classical in
theorem ksAnswer_sim {st : Statement} (h : Simulable st) (t : RState × Rpm.Log × MemWorld) :
    (ksAnswer (.simulate st)).run t =
      (fun z ↦ (z.1.1, (⟨z.1.2, t.1.proofs ++ [(t.1.world, z.1.2)]⟩, t.2.1 ++ z.2, t.2.2))) <$>
        PcsUse.coinLog (simulator.prove t.1.world st) := by
  have e : (rAnswer (.simulate st)).run t.1 =
      (fun r ↦ (r.1, ⟨r.2, t.1.proofs ++ [(t.1.world, r.2)]⟩)) <$> Rpm.liftCoins (simulator.prove t.1.world st) := by
    show (if Simulable st then _ else _) = _
    rw [if_pos h]
  show (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((rAnswer _).run t.1).interp Rpm.recordQuery).run t.2.1).interp simulator.handle).run t.2.2 = _
  rw [e]
  simp only [Rpm.Free.interp_map, StateT.run_map, PcsUse.run_liftCoins_recorded simulator.handle (fun n s ↦ rfl),
    Functor.map_map]

open Classical in
theorem ksAnswer_not_sim {st : Statement} (h : ¬ Simulable st) (t : RState × Rpm.Log × MemWorld) :
    (ksAnswer (.simulate st)).run t = pure (none, t) := by
  have e : (rAnswer (.simulate st)).run t.1 = pure (none, t.1) := by
    show (if Simulable st then _ else _) = _
    rw [if_neg h]
  show (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((rAnswer _).run t.1).interp Rpm.recordQuery).run t.2.1).interp simulator.handle).run t.2.2 = _
  rw [e]
  rfl

/-! ## The adversary's queries coupled -/

/-- **The two experiments' states related** while the adversary runs: the reduction's proofs the experiment's, its
copy the experiment's state when `full` (no proof otherwise), the knowledge-soundness simulator's state the public
part of it (`Inv`), and the calls recorded the same but for coins, after `L0` and `L1`. -/
def RelA (full : Bool) (L0 L1 : Rpm.Log) (s : SeState simulator) (t : RState × Rpm.Log × MemWorld) : Prop :=
  t.1.proofs = s.proofs ∧ (full = true → t.1.world = s.sim) ∧ (full = false → s.proofs = []) ∧
    Inv s.proofs s.sim t.2.2 ∧
    ∃ X₁ X₂, s.log = L0 ++ X₁ ∧ t.2.1 = L1 ++ X₂ ∧ LeanPcs.commitQueries X₁ = LeanPcs.commitQueries X₂

theorem commitQueries_coin (L : Rpm.Log) (n : Nat) (r : Fin (n + 1)) :
    LeanPcs.commitQueries (L ++ [⟨.coin n, r⟩]) = LeanPcs.commitQueries L := by
  simp [LeanPcs.commitQueries]

theorem commitQueries_app (L L' : Rpm.Log) :
    LeanPcs.commitQueries (L ++ L') = LeanPcs.commitQueries L ++ LeanPcs.commitQueries L' := by
  simp [LeanPcs.commitQueries]

/-- The experiment's state after a call from no proof answered `a` (on lanes). -/
abbrev sePub (s : SeState simulator) (q : Rpm.PermutationQuery) (a : Common.KState320) : SeState simulator :=
  { s with sim := stepW s.sim (toLanes q) a, log := s.log ++ [⟨.permutation q, LeanPcs.state320Equiv.symm a⟩] }

/-- **Each query of the adversary is answered alike** in the two experiments. -/
theorem coupled_step (full : Bool) (L0 L1 : Rpm.Log) (q : SeQuery) (hq : SeGood full q)
    (s : SeState simulator) (t : RState × Rpm.Log × MemWorld) (h : RelA full L0 L1 s t) :
    PcsUse.Coupled (RelA full L0 L1) (fun _ ↦ False) ((seAnswer simulator q).run s) ((ksAnswer q).run t) := by
  obtain ⟨hp, hw, hn, hinv, X₁, X₂, h₁, h₂, hX⟩ := h
  refine Or.inl ?_
  rcases q with (n | q) | st
  · refine ⟨Fin (n + 1), Rpm.coin n, id, fun r ↦ { s with log := s.log ++ [⟨Rpm.Query.coin n, r⟩] },
      fun r ↦ (t.1, t.2.1 ++ ([⟨Rpm.Query.coin n, r⟩] : Rpm.Log), t.2.2), seModel_coin n s, ksAnswer_coin n t,
      allLeaves_coin fun r ↦ ?_⟩
    exact ⟨hp, hw, hn, hinv, X₁ ++ [⟨Rpm.Query.coin n, r⟩], X₂ ++ [⟨Rpm.Query.coin n, r⟩],
      by simp only [h₁, List.append_assoc],
      by simp only [h₂, List.append_assoc], by rw [commitQueries_coin, commitQueries_coin, hX]⟩
  · by_cases hf : s.fromProofs (.permutation q) = true
    · have hF : FromProofs s.proofs s.sim q := (fromProofs_perm s q).1 hf
      have hfull : full = true := by
        cases full
        · obtain ⟨p, hp', -⟩ := hF
          rw [hn rfl] at hp'
          exact absurd hp' List.not_mem_nil
        · rfl
      have hw' := hw hfull
      have hb : t.1.fromProofs q = true := (rFromProofs t.1 q).2 (by rw [hp, hw']; exact hF)
      refine ⟨Common.KState320 × Rpm.Log, PcsUse.coinLog (Rpm.Coins.ofProbComp (drawW s.sim (toLanes q))),
        fun z ↦ LeanPcs.state320Equiv.symm z.1,
        fun z ↦ { s with sim := stepW s.sim (toLanes q) z.1, touched := true },
        fun z ↦ ({ t.1 with world := stepW s.sim (toLanes q) z.1 }, t.2.1 ++ z.2, t.2.2), ?_, ?_, ?_⟩
      · show (seModel simulator (.permutation q)).run s = _
        rw [seModel_from hf, answer_eq]
        conv_lhs => rw [← PcsUse.fst_coinLog (Rpm.Coins.ofProbComp (drawW s.sim (toLanes q)))]
        rw [Functor.map_map, Functor.map_map]
      · rw [ksAnswer_from hb, hw', answer_eq, PcsUse.coinLog_map, Functor.map_map]
      · refine Rpm.Free.AllLeaves.mono (fun z hz ↦ ?_) (PcsUse.allLeaves_coinLog _)
        exact ⟨hp, fun _ ↦ rfl, fun hf' ↦ absurd (hfull.symm.trans hf') (by simp), inv_private hinv hF z.1, X₁,
          X₂ ++ z.2, h₁, by simp only [h₂, List.append_assoc], by rw [commitQueries_app, hz, List.append_nil, hX]⟩
    · have hf' : s.fromProofs (.permutation q) = false := by simpa using hf
      have hF : ¬ FromProofs s.proofs s.sim q := fun h' ↦ hf ((fromProofs_perm s q).2 h')
      have hb : t.1.fromProofs q = false := by
        cases full
        · have h0 := hn rfl
          simp [RState.fromProofs, hp, h0]
        · have hw' := hw rfl
          by_contra hc
          exact hF (by rw [← hp, ← hw']; exact (rFromProofs t.1 q).1 (by simpa using hc))
      refine ⟨Common.KState320, Rpm.Coins.ofProbComp (drawW t.2.2 (toLanes q)), LeanPcs.state320Equiv.symm,
        fun a ↦ sePub s q a,
        fun a ↦ ({ t.1 with world := stepW t.1.world (toLanes q) a },
          t.2.1 ++ [⟨.permutation q, LeanPcs.state320Equiv.symm a⟩], stepW t.2.2 (toLanes q) a), ?_, ?_, ?_⟩
      · show (seModel simulator (.permutation q)).run s = _
        rw [seModel_pub hf', answer_eq, drawW_congr (agree_of_inv hinv hF), Functor.map_map]
      · rw [ksAnswer_pub hb, answer_eq, Functor.map_map]
        simp only [Equiv.apply_symm_apply]
      · refine (allLeaves_true _).mono fun a _ ↦ ?_
        refine ⟨hp, fun hfull ↦ by simp only [hw hfull], hn, inv_forwarded hinv hF a,
          X₁ ++ [⟨Rpm.Query.permutation q, LeanPcs.state320Equiv.symm a⟩],
          X₂ ++ [⟨Rpm.Query.permutation q, LeanPcs.state320Equiv.symm a⟩],
          by simp only [h₁, List.append_assoc], by simp only [h₂, List.append_assoc], by rw [commitQueries_app, commitQueries_app, hX]⟩
  · have hfull : full = true := hq
    have hw' := hw hfull
    by_cases hS : Simulable st
    · refine ⟨(Option Proof × MemWorld) × Rpm.Log, PcsUse.coinLog (simulator.prove s.sim st), fun z ↦ z.1.1,
        fun z ↦ { s with sim := z.1.2, proofs := s.proofs ++ [(s.sim, z.1.2)] },
        fun z ↦ (⟨z.1.2, t.1.proofs ++ [(t.1.world, z.1.2)]⟩, t.2.1 ++ z.2, t.2.2), ?_, ?_, ?_⟩
      · rw [seAnswer_sim hS]
        conv_lhs => rw [← PcsUse.fst_coinLog (simulator.prove s.sim st)]
        rw [Functor.map_map]
      · rw [ksAnswer_sim hS, hw']
      · refine (allLeaves_and (allLeaves_coinLog_fst (allLeaves_prove fakeProof s.sim st))
          (PcsUse.allLeaves_coinLog _)).mono fun z hz ↦ ?_
        exact ⟨by simp only [hp, hw'], fun _ ↦ rfl, fun hf ↦ absurd (hfull.symm.trans hf) (by simp),
          inv_proof hinv hz.1, X₁, X₂ ++ z.2, h₁, by simp only [h₂, List.append_assoc],
          by rw [commitQueries_app, hz.2, List.append_nil, hX]⟩
    · exact ⟨Unit, pure (), fun _ ↦ none, fun _ ↦ s, fun _ ↦ t, seAnswer_not_sim hS s, ksAnswer_not_sim hS t,
        ⟨hp, hw, hn, hinv, X₁, X₂, h₁, h₂, hX⟩⟩

/-! ## The frame check coupled -/

/-- **The two experiments' states related** while the frame is checked: no call of the check from a proof yet, and
the knowledge-soundness simulator's state the public part of the experiment's. -/
def RelC (s : SeState simulator) (T : MemWorld) : Prop := s.touched = false ∧ Inv s.proofs s.sim T

/-- **Each call of the check is answered alike**, or is from a proof. -/
theorem coupled_check (q : Rpm.Query) (s : SeState simulator) (T : MemWorld) (h : RelC s T) :
    PcsUse.Coupled RelC (fun s ↦ s.touched = true) ((seModel simulator q).run s) ((simulator.handle q).run T) := by
  obtain ⟨ht, hinv⟩ := h
  rcases q with n | q
  · exact Or.inl ⟨Fin (n + 1), Rpm.coin n, id, fun r ↦ { s with log := s.log ++ [⟨Rpm.Query.coin n, r⟩] }, fun _ ↦ T,
      seModel_coin n s, handle_coin n T, allLeaves_coin fun _ ↦ ⟨ht, hinv⟩⟩
  · by_cases hf : s.fromProofs (.permutation q) = true
    · refine Or.inr ?_
      rw [seModel_from hf]
      exact Rpm.Free.allLeaves_map ((allLeaves_true _).mono fun _ _ ↦ rfl)
    · have hf' : s.fromProofs (.permutation q) = false := by simpa using hf
      have hF : ¬ FromProofs s.proofs s.sim q := fun h' ↦ hf ((fromProofs_perm s q).2 h')
      refine Or.inl ⟨Common.KState320, Rpm.Coins.ofProbComp (drawW T (toLanes q)), LeanPcs.state320Equiv.symm,
        fun a ↦ sePub s q a, fun a ↦ stepW T (toLanes q) a, ?_, handle_perm q T,
        (allLeaves_true _).mono fun a _ ↦ ⟨ht, inv_forwarded hinv hF a⟩⟩
      rw [seModel_pub hf', answer_eq, drawW_congr (agree_of_inv hinv hF), Functor.map_map]

/-- A call from a proof stays recorded. -/
theorem bad_check (q : Rpm.Query) (s : SeState simulator) (h : s.touched = true) :
    ((seModel simulator q).run s).AllLeaves fun r ↦ r.2.touched = true := by
  rcases q with n | q
  · rw [seModel_coin]
    exact Rpm.Free.allLeaves_map (allLeaves_coin fun _ ↦ h)
  · by_cases hf : s.fromProofs (.permutation q) = true
    · rw [seModel_from hf]
      exact Rpm.Free.allLeaves_map ((allLeaves_true _).mono fun _ _ ↦ rfl)
    · rw [seModel_pub (by simpa using hf)]
      exact Rpm.Free.allLeaves_map ((allLeaves_true _).mono fun _ _ ↦ h)

/-- **Simulation-extractability's experiment is no likelier to be won than knowledge soundness's in the simulator's
world is broken by the reduction**, when the adversary asks for proofs only if `full`. -/
theorem se_le_ideal (adversary : SeAdversary) (full : Bool)
    (hgood : ∀ index, (adversary index).AllQueries (SeGood full)) :
    Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability Soundness.membershipExtractor) ≤
      Rpm.Pr (idealExperiment (reduction adversary full))
        (BreaksKnowledgeSoundness Soundness.membershipExtractor) := by
  sorry

end Membership.Se

end
