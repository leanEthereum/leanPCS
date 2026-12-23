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
  simp only [Rpm.Free.interp_map, StateT.run_map, Rpm.Free.interp_ask, Functor.map_map]
  rfl

theorem ksAnswer_from {q : Rpm.PermutationQuery} {t : RState × Rpm.Log × MemWorld} (h : t.1.fromProofs q = true) :
    (ksAnswer (.model (.permutation q))).run t =
      (fun z ↦ (z.1.1, ({ t.1 with world := z.1.2 }, t.2.1 ++ z.2, t.2.2))) <$>
        PcsUse.coinLog (simulator.answer t.1.world q) := by
  have e : (rAnswer (.model (.permutation q))).run t.1 =
      (fun r ↦ (r.1, { t.1 with world := r.2 })) <$> Rpm.liftCoins (simulator.answer t.1.world q) := by
    show (if t.1.fromProofs q then _ else _) = _
    rw [ite_eq_left h]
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
    rw [ite_eq_right (by simp [h])]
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
    rw [ite_eq_left h]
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
    rw [ite_eq_right h]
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

/-! ## The setup -/

theorem interp_bind' {Q : Type} {A : Q → Type} {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (answer : (q : Q) → m (A q)) (c : Rpm.Free Q A α) (f : α → Rpm.Free Q A β) :
    (c >>= f).interp answer = c.interp answer >>= fun a ↦ (f a).interp answer :=
  Rpm.Free.interp_bind answer c f

theorem seModel_nil_step (q : Rpm.Query) (W : MemWorld) (L : Rpm.Log) (b : Bool) :
    (seModel simulator q).run ⟨W, [], L, b⟩ =
      (fun r ↦ (r.1, (⟨r.2, [], L ++ [⟨q, r.1⟩], b⟩ : SeState simulator))) <$> (simulator.handle q).run W := by
  rcases q with n | q <;> rfl

/-- **Before any proof, the experiment's state is the simulator's with the calls recorded.** -/
theorem seModel_nil {α : Type} : ∀ (c : Rpm.Comp α) (W : MemWorld) (L : Rpm.Log) (b : Bool),
    (c.interp (seModel simulator)).run ⟨W, [], L, b⟩ =
      (fun z ↦ (z.1.1, (⟨z.2, [], L ++ z.1.2, b⟩ : SeState simulator))) <$>
        ((recorded c).interp simulator.handle).run W
  | .pure a, W, L, b => by
    rw [show (Rpm.Free.pure a : Rpm.Comp α) = pure a from rfl, PcsUse.recorded_pure]
    change Rpm.Free.pure _ = Rpm.Free.pure ((a, (⟨W, [], L ++ [], b⟩ : SeState simulator)))
    rw [List.append_nil]
  | .query q k, W, L, b => by
    have hq : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [hq, PcsUse.recorded_ask_bind, interp_bind', Rpm.Free.interp_ask, StateT.run_bind, seModel_nil_step,
      bind_map_left, interp_bind', Rpm.Free.interp_ask, StateT.run_bind, map_bind]
    refine bind_congr fun r ↦ ?_
    rw [Rpm.Free.interp_map, StateT.run_map, Functor.map_map, seModel_nil (k r.1)]
    simp only [List.append_assoc]

/-- The setup's record is its own log. -/
theorem recorded_setup :
    recorded Security.Membership.setup = (fun p ↦ (p, p.2)) <$> Security.Membership.setup :=
  PcsUse.recorded_recorded _

/-- **The setup's run in the simulator's world.** -/
noncomputable abbrev setupRun : Rpm.Coins ((Option LeanPcs.Commitment × Rpm.Log) × MemWorld) :=
  (Security.Membership.setup.interp simulator.handle).run MemWorld.start

theorem se_setup :
    (Security.Membership.setup.interp (seModel simulator)).run ⟨MemWorld.start, [], [], false⟩ =
      (fun z ↦ (z.1, (⟨z.2, [], z.1.2, false⟩ : SeState simulator))) <$> setupRun := by
  rw [seModel_nil, recorded_setup, Rpm.Free.interp_map, StateT.run_map, Functor.map_map]
  simp only [List.nil_append]

/-! ## The two experiments after the setup -/

/-- **Simulation-extractability's experiment after the setup**: the adversary, the calls recorded so far, the frame
check. -/
noncomputable def seRest (adversary : SeAdversary) :
    (Option LeanPcs.Commitment × Rpm.Log) × MemWorld → Rpm.Coins (SeOutcome × SeState simulator)
  | ((none, L0), W) => pure (SeOutcome.mk default false false [], ⟨W, [], L0, false⟩)
  | ((some index, L0), W) =>
    ((adversary index).interp (seAnswer simulator)).run ⟨W, [], L0, false⟩ >>= fun p ↦
      ((Security.Membership.accepts index p.1).interp (seModel simulator)).run { p.2 with touched := false } >>=
        fun r ↦ pure (SeOutcome.mk p.1 r.1 r.2.touched p.2.log, r.2)

theorem seExperiment_eq (adversary : SeAdversary) :
    seExperiment simulator adversary = Prod.fst <$> (setupRun >>= seRest adversary) := by
  unfold seExperiment
  rw [StateT.run'_eq, StateT.run_bind, se_setup, bind_map_left]
  congr 1
  refine bind_congr fun z ↦ ?_
  obtain ⟨⟨index, L0⟩, W⟩ := z
  cases index <;> rfl

/-- **Knowledge soundness's experiment after the setup**, with the adversary `B`. -/
noncomputable def ksRest (B : Security.Membership.Adversary) :
    (Option LeanPcs.Commitment × Rpm.Log) × MemWorld → Rpm.Coins (Security.Membership.Outcome × MemWorld)
  | ((none, L0), W) => pure (⟨default, L0, false⟩, W)
  | ((some index, L0), W) =>
    ((recorded (B index)).interp simulator.handle).run W >>= fun p ↦
      ((Security.Membership.accepts index p.1.1).interp simulator.handle).run p.2 >>= fun r ↦
        pure (⟨p.1.1, L0 ++ p.1.2, r.1⟩, r.2)

theorem idealExperiment_eq (B : Security.Membership.Adversary) :
    idealExperiment B = Prod.fst <$> (setupRun >>= ksRest B) := by
  unfold idealExperiment Security.Membership.knowledgeSoundnessExperiment
  rw [StateT.run'_eq]
  simp only [interp_bind', StateT.run_bind]
  congr 1
  refine bind_congr fun z ↦ ?_
  obtain ⟨⟨index, L0⟩, W⟩ := z
  cases index
  · rfl
  · simp only [interp_bind', StateT.run_bind]
    rfl

/-! ## The reduction after the setup -/

/-- **The reduction's run after the setup**, recorded and run in the simulator's world: the adversary answered by
`ksAnswer`, from the reduction's copy rebuilt from the setup's log (when `full`), the setup's calls asked again in
front of the record. -/
theorem ks_after (adversary : SeAdversary) (full : Bool) (index : LeanPcs.Commitment)
    (z : (Option LeanPcs.Commitment × Rpm.Log) × MemWorld)
    (hz : (Security.Membership.setup.interp simulator.handle).run z.2 = pure z ∧
      z.2 = replayLog MemWorld.start z.1.2 ∧ FInv z.2) :
    ((recorded (reduction adversary full index)).interp simulator.handle).run z.2 =
      (fun w ↦ ((w.1, (if full then z.1.2 else []) ++ w.2.2.1), w.2.2.2)) <$>
        ((adversary index).interp ksAnswer).run (⟨if full then z.2 else MemWorld.start, []⟩, [], z.2) := by
  have hY : ∀ b : RState, ((recorded (Prod.fst <$> ((adversary index).interp rAnswer).run b)).interp
      simulator.handle).run z.2 = (fun w ↦ ((w.1, w.2.2.1), w.2.2.2)) <$>
        ((adversary index).interp ksAnswer).run (b, [], z.2) := by
    intro b
    rw [PcsUse.recorded_map, Rpm.Free.interp_map, StateT.run_map]
    unfold recorded
    rw [PcsUse.run_interp_compose, Functor.map_map]
  cases full
  · show ((recorded (Prod.fst <$> ((adversary index).interp rAnswer).run ⟨MemWorld.start, []⟩)).interp
      simulator.handle).run z.2 = _
    rw [hY]
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · show ((recorded ((fun r ↦ replayLog MemWorld.start r.2) <$> Security.Membership.setup >>= fun world ↦
      Prod.fst <$> ((adversary index).interp rAnswer).run ⟨world, []⟩)).interp simulator.handle).run z.2 = _
    rw [PcsUse.recorded_bind, interp_bind', StateT.run_bind, PcsUse.recorded_map, recorded_setup,
      Functor.map_map, Rpm.Free.interp_map, StateT.run_map, hz.1, map_pure, pure_bind]
    simp only [← hz.2.1, ↓reduceIte]
    rw [Rpm.Free.interp_map, StateT.run_map, hY, Functor.map_map]

/-! ## The extractor's log -/

/-- The extractor reads only the calls of `π`, `π⁻¹` of a log. -/
theorem extractor_congr {l₁ l₂ : Rpm.Log} (h : LeanPcs.commitQueries l₁ = LeanPcs.commitQueries l₂)
    (st : Statement) (data : Spec.Bytes) :
    Soundness.membershipExtractor st data l₁ = Soundness.membershipExtractor st data l₂ := by
  have hp : ∀ shape c, LeanPcs.pcsExtractor shape c l₁ = LeanPcs.pcsExtractor shape c l₂ := fun shape c ↦ by
    unfold LeanPcs.pcsExtractor LeanPcs.commitEvals
    rw [h]
  simp only [Soundness.membershipExtractor, Soundness.extractor, hp]

/-- **The knowledge-soundness log extracts as the simulation-extractability one**: the setup's calls asked again
change nothing, nor do coins. -/
theorem extract_logs (full : Bool) (L0 X₁ X₂ : Rpm.Log)
    (hX : LeanPcs.commitQueries X₁ = LeanPcs.commitQueries X₂) (st : Statement) (data : Spec.Bytes) :
    Soundness.membershipExtractor st data (L0 ++ ((if full then L0 else []) ++ X₂)) =
      Soundness.membershipExtractor st data (L0 ++ X₁) := by
  have h₂ : LeanPcs.commitQueries (L0 ++ X₂) = LeanPcs.commitQueries (L0 ++ X₁) := by
    rw [commitQueries_app, commitQueries_app, hX]
  cases full
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact extractor_congr h₂ st data
  · simp only [↓reduceIte]
    rw [← List.append_assoc]
    have hins : ∀ shape c, LeanPcs.pcsExtractor shape c (L0 ++ L0 ++ X₂) = LeanPcs.pcsExtractor shape c (L0 ++ X₂) :=
      fun shape c ↦ PcsUse.pcsExtractor_insert shape c fun e he ↦ ⟨e, he, rfl⟩
    refine Eq.trans ?_ (extractor_congr h₂ st data)
    simp only [Soundness.membershipExtractor, Soundness.extractor, hins]

theorem allQueries_true {Q : Type} {A : Q → Type} {α : Type} :
    ∀ c : Rpm.Free Q A α, c.AllQueries fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => ⟨trivial, fun r ↦ allQueries_true (k r)⟩

/-- **Simulation-extractability's experiment is no likelier to be won than knowledge soundness's in the simulator's
world is broken by the reduction**, when the adversary asks for proofs only if `full`. -/
theorem se_le_ideal (adversary : SeAdversary) (full : Bool)
    (hgood : ∀ index, (adversary index).AllQueries (SeGood full)) :
    Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability Soundness.membershipExtractor) ≤
      Rpm.Pr (idealExperiment (reduction adversary full))
        (BreaksKnowledgeSoundness Soundness.membershipExtractor) := by
  classical
  rw [seExperiment_eq, idealExperiment_eq, Soundness.Pr_map, Soundness.Pr_map]
  refine PcsUse.Pr_bind_le_of_allLeaves allLeaves_setup fun z hz ↦ ?_
  obtain ⟨⟨index, L0⟩, W⟩ := z
  cases index with
  | none =>
    show Rpm.Pr (Rpm.Free.pure _) _ ≤ _
    rw [Rpm.Pr_pure, ite_eq_right (by simp [BreaksSimExtractability])]
    exact Rpm.Pr_nonneg _ _
  | some index =>
    show Rpm.Pr (((adversary index).interp (seAnswer simulator)).run ⟨W, [], L0, false⟩ >>= _) _ ≤
      Rpm.Pr (((recorded (reduction adversary full index)).interp simulator.handle).run W >>= _) _
    rw [ks_after adversary full index ((some index, L0), W) hz, bind_map_left]
    refine PcsUse.Pr_interp_le (seAnswer simulator) ksAnswer (SeGood full) (RelA full L0 []) (fun _ ↦ False)
      (fun q hq s t h ↦ coupled_step full L0 [] q hq s t h) (fun _ _ h ↦ h.elim) _ _ _ _ ?_ (fun _ _ h ↦ h.elim)
      (adversary index) (hgood index) _ _
      (Or.inl ⟨rfl, fun h ↦ by simp [h], fun _ ↦ rfl, inv_nil hz.2.2, [], [], (List.append_nil L0).symm, rfl, rfl⟩)
    intro attempt s t h
    obtain ⟨-, -, -, hinv, X₁, X₂, h₁, h₂, hX⟩ := h
    refine PcsUse.Pr_interp_le (seModel simulator) simulator.handle (fun _ ↦ True) RelC
      (fun s ↦ s.touched = true) (fun q _ s T h ↦ coupled_check q s T h) (fun q s h ↦ bad_check q s h) _ _ _ _ ?_ ?_
      (Security.Membership.accepts index attempt) (allQueries_true _) _ _ (Or.inl ⟨rfl, hinv⟩)
    · intro acc s' T' hC
      simp only [Rpm.Free.pure_def, Rpm.Pr_pure]
      by_cases hw : BreaksSimExtractability Soundness.membershipExtractor ⟨attempt, acc, s'.touched, s.log⟩
      · obtain ⟨ha, ht, hn⟩ := hw
        rw [ite_eq_left ⟨ha, ht, hn⟩, ite_eq_left]
        refine ⟨ha, fun he ↦ hn ?_⟩
        rw [h₂, List.nil_append] at he
        rw [h₁]
        unfold Security.Membership.Extracts at he ⊢
        simpa only [extract_logs full L0 X₁ X₂ hX] using he
      · rw [ite_eq_right hw]
        split_ifs <;> norm_num
    · intro acc s' hb
      simp only [Rpm.Free.pure_def, Rpm.Pr_pure]
      rw [ite_eq_right]
      rintro ⟨-, ht, -⟩
      simp_all

end Membership.Se

/-- info: 'Membership.Se.se_le_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.se_le_ideal

end
