module

public import PcsUse.Zk.Step.M1Hits
public import PcsUse.Zk.Step.M1Leaf
public import PcsUse.Zk.Step.M1Plain

/-!
# The bad event `M1` is rare

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M1Le.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

`prEvent_m1_le`: in the logged Merkle-lazy world on the honest table, `M1` has probability at most
`m1Bound (ε Q) (N Q)`, if the history of the strategy's run turns bad with probability at most
`ε Q` (`LeafBadLe ε`) and the world makes at most `N Q` queries of `H` (`HashedLe N`).
`m1_le_proved`: `M1Le`, at `m1Error`, from `LeafBadPlainLe` at `leafBadError` and `HashedLe N` for
any `N` within `hashedRoom`.

The logged world is the strategy's run over `quietBase`, the masks its secret
(`prEvent_m1_le_quiet`). There `M1` is a guess that hits a hidden leaf or a bad history
(`m1On_hits`), and each kind of guess hits with probability at most `leafProb` a guess: those made
before the masks are drawn (`leaf_le`), those of the steps
(`Common.Interactive.secret_unpredictable` with `leaf_reaches_le`) and those of the end
(`Common.Interactive.secret_unpredictable_end` with `leaf_follows_le`).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Events after a draw -/

section Prob

variable {α β : Type}

/-- An event of a continuation that implies an event of the draw is at most as likely. -/
theorem prEvent_bind_le_of_imp (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop)
    (q : β → Prop) (h : ∀ a, ∀ b ∈ support (f a), q b → p a) :
    Pr{let b ← mx >>= f}[q b] ≤ Pr{let a ← mx}[p a] :=
  prEvent_bind_le_prEvent_of_support mx f p q fun a _ hp ↦
    prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq ↦ hp (h a b hb hq)

/-- A bound on the event of every continuation by an event of another continuation plus a
constant survives a common draw. -/
theorem prEvent_bind_le_add_const (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp Prop)
    (q : β → Prop) (κ : ℝ≥0∞) (h : ∀ a, Pr{let y ← f a}[q y] ≤ Pr{let b ← g a}[b] + κ) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let b ← mx >>= g}[b] + κ := by
  rw [map_bind, prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y]
      ≤ ∑' a, (Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + Pr{let z ← mx}[z = a] * κ) :=
        tsum_le_tsum fun a ↦ (mul_le_mul' le_rfl (h a)).trans (mul_add _ _ _).le
    _ = ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + (∑' a, Pr{let z ← mx}[z = a]) * κ := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + κ :=
        add_le_add le_rfl (mul_le_of_le_one_left' (tsum_prEvent_le_one mx))

end Prob

/-! ## A guess made before the masks are drawn -/

/-- The empty history is not bad. -/
theorem not_leafBad_nil {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) :
    ¬LeafBad logInvRate data ([] : GHistory n) := by
  rintro ((⟨z, hz, -⟩ | ⟨o, p, v, z', hmem, -⟩) | ⟨z, hz, -⟩ | ⟨o, p, v, z', hmem, -⟩) <;>
    simp at *

/-- **Fixed bytes are a leaf of one of the masks with probability at most `leafProb`.** -/
theorem leaf_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) (data : Vector K (ZkLayout.dataLen n))
    (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[g ∈ allLeaves n logInvRate data ρ] ≤ leafProb := by
  have hsent : ¬SentRowAt ([] : GHistory n) .plant g := by
    rintro (⟨before, after, ps, opened, row, h, -⟩ | ⟨τ₀, ps, opened, row, h, -⟩) <;> simp at h
  refine (prEvent_mono _ _ _ fun ρ hρ ↦ ?_).trans ((leaf_reaches_le hvalid data []
    (not_leafBad_nil logInvRate data) .plant g hsent).trans
      (mul_le_of_le_one_right' (prEvent_le_one _)))
  refine ⟨?_, hρ⟩
  cases ρ with
  | nil => simp [allLeaves] at hρ
  | cons m rest =>
    rw [gameStrategy]
    exact Rpm.Free.reaches_query_nil_iff.mpr rfl

/-! ## The run and its end, together -/

/-- The honest table's strategy after a choice of the environment. -/
def honestStrategy (c : EnvChoice × (RomSim × QState)) :
    List (Vector K (2 ^ (c.1.n + 2))) → Rpm.Free (GMove c.1.n) GMove.Answer Unit :=
  gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate

/-- The first state of the strategy's run after a choice of the environment. -/
def runStart (c : EnvChoice × (RomSim × QState)) :
    GameState c.1.n × (RomSim × QState) :=
  (GameState.start c.1.n, c.2)

/-- **The masks, the trace of the strategy's run over `quietBase` and the end of the game**, after
a choice of the environment. -/
noncomputable def leafJoint (c : EnvChoice × (RomSim × QState)) :
    ProbComp (List (Vector K (2 ^ (c.1.n + 2))) ×
      (Trace (GMove c.1.n) GMove.Answer (GameState c.1.n × (RomSim × QState)) × Unit) ×
        (Bool × (RomSim × QState))) :=
  masksLaw (c.1.n + 2) >>= fun ρ ↦
    (honestStrategy c ρ).runTrace (gameEnv quietBase c.1) (runStart c) >>= fun y ↦
      gamePost quietBase c.1 (y.2, Trace.finalState (runStart c) y.1) >>= fun out ↦
        pure (ρ, y, out)

/-- On an admitted layout, `leafTail` reads `leafJoint`. -/
theorem leafTail_eq (c : EnvChoice × (RomSim × QState))
    (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate) :
    leafTail c = (fun t ↦ ((t.2.2.1, allLeaves c.1.n c.1.logInvRate c.1.data t.1), t.2.2.2)) <$>
      leafJoint c := by
  simp only [leafTail, hvalid, ↓reduceIte, leafJoint, honestStrategy, runStart,
    Rpm.Free.interp_run_eq_map_runTrace, map_bind, bind_map_left, map_pure]

/-- The support of `leafJoint`. -/
theorem mem_support_leafJoint {c : EnvChoice × (RomSim × QState)}
    {t : List (Vector K (2 ^ (c.1.n + 2))) ×
      (Trace (GMove c.1.n) GMove.Answer (GameState c.1.n × (RomSim × QState)) × Unit) ×
        (Bool × (RomSim × QState))}
    (ht : t ∈ support (leafJoint c)) :
    t.2.1 ∈ support ((honestStrategy c t.1).runTrace (gameEnv quietBase c.1) (runStart c)) ∧
      t.2.2 ∈ support (gamePost quietBase c.1
        (t.2.1.2, Trace.finalState (runStart c) t.2.1.1)) := by
  simp only [leafJoint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨ρ, -, y, hy, out, hout, rfl⟩ := ht
  exact ⟨hy, hout⟩

/-! ## The bound after a choice of the environment -/

section LeafTail

variable (c : EnvChoice × (RomSim × QState)) (N : Nat)

/-- The trace of the strategy's run over `quietBase` after a choice of the environment. -/
abbrev LeafTrace := Trace (GMove c.1.n) GMove.Answer (GameState c.1.n × (RomSim × QState)) × Unit

/-- **A guess before the masks**: one of the first `N` hashes of the start is a leaf of the
masks. -/
def GuessBefore (ρ : List (Vector K (2 ^ (c.1.n + 2)))) : Prop :=
  ∃ g ∈ (hashedOf (logOf (runStart c))).take N, g ∈ allLeaves c.1.n c.1.logInvRate c.1.data ρ

/-- **A guess of a step**: a step of the run guesses a leaf of the masks (`leafHit`). -/
def GuessStep (ρ : List (Vector K (2 ^ (c.1.n + 2)))) (y : LeafTrace c) : Prop :=
  y.1.Any (fun τ q s _ s' ↦ ∃ g ∈ stepGuesses N s s',
    leafHit c.1.logInvRate c.1.data (allLeaves c.1.n c.1.logInvRate c.1.data ρ) τ q g) (runStart c)

/-- **A guess of the end**: the end of the game guesses a leaf of the masks (`leafHitEnd`). -/
def GuessEnd (ρ : List (Vector K (2 ^ (c.1.n + 2)))) (y : LeafTrace c)
    (out : Bool × (RomSim × QState)) : Prop :=
  ∃ g ∈ endGuesses N (Trace.finalState (runStart c) y.1) out,
    leafHitEnd c.1.logInvRate c.1.data (allLeaves c.1.n c.1.logInvRate c.1.data ρ)
      (Trace.transcript y.1) g

/-- **A bad history**: the run's history turns bad. -/
def LeafTraceBad (y : LeafTrace c) : Prop :=
  Rpm.Free.EverBad (LeafBad c.1.logInvRate c.1.data) (Trace.transcript y.1)

/-- `leafJoint` as the masks with the trace, then the end of the game. -/
theorem leafJoint_eq_bind : leafJoint c = (masksLaw (c.1.n + 2) >>= fun ρ ↦ (fun y ↦ (ρ, y)) <$>
      (honestStrategy c ρ).runTrace (gameEnv quietBase c.1) (runStart c)) >>= fun p ↦
        (fun out ↦ (p.1, p.2, out)) <$>
          gamePost quietBase c.1 (p.2.2, Trace.finalState (runStart c) p.2.1) := by
  simp only [leafJoint, bind_assoc, bind_map_left, bind_pure_comp]

/-- **A guess before the masks** has probability at most `N leafProb`. -/
theorem prEvent_guessBefore_le (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate) :
    Pr{let t ← leafJoint c}[GuessBefore c N t.1] ≤ N * leafProb := by
  have h1 : Pr{let t ← leafJoint c}[GuessBefore c N t.1] ≤
      Pr{let ρ ← masksLaw (c.1.n + 2)}[GuessBefore c N ρ] := by
    refine prEvent_bind_le_of_imp _ _ (GuessBefore c N) _ fun ρ t ht hA ↦ ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨y, -, out, -, rfl⟩ := ht
    exact hA
  refine h1.trans ((Common.Interactive.prEvent_exists_mem_list_le _ _
    (fun g ρ ↦ g ∈ allLeaves c.1.n c.1.logInvRate c.1.data ρ)
    fun g _ ↦ leaf_le hvalid c.1.data g).trans ?_)
  exact mul_le_mul' (by exact_mod_cast List.length_take_le _ _) le_rfl

/-- **A guess of a step** has probability at most `N leafProb`: the masks stay unpredictable along
the run (`secret_unpredictable`), at most `N` guesses in all. -/
theorem prEvent_guessStep_le (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate) :
    Pr{let t ← leafJoint c}[GuessStep c N t.1 t.2.1] ≤ N * leafProb := by
  classical
  have h1 : Pr{let t ← leafJoint c}[GuessStep c N t.1 t.2.1] ≤
      Pr{let ρ ← masksLaw (c.1.n + 2)
         let y ← (honestStrategy c ρ).runTrace (gameEnv quietBase c.1) (runStart c)}[
        GuessStep c N ρ y] := by
    rw [leafJoint_eq_bind]
    refine (prEvent_bind_le_of_imp _ _ (fun p ↦ GuessStep c N p.1 p.2) _
      fun p t ht hB ↦ ?_).trans (le_of_eq ?_)
    · rw [support_map, Set.mem_image] at ht
      obtain ⟨out, -, rfl⟩ := ht
      exact hB
    · simp only [map_bind, Functor.map_map]
  refine h1.trans ?_
  have h2 := Common.Interactive.secret_unpredictable (masksLaw (c.1.n + 2)) (honestStrategy c)
    (gameEnv quietBase c.1) (fun _ s _ s' ↦ stepGuesses N s s')
    (fun ρ τ q g ↦ leafHit c.1.logInvRate c.1.data (allLeaves c.1.n c.1.logInvRate c.1.data ρ)
      τ q g) leafProb (fun τ q g ↦ ?_) (fun _ ↦ True)
    (fun s ↦ N - (hashedOf (logOf s)).length) (fun _ _ _ _ _ ↦ trivial)
    (fun q s' _ z hz ↦ ?_) (runStart c) trivial
  · exact h2.trans (mul_le_mul' (by exact_mod_cast Nat.sub_le _ _) le_rfl)
  · by_cases hc : ¬LeafBad c.1.logInvRate c.1.data τ ∧ ¬SentRowAt τ q g
    · exact (prEvent_mono _ _ _ fun ρ h ↦ ⟨h.1, h.2.2.1⟩).trans
        (leaf_reaches_le hvalid c.1.data τ hc.1 q g hc.2)
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ h ↦
        hc ⟨h.2.1, h.2.2.2⟩)) zero_le
  · obtain ⟨-, w, hw, -⟩ := envInv_step c.1 [] q s' (envInv_nil s') z hz
    rw [stepGuesses, hw, List.drop_left, hashedOf_append, List.length_append, List.length_take]
    omega

/-- **A guess of the end** has probability at most `N leafProb`: the masks stay unpredictable
given the run (`secret_unpredictable_end`), at most `N` guesses. -/
theorem prEvent_guessEnd_le (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate) :
    Pr{let t ← leafJoint c}[GuessEnd c N t.1 t.2.1 t.2.2] ≤ N * leafProb := by
  classical
  have h1 : Pr{let t ← leafJoint c}[GuessEnd c N t.1 t.2.1 t.2.2] =
      Pr{let ρ ← masksLaw (c.1.n + 2)
         let y ← (honestStrategy c ρ).runTrace (gameEnv quietBase c.1) (runStart c)
         let out ← gamePost quietBase c.1 (y.2, Trace.finalState (runStart c) y.1)}[
        GuessEnd c N ρ y out] := by
    simp only [leafJoint, map_bind, bind_pure_comp, Functor.map_map]
  rw [h1]
  refine Common.Interactive.secret_unpredictable_end _ (honestStrategy c) _
    (fun y ↦ gamePost quietBase c.1 (y.2, Trace.finalState (runStart c) y.1)) (GuessEnd c N)
    (N * leafProb) (fun y out _ ↦ ?_) (runStart c)
  have hlist := Common.Interactive.prEvent_exists_mem_list_le (masksLaw (c.1.n + 2))
    (endGuesses N (Trace.finalState (runStart c) y.1) out)
    (fun g ρ ↦ (honestStrategy c ρ).Follows (Trace.transcript y.1) y.2 ∧
      leafHitEnd c.1.logInvRate c.1.data (allLeaves c.1.n c.1.logInvRate c.1.data ρ)
        (Trace.transcript y.1) g)
    (ε := leafProb * Pr{let ρ ← masksLaw (c.1.n + 2)}[
      (honestStrategy c ρ).Follows (Trace.transcript y.1) y.2])
    fun g _ ↦ by
      by_cases hc : ¬LeafBad c.1.logInvRate c.1.data (Trace.transcript y.1) ∧
          ¬SentRow (Trace.transcript y.1) g
      · exact (prEvent_mono _ _ _ fun ρ h ↦ ⟨h.1, h.2.2.1⟩).trans
          (leaf_follows_le hvalid c.1.data _ hc.1 y.2 g hc.2)
      · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ h ↦
          hc ⟨h.2.1, h.2.2.2⟩)) zero_le
  refine (prEvent_mono _ _ _ fun ρ h ↦ ?_).trans (hlist.trans ?_)
  · obtain ⟨hf, g, hg, hh⟩ := h
    exact ⟨g, hg, hf, hh⟩
  · rw [← mul_assoc]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    exact_mod_cast List.length_take_le _ _

/-- **A bad history** has the probability that the history turns bad. -/
theorem prEvent_leafTraceBad_le (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate) :
    Pr{let t ← leafJoint c}[LeafTraceBad c t.2.1] ≤ Pr{let b ← turnsLeafBad c}[b] := by
  rw [leafJoint_eq_bind]
  refine (prEvent_bind_le_of_imp _ _ (fun p ↦ LeafTraceBad c p.2) _
    fun p t ht hD ↦ ?_).trans (le_of_eq ?_)
  · rw [support_map, Set.mem_image] at ht
    obtain ⟨out, -, rfl⟩ := ht
    exact hD
  · simp only [turnsLeafBad, hvalid, ↓reduceIte, map_bind, Functor.map_map]
    rfl

/-- **`M1On` after a choice of the environment**: at most the probability that the history turns
bad, plus `3 N leafProb` for the guesses, if the last log has at most `N` queries of `H`. `M1On`
needs a guess before the masks, of a step or of the end, or a bad history (`m1On_hits`). -/
theorem leafTail_le :
    Pr{let z ← leafTail c}[M1On z.1.2 z.2.2.2 ∧ (hashedOf z.2.2.2).length ≤ N] ≤
      Pr{let b ← turnsLeafBad c}[b] + 3 * N * leafProb := by
  by_cases hvalid : ZkLayout.Valid c.1.n c.1.logInvRate
  swap
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_)) zero_le
    simp only [leafTail, hvalid, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨data, -, -, -, -, hdata⟩ := h.1
    exact absurd hdata (by simp)
  rw [leafTail_eq c hvalid, prEvent_map]
  calc _ ≤ Pr{let t ← leafJoint c}[GuessBefore c N t.1 ∨ GuessStep c N t.1 t.2.1 ∨
          GuessEnd c N t.1 t.2.1 t.2.2 ∨ LeafTraceBad c t.2.1] :=
        prEvent_mono_of_support _ _ _ fun t ht h ↦
          m1On_hits c.1 N (allLeaves c.1.n c.1.logInvRate c.1.data t.1) (runStart c)
            (honestStrategy c t.1) t.2.1 (mem_support_leafJoint ht).1 t.2.2
            (mem_support_leafJoint ht).2 h.1 h.2
    _ ≤ Pr{let t ← leafJoint c}[GuessBefore c N t.1] +
          (Pr{let t ← leafJoint c}[GuessStep c N t.1 t.2.1] +
          (Pr{let t ← leafJoint c}[GuessEnd c N t.1 t.2.1 t.2.2] +
            Pr{let t ← leafJoint c}[LeafTraceBad c t.2.1])) :=
        (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
          (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ N * leafProb + (N * leafProb + (N * leafProb + Pr{let b ← turnsLeafBad c}[b])) :=
        add_le_add (prEvent_guessBefore_le c N hvalid) (add_le_add
          (prEvent_guessStep_le c N hvalid) (add_le_add (prEvent_guessEnd_le c N hvalid)
            (prEvent_leafTraceBad_le c hvalid)))
    _ = Pr{let b ← turnsLeafBad c}[b] + 3 * N * leafProb := by ring

end LeafTail

/-! ## The bound -/

/-- **`M1` is rare.** If the history of the strategy's run over `quietBase` turns bad with
probability at most `ε Q` and the logged world makes at most `N Q` queries of `H`, then `M1` has
probability at most `m1Bound (ε Q) (N Q)`, for an environment of at most `Q` calls. -/
theorem prEvent_m1_le {ε : Nat → ℝ≥0∞} {N : Nat → Nat} (hbad : LeafBadLe ε) (hN : HashedLe N)
    (env : Environment) (Q : Nat)
    (hD : env.CallsAtMost Q) :
    Pr{let z ← lazyWorldLogged env}[M1 z.2] ≤ m1Bound (ε Q) (N Q) := by
  refine (prEvent_m1_le_quiet env (N Q) (hN env Q hD)).trans ?_
  refine (prEvent_bind_le_add_const _ leafTail turnsLeafBad _ _ fun c ↦
    leafTail_le c (N Q)).trans ?_
  exact add_le_add (hbad env Q hD) le_rfl

/-! ## At `m1Error` -/

/-- **The room for the queries of `H`** in `m1Error`: the guesses' term pays for any number of
queries within `hashedRoom Q`. -/
def hashedRoom (Q : Nat) : Nat := Q + 2 ^ 82

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1200 in
/-- The guesses' term, for a number of queries of `H` within `hashedRoom`, is within the part of
`m1Error` that `leafBadError` leaves. -/
theorem guesses_le (Q N : Nat) (hN : N ≤ hashedRoom Q) :
    3 * (N : Real) * (2 ^ 31 / 2 ^ 1088) ≤ ((Q : Real) + 2 ^ 82) / 2 ^ 1000 := by
  have h1 : (N : Real) ≤ (Q : Real) + 2 ^ 82 := by exact_mod_cast hN
  have hQ : (0 : Real) ≤ (Q : Real) + 2 ^ 82 := by positivity
  have e : (3 : Real) * 2 ^ 31 / 2 ^ 1088 ≤ 1 / 2 ^ 1000 := by norm_num
  calc 3 * (N : Real) * (2 ^ 31 / 2 ^ 1088) ≤ 3 * ((Q : Real) + 2 ^ 82) * (2 ^ 31 / 2 ^ 1088) := by
        gcongr
    _ = ((Q : Real) + 2 ^ 82) * (3 * 2 ^ 31 / 2 ^ 1088) := by ring
    _ ≤ ((Q : Real) + 2 ^ 82) * (1 / 2 ^ 1000) := mul_le_mul_of_nonneg_left e hQ
    _ = ((Q : Real) + 2 ^ 82) / 2 ^ 1000 := by ring

/-- `m1Bound`, at `leafBadError` and a number of queries of `H` within `hashedRoom`, is within
`m1Error`. -/
theorem m1Bound_le_m1Error (Q N : Nat) (hN : N ≤ hashedRoom Q) :
    m1Bound (ENNReal.ofReal (leafBadError Q)) N ≤ ENNReal.ofReal (m1Error Q) := by
  have hleaf : leafProb = ENNReal.ofReal ((2 : Real) ^ 31 / 2 ^ 1088) := by
    rw [leafProb, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hterm : (3 : ℝ≥0∞) * N * leafProb =
      ENNReal.ofReal (3 * (N : Real) * ((2 : Real) ^ 31 / 2 ^ 1088)) := by
    rw [hleaf, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hM : ((m1Error Q : Rat) : Real) =
      ((leafBadError Q : Rat) : Real) + ((Q : Real) + 2 ^ 82) / 2 ^ 1000 := by
    unfold m1Error
    push_cast
    rfl
  have hQ : (0 : Real) ≤ Q := Nat.cast_nonneg Q
  have hL : (0 : Real) ≤ ((leafBadError Q : Rat) : Real) :=
    Rat.cast_nonneg.mpr (leafBadError_nonneg Q)
  rw [m1Bound, hterm, hM, ← ENNReal.ofReal_add hL (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (guesses_le Q N hN))

/-- **`M1` is rare** (`M1Le`), if the history of the strategy's run over `plainBase` turns bad
(`LeafBad`) with probability at most `leafBadError Q` and the logged world makes at most `N Q`
queries of `H`, within `hashedRoom Q`. -/
theorem m1_le_proved {N : Nat → Nat}
    (hbad : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadError Q)) (hN : HashedLe N)
    (hroom : ∀ Q, N Q ≤ hashedRoom Q) : M1Le :=
  fun env Q hD ↦
    (prEvent_m1_le (leafBadLe_of_plain hbad) hN env Q hD).trans
      (m1Bound_le_m1Error Q (N Q) (hroom Q))

end LeanPcs.Zk.Masked

end
