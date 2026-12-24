-- New here: membership's zero knowledge from its steps: the real world to `W`'s environment, leanPCS's steps for `W`
-- and `T`, the boundary between them, and the end to the simulator.
module

public import Membership.Zk.Compose.End.Ideal
public import Membership.Zk.Compose.End.Boundary
public import Membership.Zk.Compose.End.Cost
public import Membership.Completeness.Accept

/-!
# Membership's zero knowledge from its steps

The chain from the real world to the ideal world of `simulator` (`Ideal.lean`), each step a statement on the
hybrids of `Games.lean`:

| step | from | to | error |
| --- | --- | --- | --- |
| `RealClose` | the real world (`realWorld`) | `hybW1` | `realError Q` |
| `layout_close` (`W`) | `hybW1` | `hybW2` | `layoutError (Q + envCalls)` |
| `boundaryEq` | `hybW2` | `hybT1` | `0` |
| `layout_close` (`T`) | `hybT1` | `hybT2` | `layoutError (Q + envCalls)` |
| `EndClose` | `hybT2` | the ideal world (`idealGame`, `ideal_Pr`) | `endError Q` (`Compose/EndClose/`) |

* **`layout_close`** is proved: leanPCS's three one-opening steps for every environment (`rom_close_lazy`,
  `lazy_close_fake`, `refuse_close`) in a membership layout (`W`'s and `T`'s requirements, `w_layoutReq`,
  `t_layoutReq`), within `layoutError`, for an environment of at most `Q + envCalls` calls (`envCost_holds`: the
  environments make at most `2^84` calls besides the first phase's, for statements of bounded size, which the
  well-formed statements in the relation are, `claimBounded`).
* **`boundaryEq`** is proved (`Boundary.lean`), after any first phase.
* **`RealClose`** (the deployed prover to the masked one in the random-oracle model: the transfer of leanPCS's hash,
  the prover's single attempts against `maskedCommitH`'s, its openings against `zkProveStopH`, the runs where it
  gives no proof) and **`EndClose`** (the values the openings claim, the revealed values by the padding rows, `T`'s
  data) are the hypotheses of `zeroKnowledge_of_steps`, with the errors this file gives them. The steps after the
  first are stated after any first phase in scope (`GoodStart`: a well-formed statement and a witness in the
  relation, or a decision that is a constant bit), so that the pre-proof and multi-proof statements reuse them.
* **`zeroKnowledge_of_steps`**: `Security.Membership.ZeroKnowledge simulator`, the errors summing to at most
  `Security.Membership.zkBound Q` (`errors_le`).
-/

@[expose] public section

-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## leanPCS's steps in a membership layout -/

/-- **The error of leanPCS's three steps in a membership layout** at `Q` calls: the bad challenges, `3 · 2^-120`,
and the freshness of the oracles' answers. -/
def layoutError (Q : Nat) : Rat := 3 / 2 ^ 120 + ((Q : Rat) + 2 ^ 35) / 2 ^ 189

/-- `layoutError` is nonnegative. -/
theorem layoutError_nonneg (Q : Nat) : 0 ≤ layoutError Q := by unfold layoutError; positivity

/-- A sum of `ofReal`s of nonnegative rationals is the `ofReal` of their sum. -/
theorem ofReal_add_rat {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) = ENNReal.ofReal ((a + b : Rat) : ℝ) := by
  rw [← ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb), Rat.cast_add]

/-- `ofReal` of rationals is monotone. -/
theorem ofReal_le_rat {a b : Rat} (h : a ≤ b) : ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

section Layout

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare]

set_option exponentiation.threshold 1100 in
omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **The three steps' errors** are at most `layoutError` under the membership bounds. -/
theorem steps_le (h : MembershipErrors) (Q : Nat) :
    lazyError Q + wordsError Q + refuseError Q ≤ layoutError Q := by
  have h1 := LeanPcs.Zk.Masked.errors_le Q
  have h2 := zkBound_le_of_errors h Q
  unfold layoutError
  linarith

/-- **leanPCS's three steps in a membership layout**: hybrid `H1` with an environment of at most `Q` calls and the
Merkle-lazy world on the simulator's table that goes on when no commitment is made are within `layoutError Q`. -/
theorem layout_close (h : MembershipErrors) (env : Environment) (Q : Nat) (hE : env.CallsAtMost Q) :
    Pr{let b ← romWorldE env}[b = true] ≤
        Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true] + ENNReal.ofReal (layoutError Q) ∧
      Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true] ≤
        Pr{let b ← romWorldE env}[b = true] + ENNReal.ofReal (layoutError Q) := by
  have h1 := rom_close_lazy env Q hE
  have h2 := lazy_close_fake env Q hE
  have h3 := refuse_close env Q hE
  have hl := lazyError_nonneg Q
  have hw := wordsError_nonneg Q
  have hr : (0 : Rat) ≤ refuseError Q := by unfold refuseError; positivity
  have hsum : ENNReal.ofReal (refuseError Q : ℝ) + ENNReal.ofReal (wordsError Q : ℝ) +
      ENNReal.ofReal (lazyError Q : ℝ) ≤ ENNReal.ofReal (layoutError Q : ℝ) := by
    rw [ofReal_add_rat hr hw, ofReal_add_rat (add_nonneg hr hw) hl]
    exact ofReal_le_rat (by linarith [steps_le h Q])
  constructor
  · calc Pr{let b ← romWorldE env}[b = true]
        ≤ Pr{let b ← lazyWorld false realPick env}[b = true] + ENNReal.ofReal (lazyError Q) := h1.1
      _ ≤ Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true] + ENNReal.ofReal (refuseError Q) +
            ENNReal.ofReal (wordsError Q) + ENNReal.ofReal (lazyError Q) := by
          gcongr
          exact h2.1.trans (by gcongr; exact h3.1)
      _ ≤ _ := by rw [add_assoc, add_assoc, ← add_assoc (ENNReal.ofReal _)]; gcongr
  · calc Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true]
        ≤ Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) env}[b = true] + ENNReal.ofReal (refuseError Q) := h3.2
      _ ≤ Pr{let b ← romWorldE env}[b = true] + ENNReal.ofReal (lazyError Q) + ENNReal.ofReal (wordsError Q) +
            ENNReal.ofReal (refuseError Q) := by
          gcongr
          exact h2.2.trans (by gcongr; exact h1.2)
      _ ≤ _ := by
          rw [add_assoc, add_assoc]
          gcongr
          calc ENNReal.ofReal (lazyError Q : ℝ) + (ENNReal.ofReal (wordsError Q : ℝ) +
                ENNReal.ofReal (refuseError Q : ℝ))
              = ENNReal.ofReal (refuseError Q : ℝ) + ENNReal.ofReal (wordsError Q : ℝ) +
                ENNReal.ofReal (lazyError Q : ℝ) := by ring
            _ ≤ _ := hsum

end Layout

/-! ## The steps -/

/-- **The error of the first step**: the transfer of leanPCS's hash and the deployed prover's runs that differ from
the masked one's (its single attempts, a point that does not hide the data, a fold challenge in `K`, a run with no
proof), each a challenge in a set of `2^-121` a call. -/
def realError (Q : Nat) : Rat :=
  ((Q : Rat) + Security.Membership.proofCalls) / 2 ^ 121 +
    ((Q : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 197 + 1 / 2 ^ 125

/-- **The error of the last step**: the revealed values off uniform (the padding rows' bad words, `s ∈ K`), the
claimed values off the data's (a degenerate `α`), each a challenge in a set of `2^-121` a call. -/
def endError (Q : Nat) : Rat :=
  ((Q : Rat) + Security.Membership.proofCalls) / 2 ^ 121 +
    ((Q : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 197 + 1 / 2 ^ 125

/-- `realError` is nonnegative. -/
theorem realError_nonneg (Q : Nat) : 0 ≤ realError Q := by unfold realError; positivity

/-- `endError` is nonnegative. -/
theorem endError_nonneg (Q : Nat) : 0 ≤ endError Q := by unfold endError; positivity

/-- A distinguisher of at most `Q` calls of `π`, `π⁻¹` on every path. -/
def Budget (distinguisher : Security.Membership.Distinguisher) (Q : Nat) : Prop :=
  ∀ proof, (distinguisher proof).QueryCostAtMost Rpm.permutationCallCost Q

/-- **A first phase in scope**: its pair is in the relation and its statement well-formed, or its decision ignores
the proof and is a constant bit. -/
def Start.Good (s : Start) : Prop :=
  (Relation s.1 s.2.1 ∧ Security.Membership.WellFormed s.1) ∨ ∃ b : Bool, ∀ proof, s.2.2 proof = pure b

/-- A first phase's result in scope. -/
abbrev GoodStart : Type := {s : Start // s.Good}

/-- **A first phase and its decision make at most `Q` calls** (`envCost`) on every path, for every proof. -/
def StartBudget {α : Type} (start : OracleComp ESpec α) (decide : α → Option Proof → OracleComp ESpec Bool)
    (Q : Nat) : Prop :=
  ∀ proof, Common.QueryCostAtMost (start >>= fun s ↦ decide s proof) envCost Q

/-- **The environments' calls**: besides the first phase's and the decision's, `envWWith` and `envTWith` make at most
`C` calls, for statements whose resolved claims have at most `2^80` bytes. -/
def EnvCost (C : Nat) : Prop :=
  ∀ (start : OracleComp ESpec Start) (Q : Nat), StartBudget start (fun s ↦ s.2.2) Q →
    (∀ s ∈ support start, s.1.resolvedClaim.bytes.length ≤ 2 ^ 80) →
    @Environment.CallsAtMost wZkLayout (envWWith start) (Q + C) ∧
      @Environment.CallsAtMost tZkLayout (envTWith start) (Q + C)

/-- **The environments' calls are proved** (`Cost.lean`): at most `envCalls = 2^84`. -/
theorem envCost_holds : EnvCost envCalls := fun _ _ hQ hst ↦
  ⟨envWWith_callsAtMost hQ hst, envTWith_callsAtMost hQ hst⟩

/-- **The statements in scope are of bounded size**: their resolved claims have at most `2^80` bytes. The honest
prover hashes the label, and so the statement, in the transcript's chain, and the bounds of leanPCS's steps charge
those calls. -/
def ClaimBounded : Prop :=
  ∀ (statement : Statement) (witness : Witness), Relation statement witness → Security.Membership.WellFormed statement →
    statement.resolvedClaim.bytes.length ≤ 2 ^ 80

/-- **A well-formed statement in the relation has a resolved claim of `98` bytes**: `y` and `root` are Keccak-256
digests (the relation), the key `32` bytes (`WellFormed`). -/
theorem resolvedClaim_length {statement : Statement} {witness : Witness} (hrel : Relation statement witness)
    (hwf : Security.Membership.WellFormed statement) : statement.resolvedClaim.bytes.length = 98 := by
  have hy : statement.y.length = 32 := by rw [hrel.2.2.2.2.1]; exact Membership.Completeness.pair_length _ _
  have hr : statement.root.length = 32 := by rw [hrel.2.2.2.2.2]; exact Membership.Completeness.root_length _
  have hk : statement.piop.length = 32 := (Membership.Completeness.emptyKey_facts hwf).1
  simp [Statement.resolvedClaim, Statement.msg, Spec.Frame.ResolvedClaim.bytes, hy, hr, hk]

/-- **The statements in scope are of bounded size.** -/
theorem claimBounded : ClaimBounded := fun _ _ hrel hwf ↦ by
  rw [resolvedClaim_length hrel hwf]
  norm_num

/-- **The real world is close to `hybW1`**, within `realError Q`, for a well-formed statement and a witness in the
relation. -/
def RealClose : Prop :=
  ∀ (statement : Statement) (witness : Witness), Relation statement witness → Security.Membership.WellFormed statement →
    ∀ (distinguisher : Security.Membership.Distinguisher) (Q : Nat), Budget distinguisher Q →
      ENNReal.ofReal (Rpm.Pr (Rpm.run (Security.Membership.realWorld statement witness distinguisher)) (· = true)) ≤
          Pr{let b ← hybW1 statement witness distinguisher}[b = true] + ENNReal.ofReal (realError Q) ∧
        Pr{let b ← hybW1 statement witness distinguisher}[b = true] ≤
          ENNReal.ofReal (Rpm.Pr (Rpm.run (Security.Membership.realWorld statement witness distinguisher))
            (· = true)) + ENNReal.ofReal (realError Q)

/-- **`W` simulated, cut around `W` or around `T`, is one world**, after any first phase. -/
def BoundaryEq : Prop :=
  ∀ start : OracleComp ESpec Start,
    Pr{let b ← hybW2With start}[b = true] = Pr{let b ← hybT1With start}[b = true]

/-- **The boundary is proved** (`Boundary.lean`). -/
theorem boundaryEq : BoundaryEq := boundary_eq_with

/-- **The ideal world after a first phase**: the phase, the simulator's proof of its statement, its decision. -/
noncomputable def idealWith (start : OracleComp ESpec GoodStart) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase)
    (embedE start >>= fun s ↦ fakeProof s.1.1 >>= fun proof ↦ embedE (s.1.2.2 proof)))

/-- **`hybT2` is close to the ideal world** after a first phase in scope, within `endError Q`. -/
def EndClose : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let b ← hybT2With (Subtype.val <$> start)}[b = true] ≤
        Pr{let b ← idealWith start}[b = true] + ENNReal.ofReal (endError Q) ∧
      Pr{let b ← idealWith start}[b = true] ≤
        Pr{let b ← hybT2With (Subtype.val <$> start)}[b = true] + ENNReal.ofReal (endError Q)

/-! ## One proof as a first phase -/

/-- **One proof's first phase**: the statement, the witness, the distinguisher, nothing asked. -/
def startOne (statement : Statement) (witness : Witness) (distinguisher : Security.Membership.Distinguisher)
    (h : Relation statement witness ∧ Security.Membership.WellFormed statement) : OracleComp ESpec GoodStart :=
  pure ⟨(statement, witness, fun proof ↦ liftE (distinguisher proof)), Or.inl h⟩

section One

variable (statement : Statement) (witness : Witness) (distinguisher : Security.Membership.Distinguisher)
  (h : Relation statement witness ∧ Security.Membership.WellFormed statement)

theorem val_startOne : Subtype.val <$> startOne statement witness distinguisher h =
    pure (statement, witness, fun proof ↦ liftE (distinguisher proof)) := by
  simp [startOne]

theorem startBudget_one {Q : Nat} (hD : Budget distinguisher Q) :
    StartBudget (startOne statement witness distinguisher h) (fun s ↦ s.1.2.2) Q := fun proof ↦ by
  have _ : ZkLayout := wZkLayout
  simpa [startOne] using liftE_cost _ Q (hD proof)

theorem startBudget_one_val {Q : Nat} (hD : Budget distinguisher Q) :
    StartBudget (Subtype.val <$> startOne statement witness distinguisher h) (fun s ↦ s.2.2) Q := fun proof ↦ by
  have _ : ZkLayout := wZkLayout
  simpa [startOne] using liftE_cost _ Q (hD proof)

theorem idealWith_one :
    idealWith (startOne statement witness distinguisher h) = idealGame statement distinguisher := by
  have _ : ZkLayout := wZkLayout
  simp only [idealWith, startOne, idealGame, embedE_pure, pure_bind, embedE_liftE]

end One

/-! ## The bound -/

set_option exponentiation.threshold 1100 in
/-- **The errors sum to at most `zkBound`**, for environments of at most `2^84` calls besides the distinguisher's. -/
theorem errors_le {C : Nat} (hC : C ≤ 2 ^ 84) (Q : Nat) :
    realError Q + layoutError (Q + C) + layoutError (Q + C) + endError Q ≤ Security.Membership.zkBound Q := by
  have hCr : (C : Rat) ≤ 2 ^ 84 := by exact_mod_cast hC
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  unfold realError endError layoutError Security.Membership.zkBound Security.Membership.proofCalls
  push_cast
  have hlin : 2 * (((Q : Rat) + C + 2 ^ 35) / 2 ^ 189) ≤ (Q : Rat) / 2 ^ 120 + 2 ^ 86 / 2 ^ 189 := by
    have : 2 * (((Q : Rat) + C + 2 ^ 35) / 2 ^ 189) = 2 * (Q : Rat) / 2 ^ 189 + 2 * ((C : Rat) + 2 ^ 35) / 2 ^ 189 := by
      ring
    rw [this]
    have h1 : 2 * (Q : Rat) / 2 ^ 189 ≤ (Q : Rat) / 2 ^ 120 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 2 * ((C : Rat) + 2 ^ 35) / 2 ^ 189 ≤ 2 ^ 86 / 2 ^ 189 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have hconst : (6 : Rat) / 2 ^ 120 + 2 ^ 86 / 2 ^ 189 + 1 / 2 ^ 124 ≤ 2 ^ 33 / 2 ^ 120 + 1 / 2 ^ 123 := by norm_num
  have hsq : 0 ≤ ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 197 := by positivity
  have hsplit : ((Q : Rat) + 2 ^ 33) / 2 ^ 121 * 2 = (Q : Rat) / 2 ^ 120 + 2 ^ 33 / 2 ^ 120 := by ring
  have hsq2 : ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 197 * 2 ≤ ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 195 := by
    have : ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 197 * 2 = ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 196 := by ring
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  have hlin2 : (Q : Rat) / 2 ^ 120 * 2 = (Q : Rat) / 2 ^ 119 := by ring
  nlinarith [hlin, hconst, hsplit, hsq2, hlin2]

/-! ## Zero knowledge -/

/-- Five bounds in a row, the third an equality. -/
theorem chain5 {a p1 p2 p3 p4 b e1 e2 e3 e4 : ℝ≥0∞} (h1 : a ≤ p1 + e1) (h2 : p1 ≤ p2 + e2) (h3 : p2 = p3)
    (h4 : p3 ≤ p4 + e3) (h5 : p4 ≤ b + e4) : a ≤ b + (e1 + e2 + e3 + e4) :=
  calc a ≤ p1 + e1 := h1
    _ ≤ p2 + e2 + e1 := by gcongr
    _ = p3 + e2 + e1 := by rw [h3]
    _ ≤ p4 + e3 + e2 + e1 := by gcongr
    _ ≤ b + e4 + e3 + e2 + e1 := by gcongr
    _ = b + (e1 + e2 + e3 + e4) := by ring

/-- A bound of `ℝ≥0∞` between `ofReal`s of rationals is one of rationals. -/
theorem rat_le_of_ofReal {a b e : Rat} (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) + ENNReal.ofReal (e : ℝ)) : a ≤ b + e := by
  rw [ofReal_add_rat hb he, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast add_nonneg hb he)] at h
  exact_mod_cast h

/-- **Membership's zero knowledge, from its steps**: given the first step (`RealClose`) and the last step
(`EndClose`), the simulator `simulator` is zero knowledge within `zkBound` (`Security.Membership.ZeroKnowledge`).
leanPCS's steps for `W` and `T` (`layout_close`), the boundary between them (`boundaryEq`) and the environments'
calls (`envCost_holds`, for the statements in scope, `claimBounded`) are proved. -/
theorem zeroKnowledge_of_steps (hreal : RealClose) (hend : EndClose) :
    Security.Membership.ZeroKnowledge simulator := by
  intro statement witness hrel hwf distinguisher Q hD
  have hC : envCalls ≤ 2 ^ 84 := le_rfl
  have hval := val_startOne statement witness distinguisher ⟨hrel, hwf⟩
  obtain ⟨hWc, hTc⟩ := envCost_holds _ Q (startBudget_one_val statement witness distinguisher ⟨hrel, hwf⟩ hD)
    (fun s hs ↦ by
      rw [hval, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact claimBounded statement witness hrel hwf)
  rw [hval] at hWc hTc
  have h0 := hreal statement witness hrel hwf distinguisher Q hD
  have hW : Pr{let b ← hybW1 statement witness distinguisher}[b = true] ≤
        Pr{let b ← hybW2 statement witness distinguisher}[b = true] + ENNReal.ofReal (layoutError (Q + envCalls)) ∧
      Pr{let b ← hybW2 statement witness distinguisher}[b = true] ≤
        Pr{let b ← hybW1 statement witness distinguisher}[b = true] + ENNReal.ofReal (layoutError (Q + envCalls)) := by
    exact @layout_close wZkLayout Membership.Zk.W.w_facts Membership.Zk.W.w_m2 Membership.Zk.W.w_rare
      Membership.Zk.W.w_layoutReq.2.2.2.2 _ _ hWc
  have hT : Pr{let b ← hybT1 statement witness distinguisher}[b = true] ≤
        Pr{let b ← hybT2 statement witness distinguisher}[b = true] + ENNReal.ofReal (layoutError (Q + envCalls)) ∧
      Pr{let b ← hybT2 statement witness distinguisher}[b = true] ≤
        Pr{let b ← hybT1 statement witness distinguisher}[b = true] + ENNReal.ofReal (layoutError (Q + envCalls)) := by
    exact @layout_close tZkLayout Membership.Zk.T.t_facts Membership.Zk.T.t_m2 Membership.Zk.T.t_rare
      Membership.Zk.T.t_layoutReq.2.2.2.2 _ _ hTc
  have hB : Pr{let b ← hybW2 statement witness distinguisher}[b = true] =
      Pr{let b ← hybT1 statement witness distinguisher}[b = true] := by
    exact boundaryEq (pure (statement, witness, fun proof ↦ liftE (distinguisher proof)))
  have hE := hend _ Q (startBudget_one statement witness distinguisher ⟨hrel, hwf⟩ hD)
  rw [hval, idealWith_one] at hE
  change Pr{let b ← hybT2 statement witness distinguisher}[b = true] ≤ _ + _ ∧
    _ ≤ Pr{let b ← hybT2 statement witness distinguisher}[b = true] + _ at hE
  rw [← ideal_Pr] at hE
  have hr := realError_nonneg Q
  have hl := layoutError_nonneg (Q + envCalls)
  have he := endError_nonneg Q
  have hsum : ∀ e1 e2 e3 e4 : Rat, 0 ≤ e1 → 0 ≤ e2 → 0 ≤ e3 → 0 ≤ e4 →
      ENNReal.ofReal (e1 : ℝ) + ENNReal.ofReal (e2 : ℝ) + ENNReal.ofReal (e3 : ℝ) + ENNReal.ofReal (e4 : ℝ) =
        ENNReal.ofReal ((e1 + e2 + e3 + e4 : Rat) : ℝ) := fun e1 e2 e3 e4 h1 h2 h3 h4 ↦ by
    rw [ofReal_add_rat h1 h2, ofReal_add_rat (add_nonneg h1 h2) h3,
      ofReal_add_rat (add_nonneg (add_nonneg h1 h2) h3) h4]
  have hri := chain5 h0.1 hW.1 hB hT.1 hE.1
  have hir := chain5 hE.2 hT.2 hB.symm hW.2 h0.2
  rw [hsum _ _ _ _ hr hl hl he] at hri
  rw [hsum _ _ _ _ he hl hl hr] at hir
  have hri' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) (by positivity) hri
  have hir' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) (by positivity) hir
  have hbnd := errors_le hC Q
  constructor <;> linarith

/-- info: 'Membership.Zk.Compose.zeroKnowledge_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroKnowledge_of_steps

/-- info: 'Membership.Zk.Compose.envCost_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms envCost_holds

/-- info: 'Membership.Zk.Compose.errors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms errors_le

/-- info: 'Membership.Zk.Compose.layout_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms layout_close

/-- info: 'Membership.Zk.Compose.claimBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claimBounded

end Membership.Zk.Compose

end
