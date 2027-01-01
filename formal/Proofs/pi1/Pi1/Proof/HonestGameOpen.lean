module

public import Pi1.Proof.HonestGameFlat
public import PcsUse.Opening
public import Pi2.Sound.Openings
import Base.Facts

/-!
# The staged experiment as a game of each opening

The staged experiment (`expS`), its prover flat (`proveG_eq`), is for each opening the game of that opening
(`PcsUse.Opening.openingGame`) (**`expS_eq0`**, **`expS_eq1`**, **`expS_eq2`**). The game has the run before the
opening's commitment (`pre0`, `pre1`, `pre2`), the commitment, the run from the commitment to the opening's point
(`mid0`, `mid1`, `mid2`), the opening, then the rest (`rest0`, `rest1`, `rest2`). So opening `k` is refused with
probability at most leanPCS's `completenessBound` of the calls before its point (**`Pr_refused0_le`**,
**`Pr_refused1_le`**, **`Pr_refused2_le`**).
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.FiatShamir Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open PcsUse (Always)
open PcsUse.Opening (openingGame openingGame_le)
open PcsUse.Honest (AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw alwaysE_someOr mergeE someOr
  AlwaysOk alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw alwaysOk_true)

variable (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
  (wit : Input → Bytes → Option (Array UInt64)) (a : Root → Rpm.Comp Choice)

/-- The root, the choice, the IV, the setup and the witness, which the run fixes before `C1`'s commitment. -/
structure Pre where
  root : Root
  choice : Choice
  iv : Bytes
  s : Setup
  w : Array UInt64

/-- The stop of the prover's run. -/
def Pre.stop (x : Pre) (e : Stop) : IOut := stopAt x.root x.choice e

/-- **Before `C1`'s commitment** the run computes the setup, the choice, the IV, the setup of the root and a witness. -/
noncomputable def pre0 : ExceptT IOut Rpm.Comp Pre := do
  let b ← stage0 m a
  let iv ← (Spec.Chain.chainStateWith Rpm.queryPermutation (ivInput c shape b.1) : Rpm.Comp _)
  let some s := Setup.new c bytecode shape (Spec.LeanPcs.digestBytes b.1.root) | throw (stopAt b.1 b.2 .prover)
  let some w := wit b.2.1 b.2.2 | throw (stopAt b.1 b.2 .prover)
  pure ⟨b.1, b.2, iv, s, w⟩

/-- `C1`'s shape. -/
abbrev shape0 (x : Pre) : Spec.LeanPcs.Shape := stackShape x.s.layout c1

/-- `C1`'s words. -/
noncomputable abbrev words0 (x : Pre) : Vector K (2 ^ (shape0 x).n) := stackVector _ (c1Words x.s c x.w)

/-- `C2`, `F`, the stream and the claims on `C2` and `F`, which the run computes between `C1`'s commitment and its
point. -/
abbrev Mid0 (x : Pre) : Type :=
  Spec.LeanPcs.Prover.Committed (stackShape x.s.layout c2) × Spec.LeanPcs.Prover.Committed (stackShape x.s.layout f) ×
    Bytes × Claim E × Claim E

/-- **From `C1`'s commitment to its point.** -/
noncomputable def mid0 (x : Pre) (r1 : Spec.LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (Mid0 x × Vector E (shape0 x).n) := do
  let seed ← (Spec.Pi1.seedWith Rpm.queryPermutation x.iv x.choice.1.toList : Rpm.Comp _)
  let y ← (writeRound Rpm.queryPermutation (Spec.LeanPcs.digestBytes r1.root) ((portsOf c x.w).drop inputPorts)
    (.wide 5) (KeccakChannel.start seed []) : Rpm.Comp _)
  let second ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (stackShape x.s.layout c2)
    (stackVector _ (c2At x.s c x.w y.1))) (x.stop .prover)
  let stream ← (streamTail Rpm.queryPermutation x.s c x.w r1 second.commitment y.1 y.2 : Rpm.Comp _)
  let fixed ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (stackShape x.s.layout f)
    (stackVector _ (x.s.fixed.getD · 0))) (x.stop .prover)
  let k ← someOr (three <$> claimsOf Rpm.queryPermutation x.s.layout x.iv x.choice.1.toList stream) (x.stop .prover)
  pure ((second, fixed, stream, k.2.1, k.2.2), pointOf k.1.point _)

/-- **After `C1`'s opening** the run makes `C2`'s and `F`'s openings, then the verdict. -/
noncomputable def rest0 (x : Pre) (first : Spec.LeanPcs.Prover.Committed (shape0 x))
    (p : Mid0 x × Vector E (shape0 x).n) (pf1 : Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let pf2 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation p.1.1 (pointOf p.1.2.2.2.1.point _))
    (x.stop (.opening 1))
  let pf3 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation p.1.2.1 (pointOf p.1.2.2.2.2.point _))
    (x.stop (.opening 2))
  frameS Rpm.queryPermutation c bytecode shape x.root x.choice
    ⟨p.1.2.2.1, #v[(Spec.LeanPcs.claimBytes _ first.commitment (first.claimAt p.2), pf1),
      (Spec.LeanPcs.claimBytes _ p.1.1.commitment (p.1.1.claimAt (pointOf p.1.2.2.2.1.point _)), pf2),
      (Spec.LeanPcs.claimBytes _ p.1.2.1.commitment (p.1.2.1.claimAt (pointOf p.1.2.2.2.2.point _)), pf3)]⟩

/-- **The staged experiment is the game of `C1`'s opening.** -/
theorem expS_eq0 : expS m c bytecode shape wit a = openingGame (shape0) (pre0 m c bytecode shape wit a) (words0 c)
    (mid0 c) (fun x ↦ x.stop .prover) (fun x _ ↦ x.stop (.opening 0)) (rest0 c bytecode shape) := by
  unfold expS openingGame pre0 mid0 rest0
  simp only [proveG_eq, bind_assoc]
  refine bind_congr fun b ↦ ?_
  unfold proveF
  simp only [bind_assoc]
  refine bind_congr fun iv ↦ ?_
  rcases Setup.new c bytecode shape (Spec.LeanPcs.digestBytes b.1.root) with _ | s
  · simp only [Base.throw_bind']
  rcases wit b.2.1 b.2.2 with _ | w
  · simp only [Base.throw_bind']
  simp only [pure_bind, bind_assoc]
  rfl

/-! ## `C2`'s opening -/

/-- `C1`, the first five challenges and the channel after them, which the run fixes before `C2`'s commitment. -/
structure Pre1 where
  pre : Pre
  first : Spec.LeanPcs.Prover.Committed (stackShape pre.s.layout c1)
  front : List E
  ch : KeccakChannel

/-- **Before `C2`'s commitment.** -/
noncomputable def pre1 : ExceptT IOut Rpm.Comp Pre1 := do
  let x ← pre0 m c bytecode shape wit a
  let first ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (shape0 x) (words0 c x)) (x.stop .prover)
  let seed ← (Spec.Pi1.seedWith Rpm.queryPermutation x.iv x.choice.1.toList : Rpm.Comp _)
  let y ← (writeRound Rpm.queryPermutation (Spec.LeanPcs.digestBytes first.commitment.root)
    ((portsOf c x.w).drop inputPorts) (.wide 5) (KeccakChannel.start seed []) : Rpm.Comp _)
  pure ⟨x, first, y.1, y.2⟩

/-- `C2`'s shape. -/
abbrev shape1 (b : Pre1) : Spec.LeanPcs.Shape := stackShape b.pre.s.layout c2

/-- `C2`'s words. -/
noncomputable abbrev words1 (b : Pre1) : Vector K (2 ^ (shape1 b).n) := stackVector _ (c2At b.pre.s c b.pre.w b.front)

/-- `F`, the stream, the claims on `C1` and `F` and `C1`'s opening, which the run computes between `C2`'s commitment
and its point. -/
abbrev Mid1 (b : Pre1) : Type :=
  Spec.LeanPcs.Prover.Committed (stackShape b.pre.s.layout f) × Bytes × Claim E × Claim E × Bytes

/-- **From `C2`'s commitment to its point.** -/
noncomputable def mid1 (b : Pre1) (r2 : Spec.LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (Mid1 b × Vector E (shape1 b).n) := do
  let stream ← (streamTail Rpm.queryPermutation b.pre.s c b.pre.w b.first.commitment r2 b.front b.ch : Rpm.Comp _)
  let fixed ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (stackShape b.pre.s.layout f)
    (stackVector _ (b.pre.s.fixed.getD · 0))) (b.pre.stop .prover)
  let k ← someOr (three <$> claimsOf Rpm.queryPermutation b.pre.s.layout b.pre.iv b.pre.choice.1.toList stream)
    (b.pre.stop .prover)
  let pf1 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation b.first (pointOf k.1.point _))
    (b.pre.stop (.opening 0))
  pure ((fixed, stream, k.1, k.2.2, pf1), pointOf k.2.1.point _)

/-- **After `C2`'s opening** the run makes `F`'s opening, then the verdict. -/
noncomputable def rest1 (b : Pre1) (second : Spec.LeanPcs.Prover.Committed (shape1 b))
    (p : Mid1 b × Vector E (shape1 b).n) (pf2 : Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let pf3 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation p.1.1 (pointOf p.1.2.2.2.1.point _))
    (b.pre.stop (.opening 2))
  frameS Rpm.queryPermutation c bytecode shape b.pre.root b.pre.choice
    ⟨p.1.2.1, #v[(Spec.LeanPcs.claimBytes _ b.first.commitment (b.first.claimAt (pointOf p.1.2.2.1.point _)),
        p.1.2.2.2.2),
      (Spec.LeanPcs.claimBytes _ second.commitment (second.claimAt p.2), pf2),
      (Spec.LeanPcs.claimBytes _ p.1.1.commitment (p.1.1.claimAt (pointOf p.1.2.2.2.1.point _)), pf3)]⟩

/-- **The staged experiment is the game of `C2`'s opening.** -/
theorem expS_eq1 : expS m c bytecode shape wit a = openingGame (shape1) (pre1 m c bytecode shape wit a) (words1 c)
    (mid1 c) (fun b ↦ b.pre.stop .prover) (fun b _ ↦ b.pre.stop (.opening 1)) (rest1 c bytecode shape) := by
  unfold expS openingGame pre1 pre0 mid1 rest1
  simp only [proveG_eq, bind_assoc]
  refine bind_congr fun b ↦ ?_
  unfold proveF
  simp only [bind_assoc]
  refine bind_congr fun iv ↦ ?_
  rcases Setup.new c bytecode shape (Spec.LeanPcs.digestBytes b.1.root) with _ | s
  · simp only [Base.throw_bind']
  rcases wit b.2.1 b.2.2 with _ | w
  · simp only [Base.throw_bind']
  simp only [pure_bind, bind_assoc]
  rfl

/-! ## `F`'s opening -/

/-- `C1`, `C2` and the stream, which the run fixes before `F`'s commitment in the prover. -/
structure Pre2 where
  pre : Pre
  first : Spec.LeanPcs.Prover.Committed (stackShape pre.s.layout c1)
  second : Spec.LeanPcs.Prover.Committed (stackShape pre.s.layout c2)
  stream : Bytes

/-- **Before `F`'s commitment in the prover.** -/
noncomputable def pre2 : ExceptT IOut Rpm.Comp Pre2 := do
  let b ← pre1 m c bytecode shape wit a
  let second ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (shape1 b) (words1 c b)) (b.pre.stop .prover)
  let stream ← (streamTail Rpm.queryPermutation b.pre.s c b.pre.w b.first.commitment second.commitment b.front
    b.ch : Rpm.Comp _)
  pure ⟨b.pre, b.first, second, stream⟩

/-- `F`'s shape. -/
abbrev shape2 (b : Pre2) : Spec.LeanPcs.Shape := stackShape b.pre.s.layout f

/-- `F`'s words. -/
abbrev words2 (b : Pre2) : Vector K (2 ^ (shape2 b).n) := stackVector _ (b.pre.s.fixed.getD · 0)

/-- The claims on `C1` and `C2` and their openings, which the run computes between `F`'s commitment and its point. -/
abbrev Mid2 : Type := Claim E × Claim E × Bytes × Bytes

/-- **From `F`'s commitment to its point.** -/
noncomputable def mid2 (b : Pre2) (_ : Spec.LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (Mid2 × Vector E (shape2 b).n) := do
  let k ← someOr (three <$> claimsOf Rpm.queryPermutation b.pre.s.layout b.pre.iv b.pre.choice.1.toList b.stream)
    (b.pre.stop .prover)
  let pf1 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation b.first (pointOf k.1.point _))
    (b.pre.stop (.opening 0))
  let pf2 ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation b.second (pointOf k.2.1.point _))
    (b.pre.stop (.opening 1))
  pure ((k.1, k.2.1, pf1, pf2), pointOf k.2.2.point _)

/-- **After `F`'s opening** the run gives the verdict. -/
noncomputable def rest2 (b : Pre2) (fixed : Spec.LeanPcs.Prover.Committed (shape2 b)) (p : Mid2 × Vector E (shape2 b).n)
    (pf3 : Bytes) : ExceptT IOut Rpm.Comp IOut :=
  frameS Rpm.queryPermutation c bytecode shape b.pre.root b.pre.choice
    ⟨b.stream, #v[(Spec.LeanPcs.claimBytes _ b.first.commitment (b.first.claimAt (pointOf p.1.1.point _)), p.1.2.2.1),
      (Spec.LeanPcs.claimBytes _ b.second.commitment (b.second.claimAt (pointOf p.1.2.1.point _)), p.1.2.2.2),
      (Spec.LeanPcs.claimBytes _ fixed.commitment (fixed.claimAt p.2), pf3)]⟩

/-- **The staged experiment is the game of `F`'s opening.** -/
theorem expS_eq2 : expS m c bytecode shape wit a = openingGame (shape2) (pre2 m c bytecode shape wit a) (words2)
    (mid2) (fun b ↦ b.pre.stop .prover) (fun b _ ↦ b.pre.stop (.opening 2)) (rest2 c bytecode shape) := by
  unfold expS openingGame pre2 pre1 pre0 mid2 rest2
  simp only [proveG_eq, bind_assoc]
  refine bind_congr fun b ↦ ?_
  unfold proveF
  simp only [bind_assoc]
  refine bind_congr fun iv ↦ ?_
  rcases Setup.new c bytecode shape (Spec.LeanPcs.digestBytes b.1.root) with _ | s
  · simp only [Base.throw_bind']
  rcases wit b.2.1 b.2.2 with _ | w
  · simp only [Base.throw_bind']
  simp only [pure_bind, bind_assoc]
  rfl

/-! ## The stops and the values -/

/-- `pre0` gives the setup of the root, an IV of the length of a chain state and the witness of the input. -/
def P0 (x : Pre) : Prop :=
  Setup.new c bytecode shape (Spec.LeanPcs.digestBytes x.root.root) = some x.s ∧ x.iv.length = Spec.Chain.stateBytes ∧
    wit x.choice.1 x.choice.2 = some x.w

/-- `pre1` gives what `pre0` gives and a channel that has absorbed what it read, with a chain state as its state. -/
def P1 (b : Pre1) : Prop :=
  P0 c bytecode shape wit b.pre ∧ b.ch.absorbed = b.ch.cursor ∧ b.ch.state.length = Spec.Chain.stateBytes

/-- The chain's rate has `136` bytes. -/
theorem always_chainRateWith_length (d : Bytes) :
    Always (Spec.Chain.chainRateWith Rpm.queryPermutation d) fun h ↦ h.length = 136 := by
  unfold Spec.Chain.chainRateWith
  exact PcsUse.always_map ((PcsUse.always_true _).mono fun s _ ↦ PcsUse.length_rateBytes s)

/-- **A round written leaves a channel that has absorbed what it read**, its state a chain state. -/
theorem always_writeRound (root : Bytes) (values : List E) (d : Draw) (ch : KeccakChannel) :
    Always (writeRound Rpm.queryPermutation root values d ch) fun r ↦
      r.2.absorbed = r.2.cursor ∧ r.2.state.length = Spec.Chain.stateBytes := by
  cases d with
  | plain =>
    simp only [writeRound, drawWith, KeccakChannel.sampleWith, map_bind, map_pure]
    exact PcsUse.always_bind (Pi2.Sound.always_chainStateWith_length _) fun st h ↦ ⟨rfl, h⟩
  | wide n =>
    simp only [writeRound, drawWith, KeccakChannel.sampleWideWith]
    refine PcsUse.always_bind (always_chainRateWith_length _) fun out h ↦ ⟨rfl, ?_⟩
    simp [h, Spec.Chain.stateBytes]

theorem not_refused_stop {k : Fin 3} {root : Root} {choice : Choice} {e : Stop} (h : e ≠ .opening k) :
    ¬ Refused k (stopAt root choice e) := fun h' ↦ h (Option.some.inj h')

theorem not_refused_opening {k j : Fin 3} {root : Root} {choice : Choice} (h : j ≠ k) :
    ¬ Refused k (stopAt root choice (.opening j)) := not_refused_stop fun h' ↦ h (Stop.opening.inj h')

theorem alwaysE_pre0 (k : Fin 3) : AlwaysE (pre0 m c bytecode shape wit a) fun z ↦ ¬ Refused k z := by
  unfold pre0 stage0
  refine alwaysE_bind (alwaysE_bind (alwaysE_lift _ _) fun p ↦ ?_) fun b ↦ ?_
  · obtain ⟨co, l⟩ := p
    rcases co with _ | root
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (not_refused_stop (by simp))
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  refine alwaysE_bind (alwaysE_lift _ _) fun iv ↦ ?_
  split
  · split
    · exact alwaysE_pure _ _
    · exact alwaysE_throw (not_refused_stop (by simp))
  · exact alwaysE_throw (not_refused_stop (by simp))

theorem alwaysOk_pre0 : AlwaysOk (pre0 m c bytecode shape wit a) (P0 c bytecode shape wit) := by
  unfold pre0
  refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
  refine alwaysOk_bind (alwaysOk_lift _ (Pi2.Sound.always_chainStateWith_length _)) fun iv hiv ↦ ?_
  split
  next s hs =>
    split
    next w hw => exact alwaysOk_pure ⟨hs, hiv, hw⟩
    · exact alwaysOk_throw _ _
  · exact alwaysOk_throw _ _

theorem alwaysE_pre1 (k : Fin 3) : AlwaysE (pre1 m c bytecode shape wit a) fun z ↦ ¬ Refused k z := by
  unfold pre1
  exact alwaysE_bind (alwaysE_pre0 m c bytecode shape wit a k) fun x ↦ alwaysE_bind
    (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦
      alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

theorem alwaysOk_pre1 : AlwaysOk (pre1 m c bytecode shape wit a) (P1 c bytecode shape wit) := by
  unfold pre1
  refine alwaysOk_bind (alwaysOk_pre0 m c bytecode shape wit a) fun x hx ↦
    alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
  exact alwaysOk_bind (alwaysOk_lift _ (always_writeRound _ _ _ _)) fun y hy ↦ alwaysOk_pure ⟨hx, hy⟩

theorem alwaysE_pre2 (k : Fin 3) : AlwaysE (pre2 m c bytecode shape wit a) fun z ↦ ¬ Refused k z := by
  unfold pre2
  exact alwaysE_bind (alwaysE_pre1 m c bytecode shape wit a k) fun b ↦ alwaysE_bind
    (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦
      alwaysE_pure _ _

theorem alwaysOk_pre2 : AlwaysOk (pre2 m c bytecode shape wit a) fun b ↦ P0 c bytecode shape wit b.pre := by
  unfold pre2
  exact alwaysOk_bind (alwaysOk_pre1 m c bytecode shape wit a) fun b hb ↦
    alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_pure hb.1

/-- A verdict is no opening refused. -/
theorem always_frameS (k : Fin 3) (root : Root) (choice : Choice) (proof : Security.Pi1.Proof) :
    Always (frameS Rpm.queryPermutation c bytecode shape root choice proof).run fun r ↦ ¬ Refused k (mergeE r) := by
  unfold frameS
  rw [liftM, Base.run_lift_bind]
  exact PcsUse.always_bind (PcsUse.always_true _) fun _ _ h ↦ by cases h

/-- After a stop or a verdict, no opening but those of `bad` is refused. -/
theorem always_someOr_bind {α : Type} (k : Fin 3) (x : Rpm.Comp (Option α)) {e : IOut} (he : ¬ Refused k e)
    {f : α → ExceptT IOut Rpm.Comp IOut} (hf : ∀ a, Always (f a).run fun r ↦ ¬ Refused k (mergeE r)) :
    Always (someOr x e >>= f).run fun r ↦ ¬ Refused k (mergeE r) := by
  rw [PcsUse.Honest.run_someOr_bind]
  refine PcsUse.always_bind (PcsUse.always_true _) fun o _ ↦ ?_
  rcases o with _ | a
  · exact he
  · exact hf a

/-! ## Each opening -/

/-- **`C1`'s opening is refused with probability at most leanPCS's completeness bound** of the calls before its
point. -/
theorem Pr_refused0_le (hv : ∀ x, P0 c bytecode shape wit x → (shape0 x).Valid) {Qpre Qmid : ℕ}
    (cpre : (pre0 m c bytecode shape wit a).run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ x, P0 c bytecode shape wit x → ∀ r1, (mid0 c x r1).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (expI m c bytecode shape wit a)) (Refused 0) ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) := by
  unfold expI
  rw [expS_eq0]
  refine openingGame_le _ _ _ _ _ _ _ (Refused 0) (P0 c bytecode shape wit) hv (alwaysE_pre0 m c bytecode shape wit a 0)
    (alwaysOk_pre0 m c bytecode shape wit a) (fun _ ↦ not_refused_stop (by simp)) (fun x r1 ↦ ?_)
    (fun x first p pf ↦ ?_) cpre cmid hQ
  · unfold mid0
    exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind
      (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind
        (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind
          (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_pure _ _
  · unfold rest0
    exact always_someOr_bind 0 _ (not_refused_opening (by decide)) fun _ ↦
      always_someOr_bind 0 _ (not_refused_opening (by decide)) fun _ ↦ always_frameS c bytecode shape 0 _ _ _

/-- **`C2`'s opening is refused with probability at most leanPCS's completeness bound** of the calls before its
point. -/
theorem Pr_refused1_le (hv : ∀ b, P1 c bytecode shape wit b → (shape1 b).Valid) {Qpre Qmid : ℕ}
    (cpre : (pre1 m c bytecode shape wit a).run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P1 c bytecode shape wit b → ∀ r2, (mid1 c b r2).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (expI m c bytecode shape wit a)) (Refused 1) ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) := by
  unfold expI
  rw [expS_eq1]
  refine openingGame_le _ _ _ _ _ _ _ (Refused 1) (P1 c bytecode shape wit) hv (alwaysE_pre1 m c bytecode shape wit a 1)
    (alwaysOk_pre1 m c bytecode shape wit a) (fun _ ↦ not_refused_stop (by simp)) (fun b r2 ↦ ?_)
    (fun b second p pf ↦ ?_) cpre cmid hQ
  · unfold mid1
    exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind
      (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind
        (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind
          (alwaysE_someOr _ (not_refused_opening (by decide))) fun _ ↦ alwaysE_pure _ _
  · unfold rest1
    exact always_someOr_bind 1 _ (not_refused_opening (by decide)) fun _ ↦ always_frameS c bytecode shape 1 _ _ _

/-- **`F`'s opening is refused with probability at most leanPCS's completeness bound** of the calls before its
point. -/
theorem Pr_refused2_le (hv : ∀ b : Pre2, P0 c bytecode shape wit b.pre → (shape2 b).Valid) {Qpre Qmid : ℕ}
    (cpre : (pre2 m c bytecode shape wit a).run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b : Pre2, P0 c bytecode shape wit b.pre → ∀ r3,
      (mid2 b r3).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (expI m c bytecode shape wit a)) (Refused 2) ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) := by
  unfold expI
  rw [expS_eq2]
  refine openingGame_le _ _ _ _ _ _ _ (Refused 2) (fun b : Pre2 ↦ P0 c bytecode shape wit b.pre) hv
    (alwaysE_pre2 m c bytecode shape wit a 2) (alwaysOk_pre2 m c bytecode shape wit a)
    (fun _ ↦ not_refused_stop (by simp)) (fun b r3 ↦ ?_)
    (fun b fixed p pf ↦ always_frameS c bytecode shape 2 _ _ _) cpre cmid hQ
  unfold mid2
  exact alwaysE_bind (alwaysE_someOr _ (not_refused_stop (by simp))) fun _ ↦ alwaysE_bind
    (alwaysE_someOr _ (not_refused_opening (by decide))) fun _ ↦ alwaysE_bind
      (alwaysE_someOr _ (not_refused_opening (by decide))) fun _ ↦ alwaysE_pure _ _

end Pi1.Proof.Game

end
