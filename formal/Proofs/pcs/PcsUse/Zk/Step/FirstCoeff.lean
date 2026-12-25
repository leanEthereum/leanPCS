module

public import PcsUse.Zk.Step.BadSplit

/-!
# The first round message is uniform given the history up to the opening's first challenge

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/FirstCoeff.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

Before the opening's first challenge the strategy of the honest table reads the masks of the
announced attempt only through the value it announces, the committed table's at the out-of-domain
point. Masks that are zero there and set the first round message's constant coefficient
(`ZkLayoutFacts.firstMessage`, at an out-of-domain point the layout admits: `OodOkIn`) can be added
to them: the masks' law is kept, the history is followed alike, and the coefficient moves by any
value. So, given that the strategy reaches the first challenge, the coefficient is uniform.

* `prEvent_and_eq_some_le_of_shift`: a value that shifts of the secret move by every element of
  a finite group, the law and an event kept, takes each value with probability at most the
  event's over the order of the group.
* `firstCoeff`: the first round message's constant coefficient that the masks give on a history
  of answers to `plant`, all refused but the last, and one answered `announce`.
* `firstCoeff_shift`: the shift of the masks, along a history with no mismatch.
* `firstCoeff_uniform`: the result. `firstCoeffHit_le` is its form for
  `Common.Interactive.secret_unpredictable`: no guess of an environment hits the coefficient but with
  probability its budget over `|E|`.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-- The first round message's constant coefficient is additive in the table (vendored
`FirstMessage.lean`). -/
theorem firstMessage_add {m : Nat} (epsilon : E) (point oodPoint : List E)
    (a b : Vector K (2 ^ m)) :
    (LeanVM.Prover.prodRound (level0Fold epsilon point oodPoint (addWords a b) [])).headD 0 =
      (LeanVM.Prover.prodRound (level0Fold epsilon point oodPoint a [])).headD 0 +
        (LeanVM.Prover.prodRound (level0Fold epsilon point oodPoint b [])).headD 0 := by
  rw [List.headD_eq_getD, List.headD_eq_getD, List.headD_eq_getD]
  exact prodRound_getD_plus _ (arrayPlus_stackTableA a b).2.2 0

/-! ## A value that shifts of the secret move is uniform -/

section Shift

variable {Ω G : Type}

/-- **The values of a function split an event**: summed over the values, the probabilities of an
event with each value of a partial function are at most the event's. -/
theorem sum_prEvent_and_eq_some_le [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G) :
    ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ Pr{let ω ← μ}[R ω] := by
  classical
  calc ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g]
      = ∑ g : G, ∑' ω, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        Finset.sum_congr rfl fun g _ ↦ prEvent_eq_tsum_ite μ _
    _ = ∑' ω, ∑ g : G, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' ω, if R ω then Pr{let y ← μ}[y = ω] else 0 := by
        refine tsum_le_tsum fun ω ↦ ?_
        by_cases hR : R ω
        · simp only [hR, true_and, ↓reduceIte]
          cases F ω with
          | none => simp
          | some x => simp
        · simp [hR]
    _ = Pr{let ω ← μ}[R ω] := (prEvent_eq_tsum_ite μ R).symm

/-- **A value that shifts of the secret move is uniform.** Let `F` be a partial function of the
secret with values in a finite group. If for each `c` of the group a map of the secrets keeps
their law and the event `R`, and adds `c` to `F`, then `R` holds with `F` at a given value with
probability at most that of `R` over the order of the group. -/
theorem prEvent_and_eq_some_le_of_shift [AddGroup G] [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G)
    (hshift : ∀ c : G, ∃ m : Ω → Ω, m <$> μ =ᵈ μ ∧
      ∀ ω, (R ω ↔ R (m ω)) ∧ F (m ω) = (F ω).map (· + c))
    (g : G) :
    Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * Pr{let ω ← μ}[R ω] := by
  have heq : ∀ g' : G,
      Pr{let ω ← μ}[R ω ∧ F ω = some g'] = Pr{let ω ← μ}[R ω ∧ F ω = some g] := fun g' ↦ by
    obtain ⟨m, hm, hmR⟩ := hshift (-g' + g)
    refine (prEvent_congr μ _ _ fun ω ↦ ?_).trans
      ((prEvent_map μ m fun ω ↦ R ω ∧ F ω = some g).symm.trans (hm.prEvent_eq _))
    rw [(hmR ω).2, ← (hmR ω).1]
    refine and_congr_right fun _ ↦ ?_
    cases F ω with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨by rintro rfl; exact add_neg_cancel_left x g,
        fun h ↦ add_right_cancel (h.trans (add_neg_cancel_left g' g).symm)⟩
  have hsum := sum_prEvent_and_eq_some_le μ R F
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (ENNReal.mul_le_iff_le_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).mp hsum

end Shift

/-! ## The first round message's constant coefficient on a history -/

/-- **The first round message's constant coefficient of an opening**, from the masks of its
commitment, a batching challenge and the history after the accepted answer to `plant`: if the
history is one answered `announce`, the constant coefficient of the first round polynomial of
level `0` of the table the honest prover opens. None on another history. -/
def openingCoeff {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (masks : Vector K (2 ^ (n + 2))) (ε : E) :
    GHistory n → Option E
  | [⟨.announce _, some (p, v, z')⟩] =>
    some ((prodRound (level0Fold ε (ZkLayout.point p).toList z'
      ((realPick n data).opened masks z' p v) [])).headD 0)
  | _ => none

/-- **The first round message's constant coefficient that the masks give on a history**, at a
batching challenge. On a history of answers to `plant`, all refused but the last, then one
answered `announce`, it is that of the opening (`openingCoeff`) on the masks of the accepted
attempt. None on another history, or if the masks are too few. -/
def firstCoeff {n : Nat} (data : Vector K (ZkLayout.dataLen n)) :
    List (Vector K (2 ^ (n + 2))) → GHistory n → E → Option E
  | [], _, _ => none
  | _ :: _, [], _ => none
  | masks :: rest, ⟨.plant, z⟩ :: τ, ε =>
    if z.2.all fun x ↦ !inK x then openingCoeff data masks ε τ else firstCoeff data rest τ ε
  | _ :: _, ⟨.announce _, _⟩ :: _, _ => none
  | _ :: _, ⟨.iop _, _⟩ :: _, _ => none

/-- At a `plant` answer, `firstCoeff` uses the first masks if accepted, else moves to the next. -/
theorem firstCoeff_cons_plant {n : Nat} (data : Vector K (ZkLayout.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2))))
    (z : List E × List E) (τ : GHistory n) (ε : E) :
    firstCoeff data (masks :: rest) (⟨.plant, z⟩ :: τ) ε =
      if z.2.all fun x ↦ !inK x then openingCoeff data masks ε τ
      else firstCoeff data rest τ ε := rfl

/-- The opening has no first round message on a history that is not one answered `announce`. -/
theorem openingCoeff_eq_none {n : Nat} (data : Vector K (ZkLayout.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) (ε : E) {τ : GHistory n}
    (h : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      τ ≠ [⟨.announce o, some (p, v, z')⟩]) :
    openingCoeff data masks ε τ = none := by
  unfold openingCoeff
  split
  · exact absurd rfl (h _ _ _ _)
  · rfl

/-- **The out-of-domain points that a history announces are admitted by the layout**
(`ZkLayout.oodOk`). -/
def OodOkIn {n : Nat} (τ : GHistory n) : Prop :=
  ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ → ZkLayout.oodOk z'

/-- A history's tail announces admitted points if the history does. -/
theorem OodOkIn.of_cons {n : Nat} {y : (q : GMove n) × q.Answer} {τ : GHistory n}
    (h : OodOkIn (y :: τ)) : OodOkIn τ :=
  fun o p v z' hm ↦ h o p v z' (List.mem_cons_of_mem _ hm)

/-- An answer to `plant` announces no point. -/
theorem OodOkIn.cons_plant {n : Nat} (z : List E × List E) {τ : GHistory n} (h : OodOkIn τ) :
    OodOkIn (⟨.plant, z⟩ :: τ) := by
  intro o p v z' hm
  rcases List.mem_cons.mp hm with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · exact h o p v z' he

/-! ## The strategy up to the opening's first challenge -/

/-- A mismatch stays with an answer to `plant` before the history. -/
theorem Mismatch.cons_plant {n : Nat} {data : Vector K (ZkLayout.dataLen n)} {τ : GHistory n}
    (z : List E × List E) (h : Mismatch data τ) : Mismatch data (⟨.plant, z⟩ :: τ) := by
  rcases h with ⟨z₀, hz₀, h⟩ | ⟨o, p, v, z', hmem, h | ⟨z₀, hz₀, h⟩⟩
  · exact .inl ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩
  · exact .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
      .inr ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩⟩

/-- The prover's first move on a table is to ask the batching challenge. -/
theorem tableMoves_eq_query (levels : List LeanPcs.Level) (m logInvRate : Nat)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k, tableMoves levels m logInvRate point oodPoint table = .query .sample k :=
  ⟨_, rfl⟩

/-- **An attempt reaches the opening's first challenge after its answered announcement** exactly
when the announced value is the committed table's at the out-of-domain point. -/
theorem attemptMoves_reaches_sample {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (z : List E) (o : E) (p : Vector E n) (v : E)
    (z' : List E) :
    (attemptMoves pick logInvRate masks z).Reaches [⟨.announce o, some (p, v, z')⟩]
        (.iop .sample) ↔
      o = evalWords (pick.committed masks) z := by
  unfold attemptMoves
  constructor
  · intro h
    by_contra ho
    exact Rpm.Free.not_reaches_query_cons_of_ne (fun h' ↦ ho (GMove.announce.inj h')) h
  · rintro rfl
    rw [Rpm.Free.reaches_query_cons_self_iff]
    obtain ⟨k, hk⟩ := tableMoves_eq_query (zkLevels n logInvRate) (n + 2) logInvRate
      (ZkLayout.point p).toList z' (pick.opened masks z' p v)
    show (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (ZkLayout.point p).toList z'
      (pick.opened masks z' p v))).Reaches [] (.iop .sample)
    rw [hk, iopMoves]
    exact Rpm.Free.reaches_query_nil_iff.mpr rfl

/-- **Shifting the masks `i` by `ρ` moves the first round message by `c`** along `τ`: for all
masks, whether the strategy of the honest table reaches the opening's first challenge is kept, and
the first round message's constant coefficient at `ε` moves by `c`. -/
def FirstCoeffShift {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (ε c : E)
    (τ : GHistory n) (i : Nat) (ρ : Vector K (2 ^ (n + 2))) : Prop :=
  ∀ l, ((gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ↔
      (gameStrategy (realPick n data) logInvRate
        (l.modify i fun masks ↦ addWords masks ρ)).Reaches τ (.iop .sample)) ∧
    firstCoeff data (l.modify i fun masks ↦ addWords masks ρ) τ ε =
      (firstCoeff data l τ ε).map (· + c)

/-- **The announced attempt's masks shifted** (`ZkLayoutFacts.firstMessage`): after an accepted
answer `z` to `plant` and an answer to `announce` at an admitted point, along a history with no
mismatch, some masks added to the first move the first round message by `c` and keep the
announced value. -/
theorem firstCoeffShift_attempt {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (ε : E) (hε : ε ≠ 0) (c : E) (z : List E × List E)
    (o : E) (p : Vector E n) (v : E) (z' : List E)
    (hτ : ¬Mismatch data [⟨.plant, z⟩, ⟨.announce o, some (p, v, z')⟩])
    (hzok : ZkLayout.oodOk z') (hacc : (z.2.all fun x ↦ !inK x) = true) :
    ∃ ρ, FirstCoeffShift logInvRate data ε c
      [⟨.plant, z⟩, ⟨.announce o, some (p, v, z')⟩] 0 ρ := by
  have hz : z.1 = z.2 ∧ z.1.length = n + 2 := by
    by_contra hne
    exact hτ (.inl ⟨z, List.mem_cons_self, by tauto⟩)
  have hz' : z.1 = z' := by
    by_contra hne
    exact hτ (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ List.mem_cons_self,
      .inr ⟨z, List.mem_cons_self, hacc, hne⟩⟩)
  have hood : ∀ x ∈ z', inK x = false := fun x hx ↦ by
    have := List.all_eq_true.mp hacc x (by rw [← hz.1, hz']; exact hx)
    simpa using this
  obtain ⟨ρ, hρ, hc⟩ := ZkLayoutFacts.firstMessage hvalid p z' (hz' ▸ hz.2) hood hzok ε hε c
  have htable : ∀ masks, ZkLayout.table data (addWords masks ρ) =
      addWords (ZkLayout.table data masks) (ZkLayout.table (Vector.replicate _ 0) ρ) :=
    fun masks ↦ by rw [← table_add, addWords_zero]
  refine ⟨ρ, fun l ↦ ?_⟩
  cases l with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons masks rest =>
    rw [List.modify_zero_cons]
    constructor
    · simp only [gameStrategy]
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff,
        ite_eq_left hacc, ite_eq_left hacc, attemptMoves_reaches_sample,
        attemptMoves_reaches_sample]
      show o = evalWords (ZkLayout.table data masks) z.1 ↔
        o = evalWords (ZkLayout.table data (addWords masks ρ)) z.1
      rw [htable, evalWords_add, hz', hρ, add_zero]
    · rw [firstCoeff_cons_plant, firstCoeff_cons_plant, ite_eq_left hacc, ite_eq_left hacc]
      show some ((prodRound (level0Fold ε (ZkLayout.point p).toList z'
          (ZkLayout.table data (addWords masks ρ)) [])).headD 0) =
        some ((prodRound (level0Fold ε (ZkLayout.point p).toList z'
          (ZkLayout.table data masks) [])).headD 0 + c)
      rw [htable, firstMessage_add, hc]

/-- After a refused answer to `plant`, a shift of the masks `i` of the rest is one of the masks
`i + 1`. -/
theorem firstCoeffShift_refused {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {ε c : E} {z : List E × List E} (hacc : ¬(z.2.all fun x ↦ !inK x) = true) {τ : GHistory n}
    {i : Nat} {ρ : Vector K (2 ^ (n + 2))} (h : FirstCoeffShift logInvRate data ε c τ i ρ) :
    FirstCoeffShift logInvRate data ε c (⟨.plant, z⟩ :: τ) (i + 1) ρ := by
  intro l
  cases l with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons masks rest =>
    rw [List.modify_succ_cons]
    constructor
    · simp only [gameStrategy]
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff,
        ite_eq_right hacc, ite_eq_right hacc]
      exact (h rest).1
    · rw [firstCoeff_cons_plant, firstCoeff_cons_plant, ite_eq_right hacc, ite_eq_right hacc]
      exact (h rest).2

/-- **A shift of the masks of the announced attempt moves the first round message.** Along a
history with no mismatch, whose announced out-of-domain points the layout admits, that gives a
first round message, at a batching challenge that is not zero, for each `c` some masks added to those of one attempt keep whether the strategy of the
honest table reaches the opening's first challenge, and add `c` to the first round message's
constant coefficient. -/
theorem firstCoeff_shift {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (ε : E) (hε : ε ≠ 0) (c : E) :
    ∀ τ : GHistory n, ¬Mismatch data τ → OodOkIn τ →
      (∀ l, firstCoeff data l τ ε = none) ∨
        ∃ (i : Nat) (ρ : Vector K (2 ^ (n + 2))), ∀ l,
          ((gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ↔
            (gameStrategy (realPick n data) logInvRate
              (l.modify i fun masks ↦ addWords masks ρ)).Reaches τ (.iop .sample)) ∧
          firstCoeff data (l.modify i fun masks ↦ addWords masks ρ) τ ε =
            (firstCoeff data l τ ε).map (· + c)
  | [], _, _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.announce o, r⟩ :: τ, _, _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.iop move, r⟩ :: τ, _, _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.plant, z⟩ :: τ, hτ, hok => by
    by_cases hacc : (z.2.all fun x ↦ !inK x) = true
    · by_cases hshape : ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
          τ = [⟨.announce o, some (p, v, z')⟩]
      · obtain ⟨o, p, v, z', rfl⟩ := hshape
        obtain ⟨ρ, hρ⟩ := firstCoeffShift_attempt hvalid data ε hε c z o p v z' hτ
          (hok o p v z' (List.mem_cons_of_mem _ List.mem_cons_self)) hacc
        exact .inr ⟨0, ρ, hρ⟩
      · refine .inl fun l ↦ ?_
        cases l with
        | nil => rfl
        | cons masks rest =>
          rw [firstCoeff_cons_plant, ite_eq_left hacc]
          exact openingCoeff_eq_none data masks ε fun o p v z' h ↦ hshape ⟨o, p, v, z', h⟩
    · rcases firstCoeff_shift hvalid data ε hε c τ (fun h ↦ hτ (h.cons_plant z)) hok.of_cons with
        h | ⟨i, ρ, h⟩
      · refine .inl fun l ↦ ?_
        cases l with
        | nil => rfl
        | cons masks rest =>
          rw [firstCoeff_cons_plant, ite_eq_right hacc]
          exact h rest
      · exact .inr ⟨i + 1, ρ, firstCoeffShift_refused (ρ := ρ) hacc h⟩

/-! ## The result -/

/-- **The first round message is uniform given the history up to the opening's first
challenge.** Among the masks whose strategy reaches the opening's first challenge after a history
with no mismatch whose announced out-of-domain points the layout admits, each value of the first round message's constant coefficient, at a batching
challenge that is not zero, has probability at most `1 / |E|`. -/
theorem firstCoeff_uniform {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) (hτ : ¬Mismatch data τ)
    (hok : OodOkIn τ) (ε : E) (hε : ε ≠ 0) (g : E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ∧
          firstCoeff data l τ ε = some g] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample)] := by
  by_cases hnone : ∀ l, firstCoeff data l τ ε = none
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l h ↦ by
      rw [hnone l] at h
      exact nomatch h.2]
    exact zero_le
  · refine prEvent_and_eq_some_le_of_shift _ _ _ (fun c ↦ ?_) g
    rcases firstCoeff_shift hvalid data ε hε c τ hτ hok with h | ⟨i, ρ, h⟩
    · exact absurd h hnone
    · exact ⟨fun l ↦ l.modify i fun masks ↦ addWords masks ρ,
        masksLaw_modify_evalDistEq i
          (Function.Involutive.bijective fun masks ↦ addWords_cancel_right masks ρ), h⟩

/-- **A guess hits the first round message**: the move reached is the opening's first challenge,
the history before it has no mismatch and announces out-of-domain points the layout admits, and
the guess is a batching challenge that is not zero with the first round message's constant
coefficient that the masks give at it. -/
def FirstCoeffHit {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (l : List (Vector K (2 ^ (n + 2))))
    (τ : GHistory n) (q : GMove n) (guess : E × E) : Prop :=
  q = .iop .sample ∧ ¬Mismatch data τ ∧ OodOkIn τ ∧ guess.1 ≠ 0 ∧
    firstCoeff data l τ guess.1 = some guess.2

/-- **No guess hits the first round message but with probability `1 / |E|`**, given that the
strategy of the honest table reaches the move after the history. -/
theorem firstCoeffHit_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) (q : GMove n) (guess : E × E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ q ∧
          FirstCoeffHit data l τ q guess] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ q] := by
  by_cases h : q = .iop .sample ∧ ¬Mismatch data τ ∧ OodOkIn τ ∧ guess.1 ≠ 0
  · obtain ⟨rfl, hτ, hok, hε⟩ := h
    exact (prEvent_mono _ _ _ fun l hl ↦ ⟨hl.1, hl.2.2.2.2.2⟩).trans
      (firstCoeff_uniform hvalid data τ hτ hok guess.1 hε guess.2)
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l hl ↦
      h ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩]
    exact zero_le

/-! ## The coefficient is the one the strategy sends -/

/-- **The prover's first two moves on a table**: it asks the batching challenge `ε`, then sends
the constant coefficient of the first round polynomial of level `0`. -/
theorem tableMoves_eq_sample_send {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Whir.initialFold)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k : E → Unit → Rpm.Free (Move Word) Move.Answer Unit,
      tableMoves (first :: rest) m logInvRate point oodPoint table =
        .query .sample fun ε ↦
          .query (.send ((prodRound (level0Fold ε point oodPoint table [])).headD 0)) (k ε) := by
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Whir.initialFold := hfold
  exact ⟨_, rfl⟩

end LeanPcs.Zk.Masked

end
