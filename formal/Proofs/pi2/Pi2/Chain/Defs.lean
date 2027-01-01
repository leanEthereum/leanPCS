-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Generalises membership's chain
-- (`Proofs/membership/Membership/Soundness/ChainBad.lean`) to `n` rounds and to wide draws.
module

public import PcsUse.Rate.Fresh
public import Pi2.Rounds
public import PcsUse.WordChain

/-!
# A Fiat–Shamir chain of `n` rounds

A verifier on a Keccak chain (`Spec.Transcript.KeccakChannel`) hashes, for each round `j`, its state (40 bytes) and the
stream's bytes read since the last draw (round `j`'s **chunk**), and draws the round's challenges from the hash's rate;
the next state is the rate's first 40 bytes (`stateOfA`); the first state is the hash of the **label**
(`name ‖ iv ‖ public input`). A **chain specification** (`ChainSpec`) gives, for each round: its chunk's commitment, if
any (a shape and the root the chunk names), the values the round-by-round argument reads in it, and its challenges read
off a rate answer; and the statement a label names.

A round-by-round PIOP on its rounds (`Pi2.Rounds.RbrPiop S.rounds St Words`) reads the opened transcript: each round's
words under its commitment, its values, its challenges. **`chainBad`**: a message's first rate answer `a` is bad when,
for some round `j`, the message is a chain message whose `j` previous chain messages and label the evaluations before
it give (`walk`, by states), and for some choice of words under the commitments the messages name (`choices`: the sole
candidate of the word under the root, leanPCS's level `0` being in the unique-decoding regime, `survOf`, in each of
two readings of the word), `a`'s challenges turn round `j`'s state from lost
to won. **`card_chainBad_le`**: at most `Σ_(j < n) (Π_(k ≤ j) L k) · B j` answers, `L k` round `k`'s choices (two
with a commitment, one without) and `B j` the rate answers turning round `j`.
-/

@[expose] public section

namespace Pi2.Chain

open Spec LeanVM.Parameters LeanPcs.Protocol LeanPcs Spec.LeanPcs PcsUse.Rate Pi2.Rounds
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec LeanVM.Parameters LeanPcs.Protocol LeanPcs Spec.LeanPcs PcsUse.Rate Pi2.Rounds LeanVM.Protocol

/-- **A commitment's words**: their number of variables and the words. -/
abbrev Words : Type := (n : ℕ) × Vector K (2 ^ n)

/-- **A Fiat–Shamir chain specification** on statements `St`. -/
structure ChainSpec (St : Type) where
  /-- The rounds, as the round-by-round argument sees them. -/
  rounds : List RoundSpec
  /-- Round `k`'s commitment named in its chunk: its shape and its root. -/
  commit : ℕ → Bytes → Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment)
  /-- The values round `k`'s chunk carries for the round-by-round argument. -/
  values : ℕ → Bytes → List E
  /-- Round `k`'s challenges, read off its rate answer. -/
  chals : ℕ → RateAns → List E
  /-- The statement a label names. -/
  label : Bytes → Option St
  /-- The shapes the commitments are at. -/
  shapes : List Spec.LeanPcs.Shape

variable {St : Type} (S : ChainSpec St)

/-! ## Walking the chain back -/

/-- **The chain's evaluation whose state is `st`**, the first found. -/
def prevR (H : RateEvals) (st : Bytes) : Option (Bytes × RateAns) :=
  H.find? fun p ↦ p.1.getLast? == some chainTag && stateOfA p.2 == st

/-- **Walking `k` chain messages back** from the chain message `x` (without its suffix byte): the label and the `k`
messages before `x` with their answers, oldest first. -/
def walk (H : RateEvals) : ℕ → Bytes → Option (Bytes × List (Bytes × RateAns))
  | 0, x => (prevR H (x.take Spec.Chain.stateBytes)).map fun p ↦ (p.1.dropLast, [])
  | k + 1, x => do
    let p ← prevR H (x.take Spec.Chain.stateBytes)
    let r ← walk H k p.1.dropLast
    pure (r.1, r.2 ++ [(p.1.dropLast, p.2)])

/-- A walk of depth `k` returns `k` previous messages. -/
theorem length_walk {H : RateEvals} : ∀ {k : ℕ} {x lab : Bytes} {prev : List (Bytes × RateAns)},
    walk H k x = some (lab, prev) → prev.length = k
  | 0, x, lab, prev, h => by
    simp only [walk, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    rfl
  | k + 1, x, lab, prev, h => by
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, -, r, hr, he⟩ := h
    have he' := Option.some.inj he
    obtain ⟨-, rfl⟩ := Prod.mk.inj he'
    rw [List.length_append, length_walk hr]
    rfl

/-! ## Candidates and the opened transcript -/

/-- The digests of rate evaluations. -/
def digests (H : RateEvals) : PcsUse.Evals := H.map fun p ↦ (p.1, p.2.digest)

/-- The answers of rate evaluations' digests. -/
abbrev ansOf (H : RateEvals) : Bytes → Option Digest320 := LeanPcs.Protocol.Rpm.lookupEval (digests H)

/-- The digests of a prefix's rate evaluations are its evaluations. -/
theorem lookupEval_digests (T' : LeanVM.PermutationTranscript) :
    LeanPcs.Protocol.Rpm.lookupEval (digests (rateEvals T')) = PcsUse.answersOf T' := by
  unfold digests
  rw [← pcsEvaluations_eq_map]
  rfl

/-- **The words the extractor may read under a commitment**, as far as `H` answers (`PcsUse.Words.survOf`): the sole
candidate of the word under its root, in each of two readings. -/
noncomputable abbrev survOf (shape : Spec.LeanPcs.Shape) (H : RateEvals) (cm : Spec.LeanPcs.Commitment) :
    Set (Vector K (2 ^ shape.n)) :=
  PcsUse.Words.survOf shape (ansOf H) cm.root

/-- **At most two words under a commitment.** -/
theorem survOf_facts (shape : Spec.LeanPcs.Shape) (H : RateEvals) (cm : Spec.LeanPcs.Commitment) :
    (survOf shape H cm).Finite ∧ (survOf shape H cm).ncard ≤ 2 :=
  PcsUse.Words.survOf_facts shape (ansOf H) cm.root

/-- **Round `k`'s choices of words**, its chunk `chunk`: the words under the commitment it names (`survOf`), none
without a commitment. -/
noncomputable def ChainSpec.choices (H : RateEvals) (k : ℕ) (chunk : Bytes) : Set (Option Words) :=
  match S.commit k chunk with
  | none => {none}
  | some (sh, cm) => (fun w ↦ some ⟨sh.n, w⟩) '' survOf sh H cm

/-- The choices of the chain messages `xs` (without their suffix byte), in order. -/
noncomputable def ChainSpec.choiceList (H : RateEvals) (xs : List Bytes) : List (Set (Option Words)) :=
  xs.zipIdx.map fun (x, k) ↦ S.choices H k (x.drop Spec.Chain.stateBytes)

/-- **The opened rounds** of chain messages with their answers, at a choice of words `ws`. -/
def ChainSpec.opened (ws : List (Option Words)) (msgs : List (Bytes × RateAns)) : Op Words :=
  msgs.zipIdx.map fun ((x, a), k) ↦ ((ws.getD k none, S.values k (x.drop Spec.Chain.stateBytes)), S.chals k a)

/-- Round `j`'s opened message, the chain message `x`, at a choice of words. -/
def ChainSpec.openedAt (ws : List (Option Words)) (j : ℕ) (x : Bytes) : Option Words × List E :=
  (ws.getD j none, S.values j (x.drop Spec.Chain.stateBytes))

/-! ## The bad answers -/

variable (R : RbrPiop S.rounds St Words)

/-- **Round `j`'s bad answers**: `m` a chain message whose `j` previous messages and label `H` gives, and a choice of
words under the commitments they name (`choices`) with which `a`'s challenges turn round `j` from lost to won. -/
def BadAt (j : ℕ) (H : RateEvals) (m : Bytes) (a : RateAns) : Prop :=
  m.getLast? = some chainTag ∧ ∃ lab prev, walk H j m.dropLast = some (lab, prev) ∧ ∃ s, S.label lab = some s ∧
    ∃ ws, List.Forall₂ (· ∈ ·) ws (S.choiceList H (prev.map Prod.fst ++ [m.dropLast])) ∧
      ¬ R.pre s (S.opened ws prev) (S.openedAt ws j m.dropLast) ∧
      R.post s (S.opened ws prev) (S.openedAt ws j m.dropLast) (S.chals j a)

/-- **The chain's bad answers.** -/
def chainBad : RateBadSet := fun H m a ↦ ∃ j < S.rounds.length, BadAt S R j H m a

/-! ## Counting -/

open Classical in
/-- **A union over a finite set.** -/
theorem card_exists_le {ι α : Type} [Fintype α] (C : Set ι) (hC : C.Finite) {n : ℕ}
    (hn : C.ncard ≤ n) (B : ι → α → Prop) {b : ℕ} (hB : ∀ i, (Finset.univ.filter (B i)).card ≤ b) :
    (Finset.univ.filter fun c ↦ ∃ i ∈ C, B i c).card ≤ n * b := by
  calc _ ≤ (hC.toFinset.biUnion fun i ↦ Finset.univ.filter (B i)).card := Finset.card_le_card fun c hc ↦ by
        obtain ⟨i, hi, hb⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_biUnion.mpr ⟨i, hC.mem_toFinset.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ i ∈ hC.toFinset, (Finset.univ.filter (B i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hC.toFinset, b := Finset.sum_le_sum fun i _ ↦ hB i
    _ = hC.toFinset.card * b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * b := Nat.mul_le_mul_right _ (by rw [← Set.ncard_eq_toFinset_card C hC]; exact hn)

open Classical in
/-- **A choice among finite sets**: a union over the lists of choices costs the product of the sets' sizes. -/
theorem card_forall₂_le {ι α : Type} [Fintype α] :
    ∀ (Cs : List (Set ι)) (Ns : List ℕ), List.Forall₂ (fun C n ↦ C.Finite ∧ C.ncard ≤ n) Cs Ns →
      ∀ (P : List ι → α → Prop) {b : ℕ}, (∀ ws, (Finset.univ.filter (P ws)).card ≤ b) →
        (Finset.univ.filter fun a ↦ ∃ ws, List.Forall₂ (· ∈ ·) ws Cs ∧ P ws a).card ≤ Ns.prod * b
  | [], [], _, P, b, hP => by
    refine (Finset.card_le_card fun a ha ↦ ?_).trans ((hP []).trans (by simp))
    obtain ⟨ws, hws, hp⟩ := (Finset.mem_filter.mp ha).2
    rw [List.forall₂_nil_right_iff.mp hws] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  | C :: Cs, n :: Ns, .cons ⟨hf, hn⟩ hrest, P, b, hP => by
    have ih := fun w ↦ card_forall₂_le Cs Ns hrest (fun ws ↦ P (w :: ws)) (fun ws ↦ hP (w :: ws))
    refine (Finset.card_le_card fun a ha ↦ ?_).trans
      ((card_exists_le C hf hn (fun w a ↦ ∃ ws, List.Forall₂ (· ∈ ·) ws Cs ∧ P (w :: ws) a) ih).trans
        (by rw [List.prod_cons, mul_assoc]))
    obtain ⟨ws, hws, hp⟩ := (Finset.mem_filter.mp ha).2
    rcases ws with _ | ⟨w, ws⟩
    · cases hws
    · obtain ⟨hw, hws'⟩ := List.forall₂_cons.mp hws
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, ws, hws', hp⟩

end Pi2.Chain

end
