-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Generalises membership's chain
-- (`Proofs/membership/Membership/Soundness/ChainBad.lean`) to `n` rounds and to π1's wide draws.
module

public import Pi1.Sound.Rate.Fresh
public import Pi1.Rounds.Rbr
public import LeanPcs.Sound.Extractor

/-!
# A Fiat–Shamir chain of `n` rounds

π1's verifier (`Spec.Pi1.KeccakChannel`) hashes, for each round `j`, its state (40 bytes) and the stream's bytes read
since the last draw (round `j`'s **chunk**), and draws the round's challenges from the hash's rate; the next state is
the rate's first 40 bytes (`stateOfA`); the first state is the hash of the **label** (`name ‖ iv ‖ public input`). A **chain
specification** (`ChainSpec`) gives, for each round: its chunk's commitment, if any (a shape, a root and an
out-of-domain answer the chunk names), the values the round-by-round argument reads in it, and its challenges read
off a rate answer; and the statement a label names.

A round-by-round PIOP on its rounds (`Pi1.Rounds.RbrPiop S.rounds St Words`) reads the opened transcript: each round's
words under its commitment, its values, its challenges. **`chainBad`**: a message's first rate answer `a` is bad when,
for some round `j`, the message is a chain message whose `j` previous chain messages and label the evaluations before
it give (`walk`, by states), and for some choice of words under the commitments the messages name (`choices`: the sole
candidate of leanPCS's level-0 list that fits the commitment's out-of-domain answer on the point as far as the
evaluations know it, `survOf`, in each of two readings of the word), `a`'s challenges turn round `j`'s state from lost
to won. **`card_chainBad_le`**: at most `Σ_(j < n) (Π_(k ≤ j) L k) · B j` answers, `L k` round `k`'s choices (two
with a commitment, one without) and `B j` the rate answers turning round `j`.
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds

/-- **A commitment's words**: their number of variables and the words. -/
abbrev Words : Type := (n : ℕ) × Vector K (2 ^ n)

/-- **A Fiat–Shamir chain specification** on statements `St`. -/
structure ChainSpec (St : Type) where
  /-- The rounds, as the round-by-round argument sees them. -/
  rounds : List RoundSpec
  /-- Round `k`'s commitment named in its chunk: its shape, its root and out-of-domain answer. -/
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

/-- **The chain's (SHAKE256) evaluation whose state is `st`**, the first found. -/
def prevR (H : RateEvals) (st : Bytes) : Option (Bytes × RateAns) :=
  H.find? fun p ↦ p.1.getLast? == some shakeTag && stateOfA p.2 == st

/-- **Walking `k` chain messages back** from the chain message `x` (without its suffix byte): the label and the `k`
messages before `x` with their answers, oldest first. -/
def walk (H : RateEvals) : ℕ → Bytes → Option (Bytes × List (Bytes × RateAns))
  | 0, x => (prevR H (x.take Spec.Pi1.stateBytes)).map fun p ↦ (p.1.dropLast, [])
  | k + 1, x => do
    let p ← prevR H (x.take Spec.Pi1.stateBytes)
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

/-- **The out-of-domain point of a root** at `n` variables, as far as `H` answers it. -/
abbrev ptOf (H : RateEvals) (n : ℕ) (r : Digest320) : List (Option E) := LeanPcs.pointOf (ansOf H) n r

/-- **The sole survivor's words**: the words of the one candidate of `W` that fits `v` on `p`, if there is one. -/
def soleOf (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E)) (v : E) :
    Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q, LeanPcs.survivors shape.n shape.logInvRate (LeanPcs.thr0 shape) W p v = {q} ∧ q.values = w}

/-- **The words the extractor may read under a commitment**, as far as `H` answers: the sole survivor's of the word
under the root, and of the word under no answer, on the out-of-domain point as far as `H` knows it. -/
noncomputable def survOf (shape : Spec.LeanPcs.Shape) (H : RateEvals) (cm : Spec.LeanPcs.Commitment) :
    Set (Vector K (2 ^ shape.n)) :=
  soleOf shape (LeanPcs.wordUnder (ansOf H) shape cm.root) (ptOf H shape.n cm.root) cm.oodValue ∪
    soleOf shape (LeanPcs.wordUnder (fun _ ↦ none) shape cm.root) (ptOf H shape.n cm.root) cm.oodValue

/-- A sole survivor's words are at most one. -/
theorem soleOf_subsingleton (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E))
    (v : E) : (soleOf shape W p v).Subsingleton := by
  rintro w ⟨q, hq, rfl⟩ w' ⟨q', hq', rfl⟩
  rw [hq] at hq'
  rw [Set.singleton_eq_singleton_iff.mp hq']

/-- **At most two words under a commitment.** -/
theorem survOf_facts (shape : Spec.LeanPcs.Shape) (H : RateEvals) (cm : Spec.LeanPcs.Commitment) :
    (survOf shape H cm).Finite ∧ (survOf shape H cm).ncard ≤ 2 := by
  have h : ∀ W, (soleOf shape W (ptOf H shape.n cm.root) cm.oodValue).Finite ∧
      (soleOf shape W (ptOf H shape.n cm.root) cm.oodValue).ncard ≤ 1 := fun W ↦
    ⟨(soleOf_subsingleton _ _ _ _).finite, Set.ncard_le_one_iff_subsingleton.mpr (soleOf_subsingleton _ _ _ _)⟩
  obtain ⟨hf1, hn1⟩ := h (LeanPcs.wordUnder (ansOf H) shape cm.root)
  obtain ⟨hf2, hn2⟩ := h (LeanPcs.wordUnder (fun _ ↦ none) shape cm.root)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

/-- **Round `k`'s choices of words**, its chunk `chunk`: the words under the commitment it names (`survOf`), none
without a commitment. -/
noncomputable def ChainSpec.choices (H : RateEvals) (k : ℕ) (chunk : Bytes) : Set (Option Words) :=
  match S.commit k chunk with
  | none => {none}
  | some (sh, cm) => (fun w ↦ some ⟨sh.n, w⟩) '' survOf sh H cm

/-- The choices of the chain messages `xs` (without their suffix byte), in order. -/
noncomputable def ChainSpec.choiceList (H : RateEvals) (xs : List Bytes) : List (Set (Option Words)) :=
  xs.zipIdx.map fun (x, k) ↦ S.choices H k (x.drop Spec.Pi1.stateBytes)

/-- **The opened rounds** of chain messages with their answers, at a choice of words `ws`. -/
def ChainSpec.opened (ws : List (Option Words)) (msgs : List (Bytes × RateAns)) : Op Words :=
  msgs.zipIdx.map fun ((x, a), k) ↦ ((ws.getD k none, S.values k (x.drop Spec.Pi1.stateBytes)), S.chals k a)

/-- Round `j`'s opened message, the chain message `x`, at a choice of words. -/
def ChainSpec.openedAt (ws : List (Option Words)) (j : ℕ) (x : Bytes) : Option Words × List E :=
  (ws.getD j none, S.values j (x.drop Spec.Pi1.stateBytes))

/-! ## The bad answers -/

variable (R : RbrPiop S.rounds St Words)

/-- **Round `j`'s bad answers**: `m` a chain message whose `j` previous messages and label `H` gives, and a choice of
words under the commitments they name (`choices`) with which `a`'s challenges turn round `j` from lost to won. -/
def BadAt (j : ℕ) (H : RateEvals) (m : Bytes) (a : RateAns) : Prop :=
  m.getLast? = some shakeTag ∧ ∃ lab prev, walk H j m.dropLast = some (lab, prev) ∧ ∃ s, S.label lab = some s ∧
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

end Pi1.Sound.Chain

end
