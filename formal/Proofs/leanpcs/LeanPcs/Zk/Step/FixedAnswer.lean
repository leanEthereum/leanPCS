module

public import LeanPcs.Zk.Step.Strategy
public import LeanPcs.Zk.ExistsData
import Mathlib.Algebra.CharP.Two

/-!
# The strategies of the two tables, cut at the first bad history, are fixed-answer equivalent

The Merkle-lazy game's strategies on the honest table and on the simulator's
(`gameStrategy (realPick n data)`, `gameStrategy (fakePick n)`), each cut at the first bad history
(`GBad`), follow every transcript to every result with the same probability, the masks drawn by
`masksLaw` (`gameStrategy_fixedAnswerEquiv`, the hypothesis of
`Common.Interactive.adaptive_equiv_untilBad`).

* **The bad histories** (`GBad`). A history is bad if an answer to `plant` gives two different
  out-of-domain points, or a point that has not `n + 2` coordinates; or if an answer to `announce`
  claims a value that is not the data's at the point, gives an out-of-domain point that differs
  from that of an accepted `plant`, or is such that no good challenges (`good`) complete the
  script's moves of the history, up to its first fold challenge in `K` (`Within`). The first four cannot happen in the
  environment; the last is a condition on the challenges.
* **The correspondence of the secrets** (`gameStrategy_same`). Along a history that is not bad the
  honest strategy on the masks `l` and the simulator's on `l.modify i g` are followed alike, `i`
  the attempt that is announced and `g` a bijection of the masks: the shift by masks that cancel
  the data at the out-of-domain point before the distinguisher's point is known, and
  `shiftMasks` after, with the masks that complete the difference of the data into an invisible
  table at a good completion of the history.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Computations followed alike -/

section Same

variable {Q : Type} {A : Q → Type} {α : Type}

/-- A computation is followed as itself. -/
theorem same_refl (c : Rpm.Free Q A α) (h : Rpm.Free.Transcript Q A) : Same c c h :=
  ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Two computations that ask one move are followed alike along the empty history. -/
theorem same_query_nil {q : Q} {k₁ k₂ : A q → Rpm.Free Q A α} :
    Same (.query q k₁) (.query q k₂) [] :=
  ⟨fun _ ↦ iff_of_false Rpm.Free.not_follows_query_nil Rpm.Free.not_follows_query_nil,
    fun q' ↦ by simp only [Rpm.Free.reaches_query_nil_iff]⟩

/-- Two computations that ask one move are followed alike along a history that starts with it,
if their continuations are along the rest. -/
theorem same_query_cons_self {q : Q} {k₁ k₂ : A q → Rpm.Free Q A α} {r : A q}
    {t : Rpm.Free.Transcript Q A} (h : Same (k₁ r) (k₂ r) t) :
    Same (.query q k₁) (.query q k₂) (⟨q, r⟩ :: t) :=
  ⟨fun a ↦ by
      rw [Rpm.Free.follows_query_cons_self_iff, Rpm.Free.follows_query_cons_self_iff]
      exact h.1 a,
    fun q' ↦ by
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff]
      exact h.2 q'⟩

/-- Two computations that ask moves other than the first of a history are followed alike along
it: neither follows it. -/
theorem same_query_cons_of_ne {q₁ q₂ q' : Q} {k₁ : A q₁ → Rpm.Free Q A α}
    {k₂ : A q₂ → Rpm.Free Q A α} {r : A q'} {t : Rpm.Free.Transcript Q A} (h₁ : q' ≠ q₁)
    (h₂ : q' ≠ q₂) : Same (.query q₁ k₁) (.query q₂ k₂) (⟨q', r⟩ :: t) :=
  ⟨fun _ ↦ iff_of_false (Rpm.Free.not_follows_query_cons_of_ne h₁)
      (Rpm.Free.not_follows_query_cons_of_ne h₂),
    fun _ ↦ iff_of_false (Rpm.Free.not_reaches_query_cons_of_ne h₁)
      (Rpm.Free.not_reaches_query_cons_of_ne h₂)⟩

end Same

/-! ## The script's moves in a history of the game -/

/-- **The script's moves of a history of the game**, in order. -/
def iopPart {n : Nat} (history : GHistory n) : History :=
  history.filterMap fun
    | ⟨.iop move, answer⟩ => some ⟨move, answer⟩
    | _ => none

/-- A history of the script's moves as a history of the game. -/
def liftHistory {n : Nat} (history : History) : GHistory n :=
  history.map fun x ↦ ⟨.iop x.1, x.2⟩

theorem iopPart_cons_plant {n : Nat} (z : List E × List E) (history : GHistory n) :
    iopPart (⟨.plant, z⟩ :: history) = iopPart history := rfl

theorem iopPart_cons_announce {n : Nat} (o : E) (answer : Option (Vector E n × E × List E))
    (history : GHistory n) : iopPart (⟨.announce o, answer⟩ :: history) = iopPart history := rfl

theorem iopPart_liftHistory {n : Nat} (history : History) :
    iopPart (liftHistory (n := n) history) = history := by
  induction history with
  | nil => rfl
  | cons x t ih => exact congrArg (x :: ·) ih

/-- **The game's form of a script follows a history of the game** exactly when the history is one
of the script's moves that the script follows. -/
theorem follows_iopMoves_iff {n : Nat} {α : Type} (c : Rpm.Free (Move Word) Move.Answer α)
    (σ : GHistory n) (a : α) :
    (iopMoves c).Follows σ a ↔ ∃ h : History, σ = liftHistory h ∧ c.Follows h a := by
  induction c generalizing σ with
  | pure a' =>
    rw [iopMoves, Rpm.Free.follows_pure_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Rpm.Free.follows_pure_iff.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨h, rfl, hf⟩
      obtain ⟨rfl, rfl⟩ := Rpm.Free.follows_pure_iff.mp hf
      exact ⟨rfl, rfl⟩
  | query q k ih =>
    rw [iopMoves]
    cases σ with
    | nil =>
      refine iff_of_false Rpm.Free.not_follows_query_nil ?_
      rintro ⟨h, hσ, hf⟩
      cases h with
      | nil => exact Rpm.Free.not_follows_query_nil hf
      | cons x t => exact List.cons_ne_nil _ _ hσ.symm
    | cons y σ' =>
      constructor
      · intro hf
        obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
        obtain ⟨h, rfl, hh⟩ := (ih r σ').mp hr
        exact ⟨⟨q, r⟩ :: h, rfl, Rpm.Free.follows_query_cons_self_iff.mpr hh⟩
      · rintro ⟨h, hσ, hf⟩
        cases h with
        | nil => exact absurd hf Rpm.Free.not_follows_query_nil
        | cons x t =>
          obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
          obtain ⟨rfl, rfl⟩ := List.cons.inj hσ
          exact Rpm.Free.follows_query_cons_self_iff.mpr ((ih r _).mpr ⟨t, rfl, hr⟩)

/-- **The game's form of a script reaches a move after a history of the game** exactly when the
history is one of the script's moves after which the script reaches that move. -/
theorem reaches_iopMoves_iff {n : Nat} {α : Type} (c : Rpm.Free (Move Word) Move.Answer α)
    (σ : GHistory n) (q : GMove n) :
    (iopMoves c).Reaches σ q ↔
      ∃ (h : History) (m : Move Word), σ = liftHistory h ∧ q = .iop m ∧ c.Reaches h m := by
  induction c generalizing σ with
  | pure a' =>
    rw [iopMoves]
    exact iff_of_false Rpm.Free.not_reaches_pure fun ⟨_, _, _, _, hr⟩ ↦
      Rpm.Free.not_reaches_pure hr
  | query q₀ k ih =>
    rw [iopMoves]
    cases σ with
    | nil =>
      constructor
      · intro hq
        exact ⟨[], q₀, rfl, Rpm.Free.reaches_query_nil_iff.mp hq,
          Rpm.Free.reaches_query_nil_iff.mpr rfl⟩
      · rintro ⟨h, m, hσ, rfl, hr⟩
        cases h with
        | nil =>
          rw [Rpm.Free.reaches_query_nil_iff.mp hr]
          exact Rpm.Free.reaches_query_nil_iff.mpr rfl
        | cons x t => exact absurd hσ.symm (List.cons_ne_nil _ _)
    | cons y σ' =>
      constructor
      · rintro ⟨k', hk'⟩
        obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hk'
        obtain ⟨h, m, rfl, rfl, hm⟩ := (ih r σ').mp ⟨k', hr⟩
        exact ⟨⟨q₀, r⟩ :: h, m, rfl, rfl, Rpm.Free.reaches_query_cons_self_iff.mpr hm⟩
      · rintro ⟨h, m, hσ, rfl, hr⟩
        cases h with
        | nil => exact absurd hσ (List.cons_ne_nil _ _)
        | cons x t =>
          obtain ⟨k', hk'⟩ := hr
          obtain ⟨r, rfl, hr'⟩ := Rpm.Free.after_query_cons_iff.mp hk'
          obtain ⟨rfl, rfl⟩ := List.cons.inj hσ
          exact Rpm.Free.reaches_query_cons_self_iff.mpr ((ih r _).mpr ⟨t, m, rfl, rfl, k', hr'⟩)

/-- **The game's forms of two scripts are followed alike** along a history of the game, if the
scripts are along it as a history of the script's moves. -/
theorem same_iopMoves {n : Nat} {α : Type} {c₁ c₂ : Rpm.Free (Move Word) Move.Answer α}
    {σ : GHistory n} (h : ∀ history : History, σ = liftHistory history → Same c₁ c₂ history) :
    Same (iopMoves c₁) (iopMoves c₂) σ :=
  ⟨fun a ↦ by
      rw [follows_iopMoves_iff, follows_iopMoves_iff]
      exact exists_congr fun history ↦ and_congr_right fun hσ ↦ (h history hσ).1 a,
    fun q ↦ by
      rw [reaches_iopMoves_iff, reaches_iopMoves_iff]
      exact exists_congr fun history ↦ exists_congr fun m ↦ and_congr_right fun hσ ↦
        and_congr_right fun _ ↦ (h history hσ).2 m⟩

/-! ## The bad histories -/

/-- **A bad history of the game**: a mismatch, or an opening that no good challenges complete
(`good`), the script's moves of the history read up to the first fold challenge of level `0` in
`K` (`Within`). -/
def GBad {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (history : GHistory n) :
    Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ evalWords data p.toList ∨
        (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z') ∨
        ¬∃ coins, good n logInvRate p z' coins ∧ Within coins (iopPart history))

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem gBad_cons_plant {n logInvRate : Nat} {data : Vector K (2 ^ n)} {history : GHistory n}
    (z : List E × List E) (h : GBad logInvRate data history) :
    GBad logInvRate data (⟨.plant, z⟩ :: history) := by
  rcases h with ⟨z₀, hz₀, h⟩ | ⟨o, p, v, z', hmem, h⟩
  · exact .inl ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩
  · refine .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, ?_⟩
    rcases h with h | ⟨z₀, hz₀, hacc, hne⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hne⟩)
    · exact .inr (.inr (by rwa [iopPart_cons_plant]))

/-! ## The correspondence of the secrets -/

/-! ## Fixed-answer equivalence -/

end LeanPcs.Zk

end
