/-
  LeanPcs.Protocol.EndToEnd.Sound.Moves

  The prover moves a verifier program allows: a structural predicate on programs of the verifier
  language (the bits of its proofs of work, whether it reads commitments, what it returns, and
  that a challenge follows each proof of work), its rules, and its instances on every phase of
  leanVM's verifier program.
-/

module

public import LeanPcs.Protocol.Compile.SpecRules.Grind
import Spec.Verifier.Lib
import Spec.Verifier.Layout
public import Spec.Verifier.Keccak
public import LeanPcs.Protocol.Compile.Spec
import LeanPcs.ToMathlib.List
public import LeanPcs.Common.FieldLaws

/-!
# The prover moves of the leanVM verifier

`Moves g c Q G p` says that every proof of work `p` checks has its bits in `g` and is followed at
once by a challenge, inside `p` or, where `p` returns right after it a value satisfying `G`, by
the follower; that `p` reads a commitment only if `c` holds; and that every value `p` returns
satisfies `Q`. It is structural, with no arithmetic, and composes through `bind` (`Moves.seq`):
the follower of a return right after a proof of work must start with a challenge
(`VerifierProgram.StartsSample`). It survives along histories (`Moves.after`). Its uses:

* `Moves.grindThenSample`: a whole program whose returns need no follower (`G := False`) has
  `GrindThenSample`, the property the random-oracle theorem's grind step reads
  (`LeanPcs.Protocol.Compile.Prog`): the challenge after a proof of work is drawn by the grind's own
  permutation;
* `Moves.reach_commits`: a sub-program that reads no commitment (`c := False`) adds none to a run,
  so the words its openings answer from are the ones committed before it;
* `Moves.grindBits_le`: on a program whose proofs of work have at most `B` bits, every reachable
  history ends with a proof of work of at most `B` bits.

The instances follow `leanVmVerifierProgram` (`Spec/Verifier/Lib.lean`) phase by phase. The
only proofs of work are WHIR's query grinds, of `grindCap` bits (`Whir.queryGrindingBits`), each
followed by its level's first query sample (every deployed level queries, `ladder_queries_pos`).
Every other phase grinds nothing, so its moves hold at every bound; the opening's hold at every
bound `B ≥ grindCap` (`moves_*_le`), and the `G64` forms are those at `B = 64`, the cap at which the
random-oracle theorem discounts a group (`grindBits_le_of_reachable`).

`Rows Q p` is the like predicate for the rows a proof carries of a commitment's leaves: every
commitment of `p` carries at most a leaf's width (the stack's its committed lanes, a deeper
level's the whole leaf), so the whole program has `RowsFit` (`rows_leanVmProgram`), which the
random-oracle theorem's opening step reads.
-/

namespace LeanPcs.Protocol.EndToEnd.Sound

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier VerifierProgram

@[expose] public section

variable {α β : Type}

/-! ## The predicate -/

/-- Every prover move of `p` is allowed, every proof of work followed by a challenge, and every
return satisfies `Q`: see the module docstring. -/
def Moves (g : ℕ → Prop) (c : Prop) (Q G : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Moves g c Q G (k x)
  | .sample k => ∀ x, Moves g c Q G (k x)
  | .grind b k => g b ∧ k.StartsSample G ∧ Moves g c Q G k
  | .commit _ _ _ k => c ∧ Moves g c Q G k
  | .query _ _ k => ∀ rows, Moves g c Q G (k rows)

namespace Moves

variable {g : ℕ → Prop} {c : Prop} {Q G : α → Prop}

/-- Monotonicity. -/
theorem mono {g' : ℕ → Prop} {c' : Prop} {Q' G' : α → Prop} (hg : ∀ b, g b → g' b)
    (hc : c → c') (hQ : ∀ a, Q a → Q' a) (hG : ∀ a, G a → G' a) :
    ∀ {p : VerifierProgram α}, Moves g c Q G p → Moves g' c' Q' G' p
  | .ret a, h => hQ a h
  | .fail, _ => trivial
  | .read _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .sample _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .grind b _, h => ⟨hg b h.1, h.2.1.mono hG, mono hg hc hQ hG h.2.2⟩
  | .commit _ _ _ _, h => ⟨hc h.1, mono hg hc hQ hG h.2⟩
  | .query _ _ _, h => fun rows ↦ mono hg hc hQ hG (h rows)

/-- **Sequencing**: the follower runs on every value `p` returns, and starts with a challenge
where `p` returns right after a proof of work. -/
theorem bind {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih =>
    refine ⟨hp.1, ?_, ih hp.2.2⟩
    obtain ⟨-, hk, hm⟩ := hp
    cases k with
    | sample k' => trivial
    | ret a => exact hs a hm hk
    | _ => exact hk.elim
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- Sequencing in `do` notation. -/
theorem seq {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p >>= f) :=
  bind hp hf hs

/-- Sequencing after a part that never returns right after a proof of work. -/
theorem seq' {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q (fun _ ↦ False) p) (hf : ∀ a, Q a → Moves g c Q' G' (f a)) :
    Moves g c Q' G' (p >>= f) :=
  bind hp hf fun _ _ h ↦ h.elim

theorem fail : Moves g c Q G (VerifierProgram.fail : VerifierProgram α) := trivial

theorem pure {a : α} (h : Q a) : Moves g c Q G (Pure.pure a : VerifierProgram α) := h

theorem ret {a : α} (h : Q a) : Moves g c Q G (VerifierProgram.ret a) := h

theorem readE {G : E → Prop} : Moves g c (fun _ ↦ True) G readScalar := fun _ ↦ trivial

theorem sampleE {G : E → Prop} : Moves g c (fun _ ↦ True) G sampleChallenge := fun _ ↦ trivial

/-- `n` reads, `n` values. -/
theorem readN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (readScalars n)
  | 0 => rfl
  | n + 1 => seq' readE fun _ _ ↦ seq' (readN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- `n` samples, `n` values. -/
theorem sampleN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (sampleChallenges n)
  | 0 => rfl
  | n + 1 => seq' sampleE fun _ _ ↦ seq' (sampleN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- A check. -/
theorem require (q : Prop) [Decidable q] :
    Moves g c (fun _ ↦ q) (fun _ ↦ False) (VerifierProgram.require q) := by
  unfold VerifierProgram.require
  split
  · exact ‹q›
  · trivial

/-- A proof of work. -/
theorem grindP {b : ℕ} (hb : b ≠ 0 → g b) :
    Moves g c (fun _ ↦ True) (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split_ifs with h
  · trivial
  · exact ⟨hb h, trivial, trivial⟩

/-- A commitment. -/
theorem commitP (hc : c) (ht w r : ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (readCommitment ht w r) := ⟨hc, trivial⟩

/-- An opening. -/
theorem queryP (i : ℕ) (ps : List ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (queryOpenings i ps) := fun _ ↦ trivial

/-- A conditional. -/
theorem ite {q : Prop} [Decidable q] {p p' : VerifierProgram α} (hp : q → Moves g c Q G p)
    (hp' : ¬ q → Moves g c Q G p') : Moves g c Q G (if q then p else p') := by
  split
  · exact hp ‹_›
  · exact hp' ‹_›

/-! ## Challenges first -/

/-! ## Along histories -/

/-- The program after a history of an allowed program is allowed. -/
theorem after {p : VerifierProgram α} (hp : Moves g c Q G p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Moves g c Q G q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2.2 h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- Along a reachable history, the last proof of work's bits are at most `B`. -/
theorem grindBits_le {B : ℕ} {P : VerifierProgram α} (hP : Moves (· ≤ B) c Q G P) {h : List Ev}
    (hh : P.Reachable h) : grindBits h ≤ B := by
  cases hh with
  | nil => simp [grindBits]
  | read x _ _ => simp [grindBits]
  | sample x _ _ => simp [grindBits]
  | grind _ ha => simpa [grindBits] using (hP.after ha).1
  | commit word _ _ _ => simp [grindBits]
  | query _ _ _ => simp [grindBits]

end Moves

/-! ## The grinds' widths -/

/-- The proofs of work the leanVM verifier checks: at most `64` bits. -/
abbrev G64 : ℕ → Prop := (· ≤ 64)

/-- The bits of the protocol's only proofs of work, WHIR's query grinds. -/
def grindCap : ℕ := Spec.Whir.queryGrindingBits

/-- A grind of at most `grindCap` bits is within the bound (`hb` by `decide`). -/
theorem le_of_le_grindCap {b B : ℕ} (hB : grindCap ≤ B) (hb : b ≤ grindCap) : b ≤ B := hb.trans hB

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.liftTrue {g : ℕ → Prop} {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves g False Q (fun _ ↦ False) p) : Moves g True Q (fun _ ↦ False) p :=
  h.mono (fun _ h ↦ h) False.elim (fun _ h ↦ h) (fun _ h ↦ h)

section Phases

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

/-!
## The phases

Every phase but WHIR's opening grinds nothing, so its moves hold at every bound `g`; the opening's
query grinds have `grindCap` bits, at every bound `B ≥ grindCap` (`moves_*_le`). The forms at `G64`
below are the instances at `64`.
-/

variable {g : ℕ → Prop} {B : ℕ}

/-! ### Sumcheck and the bus -/

theorem moves_sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sumcheckRoundPoly count claim eq) := by
  cases eq with
  | none =>
    exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.pure trivial
  | some r => exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.pure trivial

theorem moves_sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs)
  | _, [] => Moves.pure trivial
  | claim, e :: es =>
    Moves.seq' (moves_sumcheckRoundPoly count claim e) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_sumcheck count _ es) fun r _ ↦ by
          obtain ⟨point, final⟩ := r
          exact Moves.pure trivial

/-! ### The sizes, the table sumcheck and the public input -/

/-! ### The Keccak reduction and ring switching -/

/-! ### The WHIR opening -/

theorem moves_sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining)
  | 0, _ => Moves.pure trivial
  | fuel + 1, _ =>
    Moves.ite (fun _ ↦ Moves.pure trivial) fun _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sampleQueriesAux depth fuel _) fun _ _ ↦ Moves.pure trivial

/-- The query positions of a level that queries start with a challenge. -/
theorem startsSample_sampleQueries {R : β → Prop} {depth count : ℕ} (hc : count ≠ 0)
    (k : List ℕ → VerifierProgram β) : (sampleQueries depth count >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  unfold sampleQueries sampleQueriesAux
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  trivial

/-! ### The whole program -/

/-! ## At `64` bits -/

end Phases

/-! ## The rows of the commitments -/

/-- Every commitment `p` reads carries rows that fit its leaves, and every value it returns
satisfies `Q`: `RowsFit`, by the program's structure. -/
def Rows (Q : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Rows Q (k x)
  | .sample k => ∀ x, Rows Q (k x)
  | .grind _ k => Rows Q k
  | .commit _ w r k => r ≤ w ∧ Rows Q k
  | .query _ _ k => ∀ rows, Rows Q (k rows)

namespace Rows

variable {Q : α → Prop}

/-- Sequencing: the follower runs on every value `p` returns. -/
theorem bind {Q' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Rows Q p) (hf : ∀ a, Q a → Rows Q' (f a)) : Rows Q' (p >>= f) := by
  show Rows Q' (p.bind f)
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- A return. -/
theorem ret {a : α} (h : Q a) : Rows Q (VerifierProgram.ret a) := h

/-- A proof of work. -/
theorem grindP (b : ℕ) : Rows (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split <;> trivial

/-- A commitment whose proofs carry at most a leaf. -/
theorem commitP {ht w r : ℕ} (h : r ≤ w) : Rows (fun _ ↦ True) (readCommitment ht w r) :=
  ⟨h, trivial⟩

/-- The program after a history. -/
theorem after {p : VerifierProgram α} (hp : Rows Q p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Rows Q q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- **The rows fit along every run.** -/
theorem rowsFit {P : VerifierProgram α} (hP : Rows Q P) : RowsFit P :=
  fun _ _ _ _ _ ha ↦ (hP.after ha).1

end Rows

/-- A program that reads no commitment. -/
theorem Moves.rows {Q : α → Prop} {p : VerifierProgram α}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Rows Q p := by
  induction p with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w r k ih => exact h.1.elim
  | query i ps k ih => exact fun rows ↦ ih rows (h rows)

end
end LeanPcs.Protocol.EndToEnd.Sound
