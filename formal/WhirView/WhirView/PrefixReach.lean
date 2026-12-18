-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the opened leaves of the honest opening). About leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) verifier programs (`Prog`, `Statement/LeanVmVerifier.lean`, `WhirTarget.lean`) and
-- `runFrom` (`Statement/Prover/Run.lean`).

import WhirView.PrefixRun

/-!
# The opening's first query opens the table, at its level's count of positions

`Reach0 q P`: on every branch the program's first opening is of commitment `0`, at exactly `q` positions, and the
program does not end before it. WHIR's verifier program does so at its first level's query count
(`reach0_verifyStackedOpening`, `q0 n`). Then a run on a feed with a proof (`runFrom_reach0`) opened the table at
`openQ` of its path, `q` positions, and its openings begin with the table's openings there.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover

set_option autoImplicit false

/-- **The first opening is of commitment `0`, at `q` positions**, on every branch, and no branch ends before it. -/
def Reach0 {γ : Type} (q : ℕ) : Prog γ → Prop
  | .ret _ => False
  | .fail => False
  | .read k => ∀ x, Reach0 q (k x)
  | .sample k => ∀ x, Reach0 q (k x)
  | .grind _ k => Reach0 q k
  | .commit _ _ k => Reach0 q k
  | .query i ps _ => i = 0 ∧ ps.length = q

/-- **No opening, and a result in `R`**, on every branch (no branch fails). -/
def NoQ {γ : Type} (R : γ → Prop) : Prog γ → Prop
  | .ret a => R a
  | .fail => False
  | .read k => ∀ x, NoQ R (k x)
  | .sample k => ∀ x, NoQ R (k x)
  | .grind _ k => NoQ R k
  | .commit _ _ k => NoQ R k
  | .query _ _ _ => False

section Bind

variable {γ δ : Type}

theorem Reach0.bind {q : ℕ} {f : γ → Prog δ} : ∀ (P : Prog γ), Reach0 q P → Reach0 q (P.bind f)
  | .ret _, h => h.elim
  | .fail, h => h.elim
  | .read k, h => fun x ↦ Reach0.bind (k x) (h x)
  | .sample k, h => fun x ↦ Reach0.bind (k x) (h x)
  | .grind _ k, h => Reach0.bind k h
  | .commit _ _ k, h => Reach0.bind k h
  | .query _ _ _, h => h

theorem NoQ.bind {R : γ → Prop} {q : ℕ} {f : γ → Prog δ} (hf : ∀ a, R a → Reach0 q (f a)) :
    ∀ (P : Prog γ), NoQ R P → Reach0 q (P.bind f)
  | .ret a, h => hf a h
  | .fail, h => h.elim
  | .read k, h => fun x ↦ NoQ.bind hf (k x) (h x)
  | .sample k, h => fun x ↦ NoQ.bind hf (k x) (h x)
  | .grind _ k, h => NoQ.bind hf k h
  | .commit _ _ k, h => NoQ.bind hf k h
  | .query _ _ _, h => h.elim

theorem NoQ.bindQ {R : γ → Prop} {R' : δ → Prop} {f : γ → Prog δ} (hf : ∀ a, R a → NoQ R' (f a)) :
    ∀ (P : Prog γ), NoQ R P → NoQ R' (P.bind f)
  | .ret a, h => hf a h
  | .fail, h => h.elim
  | .read k, h => fun x ↦ NoQ.bindQ hf (k x) (h x)
  | .sample k, h => fun x ↦ NoQ.bindQ hf (k x) (h x)
  | .grind _ k, h => NoQ.bindQ hf k h
  | .commit _ _ k, h => NoQ.bindQ hf k h
  | .query _ _ _, h => h.elim

theorem NoQ.bind' {R : γ → Prop} {R' : δ → Prop} {P : Prog γ} {f : γ → Prog δ} (h : NoQ R P)
    (hf : ∀ a, R a → NoQ R' (f a)) : NoQ R' (P >>= f) := NoQ.bindQ hf P h

theorem Reach0.bind' {R : γ → Prop} {q : ℕ} {P : Prog γ} {f : γ → Prog δ} (h : NoQ R P)
    (hf : ∀ a, R a → Reach0 q (f a)) : Reach0 q (P >>= f) := NoQ.bind hf P h

end Bind

/-! ## The pieces -/

theorem noQ_readScalars : ∀ j, NoQ (fun _ ↦ True) (Prog.readScalars j)
  | 0 => trivial
  | j + 1 => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_readScalars j) (fun _ _ ↦ trivial))

theorem noQ_sampleChallenges : ∀ j, NoQ (fun _ ↦ True) (Prog.sampleChallenges j)
  | 0 => trivial
  | j + 1 => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_sampleChallenges j) (fun _ _ ↦ trivial))

theorem noQ_sumcheckRoundPoly (count : ℕ) (claim : E) : ∀ e, NoQ (fun _ ↦ True) (sumcheckRoundPoly count claim e)
  | none => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_readScalars _) (fun _ _ ↦ trivial))
  | some _ => NoQ.bind' (noQ_readScalars _) (fun _ _ ↦ trivial)

theorem noQ_foldRoundsT : ∀ j s lf, NoQ (fun _ ↦ True) (foldRoundsT j s lf)
  | 0, _, _ => trivial
  | j + 1, _, _ => NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial)
      (fun _ _ ↦ NoQ.bind' (noQ_sumcheckRoundPoly 3 _ none) (fun _ _ ↦ noQ_foldRoundsT j _ _))

/-- `sampleQueriesAux` returns exactly `remaining` positions when each sample yields at least one. -/
theorem noQ_sampleQueriesAux (depth : ℕ) (hd : 1 ≤ 192 / depth) :
    ∀ fuel rem, rem ≤ fuel → NoQ (fun l : List ℕ ↦ l.length = rem) (sampleQueriesAux depth fuel rem)
  | 0, rem, h => by
    show ([] : List ℕ).length = rem
    simp only [List.length_nil]
    omega
  | fuel + 1, rem, h => by
    simp only [sampleQueriesAux]
    split_ifs with h0
    · exact h0.symm
    · refine NoQ.bind' (R := fun _ ↦ True) (fun _ ↦ trivial) (fun b _ ↦ ?_)
      refine NoQ.bind' (noQ_sampleQueriesAux depth hd fuel _ (by omega)) (fun l hl ↦ ?_)
      simp only [Prog.pure_eq, NoQ, List.length_append, List.length_map, List.length_range]
      have := Nat.min_le_right (192 / depth) rem
      have := Nat.le_min.2 ⟨hd, Nat.one_le_iff_ne_zero.2 h0⟩
      omega

end WhirView
