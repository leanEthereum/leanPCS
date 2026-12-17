-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins), after `formal/EndToEnd/ZK/PcsStream.lean`. The
-- query positions are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`'s
-- `sampleQueriesAux`, `eToNat`, `challengeOf`).
import Zk5FS.OpeningAltPow

/-!
# Coin and non-coin tracked queries, and the stream lemma

* **Coin and non-coin tracked queries** (`CProg`): a program whose tracked queries are marked as coins (`qc`: the
  answers the opening's coins are read off) or not (`qn`: the other sponge calls, the proof-of-work trials, in any
  number); `erase` forgets the mark (an `FProg`, so `close` and `badB` apply).
* **The stream lemma** (`streamC`): with exactly `n` coin queries on every path (`CountC`), the ideal run is, in
  distribution, `n` uniform states drawn first, the `i`-th coin query answered by the `i`-th (`interpSt`), the other
  tracked queries by fresh uniform states.
* **The coins of a uniform stream are uniform** (`prEvent_coinsOfStream`): the out-of-domain point's coordinates read
  as Keccak-256 digests (`laneE ∘ digestOf`), `λ` and the six lane challenges as `challengeOf`, the query positions as
  the `depth`-bit chunks of `eToNat ∘ challengeOf` (`sampleQueriesAux`) mod `2^(n − 5)`: every set of coins has
  probability its share.
-/

namespace Zk5FS.OpeningAlt

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal
open FProg

variable {A α β : Type}

/-! ## Coin and non-coin tracked queries -/

/-- **A program with marked tracked queries**: `qc` a coin query, `qn` a tracked non-coin query. -/
inductive CProg (A α : Type) : Type 1 where
  | ret (a : α)
  | step {β : Type} (m : StateT (Edges × A) ProbComp β) (k : β → CProg A α)
  | qc (x : KeccakState) (k : KeccakState → CProg A α)
  | qn (x : KeccakState) (k : KeccakState → CProg A α)

namespace CProg

/-- Sequencing. -/
def bind : CProg A α → (α → CProg A β) → CProg A β
  | ret a, f => f a
  | step m k, f => step m fun b ↦ bind (k b) f
  | qc x k, f => qc x fun y ↦ bind (k y) f
  | qn x k, f => qn x fun y ↦ bind (k y) f

/-- The marks forgotten. -/
def erase : CProg A α → FProg A α
  | ret a => .ret a
  | step m k => .step m fun b ↦ erase (k b)
  | qc x k => .q x fun y ↦ erase (k y)
  | qn x k => .q x fun y ↦ erase (k y)

theorem erase_bind (P : CProg A α) (f : α → CProg A β) : (P.bind f).erase = P.erase.bind fun a ↦ (f a).erase := by
  induction P with
  | ret a => rfl
  | step m k ih => simp only [bind, erase, FProg.bind, ih]
  | qc x k ih => simp only [bind, erase, FProg.bind, ih]
  | qn x k ih => simp only [bind, erase, FProg.bind, ih]

/-- The result mapped. -/
def map (f : α → β) (P : CProg A α) : CProg A β := P.bind fun a ↦ ret (f a)

theorem erase_map (f : α → β) (P : CProg A α) : (P.map f).erase = P.erase.bind fun a ↦ .ret (f a) :=
  erase_bind P _

/-- **At most `n` coin queries on every path** (`qn` unrestricted). -/
def CountC : CProg A α → ℕ → Prop
  | ret _, _ => True
  | step _ k, n => ∀ b, CountC (k b) n
  | qc _ k, n => 0 < n ∧ ∀ y, CountC (k y) (n - 1)
  | qn _ k, n => ∀ y, CountC (k y) n

theorem CountC.mono {P : CProg A α} : ∀ {a b : ℕ}, CountC P a → a ≤ b → CountC P b := by
  induction P with
  | ret x => intros; trivial
  | step m k ih => exact fun h hab c ↦ ih c (h c) hab
  | qc x k ih => exact fun h hab ↦ ⟨by have := h.1; omega, fun y ↦ ih y (h.2 y) (by omega)⟩
  | qn x k ih => exact fun h hab y ↦ ih y (h y) hab

theorem CountC.bind {P : CProg A α} {a b : ℕ} (hP : CountC P a) {f : α → CProg A β} (hf : ∀ x, CountC (f x) b) :
    CountC (P.bind f) (a + b) := by
  induction P generalizing a with
  | ret x => exact (hf x).mono (by omega)
  | step m k ih => exact fun c ↦ ih c (hP c)
  | qc x k ih =>
    refine ⟨by have := hP.1; omega, fun y ↦ ?_⟩
    have := ih y (hP.2 y)
    rwa [show a - 1 + b = a + b - 1 by have := hP.1; omega] at this
  | qn x k ih => exact fun y ↦ ih y (hP y)

/-- The answer `y` to the query `x`, recorded. -/
def recordAt (x y : KeccakState) : StateT (Edges × A) ProbComp KeccakState :=
  fun s ↦ pure (y, ((x, y) :: s.1, s.2))

/-- **The run with the coin answers from the stream** `ys`, in order; the other tracked queries answered ideally. -/
noncomputable def interpSt : CProg A α → List KeccakState → StateT (Edges × A) ProbComp α
  | ret a, _ => pure a
  | step m k, ys => m >>= fun b ↦ interpSt (k b) ys
  | qc x k, ys => recordAt x (ys.headD default) >>= fun y ↦ interpSt (k y) ys.tail
  | qn x k, ys => idealPerm x >>= fun y ↦ interpSt (k y) ys

end CProg

open CProg

/-- `n` independent uniform states. -/
noncomputable def iidS (n : ℕ) : ProbComp (List KeccakState) := (List.range n).mapM fun _ ↦ uState

theorem iidS_zero : iidS 0 = pure [] := rfl

theorem iidS_succ (n : ℕ) : iidS (n + 1) = (do let y ← uState; let ys ← iidS n; pure (y :: ys)) := by
  rw [iidS, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

theorem idealPerm_run (x : KeccakState) (s : Edges × A) :
    (idealPerm (A := A) x).run s = (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState := rfl

/-- **The stream lemma** for marked programs: with at most `n` coin queries on every path, `n` uniform states
drawn first (those a path does not use dropped). -/
theorem streamC (P : CProg A α) : ∀ (n : ℕ), CountC P n → ∀ s : Edges × A,
    (interpI P.erase).run s =ᵈ (do let ys ← iidS n; (interpSt P ys).run s) := by
  induction P with
  | ret a =>
    intro n _ s
    exact (evalDistEq_bind_drop (iidS n) _).symm
  | step m k ih =>
    intro n hn s
    have e1 : (interpI (CProg.step m k).erase).run s = m.run s >>= fun p ↦ (interpI (k p.1).erase).run p.2 :=
      StateT.run_bind _ _ _
    have e2 : ∀ ys, (interpSt (CProg.step m k) ys).run s = m.run s >>= fun p ↦ (interpSt (k p.1) ys).run p.2 :=
      fun ys ↦ StateT.run_bind _ _ _
    rw [e1]
    simp only [e2]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ ?_) (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    intro p
    exact ih p.1 n (hn p.1) p.2
  | qc x k ih =>
    intro n hn s
    obtain ⟨hn0, hk⟩ := hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e1 : (interpI (CProg.qc x k).erase).run s =
        uState >>= fun y ↦ (interpI (k y).erase).run ((x, y) :: s.1, s.2) := by
      show (idealPerm x >>= fun y ↦ interpI (k y).erase).run s = _
      rw [StateT.run_bind, idealPerm_run, bind_map_left]
    have e2 : ∀ y ys, (interpSt (CProg.qc x k) (y :: ys)).run s = (interpSt (k y) ys).run ((x, y) :: s.1, s.2) := by
      intro y ys
      show (recordAt x y >>= fun y ↦ interpSt (k y) ys).run s = _
      rw [StateT.run_bind]
      rfl
    rw [e1, iidS_succ]
    simp only [LawfulMonad.bind_assoc, pure_bind, e2]
    exact EvalDistEq.bind_right _ fun y ↦ ih y n' (by simpa using hk y) _
  | qn x k ih =>
    intro n hn s
    have e1 : (interpI (CProg.qn x k).erase).run s =
        uState >>= fun y ↦ (interpI (k y).erase).run ((x, y) :: s.1, s.2) := by
      show (idealPerm x >>= fun y ↦ interpI (k y).erase).run s = _
      rw [StateT.run_bind, idealPerm_run, bind_map_left]
    have e2 : ∀ ys, (interpSt (CProg.qn x k) ys).run s =
        uState >>= fun y ↦ (interpSt (k y) ys).run ((x, y) :: s.1, s.2) := by
      intro ys
      show (idealPerm x >>= fun y ↦ interpSt (k y) ys).run s = _
      rw [StateT.run_bind, idealPerm_run, bind_map_left]
    rw [e1]
    simp only [e2]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ ?_) (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    intro y
    exact ih y n (hn y) _

end Zk5FS.OpeningAlt
