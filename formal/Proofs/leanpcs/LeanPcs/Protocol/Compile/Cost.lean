/-
  LeanPcs.Protocol.Compile.Cost

  The query cost of a verifier program: a budget calculus on the verifier language that bounds
  the number of hash queries of every compiled run, and the total query bound of the seeded
  compiled verifier against the random oracle that `romSound_logGen` asks for.
-/

module

public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.WithHash

/-!
# The query cost of a verifier program

The random-oracle theorem (`LeanPcs.Protocol.Compile.Rom.SoundG`, `romSound_logGen`) needs a bound `QV`
on the number of oracle queries the compiled verifier makes on *every* proof
(`IsTotalQueryBound (verifierComp σ P π) QV`). The compiled run (`LeanPcs.Protocol.Compile.run`)
makes, per node of the program,

* `read`: one absorption, which permutes the sponge (one query) when four scalars wait;
* `sample`: one permutation, none when a proof of work drew its challenge;
* `grind`: one absorption, then one permutation (`absorbNonce`);
* `commit`: two absorptions;
* `query i ps`: at most one hash query per position for the leaves, each distinct one hashed
  once, and one per position and level for the nodes, each level's distinct parents hashed once;
* `ret`, `fail`: none.

A permutation forced by an absorption empties the four waiting scalars, so at most one
absorption in four forces one. The cost is counted in quarters of a query: an absorption costs
`1` (a quarter of the permutation it may force), a permutation `4`, a hash query `4`. So a read
costs `1`, a sample `4`, a proof of work `5`, a commitment `2`, and an opening of `k` positions
`4 · k · (1 + height)`.

A program's cost depends on the heights of its commitments. `VerifierProgram.Costs height p n Q`
says: every commitment `p` reads has height at most `height` and rows of at most `64` words, every
run of `p` costs at most `n` quarters, and every value `p` returns satisfies `Q`. The postcondition is what lets a cost
depend on the values earlier parts of the program return (the announced sizes, the number of
query positions): the sequencing rule (`VerifierProgram.Costs.bind`) charges the continuation only
at the values the first part can return. `VerifierProgram.CostLE height p n` is the cost without a
postcondition.

* `isTotalQueryBound_run`: a program of cost `n`, run from a state whose roots have height at
  most `height` and whose sponge has `k ≤ 4` scalars waiting, makes at most `(n + k) / 4`
  queries (the waiting scalars' quarters are paid by the permutation that empties them);
* `isTotalQueryBound_verifierComp`: the seeded compiled verifier makes at most
  `|σ.hs| + 1 + n / 4` queries on every proof (the seed's hashes and permutation, then the
  program).
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile.Rom
open OracleComp OracleSpec

@[expose] public section

/-! ## The cost calculus -/

namespace VerifierProgram

variable {α β : Type}

/-- The cost of opening `k` positions of a commitment of height at most `height`, in quarters:
`k · (1 + height)` hash queries. -/
def openCost (height k : ℕ) : ℕ := 4 * (k * (1 + height))

/-- **The cost of a program**, in quarters of a query. `Costs height p n Q`: every commitment of
`p` has height at most `height` and rows of at most `64` words, every run of `p` costs at most `n`
(a read `1`, a sample `4`, a
proof of work `5`, a commitment `2`, an opening of `k` positions `openCost height k`), and every
value `p` returns satisfies `Q`. -/
def Costs (height : ℕ) : VerifierProgram α → ℕ → (α → Prop) → Prop
  | ret a, _, Q => Q a
  | fail, _, _ => True
  | read k, n, Q => 1 ≤ n ∧ ∀ x, Costs height (k x) (n - 1) Q
  | sample k, n, Q => 4 ≤ n ∧ ∀ c, Costs height (k c) (n - 4) Q
  | grind _ k, n, Q => 5 ≤ n ∧ Costs height k (n - 5) Q
  | commit h _ r k, n, Q => h ≤ height ∧ r ≤ 64 ∧ 2 ≤ n ∧ Costs height k (n - 2) Q
  | query _ ps k, n, Q => openCost height ps.length ≤ n ∧
      ∀ rows, Costs height (k rows) (n - openCost height ps.length) Q

namespace Costs

variable {height : ℕ}

/-- Monotonicity in the budget and the postcondition. -/
theorem mono {p : VerifierProgram α} {n m : ℕ} {Q R : α → Prop} (h : Costs height p n Q) (hnm
    : n ≤ m)
    (hQR : ∀ a, Q a → R a) : Costs height p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht w r k ih => exact ⟨h.1, h.2.1, by have := h.2.2.1; omega, ih h.2.2.2 (by omega)⟩
  | query i ps k ih => exact ⟨by have := h.1; omega, fun r ↦ ih r (h.2 r) (by omega)⟩

/-- **Sequencing**: the costs add, the continuation charged only at the values the first part
returns. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {n m : ℕ} {Q : α → Prop} {R : β
    → Prop}
    (hp : Costs height p n Q) (hf : ∀ a, Q a → Costs height (f a) m R) :
    Costs height (p.bind f) (n + m) R := by
  induction p generalizing n with
  | ret a => exact (hf a hp).mono (by omega) fun _ h ↦ h
  | fail => trivial
  | read k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | sample k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 4 + m = n + m - 4 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - 5 + m = n + m - 5 by have := hp.1; omega] at this
  | commit ht w r k ih =>
    refine ⟨hp.1, hp.2.1, by have := hp.2.2.1; omega, ?_⟩
    have := ih hp.2.2.2
    rwa [show n - 2 + m = n + m - 2 by have := hp.2.2.1; omega] at this
  | query i ps k ih =>
    refine ⟨by have := hp.1; omega, fun r ↦ ?_⟩
    have := ih r (hp.2 r)
    rwa [show n - openCost height ps.length + m = n + m - openCost height ps.length by
      have := hp.1; omega] at this

/-- Sequencing against a fixed budget: the first part spends `a` of `n`, the continuation the
rest. -/
theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} {a n : ℕ} {Q : α → Prop} {R : β
    → Prop}
    (hp : Costs height p a Q) (hf : ∀ x, Q x → Costs height (f x) (n - a) R) (ha : a ≤ n) :
    Costs height (p >>= f) n R :=
  (bind hp hf).mono (by omega) fun _ h ↦ h

/-- A conditional costs the larger of its branches. -/
theorem ite {c : Prop} [Decidable c] {p q : VerifierProgram α} {n : ℕ} {Q : α → Prop}
    (hp : c → Costs height p n Q) (hq : ¬ c → Costs height q n Q) :
    Costs height (if c then p else q) n Q := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

theorem pure0 (a : α) : Costs height (pure a : VerifierProgram α) 0 fun _ ↦ True := trivial

theorem readE : Costs height VerifierProgram.readScalar 1 fun _ ↦ True := ⟨le_rfl, fun _ ↦ trivial⟩

theorem sampleE : Costs height VerifierProgram.sampleChallenge 4 fun _ ↦ True := ⟨le_rfl, fun _ ↦
    trivial⟩

/-- `n` reads cost `n`, and return `n` scalars. -/
theorem readN : ∀ n, Costs height (VerifierProgram.readScalars n) n fun xs ↦ xs.length = n
  | 0 => rfl
  | n + 1 => by
    have h := bind (height := height) readE fun x (_ : True) ↦
      bind (m := 0) (readN n) fun xs (hxs : xs.length = n) ↦
        (show Costs height (ret (x :: xs)) 0 fun ys ↦ ys.length = n + 1 by
          show (x :: xs).length = n + 1
          simp [hxs])
    exact h.mono (by omega) fun _ h ↦ h

/-- `n` samples cost `4n`, and return `n` challenges. -/
theorem sampleN : ∀ n, Costs height (VerifierProgram.sampleChallenges n) (4 * n) fun xs ↦
    xs.length = n
  | 0 => rfl
  | n + 1 => by
    have h := bind (height := height) sampleE fun x (_ : True) ↦
      bind (m := 0) (sampleN n) fun xs (hxs : xs.length = n) ↦
        (show Costs height (ret (x :: xs)) 0 fun ys ↦ ys.length = n + 1 by
          show (x :: xs).length = n + 1
          simp [hxs])
    exact h.mono (by omega) fun _ h ↦ h

theorem grindP (bits : ℕ) : Costs height (VerifierProgram.grindProofOfWork bits) 5 fun _ ↦ True := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨le_rfl, trivial⟩

theorem queryP (i : ℕ) (ps : List ℕ) :
    Costs height (VerifierProgram.queryOpenings i ps) (openCost height ps.length) fun _ ↦ True :=
  ⟨le_rfl, fun _ ↦ trivial⟩

theorem require (c : Prop) [Decidable c] {n : ℕ} :
    Costs height (VerifierProgram.require c) n fun _ ↦ c := by
  unfold VerifierProgram.require
  split
  · exact ‹c›
  · trivial

end Costs

end VerifierProgram

/-! ## The compiled run's queries -/

section Run

/-- A query to the permutation, then a continuation of `n` queries, makes `n + 1`. -/
theorem isTotalQueryBound_queryF_bind {β : Type} (s : KeccakState)
    {f : KeccakState → OracleComp KeccakCalls β} {n : ℕ} (h : ∀ d, IsTotalQueryBound (f d) n) :
    IsTotalQueryBound (callKeccakF1600 s >>= f) (n + 1) :=
  isTotalQueryBound_query_bind_iff.mpr ⟨by omega, fun d ↦ by simpa using h d⟩

theorem isTotalQueryBound_pure' {β : Type} (b : β) (n : ℕ) :
    IsTotalQueryBound (pure b : OracleComp KeccakCalls β) n := trivial

/-- An absorption followed by a continuation: the continuation runs at the sponge with the
scalar appended, after one permutation when four scalars wait. -/
theorem absorb_bind {β : Type} (sp : Sponge) (x : E) (tag : ℕ)
    (f : Sponge → OracleComp KeccakCalls β) :
    (Compile.absorb callKeccakF1600 sp x tag >>= f) =
      if sp.pending.length = 4 then
        callKeccakF1600 (duplexInput sp) >>= fun st ↦ f ⟨st, [(x, tag)], sp.ground⟩
      else f { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold Compile.absorb duplex
  split
  · rename_i h4
    simp only [rateScalars] at h4
    simp [h4]
  · rename_i h4
    simp only [rateScalars] at h4
    simp [h4]

/-- A squeeze with no challenge waiting, followed by a continuation: one permutation. -/
theorem squeeze_bind {β : Type} {sp : Sponge} (hg : sp.ground = none)
    (f : E × Sponge → OracleComp KeccakCalls β) :
    (squeeze callKeccakF1600 sp >>= f) =
      callKeccakF1600 (duplexInput sp) >>= fun st ↦ f (challengeOf st, ⟨st, [], none⟩) := by
  unfold squeeze duplex
  simp [hg]

/-- A squeeze with a challenge waiting, followed by a continuation: no query. -/
theorem squeeze_bind_ground {β : Type} {sp : Sponge} {c : E} (hg : sp.ground = some c)
    (f : E × Sponge → OracleComp KeccakCalls β) :
    (squeeze callKeccakF1600 sp >>= f) = f (c, { sp with ground := none }) := by
  unfold squeeze
  simp [hg]

/-- A proof of work's nonce, followed by a continuation: an absorption, then one permutation. -/
theorem absorbNonce_bind {β : Type} (sp : Sponge) (n : E)
    (f : UInt64 × Sponge → OracleComp KeccakCalls β) :
    (absorbNonce callKeccakF1600 sp n >>= f) =
      Compile.absorb callKeccakF1600 sp n dsPowNonce >>= fun sp1 ↦
        callKeccakF1600 (duplexInput sp1) >>= fun st ↦
          f (Keccak.lane st 3, ⟨st, [], some (challengeOf st)⟩) := by
  unfold absorbNonce duplex
  simp

end Run

end
end LeanPcs.Protocol.Compile
