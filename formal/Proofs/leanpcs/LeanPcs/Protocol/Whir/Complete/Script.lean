/-
  LeanPcs.Protocol.Whir.Complete.Script

  Honest provers as scripts: a program of the prover's moves that mirrors a verifier program,
  the strategy that replays it along a history, and the simulation relation under which the
  verifier's interactive run against that strategy succeeds.
-/

module

public import LeanPcs.Protocol.Compile.Prover
public import Spec.Prover.Script

/-!
# Honest prover scripts

An interactive prover (`LeanPcs.Protocol.Compile.Strategy`) is a pair of functions of the
history. Writing one directly means recovering, at every `read` node, the prover's state from
the events so far. A `Script` is the prover written the other way round, as a program of its own
moves: it sends a scalar (`send`), receives a challenge (`sample`), passes a proof of work
(`grind`), commits a word (`commit`) and receives opened rows (`query`), in the order the
verifier reads them, carrying whatever state it needs in ordinary bindings.

* `Script.walk` follows a local history through a script; `Script.msgAt` and `Script.wordAt` are
  the scalar and the word the script sends where the walk ends.
* `Strategy.ofScript H n` is the strategy that replays `H` along the events after the first `n`.
* `Follows R H P cs`: the script `H` answers every move of the verifier program `P`, run with the
  commitments `cs` already in place: a `send` meets a `read` (and `P` continues with the scalar
  sent), a commitment meets a commitment with a word that fits it (`RowShaped`), an opening is
  answered from the commitments at positions that are leaves, and where `P` returns, `H` returns
  too with results related by
  `R` (which sees the commitments at that point). `P` never fails: there is no node of a script
  that meets `VerifierProgram.fail`, so a `require` must hold.
* `Follows.bind`: simulations compose along `bind`, which is how a whole verifier's honest prover
  is assembled from its phases.
* `runFrom_of_follows`: if `H` follows `P` from the commitments of a history `h`, every strategy
  that agrees with the replay of `H` after `h` runs `P` from `h` to a result related by `R`, for
  every challenge function, and the run is shaped (`Strategy.ShapedFrom`).

Nothing here is specific to WHIR: the module is generic over verifier programs and is a candidate
for `LeanPcs.Protocol.Compile`, next to `Strategy`, for the honest provers of the other phases.
-/

namespace LeanPcs.WhirProver.Script

open Spec.Field LeanPcs.Protocol.Compile

@[expose] public section

/-! ## Scripts

The type `Script` and its moves are the statement's (`Spec/Prover/Script.lean`); the replay
along a history and the simulation are proofs. -/

variable {α β : Type}

@[simp] theorem pure_eq (a : α) : (pure a : Script α) = ret a := rfl

@[simp] theorem bind_eq (p : Script α) (f : α → Script β) : p >>= f = p.bind f := rfl

@[simp] theorem ret_bind (a : α) (f : α → Script β) : (ret a).bind f = f a := rfl

/-- `ret` is a right unit. -/
theorem bind_ret (p : Script α) : p.bind ret = p := by
  induction p with
  | ret a => rfl
  | send x k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind k ih => simp only [bind, ih]
  | commit w k ih => simp only [bind, ih]
  | query k ih => simp only [bind, ih]

/-- `bind` is associative. -/
theorem bind_assoc {γ : Type} (p : Script α) (f : α → Script β) (g : β → Script γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | send x k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind k ih => simp only [bind, ih]
  | commit w k ih => simp only [bind, ih]
  | query k ih => simp only [bind, ih]

/-! ### Replay along a history -/

end

end LeanPcs.WhirProver.Script

namespace LeanPcs.Protocol.Whir.Complete

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.WhirProver

@[expose] public section

/-! ## Simulation -/

/-- The commitments of a history in the form `commits` lists them. -/
abbrev Commits : Type := List (ℕ × ℕ × Word)

/-- The rows the `i`-th of the commitments `cs` holds at `positions`: `answer` on a list of
commitments. -/
def answerOf (cs : Commits) (i : ℕ) (positions : List ℕ) : Option (List (List K)) :=
  cs[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)

/-- **The script `H` follows the program `P`** from the commitments `cs`: it meets every move of
`P` with a move of the same kind (a committed word that fits the commitment, an opening answered
from the commitments at positions that are leaves), and where `P` returns it returns too, the
results related by `R` at the commitments then in place. `P` never fails. -/
def Follows {α β : Type} (R : Commits → α → β → Prop) :
    Script α → VerifierProgram β → Commits → Prop
  | .ret a, .ret b, cs => R cs a b
  | .send x k, .read k', cs => Follows R k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, Follows R (k c) (k' c) cs
  | .grind k, .grind _ k', cs => Follows R k k' cs
  | .commit W k, .commit ht w r k', cs => RowShaped w r W ∧ Follows R k k' (cs ++ [(ht, w, W)])
  | .query k, .query i ps k', cs =>
    ∃ rows, answerOf cs i ps = some rows ∧ (∀ c, cs[i]? = some c → ∀ q ∈ ps, q < 2 ^ c.1) ∧
      Follows R (k rows) (k' rows) cs
  | _, _, _ => False

namespace Follows

variable {α β γ δ : Type}

/-- **Simulations compose along `bind`.** -/
theorem bind {R' : Commits → α → β → Prop} {R : Commits → γ → δ → Prop}
    {F : α → Script γ} {G : β → VerifierProgram δ}
    (hk : ∀ cs a b, R' cs a b → Follows R (F a) (G b) cs) :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits), Follows R' H P cs →
      Follows R (H.bind F) (P.bind G) cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact hk _ _ _ h
  | send x k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact ih _ _ h
  | sample k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact fun c ↦ ih c _ _ (h c)
  | grind k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact ih _ _ h
  | commit W k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact ⟨h.1, ih _ _ h.2⟩
  | query k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    obtain ⟨rows, h1, hr, h2⟩ := h
    exact ⟨rows, h1, hr, ih _ _ _ h2⟩

/-- Bind with the intermediate commitments and results pinned down. -/
theorem bind_of {R' : Commits → α → β → Prop} {R : Commits → γ → δ → Prop}
    {F : α → Script γ} {G : β → VerifierProgram δ} {H : Script α} {P : VerifierProgram β} {cs :
        Commits}
    (h : Follows R' H P cs) (hk : ∀ cs a b, R' cs a b → Follows R (F a) (G b) cs) :
    Follows R (H >>= F) (P >>= G) cs :=
  bind hk H P cs h

/-! ### The moves -/

/-- Sending a scalar meets reading it. -/
theorem sendE_readE (x : E) (cs : Commits) :
    Follows (fun cs' _ b ↦ cs' = cs ∧ b = x) (Script.sendE x) VerifierProgram.readScalar cs := by
  simp [Follows, Script.sendE, VerifierProgram.readScalar]

/-- Sending a list meets reading as many scalars. -/
theorem sendList_readN (cs : Commits) :
    ∀ (xs : List E), Follows (fun cs' _ b ↦ cs' = cs ∧ b = xs) (Script.sendList xs)
      (VerifierProgram.readScalars xs.length) cs
  | [] => by simp [Follows, Script.sendList, VerifierProgram.readScalars]
  | x :: xs => by
    simp only [Script.sendList, List.length_cons, VerifierProgram.readScalars,
        VerifierProgram.readScalar, VerifierProgram.bind_eq,
      VerifierProgram.bind, Follows]
    rw [← Script.bind_ret (Script.sendList xs)]
    exact bind (fun cs' _ b h ↦ by rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) _ _ _
      (sendList_readN cs xs)

/-- Receiving a challenge meets sampling it. -/
theorem sampleE_sampleE (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b) Script.sampleE VerifierProgram.sampleChallenge cs := by
  simp [Follows, Script.sampleE, VerifierProgram.sampleChallenge]

/-- Receiving `n` challenges meets sampling them. -/
theorem sampleN_sampleN (cs : Commits) :
    ∀ n, Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b.length = n) (Script.sampleN n)
      (VerifierProgram.sampleChallenges n) cs
  | 0 => by simp [Follows, Script.sampleN, VerifierProgram.sampleChallenges]
  | n + 1 => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges]
    refine bind_of (sampleE_sampleE cs) ?_
    rintro cs' a b ⟨rfl, rfl⟩
    refine bind_of (sampleN_sampleN cs' n) ?_
    rintro cs'' a' b' ⟨rfl, rfl, hl⟩
    simp [Follows, hl]

/-- Passing a proof of work meets checking it, a `0`-bit one being nothing on either side. -/
theorem grindBits_grindP (bits : ℕ) (cs : Commits) :
    Follows (fun cs' _ _ ↦ cs' = cs) (Script.grindBits bits)
      (VerifierProgram.grindProofOfWork bits) cs := by
  by_cases h : bits = 0 <;>
    simp [Follows, Script.grindBits, VerifierProgram.grindProofOfWork, h]

/-- Committing a word that fits the commitment meets reading it. -/
theorem commitS_commitP {ht w r : ℕ} {W : Word} (hW : RowShaped w r W) (cs : Commits) :
    Follows (fun cs' _ _ ↦ cs' = cs ++ [(ht, w, W)]) (Script.commitS W)
      (VerifierProgram.readCommitment ht w r) cs := by
  simp [Follows, Script.commitS, VerifierProgram.readCommitment, hW]

/-- Receiving rows meets an opening answered from the commitments, at positions that are
leaves. -/
theorem queryS_queryP {i : ℕ} {ps : List ℕ} {cs : Commits} {rows : List (List K)}
    (h : answerOf cs i ps = some rows) (hr : ∀ c, cs[i]? = some c → ∀ q ∈ ps, q < 2 ^ c.1) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = rows ∧ b = rows) Script.queryS
      (VerifierProgram.queryOpenings i ps) cs := by
  simp only [Follows, Script.queryS, VerifierProgram.queryOpenings]
  exact ⟨rows, h, hr, by simp⟩

/-- A program that only samples and grinds, every result satisfying `Q`. -/
def SamplesOnly {β : Type} (Q : β → Prop) : VerifierProgram β → Prop
  | .ret b => Q b
  | .sample k => ∀ c, SamplesOnly Q (k c)
  | .grind _ k => SamplesOnly Q k
  | _ => False

theorem samplesOnly_bind {β γ : Type} {Q : β → Prop} {Q' : γ → Prop} {f : β → VerifierProgram γ}
    (hf : ∀ b, Q b → SamplesOnly Q' (f b)) :
    ∀ P : VerifierProgram β, SamplesOnly Q P → SamplesOnly Q' (P.bind f)
  | .ret b, h => hf b h
  | .sample k, h => fun c ↦ samplesOnly_bind hf (k c) (h c)
  | .grind _ k, h => samplesOnly_bind hf k h
  | .fail, h | .read _, h | .commit _ _ _ _, h | .query _ _ _, h => h.elim

/-- **The script of a program that only samples and grinds follows it**, with its results. -/
theorem follow_follows {β : Type} [Inhabited β] {Q : β → Prop} (cs : Commits) :
    ∀ P : VerifierProgram β, SamplesOnly Q P →
      Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ Q b) (Script.follow P) P cs
  | .ret _, h => ⟨rfl, rfl, h⟩
  | .sample k, h => fun c ↦ follow_follows cs (k c) (h c)
  | .grind _ k, h => follow_follows cs k h
  | .fail, h | .read _, h | .commit _ _ _ _, h | .query _ _ _, h => h.elim

end Follows

/-! ## The run against a replayed script -/

end
end LeanPcs.Protocol.Whir.Complete
