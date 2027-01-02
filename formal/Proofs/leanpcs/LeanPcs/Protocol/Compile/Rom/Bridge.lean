/-
  LeanPcs.Protocol.Compile.Rom.Bridge

  The hash and permutation an implementation of the oracles answers, and the runs against the
  logged random oracles read under the final log's answers.
-/

module

public import LeanPcs.Protocol.Compile.Rom.History
public import LeanPcs.Protocol.Compile.Rom.Potential
public import LeanPcs.Protocol.ToVCVio.Rom.LoggedOracle
public import LeanPcs.Protocol.WithHash

/-!
# Implementations of the oracles, and runs against the logged oracles

The hash is a random oracle `Bytes →ₒ Digest dw` and the permutation a random oracle
`KeccakState →ₒ KeccakState` (`HashCalls`).

* `implH`, `implF`, `HashKit.implHash`: the hash, the permutation and the hash on a kit's
  messages that an implementation of the oracles answers; at the Keccak-256 kit, which has no
  suffix, `callHash_keccak` and `implHash_keccak`. `simulateQ_callPermutation`,
  `simulateQ_queryF`: interpreting a permutation query by an implementation is its answer.
* `simulateQ_look_of_mem_support`: every outcome of a computation run against the logged random
  oracles (`loggedRO`) is the computation's value when each query is answered by the final log
  (`lookImpl`), or any longer log: the run only appends, and an answered query keeps its answer.
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile.Rom
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol.Rom
  LeanVM.Protocol.Rom
open OracleComp OracleSpec

@[expose] public section

export LeanPcs (HashCalls callPermutation)

variable {dw : ℕ} {kit : HashKit dw}

/-! ## Implementations of the oracles -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl (HashCalls dw) r)

/-- The hash an implementation answers. -/
def implH : Bytes → r (Digest dw) := fun x ↦ impl (.inl x)

/-- The permutation an implementation answers. -/
def implF : KeccakState → r KeccakState := fun s ↦ impl (.inr s)

/-- The hash an implementation answers on messages, at a kit. -/
def _root_.LeanPcs.Protocol.Compile.HashKit.implHash (kit : HashKit dw) : Bytes → r (Digest dw) :=
  fun x ↦ impl (.inl (x ++ kit.tag))

theorem simulateQ_callPermutation (s : KeccakState) :
    simulateQ impl (callPermutation s) = implF impl s := by
  simp [callPermutation, implF]

end Commute

section CommuteStock

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl LeanVM.KeccakCalls r)

/-- The Keccak-256 kit has no suffix: its call to the hash is Keccak-256's. -/
@[simp] theorem callHash_keccak : HashKit.keccak.callHash = LeanVM.callKeccak256 :=
  funext fun x ↦ by
    unfold HashKit.callHash LeanVM.callKeccak256
    rw [HashKit.keccak_tag, List.append_nil]

omit [Monad r] [LawfulMonad r] in
/-- The Keccak-256 kit has no suffix: the hash an implementation answers on its messages is the hash it
answers. -/
@[simp] theorem implHash_keccak : HashKit.keccak.implHash impl = implH impl :=
  funext fun x ↦ by
    unfold HashKit.implHash implH
    rw [HashKit.keccak_tag, List.append_nil]

theorem simulateQ_queryF (s : KeccakState) : simulateQ impl (LeanVM.callKeccakF1600 s) = implF impl s :=
  simulateQ_callPermutation impl s

end CommuteStock

/-! ## Runs against the logged oracles -/

/-- The answers of a log, as an implementation of the oracles in `Option`. -/
def lookImpl (ℓ : Log dw) : QueryImpl (HashCalls dw) Option := logLookup ℓ

theorem logLookup_of_prefix {ℓ ℓ' : Log dw} (hp : ℓ <+: ℓ') {t : Bytes ⊕ KeccakState}
    {v : (HashCalls dw).Range t} (h : logLookup ℓ t = some v) : logLookup ℓ' t = some v := by
  rcases t with x | s
  · exact lookH_of_prefix hp h
  · exact lookF_of_prefix hp h

theorem logLookup_logRecord_self {ℓ : Log dw} {t : Bytes ⊕ KeccakState} (h : logLookup ℓ t = none)
    (u : (HashCalls dw).Range t) : logLookup (logRecord ℓ t u) t = some u := by
  rw [logLookup_logRecord ℓ t u h t]
  simp

theorem prefix_logRecord (ℓ : Log dw) (t : Bytes ⊕ KeccakState) (u : (HashCalls dw).Range t) :
    ℓ <+: logRecord ℓ t u := by
  rcases t with x | s <;> exact List.prefix_append _ _

/-- **Runs against the logged oracles.** Every outcome of a run against `loggedRO` from `ℓ` ends
with a log extending `ℓ`, and is the computation's value when every query is answered by any
log extending the final one. -/
theorem simulateQ_look_of_mem_support {β : Type} (oa : OracleComp (HashCalls dw) β) :
    ∀ (ℓ : Log dw) (z : β × Log dw), z ∈ support ((simulateQ loggedRO oa).run ℓ) →
      ℓ <+: z.2 ∧ ∀ ℓ', z.2 <+: ℓ' → simulateQ (lookImpl ℓ') oa = some z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro ℓ z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨List.prefix_refl _, fun _ _ ↦ rfl⟩
  | query_bind t mx ih =>
    intro ℓ z hz
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [OracleQuery.input_query, monadLift_self] at hz
    change z ∈ support ((loggedRO t).run ℓ >>= fun p ↦ (simulateQ loggedRO (mx p.1)).run p.2)
      at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hp' : ℓ <+: p.2 ∧ logLookup p.2 t = some p.1 := by
      rw [loggedRO_isLazySampler t ℓ] at hp
      beta_reduce at hp
      rcases hl : logLookup ℓ t with _ | u
      · rw [hl] at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨u, -, rfl⟩ := hp
        exact ⟨prefix_logRecord ℓ t u, logLookup_logRecord_self hl u⟩
      · rw [hl] at hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨List.prefix_refl _, hl⟩
    obtain ⟨h1, h2⟩ := ih p.1 p.2 z hz
    refine ⟨hp'.1.trans h1, fun ℓ' hℓ' ↦ ?_⟩
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id]
    change (logLookup ℓ' t).bind (fun u ↦ simulateQ _ (mx u)) = _
    rw [logLookup_of_prefix (h1.trans hℓ') hp'.2]
    exact h2 ℓ' hℓ'

end
end LeanPcs.Protocol.Compile.Rom
