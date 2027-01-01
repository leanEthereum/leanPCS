module

public import LeanPcs.Sound.Seedings
public import LeanPcs.Sound.VerifierReal
public import LeanPcs.Sound.VerifierCost
public import LeanPcs.Protocol.Compile.Rom.RunBind

/-!
# What an accepted opening says of the log

The verifier of an opening (`pcsV`), every query answered by a log `ℓ`
(`Compile.Rom.lookImpl`), is the verifier with the log's SHAKE256-320 and permutation answers
(`pcsV_look`). If it accepts (`accepts_of_verifyWithHash`):

* the shape has levels;
* the log answers the claim's hash and the seed's permutation;
* the run of `verifyWhir` from the seed and the commitment's root accepts, and so does, with its
  extracted history from any history, the opening that returns its trace and then `true`
  (`xrunC_of_verifyWhir`): the program the certificate is about.

`pcsV_queries`: the verifier makes at most `verifierCallBound` queries, each costing at least one
permutation call (`pcsV_cost`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Rpm LeanPcs.Protocol.EndToEnd LeanVM.Protocol.EndToEnd
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rom
  LeanVM.Protocol.Rom

/-! ## The verifier under a log -/

/-- **The verifier with every query answered by a log** is the verifier with the log's
SHAKE256-320 answers on messages and its permutation answers. -/
theorem pcsV_look (ℓ : LeanPcs.Protocol.Compile.Rom.Log 5) (a : ExtractionInput) :
    simulateQ (lookImpl ℓ) (pcsV a) =
      verifyWithHash (m := Option) (kit.hashAt ℓ) (lookF ℓ) a.shape a.commitment a.claim
        a.proof := by
  have hS : (fun x ↦ simulateQ (lookImpl ℓ) (callShake x)) = kit.hashAt ℓ := by
    funext x
    simp only [callShake, callHash, simulateQ_spec_query]
    rfl
  have hF : (fun s ↦ simulateQ (lookImpl ℓ) (callPermutation s)) = lookF ℓ := by
    funext s
    simp only [callPermutation, simulateQ_spec_query]
    rfl
  rw [pcsV, verifyWithHash_natural (fun {_} ↦ simulateQ (lookImpl ℓ))
    (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), hS, hF]

/-- The tree of the first level of a shape has `rootHeight` levels. -/
theorem levelHeight_first {shape : Spec.LeanPcs.Shape} {first : Level} {rest : List Level}
    (hl : Spec.LeanPcs.ladder shape.n shape.logInvRate = some (first :: rest)) :
    levelHeight shape.n first.whir = rootHeight shape := by
  obtain ⟨levels, hl', hf⟩ := ladder_facts (shape := shape) (valid_of_ladder hl)
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨h1, h2⟩ := hf.first first rfl
  rw [levelHeight, rootHeight, h1, h2]
  rfl

/-- **An accepted opening, under answers in `Option`**: the shape has levels, the answers hold
the seed, and the run of `verifyWhir` on the claim from the seed, the root of level `0` as
commitment `0`, a tree of `rootHeight` levels with leaves and rows of `2^6` words, returns. -/
theorem accepts_of_verifyWithHash {S : Bytes → Option Digest320}
    {F : KeccakState → Option KeccakState} {shape : Spec.LeanPcs.Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof}
    (h : verifyWithHash (m := Option) S F shape commitment claim proof = some true) :
    ∃ (first : Level) (rest : List Level) (seed : KeccakState) (folds : List E) (s : RunState 5),
      Spec.LeanPcs.ladder shape.n shape.logInvRate = some (first :: rest) ∧
      claimSeedWithHash (m := Option) S F shape commitment claim = some seed ∧
      runWithHashC (m := Option) kit Completion.stock S F
        (Spec.LeanPcs.verifyWhir (first :: rest) shape.n claim.point.toList claim.value)
        ⟨⟨seed, [], none⟩, proof,
          [(commitment.root, rootHeight shape, 2 ^ laneBits)]⟩ [] =
        some (some (folds, s)) := by
  rw [verifyWithHash] at h
  obtain ⟨r, hr, hsome⟩ := Option.bind_eq_some_iff.mp h
  have hr' : r.isSome = true := Option.some.inj hsome
  unfold verifyFoldsWithHash at hr
  rcases hl : Spec.LeanPcs.ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · simp only [hl] at hr
    obtain rfl : none = r := Option.some.inj hr
    exact absurd hr' (by decide)
  · simp only [hl] at hr
    obtain rfl : none = r := Option.some.inj hr
    exact absurd hr' (by decide)
  · simp only [hl] at hr
    obtain ⟨seed, hseed, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp hr
    rcases res with _ | ⟨folds, s⟩
    · obtain rfl : none = r := Option.some.inj hr
      exact absurd hr' (by decide)
    · rw [levelHeight_first hl] at hres
      exact ⟨first, rest, seed, folds, s, rfl, hseed, hres⟩

/-! ## The run -/

/-- **An accepted run of the opening has an extracted history**, from any history: if the run of
`verifyWhir` returns under answers in `Option`, the opening that returns its trace, followed by
`true`, accepts in the engine's reading from the history `h₀`, with the same final state. -/
theorem xrunC_of_verifyWhir {H : Bytes → Option Digest320} {F : KeccakState → Option KeccakState}
    {levels : List Level} {n : ℕ} {point : List E} {value : E}
    {s₀ s : RunState 5} {folds : List E}
    (h : runWithHashC (m := Option) kit Completion.stock H F
      (Spec.LeanPcs.verifyWhir levels n point value) s₀ [] = some (some (folds, s)))
    (h₀ : List Ev) :
    ∃ hist, xrunC kit Completion.stock H F
        ((verifyWhirG levels n point value).bind fun _ ↦
          VerifierProgram.ret true) s₀ h₀ = some (true, s, h₀ ++ hist) := by
  obtain ⟨hist, hx⟩ := xrunC_of_runWithHashC kit Completion.skeletal_stock H F _ s₀ [] h
  rw [verifyWhir_eq, xrunC_bind] at hx
  obtain ⟨⟨tr, s', hist'⟩, hr, hret⟩ := Option.bind_eq_some_iff.mp hx
  simp only [xrunC, Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨-, rfl, rfl⟩ := hret
  refine ⟨hist', ?_⟩
  have ha := xrunC_stock_append_hist kit H F h₀
    ((verifyWhirG levels n point value).bind fun _ ↦ VerifierProgram.ret true)
    s₀ []
  rw [List.append_nil] at ha
  rw [ha, xrunC_bind, hr]
  rfl

/-! ## The verifier's queries -/

/-- A computation of cost at most `Q`, each query costing at least one, makes at most `Q`
queries. -/
theorem isTotalQueryBound_of_cost {ι α : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
    (hw : ∀ t, 1 ≤ w t) {oa : OracleComp spec α} {Q : ℕ} (h : Common.QueryCostAtMost oa w Q) :
    IsTotalQueryBound oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    have := hw t
    exact isTotalQueryBound_query_bind_iff.mpr
      ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

/-- **The verifier makes at most `verifierCallBound` queries** to the two random oracles. -/
theorem pcsV_queries (a : ExtractionInput) : IsTotalQueryBound (pcsV a) verifierCallBound :=
  isTotalQueryBound_of_cost (fun t ↦ by
    rcases t with x | s
    · rw [pcsBlocks_inl]
      exact Nat.le_add_left 1 _
    · exact le_rfl) (pcsV_cost a)

end LeanPcs

end
