module

public import Chain.Complete.Needs.ChainRuns
public import Chain.Complete.Trace

/-!
# The frame check's head, recorded

The frame check's verifier (`verifyTWith`) draws its head by a run of blocks (`headWith_eq`): its `α` is the challenge
of the rate of the label's answer's state hashed with the stream's first 160 bytes (`always_recorded_verifyTWith`).
-/

@[expose] public section

open Security

namespace Chain.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf length_stateOf)
open Pi2.Sound (runC runC_bind runC_pure runC_sample runBlocks headBlocks results afterBlocks segs)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-- **The head from the head's blocks' reads**: `α, γ` off the first rate, `t` off the second. -/
def headOfRs (statement : List E) : List (List Bytes × Bytes) → Option Head
  | [([h1, h2, h3, wh, wt], ag), ([qh, qt], t)] =>
    some (Pi2.Sound.headOf statement h1 h2 h3 wh wt qh qt (Pi2.Sound.chalOf ag) (Spec.Chain.challengeAt ag 1)
      (Pi2.Sound.chalOf t))
  | _ => none

section Head

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **The head is a run of blocks**, three claim hashes read. -/
theorem headWith_eq (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash]) (statement : List E) :
    headWith π spec statement = runBlocks π headBlocks >>= fun rs ↦ Pi2.Piop.liftOpt (headOfRs statement rs) := by
  unfold headWith
  simp only [hr, readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, bind_assoc, pure_bind,
    Pi2.Sound.sampleWith_eq, Pi2.Sound.samplePairWith_eq, map_eq_bind_pure_comp, Function.comp_apply]
  simp only [runBlocks, Pi2.Sound.block, Pi2.Sound.takes, headBlocks, List.mapM_cons, List.mapM_nil, bind_assoc,
    pure_bind]
  simp only [headOfRs, Pi2.Sound.headOf, Pi2.hashLimbs]
  rfl

/-- **The rest of the verifier keeps the head.** -/
theorem runC_keep {α : Type} (h : Head) (x : ChanM m α) (c : Chan) :
    runC (do let r ← x; (finish : ChanM m Unit); pure (h, r)) c =
      (Option.map fun p ↦ ((h, p.1), p.2)) <$> runC (do let r ← x; (finish : ChanM m Unit); pure r) c := by
  simp only [runC_bind, map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨r, c'⟩
  · simp
  · simp only [map_bind]
    refine bind_congr fun o' ↦ ?_
    rcases o' with _ | ⟨u, c''⟩
    · simp
    · simp [runC_pure]

end Head

/-- **A channel program's steps, recorded.** -/
theorem always_recorded_runC_bind {α β : Type} {x : ChanM Rpm.Comp α} {f : α → ChanM Rpm.Comp β} {c : Chan}
    {P : Option (α × Chan) × Rpm.Log → Prop} {Q : Option (β × Chan) × Rpm.Log → Prop}
    (hx : Always (recorded (runC x c)) P) (hnone : ∀ L, P (none, L) → Q (none, L))
    (hf : ∀ a c' L, P (some (a, c'), L) → Always (recorded (runC (f a) c')) fun q ↦ Q (q.1, L ++ q.2)) :
    Always (recorded (runC (x >>= f) c)) Q := by
  rw [runC_bind]
  refine PcsUse.always_recorded_bind hx fun p hp ↦ ?_
  obtain ⟨o, L⟩ := p
  rcases o with _ | ⟨a, c'⟩
  · rw [PcsUse.recorded_pure]
    show Q (none, L ++ [])
    rw [List.append_nil]
    exact hnone L hp
  · exact hf a c' L hp

/-- **A run of blocks, recorded**: its reads off the chain's runs over its segments. -/
theorem always_recorded_runBlocks (bl : List (List ℕ)) (c : Chan) (hc : c.cursor ≤ c.data.length) :
    Always (recorded (runC (runBlocks Rpm.queryPermutation bl) c)) fun q ↦
      ∀ rs c', q.1 = some (rs, c') → ∃ sts, KChain (LeanPcs.commitQueries q.2) c.state
        (segs c.data c.absorbed c.cursor bl) sts ∧ rs = results c.data c.cursor bl sts := by
  rw [Pi2.Sound.runC_runBlocks _ _ _ hc, PcsUse.recorded_map]
  refine PcsUse.always_map ((always_recorded_chainK _ _).mono fun q hq rs c' h ↦ ?_)
  dsimp only at h
  split at h
  · cases h
    exact ⟨q.1, hq, rfl⟩
  · cases h

/-- **The frame check's head, recorded**: where π2's verifier draws a head, it is the head blocks' reads off the
label's run and the chain's runs over the stream's head segments. -/
theorem always_recorded_verifyTWith (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (claim stream publicInput : Bytes) (hp : publicInputOf claim = some publicInput) :
    Always (recorded (verifyTWith Rpm.queryPermutation inst claim stream)) fun p ↦
      ∀ hd red, p.1 = some (hd, red) → ∃ d0 sts,
        ChainRun (LeanPcs.commitQueries p.2) (inst.spec.fold.name ++ inst.iv ++ claim) d0 ∧
        KChain (LeanPcs.commitQueries p.2) (stateOf d0) (segs stream 0 0 headBlocks) sts ∧
        headOfRs (statementWords publicInput) (results stream 0 headBlocks sts) = some hd := by
  unfold verifyTWith
  rw [hp]
  dsimp only
  refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p ⟨d0, h0, e0⟩ ↦ ?_
  rw [headWith_eq _ _ hr, bind_pure_comp, PcsUse.recorded_map]
  refine PcsUse.always_map ?_
  change Always (recorded (runC _ (Chan.init p.1 stream))) _
  rw [bind_assoc]
  refine always_recorded_runC_bind (always_recorded_runBlocks headBlocks _ (Nat.zero_le _))
    (fun L _ hd red h ↦ by cases h) fun rs c' L hL ↦ ?_
  obtain ⟨sts, hsts, rfl⟩ := hL rs c' rfl
  simp only [Chan.init] at hsts ⊢
  rw [runC_bind, Pi2.Sound.runC_liftOpt]
  rcases hh : headOfRs (statementWords publicInput) (results stream 0 headBlocks sts) with _ | h
  · simp only [Option.map_none, pure_bind]
    rw [PcsUse.recorded_pure]
    intro hd red hx
    cases hx
  · simp only [Option.map_some, pure_bind]
    have e := runC_keep h (tailWith Rpm.queryPermutation inst.spec h) c'
    rw [e, PcsUse.recorded_map]
    refine PcsUse.always_map ((Pi2.Sound.always_true _).mono fun q _ hd red hx ↦ ?_)
    simp only [Option.map_map] at hx
    rcases hq : q.1 with _ | ⟨r, c''⟩
    · rw [hq] at hx; cases hx
    · rw [hq] at hx
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      refine ⟨d0, sts, h0.mono fun e he ↦ mem_commitQueries_append_left he, ?_, hh⟩
      rw [← e0]
      exact hsts.mono fun e he ↦ mem_commitQueries_append_right (mem_commitQueries_append_left he)

end Chain.Complete

end
