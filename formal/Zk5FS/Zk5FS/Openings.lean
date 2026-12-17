-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O). The opening's prover is the Statement's `proveClaimWith`
-- (`formal/Statement/PcsQuotient/Prover.lean`), on leanerVM's WHIR prover and sponge (branch `mumbai`, commit
-- 6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`'s `runFrom`, `Statement/LeanVmVerifier.lean`'s `Sponge`).
import Zk5FS.Closed

/-!
# The openings' sponges, with tracked queries

Each opening (`proveClaimWith`, leanVM's WHIR prover) starts from its own sponge (`pcsSpongeWith`): Keccak-256 of
the claim's bytes (`pcsClaimBytes`: version, `n`, root, out-of-domain answer, point, value), then one permutation of
the seed input. Every coin of the opening (`λ`, the lane challenges, the query positions, the later levels') is
squeezed from that sponge after the seed, so it is drawn **after the commitment and the claim point**, from the
seed's capacity.

* **`spongeF c claim`**: the sponge with each permutation call tracked (`FProg.q`); **`interpR_spongeF`**: run for
  real, it is `pcsSpongeWith`. **`openingF`**: the opening as the tracked sponge, then the rest of the opening
  (`openRest`: the root's halves absorbed, the out-of-domain point, the WHIR prover's run) a black box;
  **`interpR_openingF`**: run for real, it is `proveClaimWith`.
* **The seed is programmed** (`out_spongeF`): run with the stream `es` (`interpS`), the opening's initial sponge is
  `⟨mk (es i) w, []⟩`, `i` its last tracked query (`countQ_spongeF`), `w` fresh uniform words: in the ideal run, a
  uniform state independent of everything before (`idealPerm`'s answer).
* **Its cost** (`badB_spongeF`): the first block's local cost `εq s x₁` (`x₁ = firstBlock (pcsClaimBytes c claim)`),
  then each later block and the seed at most `δq L`, each injective in the previous answer (`badB_chain`). The first
  block holds the claim's root, answer and first coordinates; bounding its local cost (that no earlier permutation
  call had that input) is the one freshness fact left to the composition.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

variable {A α : Type}

/-! ### The sponge and the opening -/

/-- **The opening's sponge with tracked queries**: each block of the claim's bytes, then the seed. -/
noncomputable def spongeF (c : Commitment) (claim : Claim) : FProg A Sponge :=
  (keccakF (pcsClaimBytes c claim)).bind fun iv ↦ .q (seedInput iv zeroDigest) fun st ↦ .ret ⟨st, []⟩

theorem interpR_spongeF (c : Commitment) (claim : Claim) :
    interpR (spongeF (A := A) c claim) = pcsSpongeWith edgePerm c claim := by
  simp only [spongeF, pcsSpongeWith, interpWith_bind, interpR_keccakF, interpWith]

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The opening after its sponge** (`proveClaimWith` from the sponge on): the root's halves absorbed, the
out-of-domain point, the WHIR prover's run. -/
def openRest (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) (sp : Sponge) :
    m (Option Compile.Proof) := do
  let n := claim.point.length
  let (r0, r1) := digestScalars tree.root
  let sp ← absorb F sp r0 dsObserve
  let sp ← absorb F sp r1 dsObserve
  let z ← oodPointWith F n c.root
  let program := verifyStackedOpening n logInvRate (pcsStackClaims z c claim)
  let r ← runFrom F fuel program (some (pcsOpeningScript n table z c claim)) sp [tree]
  return r.map fun t ↦ ⟨r0 :: r1 :: t.1, t.2⟩

/-- **An opening is its sponge, then the rest.** -/
theorem proveClaimWith_split (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith F fuel tree table c claim = pcsSpongeWith F c claim >>= openRest F fuel tree table c claim := by
  unfold proveClaimWith openRest
  rcases digestScalars tree.root with ⟨r0, r1⟩
  rfl

end With

/-- **The opening with its sponge's queries tracked**, the rest a black box. -/
noncomputable def openingF (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    FProg A (Option Compile.Proof) :=
  (spongeF c claim).bind fun sp ↦ .step (openRest edgePerm fuel tree table c claim sp) .ret

theorem interpR_openingF (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    interpR (openingF (A := A) fuel tree table c claim) = proveClaimWith edgePerm fuel tree table c claim := by
  simp only [openingF, interpWith_bind, interpR_spongeF, interpWith, bind_pure, proveClaimWith_split]

/-! ### The seed is programmed -/

theorem countQ_spongeF (c : Commitment) (claim : Claim) :
    CountQ (spongeF (A := A) c claim) ((pcsClaimBytes c claim).length / rate + 2) :=
  CountQ.bind (b := 1) (countQ_keccakF _) fun _ ↦ ⟨0, rfl, fun _ ↦ rfl⟩

theorem countQ_openingF (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    CountQ (openingF (A := A) fuel tree table c claim) ((pcsClaimBytes c claim).length / rate + 2) :=
  CountQ.bind (b := 0) (countQ_spongeF c claim) fun _ _ ↦ rfl

/-- **The programmed seed**: run with the stream `es`, the opening's initial sponge is a state whose challenge part
is the stream's element at its last tracked query, with an empty queue. -/
theorem out_spongeF (c : Commitment) (claim : Claim) (es : List E) (s : Edges × A) (o : Sponge × (Edges × A))
    (ho : o ∈ support ((interpS (spongeF c claim) es).run s)) :
    ∃ w, o.1 = ⟨mk (es.getD ((pcsClaimBytes c claim).length / rate + 1) 0) w, []⟩ := by
  obtain ⟨p, -, ho⟩ := mem_bind (countQ_keccakF _) ho
  obtain ⟨w, s', ho⟩ := mem_q ho
  simp only [interpS, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  exact ⟨w, by rw [headD_drop]⟩

/-! ### The sponge's cost -/

/-- The first permutation input of Keccak-256 of `d`. -/
def firstBlock (d : List UInt8) : KeccakState :=
  if d.length / rate = 0 then blockIn zeroSt (padBlock d) else blockIn zeroSt (d.take rate)

theorem seedInput_inj : Function.Injective fun iv : Digest ↦ seedInput iv zeroDigest := by
  intro a b h
  have h' : ∀ i : Fin 4, a[i.val] = b[i.val] := fun i ↦ by
    have := congrArg (fun v : KeccakState ↦ v[i.val]'(by omega)) h
    simpa [seedInput, i.isLt] using this
  exact Vector.ext fun i hi ↦ h' ⟨i, hi⟩

/-- The rest of the sponge after an answer: the later blocks, then the seed, each injective in the previous answer. -/
theorem badB_absorb_seed (L : ℕ) (K : Sponge → FProg A α) (B : ℝ≥0∞) :
    ∀ (b : ℕ) (d : List UInt8) (x : KeccakState) (s : Edges × A), s.1.length + b + 3 ≤ L →
      (∀ sp (s' : Edges × A), s'.1.length = s.1.length + b + 3 → badB (K sp) s' ≤ B) →
      ∑' y, Pr{let z ← uState}[z = y] * badB ((absorbF b y d).bind fun st ↦
          .q (seedInput (digestOf st) zeroDigest) fun st' ↦ K ⟨st', []⟩) ((x, y) :: s.1, s.2) ≤
        (b + 2) * δq L + B
  | 0, d, x, s, hs, hK => by
    simp only [absorbF, FProg.bind]
    refine (badB_chain L x (fun y ↦ blockIn y (padBlock d)) (prEvent_state_inj _)
      (fun y y' ↦ .q (seedInput (digestOf y') zeroDigest) fun st' ↦ K ⟨st', []⟩) s (by omega) (δq L + B)
      fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    refine badB_chain L _ (fun y ↦ seedInput (digestOf y) zeroDigest)
      (fun z ↦ prEvent_uState_digest _ seedInput_inj z) (fun _ st' ↦ K ⟨st', []⟩) ((x, y) :: s.1, s.2)
      (by simp only [List.length_cons]; omega) B fun y' ↦ ?_
    refine badB_last (seedInput (digestOf y') zeroDigest) (fun st' ↦ K ⟨st', []⟩)
      ((blockIn y (padBlock d), y') :: (x, y) :: s.1, s.2) B fun y'' ↦ hK _ _ ?_
    simp only [List.length_cons]
  | b + 1, d, x, s, hs, hK => by
    simp only [absorbF, FProg.bind]
    refine (badB_chain L x (fun y ↦ blockIn y (d.take rate)) (prEvent_state_inj _)
      (fun _ y' ↦ (absorbF b y' (d.drop rate)).bind fun st ↦
        .q (seedInput (digestOf st) zeroDigest) fun st' ↦ K ⟨st', []⟩) s (by omega)
      ((b + 2) * δq L + B) fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    exact badB_absorb_seed L K B b (d.drop rate) _ ((x, y) :: s.1, s.2)
      (by simp only [List.length_cons]; omega) fun sp s' hs' ↦ hK sp s' (by simp only [List.length_cons] at hs'; omega)

/-- **The sponge's cost**, then a continuation's: the first block's local cost, then `δq L` for each later block
and the seed. -/
theorem badB_spongeF (L : ℕ) (c : Commitment) (claim : Claim) (K : Sponge → FProg A α) (s : Edges × A)
    (hs : s.1.length + (pcsClaimBytes c claim).length / rate + 2 ≤ L) (B : ℝ≥0∞)
    (hK : ∀ sp (s' : Edges × A), s'.1.length = s.1.length + ((pcsClaimBytes c claim).length / rate + 2) →
      badB (K sp) s' ≤ B) :
    badB ((spongeF c claim).bind K) s ≤
      εq s (firstBlock (pcsClaimBytes c claim)) + ((pcsClaimBytes c claim).length / rate + 1 : ℕ) * δq L + B := by
  generalize hd : pcsClaimBytes c claim = d at hs hK ⊢
  simp only [spongeF, hd, PcsQuotient.EndToEnd.keccakF, FProg.bind_assoc, FProg.bind]
  unfold firstBlock
  generalize hb : d.length / rate = b at hs hK ⊢
  cases b with
  | zero =>
    simp only [absorbF, FProg.bind, ite_true]
    rw [badB_q, show εq s (blockIn zeroSt (padBlock d)) + ((0 + 1 : ℕ) : ℝ≥0∞) * δq L + B =
      εq s (blockIn zeroSt (padBlock d)) + (δq L + B) by push_cast; ring]
    refine add_le_add le_rfl ?_
    refine badB_chain L _ (fun y ↦ seedInput (digestOf y) zeroDigest)
      (fun z ↦ prEvent_uState_digest _ seedInput_inj z) (fun _ st' ↦ K ⟨st', []⟩) s (by omega) B fun y' ↦ ?_
    refine badB_last (seedInput (digestOf y') zeroDigest) (fun st' ↦ K ⟨st', []⟩)
      ((blockIn zeroSt (padBlock d), y') :: s.1, s.2) B fun y'' ↦ hK _ _ ?_
    simp only [List.length_cons]
  | succ b =>
    simp only [absorbF, FProg.bind, Nat.succ_ne_zero, ite_false]
    rw [badB_q, show εq s (blockIn zeroSt (d.take rate)) + ((b + 1 + 1 : ℕ) : ℝ≥0∞) * δq L + B =
      εq s (blockIn zeroSt (d.take rate)) + ((b + 2) * δq L + B) by push_cast; ring]
    refine add_le_add le_rfl ?_
    exact badB_absorb_seed L K B b (d.drop rate) _ s (by omega) fun sp s' hs' ↦ hK sp s' (by omega)

/-! ### The phase, then tracked continuations (the openings), programmed -/

/-- **The phase and a tracked continuation, programmed**: for a continuation `k` with `n` tracked queries and draws
on every path (the openings as `openingF`, their sponges' queries tracked) costing at most `B` from any state of at
most `L` edges, the real run (`interpR`: the challenge phase, then `k` with the lazily sampled permutation) is within
`εfs5 + B` of the programmed run: a uniform stream chosen first, the phase's challenges and scalars and `k`'s tracked
answers (the openings' seeds) read from it, on every observation with values in `[0, 1]`. -/
theorem phase5_programmed_bind {β : Type} (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement)
    (s : Edges × A) (hs : s.1.length = 0) (k : Challenges5 × PhaseOut5 → FProg A β) (n : ℕ)
    (hn : ∀ o, CountQ (k o) n) (B : ℝ≥0∞) (hk : ∀ o (s' : Edges × A), s'.1.length ≤ phaseL → badB (k o) s' ≤ B) :
    CloseF ((interpR ((phaseF5 c stmt).bind k)).run s)
      (do let es ← iidE (2 * c.cellVars + 18 + n); (interpS ((phaseF5 c stmt).bind k) es).run s) (εfs5 + B) :=
  closeF_congr_right ((close _ s).mono (phase_bound5_bind c hc stmt s hs k B hk))
    (stream _ _ ((countQ_phaseF5 c stmt).bind hn) s)

theorem interpR_phaseF5_bind {β : Type} (c : HalfCircuit) (stmt : Statement) (k : Challenges5 × PhaseOut5 → FProg A β) :
    interpR ((phaseF5 c stmt).bind k) = challengePhase5 c stmt uniformReveal5 >>= fun o ↦ interpR (k o) := by
  rw [← interpR_phaseF5]
  exact interpWith_bind _ _ _

end Zk5FS
