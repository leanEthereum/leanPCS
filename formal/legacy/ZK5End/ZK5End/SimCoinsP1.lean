-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `RestGrind`'s opening): `lamPre`'s calls before `λ` against the lazily sampled permutation, what
-- they record and which edges they add.
import ZK5End.SimCoinsDet

/-!
# The opening's calls before `λ`

`lamPre F root c claim` is `p1 F c claim` (the claim's Keccak-256, the seed, the out-of-domain point recomputed)
then `λ`'s call at `duplexInput ⟨y_s, rootPend root⟩` (`lamPre_eq`); over the simulator's `π` it is the model's
computation run (`lamPre_lift`).

* **`Grows P E E'`**: `E'` is `E` with edges whose inputs have `P` prepended, every recorded answer kept.
* **`p1_supp`**: a run of `p1` from `E` records a trace of the claim's Keccak-256 (`AbsTr`) and the seed's answer,
  and adds only edges at the trace's inputs, the seed's input, or zero-capacity inputs (the out-of-domain point).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open V5zCore.PlainZkTable.CoinsAlt (capZ CapEq)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### `lamPre` as `p1`, then `λ`'s call -/

section Monadic

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- **The opening's calls before `λ`**: the claim's Keccak-256, the seed's call, the out-of-domain point
recomputed. Returns the seed's answer and the point. -/
def p1 (c : Commitment) (claim : Claim) : m (KeccakState × List E) := do
  let iv ← keccak256With F (pcsClaimBytes c claim)
  let y ← F (seedInput iv zeroDigest)
  let zo ← oodPointWith F claim.point.length c.root
  return (y, zo)

/-- `λ`'s call after `p1`. -/
def lamCall (root : Digest) (q : KeccakState × List E) : m (List E × E × Sponge) := do
  let yl ← F (duplexInput ⟨q.1, rootPend root⟩)
  return (q.2, challengeOf yl, ⟨yl, []⟩)

theorem lamPre_eq (root : Digest) (c : Commitment) (claim : Claim) :
    lamPre F root c claim = p1 F c claim >>= lamCall F root := by
  simp [lamPre, p1, lamCall, pcsSpongeWith, Compile.absorb, Compile.squeeze, Compile.duplex, rateScalars, rootPend]

end Monadic

theorem lamPre_lift (root : Digest) (c : Commitment) (claim : Claim) :
    lamPre simPerm root c claim = liftSim (lamPre queryPermutation root c claim) := by
  have h := V5zCore.PlainZkTable.Coins.isHom_simulateQ (progOracle)
  unfold lamPre liftSim
  simp only [h.bind, h.pure, V5zCore.PlainZkTable.Coins.IsHom.sponge h, V5zCore.PlainZkTable.Coins.IsHom.absorb' h,
    V5zCore.PlainZkTable.Coins.IsHom.ood h, V5zCore.PlainZkTable.Coins.IsHom.squeeze' h]
  rfl

/-! ### Growing edges -/

/-- **`E'` grows from `E` by edges with inputs in `P`**, every recorded answer kept. -/
def Grows (P : KeccakState → Prop) (E E' : Edges) : Prop :=
  (∃ N, E' = N ++ E ∧ ∀ e ∈ N, P e.1) ∧ ∀ x y, forwardLookup E x = some y → forwardLookup E' x = some y

theorem Grows.refl (P : KeccakState → Prop) (E : Edges) : Grows P E E :=
  ⟨⟨[], rfl, by simp⟩, fun _ _ h ↦ h⟩

theorem Grows.mono {P Q : KeccakState → Prop} {E E' : Edges} (h : Grows P E E') (hPQ : ∀ x, P x → Q x) :
    Grows Q E E' :=
  ⟨by obtain ⟨N, hN, hP⟩ := h.1; exact ⟨N, hN, fun e he ↦ hPQ _ (hP e he)⟩, h.2⟩

theorem Grows.trans {P Q : KeccakState → Prop} {E E' E'' : Edges} (h1 : Grows P E E') (h2 : Grows Q E' E'') :
    Grows (fun x ↦ P x ∨ Q x) E E'' := by
  obtain ⟨⟨N1, rfl, hP⟩, hl1⟩ := h1
  obtain ⟨⟨N2, rfl, hQ⟩, hl2⟩ := h2
  refine ⟨⟨N2 ++ N1, by simp, fun e he ↦ ?_⟩, fun x y hx ↦ hl2 x y (hl1 x y hx)⟩
  rcases List.mem_append.1 he with he | he
  · exact Or.inr (hQ e he)
  · exact Or.inl (hP e he)

/-- The lazy run of a computation of the model. -/
abbrev lz {α : Type} (X : OracleComp RandomPermutationOracles α) (E : Edges) : ProbComp (α × Edges) :=
  (simulateQ lazyRandomPermutationOracles X).run E

theorem lz_bind {α β : Type} (X : OracleComp RandomPermutationOracles α) (f : α → OracleComp RandomPermutationOracles β)
    (E : Edges) : lz (X >>= f) E = lz X E >>= fun p ↦ lz (f p.1) p.2 := by
  simp only [lz, simulateQ_bind, StateT.run_bind]

theorem lz_pure {α : Type} (a : α) (E : Edges) : lz (pure a : OracleComp RandomPermutationOracles α) E = pure (a, E) := by
  simp [lz]

theorem lz_call (x : KeccakState) (E : Edges) :
    lz (queryPermutation x) E = (lazyRandomPermutation (.forward x)).run E := by
  simp [lz, queryPermutation, lazyRandomPermutationOracles]
  rfl

/-- **One call records its answer** and grows the edges by its input. -/
theorem call_supp (x : KeccakState) (E : Edges) (z : KeccakState × Edges) (hz : z ∈ support (lz (queryPermutation x) E)) :
    forwardLookup z.2 x = some z.1 ∧ Grows (· = x) E z.2 := by
  rw [lz_call] at hz
  cases hx : forwardLookup E x with
  | some y =>
    simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hx, Grows.refl _ _⟩
  | none =>
    simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx, support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    refine ⟨by simp [forwardLookup], ⟨[(x, y)], rfl, by simp⟩, fun x' y' hx' ↦ ?_⟩
    simp only [forwardLookup]
    rw [if_neg (fun h ↦ by subst h; rw [hx] at hx'; cases hx')]
    exact hx'

/-! ### The claim's Keccak-256 -/

theorem absorb_supp : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8) (E : Edges) (z : KeccakState × Edges),
    z ∈ support (lz (absorbWith queryPermutation b st d) E) →
    ∃ tr, AbsTr b st d tr ∧ (∀ e ∈ tr, forwardLookup z.2 e.1 = some e.2) ∧
      (tr.getLastD (default, default)).2 = z.1 ∧ Grows (fun x ↦ ∃ e ∈ tr, e.1 = x) E z.2
  | 0, st, d, E, z, hz => by
    have e : absorbWith queryPermutation 0 st d = queryPermutation (blockIn st (padBlock d)) := rfl
    rw [e] at hz
    obtain ⟨hl, hg⟩ := call_supp _ E z hz
    exact ⟨[(blockIn st (padBlock d), z.1)], ⟨z.1, rfl⟩, by simpa using hl, by simp,
      hg.mono fun x hx ↦ ⟨_, List.mem_singleton_self _, hx.symm⟩⟩
  | b + 1, st, d, E, z, hz => by
    have e : absorbWith queryPermutation (b + 1) st d = queryPermutation (blockIn st (d.take rate)) >>= fun st' ↦
        absorbWith queryPermutation b st' (d.drop rate) := rfl
    rw [e, lz_bind, mem_support_bind_iff] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    obtain ⟨hl1, hg1⟩ := call_supp _ E z1 hz1
    obtain ⟨tr, htr, hrec, hlast, hg⟩ := absorb_supp b z1.1 (d.drop rate) z1.2 z hz
    refine ⟨(blockIn st (d.take rate), z1.1) :: tr, ⟨z1.1, tr, rfl, htr⟩, fun e he ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact hg.2 _ _ hl1
      · exact hrec e he
    · obtain ⟨y1, rest1, hr1⟩ := absTr_head b z1.1 (d.drop rate) tr htr
      rw [hr1] at hlast ⊢
      simpa [List.getLastD_cons] using hlast
    · refine (hg1.trans hg).mono fun x hx ↦ ?_
      rcases hx with rfl | ⟨e, he, rfl⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

theorem keccak_supp (d : List UInt8) (E : Edges) (z : Digest × Edges)
    (hz : z ∈ support (lz (keccak256With queryPermutation d) E)) :
    ∃ tr, AbsTr (d.length / rate) zeroSt d tr ∧ (∀ e ∈ tr, forwardLookup z.2 e.1 = some e.2) ∧
      PcsQuotient.EndToEnd.digestOf (tr.getLastD (default, default)).2 = z.1 ∧
      Grows (fun x ↦ ∃ e ∈ tr, e.1 = x) E z.2 := by
  unfold KeccakHash.keccak256With at hz
  rw [lz_bind, mem_support_bind_iff] at hz
  obtain ⟨z1, hz1, hz⟩ := hz
  rw [lz_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨tr, htr, hrec, hlast, hg⟩ := absorb_supp _ zeroSt d E z1 hz1
  exact ⟨tr, htr, hrec, by rw [hlast]; rfl, hg⟩

theorem keccak_short_supp (d : List UInt8) (hd : d.length < rate) (E : Edges) (z : Digest × Edges)
    (hz : z ∈ support (lz (keccak256With queryPermutation d) E)) : Grows capZ E z.2 := by
  obtain ⟨tr, htr, -, -, hg⟩ := keccak_supp d E z hz
  rw [Nat.div_eq_of_lt hd] at htr
  obtain ⟨y, rfl⟩ := htr
  refine hg.mono fun x hx ↦ ?_
  obtain ⟨e, he, rfl⟩ := hx
  rw [List.mem_singleton] at he
  subst he
  exact capZ_blockIn_zero _

theorem mapM_supp {α β : Type} (P : KeccakState → Prop) (f : α → OracleComp RandomPermutationOracles β)
    (hf : ∀ a E z, z ∈ support (lz (f a) E) → Grows P E z.2) :
    ∀ (l : List α) (E : Edges) (z : List β × Edges), z ∈ support (lz (l.mapM f) E) → Grows P E z.2
  | [], E, z, hz => by
    rw [List.mapM_nil, lz_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Grows.refl _ _
  | a :: l, E, z, hz => by
    rw [List.mapM_cons, lz_bind, mem_support_bind_iff] at hz
    obtain ⟨z1, hz1, hz⟩ := hz
    rw [lz_bind, mem_support_bind_iff] at hz
    obtain ⟨z2, hz2, hz⟩ := hz
    rw [lz_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ((hf a E z1 hz1).trans (mapM_supp P f hf l z1.2 z2 hz2)).mono fun x hx ↦ by rcases hx with h | h <;> exact h

theorem ood_supp (n : ℕ) (r : Digest) (Eb : Edges) (z : List E × Edges)
    (hz : z ∈ support (lz (oodPointWith queryPermutation n r) Eb)) : Grows capZ Eb z.2 := by
  unfold oodPointWith at hz
  refine mapM_supp capZ _ (fun j E' z' hz' ↦ ?_) _ Eb z hz
  rw [lz_bind, mem_support_bind_iff] at hz'
  obtain ⟨z1, hz1, hz'⟩ := hz'
  rw [lz_pure, support_pure, Set.mem_singleton_iff] at hz'
  subst hz'
  exact keccak_short_supp _ (by rw [oodInput_len]; decide) E' z1 hz1

/-- **What `p1` records and adds.** -/
theorem p1_supp (c : Commitment) (claim : Claim) (Eb : Edges) (z : (KeccakState × List E) × Edges)
    (hz : z ∈ support (lz (p1 queryPermutation c claim) Eb)) :
    ∃ tr, AbsTr ((pcsClaimBytes c claim).length / rate) zeroSt (pcsClaimBytes c claim) tr ∧
      (∀ e ∈ tr, forwardLookup z.2 e.1 = some e.2) ∧
      forwardLookup z.2 (seedOf (tr.getLastD (default, default)).2) = some z.1.1 ∧
      Grows (fun x ↦ (∃ e ∈ tr, e.1 = x) ∨ x = seedOf (tr.getLastD (default, default)).2 ∨ capZ x) Eb z.2 := by
  unfold p1 at hz
  rw [lz_bind, mem_support_bind_iff] at hz
  obtain ⟨z1, hz1, hz⟩ := hz
  obtain ⟨tr, htr, hrec, hdig, hg1⟩ := keccak_supp _ Eb z1 hz1
  rw [lz_bind, mem_support_bind_iff] at hz
  obtain ⟨z2, hz2, hz⟩ := hz
  rw [lz_bind, mem_support_bind_iff] at hz
  obtain ⟨z3, hz3, hz⟩ := hz
  rw [lz_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hseed : seedInput z1.1 zeroDigest = seedOf (tr.getLastD (default, default)).2 := by
    rw [seedOf, hdig]
  rw [hseed] at hz2
  obtain ⟨hl2, hg2⟩ := call_supp _ _ z2 hz2
  have hg3 := ood_supp _ _ _ z3 hz3
  refine ⟨tr, htr, fun e he ↦ hg3.2 _ _ (hg2.2 _ _ (hrec e he)), hg3.2 _ _ hl2, ?_⟩
  refine ((hg1.trans hg2).trans hg3).mono fun x hx ↦ ?_
  rcases hx with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end

end V5z.StepWT
