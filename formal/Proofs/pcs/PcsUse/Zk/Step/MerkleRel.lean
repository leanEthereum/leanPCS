module

public import PcsUse.Zk.Step.MerkleDefs
public import LeanVM.Pcs.Zk.Step.MerkleLog
public import PcsUse.Zk.Step.LazyRun
public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import LeanVM.Pcs.Zk.Step.MerkleRel

/-!
# The real and the logged random-oracle run, a step of the oracles at a time

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/MerkleRel.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

The Merkle-lazy step of leanPCS's zero knowledge (`merkleLazy_untilBad`) couples two runs of the
two random oracles `H` and `F`: the real run (`runS`, the oracles lazily sampled) and the logged
run (`runL`, the same with the log of the bad events `M1` and `M2`).

* `relTriple_support`, `relTriple_of_bad`, `relTriple_simulateQ_run_untilBad`: couplings
  (VCVio's `RelTriple`) that hold until the right side turns bad.
* `Planted`, `Pending`, `BadX`: the bad events with some leaves planted beside those the log
  records, for the tree of level `0`, whose leaves the Merkle-lazy world records only in `prove`.
* `CacheRel`: the relation between the caches. The real cache holds the digest of every leaf it
  hashed; the logged run's holds none at a pending leaf, one that is planted and not yet opened.
* `oracle_step`, `relTriple_embedZ`: a step of the oracles, and so every computation that calls
  coins, `H`, `π` and `π⁻¹` only, keeps the caches related and gives the same answer in both
  runs, until `H` is queried at a pending leaf, which is the bad event `M1`.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-! ## Couplings -/

section Rel

variable {α β γ δ : Type}

end Rel

/-! ## The logged run -/

section Runs

variable {α β : Type}

end Runs

/-! ## The bad events, the leaves of level `0` counted before they are recorded -/

/-! ## The relation between the caches -/

/-- **Every opened point was planted, or asked of `H`, before it was opened**: the game opens
planted leaves, and an environment reprograms a point after asking it (`askE`). -/
def OpenedOK (log : List LazyEvent) : Prop :=
  ∀ before after data, log = before ++ LazyEvent.opened data :: after →
    (∃ event ∈ before, data ∈ event.leaves) ∨ LazyEvent.hashed (hKey data) ∈ before

/-- **The caches of the real and of the logged run agree off the pending leaves.** The answers of
`F` are the same; those of `H` are the same at every input that is not the input of the hash for
a pending leaf (`hKey`), and the logged run has none at the input for a pending leaf; the logged
run has an answer of `H` at the input for some bytes only where the log records a query there or
the bytes as an opened point; and every opened point was planted, or asked of `H`, before it was
opened (`OpenedOK`). -/
structure CacheRel (e : List Bytes) (c : RomCache) (s : RomCache × List LazyEvent) : Prop where
  other : ∀ x, c (.inr x) = s.1 (.inr x)
  same : ∀ input, (∀ data, Pending e s.2 data → input ≠ hKey data) →
    c (.inl input) = s.1 (.inl input)
  hidden : ∀ data, Pending e s.2 data → s.1 (.inl (hKey data)) = none
  touched : ∀ data, s.1 (.inl (hKey data)) ≠ none →
    LazyEvent.hashed (hKey data) ∈ s.2 ∨ LazyEvent.opened data ∈ s.2
  opened : OpenedOK s.2

omit [ZkLayout] in
/-- `OpenedOK` is kept when a query of `H` is logged. -/
theorem opened_append_hashed {log : List LazyEvent} {d : Bytes} (h : OpenedOK log) :
    OpenedOK (log ++ [LazyEvent.hashed d]) := by
  intro before after data heq
  rcases append_singleton_eq_split heq with ⟨-, h2, -⟩ | ⟨after', -, h1⟩
  · cases h2
  · exact h before after' data h1

omit [ZkLayout] in
/-- A query of `H` off the pending leaves that the caches answer keeps them related. -/
theorem CacheRel.hashed_hit {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) (input : Bytes) :
    CacheRel e c (s.1, s.2 ++ [LazyEvent.hashed input]) where
  other := hg.other
  same k hk := hg.same k fun d hd ↦ hk d ((pending_append_hashed e s.2 input d).mpr hd)
  hidden d hd := hg.hidden d (by rwa [pending_append_hashed] at hd)
  touched d hd := by
    rcases hg.touched d hd with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_left _ h)
  opened := opened_append_hashed hg.opened

omit [ZkLayout] in
/-- A fresh query of `H` off the pending leaves, answered alike, keeps the caches related. -/
theorem CacheRel.hashed_miss {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) {input : Bytes} (hn : ∀ data, Pending e s.2 data → input ≠ hKey data)
    (u : Common.DigestBytes320) :
    CacheRel e (c.cacheQuery (.inl input) u)
      (s.1.cacheQuery (.inl input) u, s.2 ++ [LazyEvent.hashed input]) where
  other x := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.other x
  same k hk := by
    by_cases hkk : k = input
    · subst hkk; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hkk),
        QueryCache.cacheQuery_of_ne _ _ (by simpa using hkk)]
      exact hg.same k fun d hd ↦ hk d ((pending_append_hashed e s.2 input d).mpr hd)
  hidden d hd := by
    rw [pending_append_hashed] at hd
    have hdd : hKey d ≠ input := fun h ↦ hn d hd h.symm
    show (s.1.cacheQuery (.inl input) u) (.inl (hKey d)) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hdd)]
    exact hg.hidden d hd
  touched d hd := by
    by_cases hdd : hKey d = input
    · subst hdd; exact Or.inl (by simp)
    · have hd' : s.1 (.inl (hKey d)) ≠ none := by
        rwa [show (s.1.cacheQuery (.inl input) u, s.2 ++ [LazyEvent.hashed input]).1
            (.inl (hKey d)) = s.1 (.inl (hKey d)) from
          QueryCache.cacheQuery_of_ne _ _ (by simpa using hdd)] at hd
      rcases hg.touched d hd' with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_left _ h)
  opened := opened_append_hashed hg.opened

/-- A fresh query of `F`, answered alike, keeps the caches related. -/
theorem CacheRel.fresh_other {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) (x : Common.KState320) (u : Common.KState320) :
    CacheRel e (c.cacheQuery (.inr x) u) (s.1.cacheQuery (.inr x) u, s.2) where
  other y := by
    by_cases hy : y = x
    · subst hy; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hy),
        QueryCache.cacheQuery_of_ne _ _ (by simpa using hy)]
      exact hg.other y
  same d hd := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.same d hd
  hidden d hd := by
    show (s.1.cacheQuery (.inr x) u) (.inl (hKey d)) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.hidden d hd
  touched d hd := by
    refine hg.touched d ?_
    rwa [show (s.1.cacheQuery (.inr x) u, s.2).1 (.inl (hKey d)) = s.1 (.inl (hKey d)) from
      QueryCache.cacheQuery_of_ne _ _ (by simp)] at hd
  opened := hg.opened

/-! ## A step of the two random oracles -/

section Step

variable {α β : Type}

/-- **A step of the two random oracles keeps the caches related**, with the same answer, or the
log turns bad. -/
theorem oracle_step (e : List Bytes) (t : HFSpec.Domain) (c : RomCache)
    (s : RomCache × List LazyEvent) (hg : CacheRel e c s) :
    RelTriple ((HFS.romImpl t).run c) ((loggedBase.oracle t).run s)
      fun p₁ p₂ ↦ BadX e p₂.2.2 ∨ (p₁.1 = p₂.1 ∧ CacheRel e p₁.2 p₂.2) := by
  rw [loggedBase_oracle_run]
  refine relTriple_map_right ?_
  rcases t with n | data | x
  · rw [romImpl_coin_run, romImpl_coin_run]
    refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun a b hab ↦ ?_)
    cases hab
    exact Or.inr ⟨rfl, by simpa [hashedEvent] using hg⟩
  · rw [Common.romImpl_inr_run, Common.romImpl_inr_run]
    by_cases hp : ∃ d, Pending e s.2 d ∧ data = hKey d
    · obtain ⟨d, hp, rfl⟩ := hp
      refine relTriple_post_mono (relTriple_true _ _) fun _ _ _ ↦ Or.inl ?_
      exact Or.inl ⟨d, s.2, [], rfl, hp.2, hp.1.mono (List.Subset.refl _)
        (List.subset_append_left _ _)⟩
    · replace hp : ∀ d, Pending e s.2 d → data ≠ hKey d := fun d hd h ↦ hp ⟨d, hd, h⟩
      refine relTriple_post_mono (relTriple_roStep _ c s.1 (hg.same data hp)) ?_
      rintro ⟨a, c₁⟩ ⟨b, c₂⟩ ⟨h1, h2 | h2⟩
      · obtain ⟨-, rfl, rfl⟩ := h2
        exact Or.inr ⟨h1, hg.hashed_hit data⟩
      · obtain ⟨-, h3, h4⟩ := h2
        dsimp only at h3 h4
        subst h3 h4
        exact Or.inr ⟨h1, hg.hashed_miss hp _⟩
  · rw [Common.romImpl_inr_run, Common.romImpl_inr_run]
    refine relTriple_post_mono (relTriple_roStep _ c s.1 (hg.other x)) ?_
    rintro ⟨a, c₁⟩ ⟨b, c₂⟩ ⟨h1, h2 | h2⟩
    · obtain ⟨-, rfl, rfl⟩ := h2
      exact Or.inr ⟨h1, by simpa [hashedEvent] using hg⟩
    · obtain ⟨-, h3, h4⟩ := h2
      dsimp only at h3 h4
      subst h3 h4
      exact Or.inr ⟨h1, by simpa [hashedEvent] using hg.fresh_other x _⟩

/-- **A computation of `ZSpec` runs alike in the two runs**, from related caches: the same value
and state of the simulator, the caches related, or the log turns bad. -/
theorem relTriple_embedZ (e : List Bytes) (X : OracleComp ZSpec α) (σ : RomSim) (c : RomCache)
    (s : RomCache × List LazyEvent) (hg : CacheRel e c s) :
    RelTriple (runS (embedZ X) σ c) (runL (embedZ X) σ s)
      fun z w ↦ BadX e w.2.2 ∨ (z.1 = w.1 ∧ CacheRel e z.2 w.2) := by
  unfold runS runL
  rw [simulateQ_embedZ_run', simulateQ_embedZ_run']
  refine relTriple_simulateQ_run_untilBad _ _ (CacheRel e) (fun s ↦ BadX e s.2)
    (fun t s hb z hz ↦ ?_) (oracle_step e) _ c s hg
  rw [loggedBase_oracle_run, support_map] at hz
  obtain ⟨r, -, rfl⟩ := hz
  exact hb.mono (List.Sublist.refl _) (List.prefix_append _ _)

end Step

end LeanPcs.Zk.Masked

end
