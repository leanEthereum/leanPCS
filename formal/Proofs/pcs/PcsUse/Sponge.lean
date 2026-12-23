module

public import PcsUse.Stable

/-!
# Hashes computed in a game are answered in its transcript

`PcsUse.fresh_le` and `PcsUse.stable_le` read the hash answers a transcript holds (`answersOf`,
`LeanPcs.pcsEvaluations`: the messages whose whole sponge path the transcript holds as a chain of
fresh forward queries from the initial state). A hash computed inside the game over the model's `π`
(`LeanPcs.pcsHashWith Rpm.queryPermutation x`, so Keccak-256 and SHAKE256-320) puts its sponge run
in the transcript (`always_recorded_pcsHashWith`); the run is a chain of the replay, and its result
the transcript's answer at `x` (`mem_pcsEvaluations_of_run`, `answersOf_of_run`), unless a fresh
answer of `π` or `π⁻¹` repeats a capacity: the initial state's, an earlier edge's, or its query's
(`CapBad`). That has probability at most `Q · 2Q / 2^512 + Q² / 2^508` (`capBad_le`).

* `CapStep`, `CapFree`: a step of the transcript, on states with a digest part of 40 bytes
  (`LeanPcs.pcsKit`), answers a fresh query with a capacity of the initial state, of an earlier
  edge's endpoint or of the query, or a repeated query with another answer than before.
* `Always c P`: every path of the computation `c` ends in a value with `P`; recording composes
  (`always_recorded_bind`), and a game's probability reads `P` off every outcome
  (`Pr_run_le_of_always`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs

/-! ## Capacity freshness -/

/-- The capacities a step must avoid: the initial state's and those of the edges' endpoints. -/
def capsOf (σ : SimSt) : List Common.KCap :=
  pcsKit.iv.2 :: σ.edges.flatMap fun e ↦ [e.1.2, e.2.2]

/-- **A bad step**: a fresh query answered with a capacity of the initial state, of an earlier
edge's endpoint or of the query, or a repeated query answered otherwise than before. -/
def CapStep (σ : SimSt) : SpQuery × SpSt → Prop
  | (.forward x, y) =>
    match Common.forwardLookup σ.edges x with
    | some y' => y' ≠ y
    | none => y.2 ∈ capsOf σ ∨ y.2 = x.2
  | (.inverse y, x) =>
    match Common.inverseLookup σ.edges y with
    | some x' => x' ≠ x
    | none => x.2 ∈ capsOf σ ∨ x.2 = y.2

/-- **A capacity-fresh log**: no step of its replay is bad. -/
def CapFree (L : SimLog) : Prop :=
  ∀ t (h : t < L.length), ¬ CapStep (Common.replay pcsKit.iv (L.take t)) L[t]

theorem capFree_append {L : SimLog} {e : SpQuery × SpSt} (h : CapFree (L ++ [e])) :
    CapFree L ∧ ¬ CapStep (Common.replay pcsKit.iv L) e := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have := h t (by simp; omega)
    rwa [List.take_append_of_le_length ht.le, List.getElem_append_left ht] at this
  · have := h L.length (by simp)
    rw [List.take_left] at this
    simpa using this

/-! ## The replay of a capacity-fresh log -/

/-- **The replay's invariants**: the initial chain is there; every chain's state has a capacity to
avoid; the chains' capacities are distinct; and a chain extends by each edge from it. -/
structure ReplayInv (σ : SimSt) : Prop where
  init : (pcsKit.iv, []) ∈ σ.chains
  caps : ∀ c ∈ σ.chains, c.1.2 ∈ capsOf σ
  nodup : (σ.chains.map fun c ↦ c.1.2).Nodup
  extend : ∀ c ∈ σ.chains, ∀ B t, (Common.absorb c.1 B, t) ∈ σ.edges → (t, c.2 ++ [B]) ∈ σ.chains

theorem replayInv_init : ReplayInv (Common.SimState.init pcsKit.iv) where
  init := List.mem_singleton_self _
  caps c hc := by
    rw [List.mem_singleton.mp hc]
    exact List.mem_cons_self
  nodup := List.nodup_singleton _
  extend _ _ _ _ he := by simp [Common.SimState.init] at he

/-- More edges, more capacities to avoid. -/
theorem capsOf_cons {σ : SimSt} (e : SpSt × SpSt) (chains : List (SpSt × List
    (Common.DigestBytes320 × Common.KRest320))) {c : Common.KCap} (h : c ∈ capsOf σ) :
    c ∈ capsOf ⟨e :: σ.edges, chains⟩ := by
  simp only [capsOf, List.mem_cons, List.flatMap_cons, List.mem_append] at h ⊢
  tauto

/-- An edge's endpoints are capacities to avoid. -/
theorem mem_capsOf_of_edge {σ : SimSt} {e : SpSt × SpSt} (he : e ∈ σ.edges) :
    e.1.2 ∈ capsOf σ ∧ e.2.2 ∈ capsOf σ := by
  simp only [capsOf, List.mem_cons, List.mem_flatMap]
  exact ⟨Or.inr ⟨e, he, by simp⟩, Or.inr ⟨e, he, by simp⟩⟩

/-- **The chain of a capacity**: with distinct capacities, the chain a query's capacity finds is
the one of that capacity. -/
theorem chainOf_eq {σ : SimSt} (hσ : ReplayInv σ) {c : SpSt × List (Common.DigestBytes320 ×
    Common.KRest320)} (hc : c ∈ σ.chains) {x : SpSt} (hx : c.1.2 = x.2) :
    Common.chainOf σ.chains x = some c := by
  unfold Common.chainOf
  rcases hf : σ.chains.find? (fun p ↦ decide (p.1.2 = x.2)) with _ | c'
  · rw [List.find?_eq_none] at hf
    exfalso
    exact absurd (decide_eq_true hx) (by simpa using hf c hc)
  · have hc' := List.mem_of_find?_eq_some hf
    have hx' : c'.1.2 = x.2 := by simpa using List.find?_some hf
    rw [hf, List.inj_on_of_nodup_map hσ.nodup hc' hc (hx'.trans hx.symm)]

theorem replayStep_inverse_some {σ : SimSt} {y x' : SpSt} (x : SpSt)
    (hy : Common.inverseLookup σ.edges y = some x') : Common.replayStep σ (.inverse y, x) = σ := by
  simp only [Common.replayStep, hy]

theorem replayStep_inverse_none {σ : SimSt} {y : SpSt} (x : SpSt)
    (hy : Common.inverseLookup σ.edges y = none) :
    Common.replayStep σ (.inverse y, x) = ⟨(x, y) :: σ.edges, σ.chains⟩ := by
  simp only [Common.replayStep, hy]

theorem replayStep_forward_unrooted' {σ : SimSt} {x : SpSt} (y : SpSt)
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = none) :
    Common.replayStep σ (.forward x, y) = ⟨(x, y) :: σ.edges, σ.chains⟩ := by
  simp only [Common.replayStep, hx, hch]

/-- The chain a query finds is a chain of its capacity. -/
theorem chainOf_spec {σ : SimSt} {x : SpSt} {c : SpSt × List (Common.DigestBytes320 ×
    Common.KRest320)} (h : Common.chainOf σ.chains x = some c) : c ∈ σ.chains ∧ c.1.2 = x.2 :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- **A good step keeps the replay's invariants.** -/
theorem replayInv_step {σ : SimSt} (hσ : ReplayInv σ) {e : SpQuery × SpSt} (he : ¬ CapStep σ e) :
    ReplayInv (Common.replayStep σ e) := by
  obtain ⟨q, a⟩ := e
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup σ.edges y with _ | x'
    · have hfr : ¬ (a.2 ∈ capsOf σ ∨ a.2 = y.2) := by simpa [CapStep, hy] using he
      rw [replayStep_inverse_none a hy]
      refine ⟨hσ.init, fun c hc ↦ capsOf_cons _ _ (hσ.caps c hc), hσ.nodup,
        fun c hc B t het ↦ ?_⟩
      rcases List.mem_cons.mp het with h | h
      · obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact absurd (Or.inl (h1 ▸ hσ.caps c hc)) hfr
      · exact hσ.extend c hc B t h
    · rw [replayStep_inverse_some a hy]
      exact hσ
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · have hfr : ¬ (a.2 ∈ capsOf σ ∨ a.2 = x.2) := by simpa [CapStep, hx] using he
      rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · rw [replayStep_forward_unrooted' a hx hch]
        refine ⟨hσ.init, fun c hc ↦ capsOf_cons _ _ (hσ.caps c hc), hσ.nodup,
          fun c hc B t het ↦ ?_⟩
        rcases List.mem_cons.mp het with h | h
        · obtain ⟨h1, -⟩ := Prod.mk.inj h
          rw [chainOf_eq hσ hc (h1 ▸ rfl)] at hch
          cases hch
        · exact hσ.extend c hc B t h
      · obtain ⟨hsβ, hs2⟩ := chainOf_spec hch
        rw [replayStep_forward_rooted a hx hch]
        have hnot : ∀ c ∈ σ.chains, c.1.2 ≠ a.2 := fun c hc h ↦ hfr (Or.inl (h ▸ hσ.caps c hc))
        refine ⟨List.mem_cons_of_mem _ hσ.init, fun c hc ↦ ?_, ?_, fun c hc B t het ↦ ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact (mem_capsOf_of_edge (σ := ⟨(x, a) :: σ.edges, _⟩) List.mem_cons_self).2
          · exact capsOf_cons _ _ (hσ.caps c hc)
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun h ↦ ?_, hσ.nodup⟩
          obtain ⟨c, hc, hca⟩ := List.mem_map.mp h
          exact hnot c hc hca
        · rcases List.mem_cons.mp hc with rfl | hc
          · rcases List.mem_cons.mp het with h | h
            · obtain ⟨h1, -⟩ := Prod.mk.inj h
              exact absurd (Or.inr (h1 ▸ rfl)) hfr
            · exact absurd (Or.inl (mem_capsOf_of_edge h).1) hfr
          · rcases List.mem_cons.mp het with h | h
            · obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hcx : c.1.2 = x.2 := h1 ▸ rfl
              rw [chainOf_eq hσ hc hcx] at hch
              cases hch
              subst h1 h2
              rw [Common.blockTo_absorb]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hσ.extend c hc B t h)
    · rw [replayStep_forward_some a hx]
      exact hσ

/-- **A capacity-fresh log replays with the invariants.** -/
theorem replayInv_of_capFree {L : SimLog} (h : CapFree L) : ReplayInv (Common.replay pcsKit.iv L) := by
  induction L using List.reverseRecOn with
  | nil => exact replayInv_init
  | append_singleton L e ih =>
    obtain ⟨hL, he⟩ := capFree_append h
    rw [replay_append]
    exact replayInv_step (ih hL) he

/-- **A capacity-fresh log's forward entries are edges of its replay.** -/
theorem edge_of_capFree {L : SimLog} (h : CapFree L) {x y : SpSt}
    (hxy : (Common.PermutationQuery.forward x, y) ∈ L) :
    (x, y) ∈ (Common.replay pcsKit.iv L).edges := by
  induction L using List.reverseRecOn with
  | nil => simp at hxy
  | append_singleton L e ih =>
    obtain ⟨hL, he⟩ := capFree_append h
    rw [replay_append]
    rcases List.mem_append.mp hxy with hm | hm
    · exact Common.mem_replayStep_edges e (ih hL hm)
    · obtain rfl := (List.mem_singleton.mp hm).symm
      rcases hx : Common.forwardLookup (Common.replay pcsKit.iv L).edges x with _ | y'
      · rcases hch : Common.chainOf (Common.replay pcsKit.iv L).chains x with _ | c
        · rw [replayStep_forward_unrooted' y hx hch]
          exact List.mem_cons_self
        · obtain ⟨s, β⟩ := c
          rw [replayStep_forward_rooted y hx hch]
          exact List.mem_cons_self
      · have hy : y' = y := by
          by_contra hne
          exact he (by simp only [CapStep, hx]; exact hne)
        subst hy
        rw [replayStep_forward_some y' hx]
        exact Common.mem_of_fwdLookup_eq_some hx

/-! ## Sponge runs -/

/-- **A sponge run** through the pairs `P` (a query and its answer): from `s`, absorb each block
and take the answer, to `t`. -/
inductive RunIn (P : SpSt × SpSt → Prop) :
    SpSt → List (Common.DigestBytes320 × Common.KRest320) → SpSt → Prop
  | nil (s : SpSt) : RunIn P s [] s
  | cons (s : SpSt) (B : Common.DigestBytes320 × Common.KRest320)
      (bs : List (Common.DigestBytes320 × Common.KRest320)) (y t : SpSt) :
      P (Common.absorb s B, y) → RunIn P y bs t → RunIn P s (B :: bs) t

/-- A run through fewer pairs is a run through more. -/
theorem RunIn.mono {P P' : SpSt × SpSt → Prop} (hP : ∀ p, P p → P' p) {s t : SpSt}
    {bs : List (Common.DigestBytes320 × Common.KRest320)} (h : RunIn P s bs t) : RunIn P' s bs t := by
  induction h with
  | nil s => exact .nil s
  | cons s B bs y t hp _ ih => exact .cons s B bs y t (hP _ hp) ih

/-- **A run through the replay's edges from a chain is a chain.** -/
theorem chain_of_run {σ : SimSt} (hσ : ReplayInv σ) {s t : SpSt}
    {bs : List (Common.DigestBytes320 × Common.KRest320)} (h : RunIn (· ∈ σ.edges) s bs t) :
    ∀ β, (s, β) ∈ σ.chains → (t, β ++ bs) ∈ σ.chains := by
  induction h with
  | nil s => intro β hβ; simpa using hβ
  | cons s B bs y t hp _ ih =>
    intro β hβ
    have := ih (β ++ [B]) (hσ.extend (s, β) hβ B y hp)
    simpa using this

/-- **On a capacity-fresh log, a run of a message's padding from the initial state is answered**:
the message's evaluation is the digest part of the run's end. -/
theorem mem_simEvals_of_run {L : SimLog} (h : CapFree L) {m : Bytes} {t : SpSt}
    (hrun : RunIn (fun p ↦ (Common.PermutationQuery.forward p.1, p.2) ∈ L) pcsKit.iv
      (pcsKit.pad.pad m) t) :
    (m, pcsKit.digest.symm t.1.1) ∈ simEvals (Common.replay pcsKit.iv L) := by
  have hσ := replayInv_of_capFree h
  have hc := chain_of_run hσ (hrun.mono fun _ hp ↦ edge_of_capFree h hp) [] hσ.init
  rw [List.nil_append] at hc
  refine List.mem_map.mpr ⟨(m, t.1.1), List.mem_filterMap.mpr ⟨_, hc, ?_⟩, rfl⟩
  rw [(pcsKit.pad.unpad_eq_some_iff _ m).mpr rfl]
  rfl

end PcsUse

end
