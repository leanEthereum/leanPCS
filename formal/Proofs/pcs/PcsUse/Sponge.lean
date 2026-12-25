module

public import PcsUse.Stable
public import PcsUse.Run

/-!
# Hashes computed in a game are answered in its transcript

`PcsUse.fresh_le` reads the hash answers a transcript holds (`answersOf`,
`LeanPcs.pcsEvaluations`: the messages whose whole sponge path the transcript holds as a chain of
fresh forward queries from the initial state). A hash computed inside the game over the model's `π`
(`LeanPcs.pcsHashWith Security.Rpm.queryPermutation x`, so Keccak-256 and SHAKE256-320) puts its sponge run
in the transcript (`always_recorded_pcsHashWith`); the run is a chain of the replay, and its result
the transcript's answer at `x` (`mem_pcsEvaluations_of_run`, `answersOf_of_run`), unless a fresh
answer of `π` or `π⁻¹` repeats a capacity: the initial state's, an earlier edge's, or its query's
(`CapBad`). That has probability at most `Q · 2Q / 2^512 + Q² / 2^508` (`capBad_le`).

* `CapStep`, `CapFree`: a step of the transcript, on states with a digest part of 40 bytes
  (`LeanPcs.pcsKit`), answers a fresh query with a capacity of the initial state, of an earlier
  edge's endpoint or of the query, or a repeated query with another answer than before.
* `Always c P`: every path of the computation `c` ends in a value with `P`; recording composes
  (`always_recorded_bind`), and a game's probability reads `P` off every outcome
  (`Pr_run_le_of_always`), an event decided by its first part off that part (`Pr_bind_le_prefix`).
  Keccak-256 and SHAKE256-320 computed in a game are sponge runs of its transcript
  (`always_recorded_keccak256With`, `always_recorded_shake256_320With`).
* Collisions (`collisionBad`, `collision_inj`): two Keccak-256 runs of a transcript with one result are of one input
  (`keccak_eq_of_runs`), unless a new Keccak-256 answer agrees on its first 256 bits with an earlier
  one of another message (`keccakBad`, through `fresh_le`: `keccakCollision_le`,
  `Q · Q · 2^64 / 2^320 + Q² / 2^508`); two SHAKE256-320 runs with one result are of one input
  (`shake_eq_of_runs`), unless a new SHAKE256-320 answer equals an earlier one of another message (`shakeBad`:
  `shakeCollision_le`, `Q · Q / 2^320 + Q² / 2^508`).
-/

@[expose] public section

open Security

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs Spec.LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.LeanIsa LeanPcs.Protocol
  LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile
open Security.Frame (recorded)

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

/-- A capacity-fresh log with a last entry is capacity-fresh before it, and that step is not bad. -/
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

/-- An inverse query already answered leaves the simulator's state unchanged. -/
theorem replayStep_inverse_some {σ : SimSt} {y x' : SpSt} (x : SpSt)
    (hy : Common.inverseLookup σ.edges y = some x') : Common.replayStep σ (.inverse y, x) = σ := by
  simp only [Common.replayStep, hy]

/-- A new inverse query adds its edge and keeps the chains. -/
theorem replayStep_inverse_none {σ : SimSt} {y : SpSt} (x : SpSt)
    (hy : Common.inverseLookup σ.edges y = none) :
    Common.replayStep σ (.inverse y, x) = ⟨(x, y) :: σ.edges, σ.chains⟩ := by
  simp only [Common.replayStep, hy]

/-- A new forward query at a state on no chain adds its edge and keeps the chains. -/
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

/-! ## On the transcript -/

/-- **A forward query of the transcript and its answer**, on states with a digest part of 40
bytes. -/
def FwdIn (T : PermutationTranscript) (p : SpSt × SpSt) : Prop :=
  (Common.PermutationQuery.forward p.1, p.2) ∈ T.map pcsKit.entryTo

/-- **A bad step of the transcript**: its replay is not capacity-fresh. -/
def CapBad (T : PermutationTranscript) : Prop := ¬ CapFree (T.map pcsKit.entryTo)

/-- **A sponge run of a message's padding in a transcript is an evaluation of it**, unless the
transcript has a bad step. -/
theorem mem_pcsEvaluations_of_run {T : PermutationTranscript} (h : ¬ CapBad T) {m : Bytes}
    {t : SpSt} (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad m) t) :
    (m, pcsKit.digest.symm t.1.1) ∈ pcsEvaluations T := by
  rw [pcsEvaluations_eq]
  exact mem_simEvals_of_run (not_not.mp h) hrun

/-- A step of the replay adds at most one evaluation. -/
theorem simEvals_replayStep_le (σ : SimSt) (e : SpQuery × SpSt) :
    ∃ l : Evals, l.length ≤ 1 ∧ simEvals (Common.replayStep σ e) = l ++ simEvals σ := by
  obtain ⟨l, hl⟩ := simEvals_replayStep σ e
  refine ⟨l, ?_, hl⟩
  have h := length_simPaths_replayStep σ e
  have hlen := congrArg List.length hl
  simp only [simEvals, List.length_map, List.length_append] at hlen
  omega

/-- **Without a changed answer, an evaluation of the transcript is its answer.** -/
theorem answersOf_of_mem {Bad : BadSet} {T : PermutationTranscript} (hT : ¬ FreshBad Bad T)
    {m : Bytes} {d : Digest320} (hm : (m, d) ∈ pcsEvaluations T) : answersOf T m = some d := by
  suffices h : ∀ n, n ≤ T.length → (m, d) ∈ pcsEvaluations (T.take n) →
      ∃ k, answersOf (T.take k) m = some d by
    obtain ⟨k, hk⟩ := h T.length le_rfl (by rwa [List.take_length])
    exact answersOf_take_end hT hk
  intro n
  induction n with
  | zero =>
    intro _ h0
    rw [List.take_zero, pcsEvaluations_eq, List.map_nil] at h0
    have : simEvals (Common.replay pcsKit.iv []) = [] := by
      rw [simEvals, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
      exact length_simPaths_init
    rw [this] at h0
    cases h0
  | succ n ih =>
    intro hn hmem
    have hnT : n < T.length := by omega
    rw [pcsEvaluations_eq, List.take_add_one, List.getElem?_eq_getElem hnT, Option.toList_some,
      List.map_append, List.map_singleton, replay_append] at hmem
    obtain ⟨l, hl1, hl⟩ := simEvals_replayStep_le
      (Common.replay pcsKit.iv ((T.take n).map pcsKit.entryTo)) (pcsKit.entryTo T[n])
    rw [hl] at hmem
    rcases List.mem_append.mp hmem with hin | hold
    · refine ⟨n + 1, ?_⟩
      obtain ⟨p, rfl⟩ : ∃ p, l = [p] := by
        rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
        · cases hin
        · exact ⟨p, rfl⟩
        · simp at hl1
      rw [List.mem_singleton] at hin
      subst hin
      rw [answersOf_take_succ T hnT, simAnswers, hl]
      simp [lookupEval]
    · exact ih (by omega) (by rwa [pcsEvaluations_eq])

/-- **A sponge run of a message's padding in a transcript is its answer**, unless the transcript
has a bad step or a changed answer. -/
theorem answersOf_of_run {Bad : BadSet} {T : PermutationTranscript} (hcap : ¬ CapBad T)
    (hT : ¬ FreshBad Bad T) {m : Bytes} {t : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad m) t) :
    answersOf T m = some (pcsKit.digest.symm t.1.1) :=
  answersOf_of_mem hT (mem_pcsEvaluations_of_run hcap hrun)

/-- More queries, more runs. -/
theorem FwdIn.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {p : SpSt × SpSt}
    (hp : FwdIn T p) : FwdIn T' p := by
  obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨e, h e he, hep⟩

/-! ## Every path of a computation -/

/-- **Every path of a computation ends in a value with `P`**, whatever the answers. -/
def Always {α : Type} : Rpm.Comp α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ r, Always (k r) P

theorem Always.mono {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {c : Rpm.Comp α}, Always c P → Always c Q
  | .pure a, h => hPQ a h
  | .query _ k, h => fun r ↦ Always.mono hPQ (c := k r) (h r)

/-- Every path of `pure a` ends in `P` when `P a`. -/
theorem always_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Always (pure a : Rpm.Comp α) P :=
  h

/-- `Always` composes through `bind`. -/
theorem always_bind {α β : Type} {P : α → Prop} {Q : β → Prop} :
    ∀ {c : Rpm.Comp α} {f : α → Rpm.Comp β}, Always c P → (∀ a, P a → Always (f a) Q) →
      Always (c >>= f) Q
  | .pure a, _, h, hf => hf a h
  | .query _ k, _, h, hf => fun r ↦ always_bind (c := k r) (h r) hf

/-- Every value of `f <$> c` has `P` if every value `a` of `c` has `P (f a)`. -/
theorem always_map {α β : Type} {P : β → Prop} {f : α → β} {c : Rpm.Comp α}
    (h : Always c fun a ↦ P (f a)) : Always (f <$> c) P := by
  rw [map_eq_bind_pure_comp]
  exact always_bind h fun _ ha ↦ ha

/-- `Always` through a map, back. -/
theorem always_of_map {α β : Type} {f : α → β} {P : β → Prop} :
    ∀ {c : Rpm.Comp α}, Always (f <$> c) P → Always c fun a ↦ P (f a)
  | .pure _, h => h
  | .query _ k, h => fun r ↦ always_of_map (c := k r) (h r)

/-- Every path ends in a value. -/
theorem always_true {α : Type} : ∀ c : Rpm.Comp α, Always c fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => fun r ↦ always_true (k r)

/-- Keccak-256 computed in a game returns 32 bytes on every path. -/
theorem always_keccak256With_length (d : Spec.Bytes) :
    Always (Spec.keccak256With Rpm.queryPermutation d) fun h ↦ h.length = 32 :=
  always_map ((always_true _).mono fun d _ ↦ LeanPcs.Protocol.KeccakHash.digestBytes_length d)

/-- **A recorded sequence**: what the first part's record satisfies, the second's continues. -/
theorem always_recorded_bind {α β : Type} {P : α × Rpm.Log → Prop} {Q : β × Rpm.Log → Prop}
    {c : Rpm.Comp α} {f : α → Rpm.Comp β} (h : Always (recorded c) P)
    (hf : ∀ p, P p → Always (recorded (f p.1)) fun p' ↦ Q (p'.1, p.2 ++ p'.2)) :
    Always (recorded (c >>= f)) Q := by
  rw [recorded_bind]
  exact always_bind h fun p hp ↦ always_map (hf p hp)

/-- The values of a game's run are values of its paths. -/
theorem mem_support_of_always {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → ∀ a ∈ support (Rpm.toOracleComp c), P a
  | .pure a, h, a', ha => by
    have e : Rpm.toOracleComp (Rpm.Free.pure a) = pure a := rfl
    rw [e, support_pure, Set.mem_singleton_iff] at ha
    rwa [ha]
  | .query q k, h, a, ha => by
    have e : Rpm.toOracleComp (Rpm.Free.query q k) =
        Rpm.askOracle q >>= fun r ↦ Rpm.toOracleComp (k r) := rfl
    rw [e, mem_support_bind_iff] at ha
    obtain ⟨r, -, ha⟩ := ha
    exact mem_support_of_always (c := k r) (h r) a ha

/-- **A game's probabilities read a property of every path off its outcomes.** -/
theorem Pr_run_le_of_always {α : Type} {c : Rpm.Comp α} {P p q : α → Prop} (h : Always c P)
    (himp : ∀ a, P a → p a → q a) : Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run c) q := by
  refine (Pr_run_le_Pr_run_iff _ _ _ _).2 (prEvent_mono_of_support _ _ _ fun a ha hp ↦
    himp a (mem_support_of_always h a ?_) hp)
  exact support_simulateQ_run'_subset _ _ _ ha

/-- **An event decided by a game's first part**: if every path of every continuation of a value outside `p` misses
`q`, the game's `q` is no likelier than its first part's `p`. -/
theorem Pr_bind_le_prefix {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (p : α → Prop) (q : β → Prop)
    (h : ∀ a, ¬ p a → Always (f a) fun b ↦ ¬ q b) :
    Rpm.Pr (Rpm.run (c >>= f)) q ≤ Rpm.Pr (Rpm.run c) p := by
  classical
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  rw [runFrom_bind]
  have e : runFrom c [] = Prod.fst <$>
      (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run [] := rfl
  rw [e, prEvent_map]
  conv_rhs => rw [← bind_pure ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run [])]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦ ?_
  by_cases hp : p r.1
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    rw [prEvent_pure]
    simp [hp]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hq ↦ ?_) zero_le
    exact mem_support_of_always (h r.1 hp) y (support_simulateQ_run'_subset _ _ _ hy) hq

/-! ## The permutation queries of a log -/

/-- The permutation queries of two logs one after the other. -/
theorem commitQueries_append (l₁ l₂ : Rpm.Log) :
    commitQueries (l₁ ++ l₂) = commitQueries l₁ ++ commitQueries l₂ :=
  List.filterMap_append

/-- A query of the first log is a query of the appended log. -/
theorem mem_commitQueries_append_left {l₁ l₂ : Rpm.Log} {e} (he : e ∈ commitQueries l₁) :
    e ∈ commitQueries (l₁ ++ l₂) := by
  rw [commitQueries_append]
  exact List.mem_append_left _ he

/-- A query of the second log is a query of the appended log. -/
theorem mem_commitQueries_append_right {l₁ l₂ : Rpm.Log} {e} (he : e ∈ commitQueries l₂) :
    e ∈ commitQueries (l₁ ++ l₂) := by
  rw [commitQueries_append]
  exact List.mem_append_right _ he

/-! ## A hash computed in a game -/

/-- The model's `π` on states with a digest part of 40 bytes. -/
def splitPerm (y : SpSt) : Rpm.Comp SpSt := pcsKit.state <$> Rpm.queryPermutation (pcsKit.state.symm y)

/-- **An absorbing computed in a game is a run of its transcript.** -/
theorem always_recorded_absorbAll :
    ∀ (bs : List (Common.DigestBytes320 × Common.KRest320)) (s : SpSt),
      Always (recorded (Common.absorbAll splitPerm s bs)) fun p ↦
        RunIn (FwdIn (commitQueries p.2)) s bs p.1
  | [], s => by
    show Always (recorded (pure s : Rpm.Comp SpSt)) _
    rw [recorded_pure]
    exact RunIn.nil s
  | B :: bs, s => by
    have e : Common.absorbAll splitPerm s (B :: bs) =
        Rpm.Free.ask (.permutation (.forward (pcsKit.state.symm (Common.absorb s B)))) >>=
          fun a ↦ Common.absorbAll splitPerm (pcsKit.state a) bs := by
      show splitPerm (Common.absorb s B) >>= _ = _
      rw [splitPerm, bind_map_left]
      rfl
    rw [e, recorded_ask_bind]
    intro a
    refine always_map ((always_recorded_absorbAll bs (pcsKit.state a)).mono fun p hp ↦ ?_)
    refine RunIn.cons s B bs (pcsKit.state a) p.1 ?_ (hp.mono fun q hq ↦ ?_)
    · simp [FwdIn, commitQueries, SpongeKit.entryTo, mapQ]
    · simp only [FwdIn, commitQueries, List.singleton_append, List.filterMap_cons] at hq ⊢
      exact List.mem_cons_of_mem _ hq

/-- **A hash computed in a game over the model's `π` is a sponge run of its transcript**: the run
of its input's padding from the initial state, its result the digest part of the run's end. -/
theorem always_recorded_pcsHashWith (x : Bytes) :
    Always (recorded (pcsHashWith Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad x) t ∧
        p.1 = pcsKit.digest.symm t.1.1 := by
  rw [pcsHashWith_eq_kit, SpongeKit.hashWith, Common.spongeWith, recorded_map, recorded_map]
  exact always_map (always_map ((always_recorded_absorbAll _ _).mono fun p hp ↦ ⟨p.1, hp, rfl⟩))

/-- **Keccak-256 computed in a game over the model's `π` is a sponge run of its transcript**: the
run of its input with the suffix byte `0x01`, its result the first 256 bits of the run's end. -/
theorem always_recorded_keccak256With (x : Bytes) :
    Always (recorded (keccak256With Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag])) t ∧
        p.1 = truncate256 (pcsKit.digest.symm t.1.1) := by
  rw [← pcsHashWith_keccak, recorded_map]
  exact always_map ((always_recorded_pcsHashWith _).mono fun _ ⟨t, ht, he⟩ ↦ ⟨t, ht, by rw [he]⟩)

/-- **SHAKE256-320 computed in a game over the model's `π` is a sponge run of its transcript**: the
run of its input with the suffix byte `0x1F`, its result the run end's digest part. -/
theorem always_recorded_shake256_320With (x : Bytes) :
    Always (recorded (shake256_320With Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [shakeTag])) t ∧
        p.1 = pcsKit.digest.symm t.1.1 := by
  rw [← pcsHashWith_shake]
  exact always_recorded_pcsHashWith _

/-! ## A step of the simulator -/

/-- `F` has been queried at recorded inputs only. -/
abbrev FDom (σ : SimSt) (c : Hfs.QueryCache) : Prop := Common.FDom (Msg := Bytes) σ c

/-- **A uniform state's capacity falls in a set of `k` capacities with probability `k / 2^512`.** -/
theorem prEvent_uniform_cap_le {A : Type} [Fintype A] [Nonempty A] [SampleableType A]
    [SampleableType (A × Common.KCap)] (F : Finset Common.KCap) :
    Pr{let u ← $ᵗ (A × Common.KCap)}[u.2 ∈ F] ≤ (F.card : ℝ≥0∞) / 2 ^ 512 := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_prod, Common.card_kCap]
  have hf : (Finset.univ.filter fun u : A × Common.KCap ↦ u.2 ∈ F) = Finset.univ ×ˢ F := by
    ext u
    simp
  rw [hf, Finset.card_product, Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
  have hA : (Fintype.card A : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.mul_div_mul_left _ _ hA (ENNReal.natCast_ne_top _), Nat.cast_pow, Nat.cast_ofNat]

/-- The capacities a step from `σ` with the query capacity `k` must avoid: at most
`2 · |edges| + 2`. -/
theorem card_caps_le (σ : SimSt) (k : Common.KCap) :
    ((k :: capsOf σ).toFinset.card : ℝ≥0∞) ≤ ((2 * σ.edges.length + 2 : ℕ) : ℝ≥0∞) := by
  refine Nat.cast_le.mpr ((List.toFinset_card_le _).trans (le_of_eq ?_))
  simp only [capsOf, List.length_cons, List.length_flatMap, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_nil]
  ring

/-- **A step of the simulator is bad with probability at most `(2 · |edges| + 2) / 2^512`**, from a
state whose `F` holds only edge inputs. -/
theorem prEvent_capStep_le (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache) (hF : FDom σ c) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        CapStep σ (q, v.1.1)] ≤ ((2 * σ.edges.length + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  classical
  cases q with
  | forward x =>
    have e := Common.simulator2_fwd_run pcsKit.pad x (σ, c)
    have h1 : Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (.forward x)).run σ)).run c}[CapStep σ (.forward x, v.1.1)] =
        Pr{let z ← Common.fwdStep2 pcsKit.pad x (σ, c)}[CapStep σ (.forward x, z.1)] := by
      rw [← e, prEvent_map]
    rw [h1]
    unfold Common.fwdStep2
    rcases hx : Common.forwardLookup σ.edges x with _ | y
    · have hev : ∀ z : SpSt × Common.FState Bytes Common.DigestBytes320 Common.KRest320 Common.KCap,
          CapStep σ (.forward x, z.1) → z.1.2 ∈ (x.2 :: capsOf σ).toFinset := fun z hz ↦ by
        simp only [CapStep, hx] at hz
        simp only [List.mem_toFinset, List.mem_cons]
        tauto
      refine le_trans (prEvent_mono _ _ _ hev) (le_trans ?_
        (ENNReal.div_le_div_right (card_caps_le σ x.2) _))
      dsimp only
      have hfs : Pr{let z ← Common.fStep x (σ, c)}[z.1.2 ∈ (x.2 :: capsOf σ).toFinset] ≤
          ((x.2 :: capsOf σ).toFinset.card : ℝ≥0∞) / 2 ^ 512 := by
        have hcx : c (.inr x) = none := by
          by_contra hne
          exact (Common.fwdLookup_eq_none_iff.mp hx) (hF x hne)
        unfold Common.fStep
        rw [prEvent_map, Common.roStep_of_none hcx, bind_pure_comp, prEvent_map]
        exact prEvent_uniform_cap_le _
      split
      · rename_i r β _
        split
        · refine prEvent_bind_le_of_forall_le _ _ _ fun w ↦ ?_
          rw [bind_pure_comp, prEvent_map]
          exact prEvent_uniform_cap_le _
        · exact hfs
      · exact hfs
    · dsimp only
      rw [prEvent_pure]
      simp [CapStep, hx]
  | inverse y =>
    have e := Common.simulator2_inv_run pcsKit.pad (Msg := Bytes) y (σ, c)
    have h1 : Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (.inverse y)).run σ)).run c}[CapStep σ (.inverse y, v.1.1)] =
        Pr{let z ← Common.invStep2 (Msg := Bytes) y (σ, c)}[CapStep σ (.inverse y, z.1)] := by
      rw [← e, prEvent_map]
    rw [h1]
    unfold Common.invStep2
    rcases hy : Common.inverseLookup σ.edges y with _ | x
    · dsimp only
      rw [prEvent_map]
      refine le_trans (prEvent_mono _ _ _ fun u hu ↦ ?_) (le_trans (prEvent_uniform_cap_le
        (y.2 :: capsOf σ).toFinset) (ENNReal.div_le_div_right (card_caps_le σ y.2) _))
      simp only [CapStep, hy] at hu
      simp only [List.mem_toFinset, List.mem_cons]
      tauto
    · dsimp only
      rw [prEvent_pure]
      simp [CapStep, hy]

/-! ## The simulated run -/

/-- A step of the replay adds at most one edge. -/
theorem length_edges_replayStep (σ : SimSt) (e : SpQuery × SpSt) :
    (Common.replayStep σ e).edges.length ≤ σ.edges.length + 1 := by
  obtain ⟨q, a⟩ := e
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup σ.edges y with _ | x
    · rw [replayStep_inverse_none a hy]
      simp
    · rw [replayStep_inverse_some a hy]
      omega
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · rw [replayStep_forward_unrooted' a hx hch]
        simp
      · rw [replayStep_forward_rooted a hx hch]
        simp
    · rw [replayStep_forward_some a hx]
      omega

/-- A replay has at most one edge an entry. -/
theorem length_edges_replay (L : SimLog) : (Common.replay pcsKit.iv L).edges.length ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [Common.replay, Common.SimState.init]
  | append_singleton L e ih =>
    rw [replay_append, List.length_append, List.length_singleton]
    exact (length_edges_replayStep _ e).trans (Nat.add_le_add_right ih 1)

/-- **A step keeps `F` at recorded inputs.** -/
theorem fDom_step {σ : SimSt} {c : Hfs.QueryCache} (hF : FDom σ c) (q : SpQuery)
    {v : (SpSt × SimSt) × Hfs.QueryCache}
    (hv : v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
      σ)).run c)) : FDom v.1.2 v.2 := by
  cases q with
  | forward x =>
    have hv' : (v.1.1, (v.1.2, v.2)) ∈ support (Common.fwdStep2 pcsKit.pad x (σ, c)) := by
      rw [← Common.simulator2_fwd_run, support_map]
      exact ⟨v, hv, rfl⟩
    exact Common.fDom_fwdStep2 pcsKit.pad x (σ, c) hF hv'
  | inverse y =>
    have hv' : (v.1.1, (v.1.2, v.2)) ∈ support (Common.invStep2 (Msg := Bytes) y (σ, c)) := by
      rw [← Common.simulator2_inv_run pcsKit.pad, support_map]
      exact ⟨v, hv, rfl⟩
    exact Common.fDom_invStep2 y (σ, c) hF hv'

/-- **The run is capacity-bad with probability at most `Q · 2N / 2^512`**, for an adversary of at
most `Q` queries, from a state with the invariants and a log of at most `N - Q` entries. -/
theorem prEvent_simRun_capStep_le {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α) {N : ℕ} :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s → FDom s.1.1 s.2 →
      s.1.2.length + Q ≤ N →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        CapStep (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤
        Q * (((2 * N : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  induction A using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s _ _ _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ⟨t, ht, h, _⟩ ↦ ?_)
      zero_le
    simp only [simRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact absurd h (by simp; omega)
  | query_bind q k ih =>
    intro Q hA s hs hF hN
    rw [isTotalQueryBound_query_bind_iff] at hA
    obtain ⟨hQ, hk⟩ := hA
    rw [simRun_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun v ↦ CapStep s.1.1 (mapQ pcsKit.state q, v.1.1)) _ (ε := ((Q - 1 : ℕ) : ℝ≥0∞) *
        (((2 * N : ℕ) : ℝ≥0∞) / 2 ^ 512)) fun v hv hnot ↦ ?_).trans ?_
    · have hs' := simInv_step hs _ hv
      refine (prEvent_mono_of_support _ _ _ fun w hw hbad ↦ ?_).trans
        (ih _ (Q - 1) (hk _) _ hs' (fDom_step hF _ hv) (by simp; omega))
      obtain ⟨t, ht, h, hbad⟩ := exists_step_after _ hs.1 hnot
        (by obtain ⟨L, hL⟩ := log_prefix_simRun _ _ w hw; exact ⟨L, by rw [← hL]; simp⟩) hbad
      exact ⟨t, by simpa using ht, h, hbad⟩
    · have hlen : 2 * s.1.1.edges.length + 2 ≤ 2 * N := by
        have := length_edges_replay s.1.2
        rw [← hs.1] at this
        omega
      have h1 := (prEvent_capStep_le (mapQ pcsKit.state q) s.1.1 s.2 hF).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr hlen) _)
      calc _ ≤ ((2 * N : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            ((Q - 1 : ℕ) : ℝ≥0∞) * (((2 * N : ℕ) : ℝ≥0∞) / 2 ^ 512) := add_le_add h1 le_rfl
        _ = _ := add_mul_pred_eq hQ _

/-- A capacity-bad log read on lanes has a bad step. -/
theorem capBad_map_entryOf {L : SimLog} (h : CapBad (L.map pcsKit.entryOf)) :
    ∃ t, 0 ≤ t ∧ ∃ h : t < L.length, CapStep (Common.replay pcsKit.iv (L.take t)) L[t] := by
  have e : (L.map pcsKit.entryOf).map pcsKit.entryTo = L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e
  unfold CapBad CapFree at h
  rw [e] at h
  push Not at h
  obtain ⟨t, ht, hbad⟩ := h
  exact ⟨t, Nat.zero_le _, ht, hbad⟩

/-- **The simulated run of an adversary of at most `Q` queries is capacity-bad with probability at
most `Q · 2Q / 2^512`.** -/
theorem prEvent_simRun_capBad_le {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        CapBad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ 512) :=
  (prEvent_mono_of_support _ _ _ fun _ _ h ↦ capBad_map_entryOf h).trans
    (prEvent_simRun_capStep_le A Q hA ((Common.SimState.init pcsKit.iv, []), ∅)
      ⟨rfl, fun m d hd ↦ by simp at hd, simPaths_init, length_simPaths_init.le⟩
      (fun x hx ↦ by simp at hx) (by simp))

/-- **A deterministic adversary of at most `Q` queries makes a capacity-bad transcript with
probability at most `Q · 2Q / 2^512 + rpmError Q`.** -/
theorem prEvent_detRun_capBad_le {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[CapBad p.2.2] ≤
      Q * (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ 512) + rpmError Q := by
  have hA' : ((simulateQ recordPerm A).run []).IsTotalQueryBound Q := by
    have h := isTotalQueryBound_recordPerm (fun a ↦ (pure a : OracleComp PermSpec α)) A [] Q
      (by simpa using hA)
    rw [← isTotalQueryBound_map_iff _ Prod.fst]
    simpa [map_eq_bind_pure_comp] using h
  have e : pcsDetRun ((simulateQ recordPerm A).run []) noPost =
      (fun p ↦ ((p.1, p.2.2), ())) <$> (simulateQ loggedPermDet A).run ([], []) := by
    rw [pcsDetRun, loggedPermDet_recordPerm A [] []]
    simp [noPost]
  have h1 : Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[CapBad p.2.2] =
      Pr{let z ← pcsDetRun ((simulateQ recordPerm A).run []) noPost}[CapBad z.1.2] := by
    rw [e, prEvent_map]
  have h2 := pcsKit.detRun_le_romGame pcsKit_laws ((simulateQ recordPerm A).run []) noPost
    (fun _ ↦ trivial) hA' (fun _ ↦ Common.isWeightBound_pure _ _ 0) (fun z ↦ CapBad z.1.2)
  rw [romGame_recordPerm, prEvent_map, ← pcsDetRun_eq, Nat.add_zero] at h2
  rw [h1]
  exact h2.trans (add_le_add (prEvent_simRun_capBad_le hA) le_rfl)

/-- The bound `Q · 2Q / 2^512 + Q² / 2^508` of `Rat`, read in `ℝ≥0∞`. -/
theorem ofReal_capBound (Q : ℕ) :
    ENNReal.ofReal ((((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508 : ℚ)) : ℝ) =
      Q * (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ 512) + rpmError Q := by
  rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_div_two_pow, rpmError]
  have hm : ENNReal.ofReal (((Q : ℚ) * ((2 * Q : ℕ) : ℚ) : ℚ) : ℝ) =
      (Q : ℝ≥0∞) * ((2 * Q : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_mul, Rpm.ofReal_ratCast_natCast, Nat.cast_mul]
  have hp : ENNReal.ofReal (((Q : ℚ) ^ 2 : ℚ) : ℝ) = (Q : ℝ≥0∞) ^ 2 := by
    rw [← Nat.cast_pow, Rpm.ofReal_ratCast_natCast, Nat.cast_pow]
  rw [hm, hp, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow]
  ring

/-- **Capacity freshness, in the random-permutation model.** A recorded game of at most `Q` calls
of `π`, `π⁻¹`: some step of its transcript answers a fresh query with a capacity of the initial
state, of an earlier edge's endpoint or of the query, or a repeated query otherwise than before,
with probability at most `Q · 2Q / 2^512 + Q² / 2^508`. -/
theorem capBad_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ CapBad (commitQueries p.2)) ≤
      (Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ofReal_capBound]
  have h1 : Rpm.toOracleComp (recorded G) =
      (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
        (simulateQ Common.loggedOracles (Rpm.toOracleComp G)).run [] :=
    toOracleComp_run_interp_recordQuery G [] [] rfl
  have hl := congrArg (fun X ↦ Pr{let w ← X}[CapBad w.2.2])
    (logged_run (Rpm.toOracleComp G) [] [])
  simp only [prEvent_map, permutationQueriesVcv_nil] at hl
  rw [h1, Common.runWithRandomPermutation_map, prEvent_map, Common.runWithRandomPermutation,
    StateT.run'_eq, prEvent_map]
  simp only [commitQueries_transcriptOfVcv]
  rw [hl]
  obtain ⟨A, hA, hle⟩ := exists_det_rpm (fun p ↦ pure p) (fun y ↦ CapBad y.2.2)
    ((Rpm.queryCostAtMost_permutationCallCost_iff G Q).1 hG)
  simp only [bind_pure] at hle
  exact hle.trans (prEvent_detRun_capBad_le hA)

/-! ## Keccak-256 collisions -/

/-- A message of Keccak-256: with the suffix byte `0x01`. -/
def IsKeccakMsg (m : Bytes) : Prop := m.getLast? = some keccakTag

/-- **The collisions' bad set**: a new Keccak-256 answer whose first 256 bits are those of an
earlier Keccak-256 answer to another message. -/
def keccakBad : BadSet := fun L m d ↦
  IsKeccakMsg m ∧ ∃ p ∈ L, p.1 ≠ m ∧ IsKeccakMsg p.1 ∧ truncate256 p.2 = truncate256 d

/-- A digest with given first 256 bits: `2^64` of them. -/
theorem card_truncate256_le (h : Digest256) [Fintype {d : Digest320 // truncate256 d = h}] :
    Fintype.card {d : Digest320 // truncate256 d = h} ≤ 2 ^ 64 := by
  refine (Fintype.card_le_of_injective (fun d : {d : Digest320 // truncate256 d = h} ↦
    (d.1 : Vector UInt64 5)[4]) fun a b hab ↦ Subtype.ext ?_).trans
    (le_of_eq Rom.card_uint64)
  have ha := a.2
  have hb := b.2
  refine Vector.ext fun i hi ↦ ?_
  have h4 : a.1[4] = b.1[4] := hab
  have hab' : truncate256 a.1 = truncate256 b.1 := ha.trans hb.symm
  simp only [truncate256, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq] at hab'
  interval_cases i <;> simp_all

/-- **The collisions' bad set has at most `2^64` digests for each evaluation before.** -/
theorem card_keccakBad_le (L : Evals) (m : Bytes) [Fintype {d // keccakBad L m d}] :
    Fintype.card {d // keccakBad L m d} ≤ L.length * 2 ^ 64 := by
  classical
  let fib : Bytes × Digest320 → Finset Digest320 := fun p ↦
    Finset.univ.filter fun d ↦ truncate256 d = truncate256 p.2
  have hsub : Finset.univ.filter (keccakBad L m) ⊆ L.toFinset.biUnion fib := fun d hd ↦ by
    obtain ⟨-, p, hp, -, -, ht⟩ := (Finset.mem_filter.mp hd).2
    exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm⟩⟩
  calc Fintype.card {d // keccakBad L m d}
      = (Finset.univ.filter (keccakBad L m)).card := Fintype.card_subtype _
    _ ≤ (L.toFinset.biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ L.toFinset, (fib p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ L.toFinset, 2 ^ 64 := Finset.sum_le_sum fun p _ ↦ by
        rw [← Fintype.card_subtype]
        exact card_truncate256_le _
    _ ≤ L.length * 2 ^ 64 := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- The transcript's evaluations before any query: none. -/
theorem pcsEvaluations_nil : pcsEvaluations [] = [] := by
  rw [pcsEvaluations_eq, List.map_nil, simEvals, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
  exact length_simPaths_init

/-- **Two messages of one step**: a step gives at most one message its first answer. -/
theorem eq_of_born_same {T : PermutationTranscript} {k : ℕ} (hk : k < T.length) {m m' : Bytes}
    (hm : answersOf (T.take k) m = none) (hm1 : answersOf (T.take (k + 1)) m ≠ none)
    (hm' : answersOf (T.take k) m' = none) (hm1' : answersOf (T.take (k + 1)) m' ≠ none) :
    m = m' := by
  obtain ⟨l, hl1, hl⟩ := simEvals_replayStep_le
    (Common.replay pcsKit.iv ((T.take k).map pcsKit.entryTo)) (pcsKit.entryTo T[k])
  have hin : ∀ x, answersOf (T.take k) x = none → answersOf (T.take (k + 1)) x ≠ none →
      ∃ e, (x, e) ∈ l := fun x hx hx1 ↦ by
    rw [answersOf_take_succ T hk, simAnswers, hl] at hx1
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hx1
    rcases List.mem_append.mp (lookupEval_mem he) with h | h
    · exact ⟨e, h⟩
    · exact absurd hx (by rw [answersOf_eq, simAnswers]; exact fun h' ↦
        lookupEval_eq_none h' h)
  obtain ⟨e, he⟩ := hin m hm hm1
  obtain ⟨e', he'⟩ := hin m' hm' hm1'
  rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
  · cases he
  · rw [List.mem_singleton] at he he'
    exact congrArg Prod.fst (he.trans he'.symm)
  · simp at hl1

/-- The step at which a message answered at the end gets its first answer. -/
theorem exists_birth_nil {T : PermutationTranscript} {m : Bytes} (h : answersOf T m ≠ none) :
    ∃ k, k < T.length ∧ answersOf (T.take k) m = none ∧ answersOf (T.take (k + 1)) m ≠ none := by
  obtain ⟨k, -, hk⟩ := exists_birth (t := 0) (Nat.zero_le _)
    (by rw [List.take_zero, answersOf, pcsEvaluations_nil]; rfl) h
  exact ⟨k, hk⟩

/-- **A collision's bad set**: a new answer to a message with `P` whose image by `f` is that of an earlier answer to
another message with `P`. -/
def collisionBad {α : Type} (P : Bytes → Prop) (f : Digest320 → α) : BadSet := fun L m d ↦
  P m ∧ ∃ p ∈ L, p.1 ≠ m ∧ P p.1 ∧ f p.2 = f d

/-- **Without a new answer in a collision's bad set or a changed answer, two evaluations of a transcript of messages
with `P`, with one image by `f`, are of one message.** -/
theorem collision_inj {α : Type} {P : Bytes → Prop} {f : Digest320 → α} {T : PermutationTranscript}
    (hT : ¬ FreshBad (collisionBad P f) T) {m m' : Bytes} {d d' : Digest320} (hm : (m, d) ∈ pcsEvaluations T)
    (hm' : (m', d') ∈ pcsEvaluations T) (hk : P m) (hk' : P m') (hdd : f d = f d') : m = m' := by
  by_contra hne
  have ha := answersOf_of_mem hT hm
  have ha' := answersOf_of_mem hT hm'
  obtain ⟨k, hkT, hk0, hk1⟩ := exists_birth_nil (by rw [ha]; simp : answersOf T m ≠ none)
  obtain ⟨k', hkT', hk0', hk1'⟩ := exists_birth_nil (by rw [ha']; simp : answersOf T m' ≠ none)
  have key : ∀ {m m' : Bytes} {d d' : Digest320} {k k' : ℕ}, m ≠ m' → P m → P m' → f d = f d' →
      answersOf T m = some d → answersOf T m' = some d' → k < k' → k' < T.length →
      answersOf (T.take (k + 1)) m ≠ none → answersOf (T.take k') m' = none →
      answersOf (T.take (k' + 1)) m' ≠ none → False := by
    intro m m' d d' k k' hne hk hk' hdd ha ha' hlt hk'T h1 h0' h1'
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h1
    have he' : answersOf (T.take k') m = some e := answersOf_take_le hT he k' (by omega)
    have hed : e = d := Option.some.inj ((answersOf_take_end hT he).symm.trans ha)
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp h1'
    have hgd : g = d' := Option.some.inj ((answersOf_take_end hT hg).symm.trans ha')
    subst hed hgd
    exact hT ⟨k', hk'T, m', g, hg, Or.inl ⟨h0', hk', (m, e), lookupEval_mem he', hne, hk, hdd⟩⟩
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact key hne hk hk' hdd ha ha' hlt hkT' hk1 hk0' hk1'
  · subst heq
    exact hne (eq_of_born_same hkT hk0 hk1 hk0' hk1')
  · exact key (Ne.symm hne) hk' hk hdd.symm ha' ha hgt hkT hk1' hk0 hk1

/-- **Without a new answer in the collisions' bad set or a changed answer, two Keccak-256
evaluations of a transcript with the same first 256 bits are of one message.** -/
theorem keccak_inj {T : PermutationTranscript} (hT : ¬ FreshBad keccakBad T) {m m' : Bytes}
    {d d' : Digest320} (hm : (m, d) ∈ pcsEvaluations T) (hm' : (m', d') ∈ pcsEvaluations T)
    (hk : IsKeccakMsg m) (hk' : IsKeccakMsg m') (hdd : truncate256 d = truncate256 d') :
    m = m' :=
  collision_inj (P := IsKeccakMsg) (f := truncate256) hT hm hm' hk hk' hdd

open Classical in
/-- **Keccak-256 collisions among the transcript's evaluations, in the random-permutation model**:
in a recorded game of at most `Q` calls, a new Keccak-256 answer agrees on its first 256 bits with
an earlier one of another message, or an answer changes, with probability at most
`Q · Q · 2^64 / 2^320 + Q² / 2^508`. -/
theorem keccakCollision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ FreshBad keccakBad (commitQueries p.2)) ≤
      (Q : ℚ) * ((Q * 2 ^ 64 : ℕ) : ℚ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  fresh_le G hG keccakBad fun L m hL ↦
    (card_keccakBad_le L m).trans (Nat.mul_le_mul_right _ hL.le)

/-- **Keccak-256 computed twice in a game, with one result, is computed on one input**, unless the
transcript has a bad step, a new Keccak-256 answer colliding with an earlier one, or a changed
answer. -/
theorem keccak_eq_of_runs {T : PermutationTranscript} (hcap : ¬ CapBad T)
    (hT : ¬ FreshBad keccakBad T) {x x' : Bytes} {t t' : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag])) t)
    (hrun' : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x' ++ [keccakTag])) t')
    (heq : truncate256 (pcsKit.digest.symm t.1.1) = truncate256 (pcsKit.digest.symm t'.1.1)) :
    x = x' :=
  List.append_cancel_right (keccak_inj hT (mem_pcsEvaluations_of_run hcap hrun)
    (mem_pcsEvaluations_of_run hcap hrun') (by simp [IsKeccakMsg]) (by simp [IsKeccakMsg]) heq)

/-! ## SHAKE256-320 collisions -/

/-- A message of SHAKE256: with the suffix byte `0x1F`. -/
def IsShakeMsg (m : Bytes) : Prop := m.getLast? = some shakeTag

/-- **The SHAKE256-320 collisions' bad set**: a new SHAKE256-320 answer equal to an earlier SHAKE256-320 answer to
another message. -/
def shakeBad : BadSet := collisionBad IsShakeMsg id

/-- **The SHAKE256-320 collisions' bad set has at most one digest for each evaluation before.** -/
theorem card_shakeBad_le (L : Evals) (m : Bytes) [Fintype {d // shakeBad L m d}] :
    Fintype.card {d // shakeBad L m d} ≤ L.length := by
  classical
  calc Fintype.card {d // shakeBad L m d}
      = (Finset.univ.filter (shakeBad L m)).card := Fintype.card_subtype _
    _ ≤ (L.map Prod.snd).toFinset.card := Finset.card_le_card fun d hd ↦ by
        obtain ⟨-, p, hp, -, -, he⟩ := (Finset.mem_filter.mp hd).2
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, he⟩)
    _ ≤ (L.map Prod.snd).length := List.toFinset_card_le _
    _ = L.length := List.length_map _

open Classical in
/-- **SHAKE256-320 collisions among the transcript's evaluations, in the random-permutation model**: in a recorded
game of at most `Q` calls, a new SHAKE256-320 answer equals an earlier one of another message, or an answer changes,
with probability at most `Q · Q / 2^320 + Q² / 2^508`. -/
theorem shakeCollision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ FreshBad shakeBad (commitQueries p.2)) ≤
      (Q : ℚ) * (Q : ℕ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  fresh_le G hG shakeBad fun L m hL ↦ (card_shakeBad_le L m).trans hL.le

/-- **SHAKE256-320 computed twice in a game, with one result, is computed on one input**, unless the transcript has a
bad step, a new SHAKE256-320 answer equal to an earlier one, or a changed answer. -/
theorem shake_eq_of_runs {T : PermutationTranscript} (hcap : ¬ CapBad T)
    (hT : ¬ FreshBad shakeBad T) {x x' : Bytes} {t t' : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x ++ [shakeTag])) t)
    (hrun' : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (x' ++ [shakeTag])) t')
    (heq : pcsKit.digest.symm t.1.1 = pcsKit.digest.symm t'.1.1) :
    x = x' :=
  List.append_cancel_right (collision_inj (P := IsShakeMsg) (f := id) hT (mem_pcsEvaluations_of_run hcap hrun)
    (mem_pcsEvaluations_of_run hcap hrun') (by simp [IsShakeMsg]) (by simp [IsShakeMsg]) heq)

end PcsUse

end
