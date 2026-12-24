-- New here: the simulator's state without what simulated proofs programmed, and the calls that do not read it.
module

public import Membership.Se.Extend

/-!
# The public part of the simulator's state

In the simulation-extractability experiment one state `P` of membership's simulator answers every call and makes
the simulated proofs. The reduction to knowledge soundness keeps `P` itself and lets the knowledge-soundness
experiment's simulator hold a state `T` with only what the setup and the adversary's other calls put there: `T` is
`P` without the edges and rooted states the proofs added or the calls that read them put (`Inv`: `PubSub`, the
public entries in order), its `H` answers `P`'s at every message whose padded path no proof tainted.

A call no simulated proof programmed (`memFromProof` false for every proof) has the same lookups in `P` and `T`
(**`agree_of_inv`**), so the two draw its answer alike; and the relation stays:

* **`inv_forwarded`**: both states step by the same answer;
* **`inv_private`**: a call from a proof steps `P` alone;
* **`inv_proof`**: a simulated proof extends `P` alone.
-/

@[expose] public section

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose

/-! ## A list without some private entries -/

/-- **`l₁` is `l₂` without some of its entries, each `priv`**, in order. -/
inductive PubSub {α : Type} (priv : α → Prop) : List α → List α → Prop
  | nil : PubSub priv [] []
  | keep (a : α) {l₁ l₂ : List α} : PubSub priv l₁ l₂ → PubSub priv (a :: l₁) (a :: l₂)
  | skip (a : α) {l₁ l₂ : List α} : priv a → PubSub priv l₁ l₂ → PubSub priv l₁ (a :: l₂)

theorem PubSub.refl {α : Type} (priv : α → Prop) : ∀ l : List α, PubSub priv l l
  | [] => .nil
  | a :: l => .keep a (PubSub.refl priv l)

theorem PubSub.mono {α : Type} {priv priv' : α → Prop} (h : ∀ a, priv a → priv' a) {l₁ l₂ : List α}
    (hp : PubSub priv l₁ l₂) : PubSub priv' l₁ l₂ := by
  induction hp with
  | nil => exact .nil
  | keep a _ ih => exact .keep a ih
  | skip a ha _ ih => exact .skip a (h a ha) ih

/-- Entries in front, all private. -/
theorem PubSub.skips {α : Type} {priv : α → Prop} {l₁ l₂ : List α} (hp : PubSub priv l₁ l₂) :
    ∀ N : List α, (∀ a ∈ N, priv a) → PubSub priv l₁ (N ++ l₂)
  | [], _ => hp
  | a :: N, h => .skip a (h a List.mem_cons_self) (PubSub.skips hp N fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- **The first match of a list without private entries**: the full list's, if it is public. -/
theorem PubSub.find?_eq {α : Type} {priv : α → Prop} {l₁ l₂ : List α} (hp : PubSub priv l₁ l₂) (p : α → Bool)
    {a : α} (ha : l₂.find? p = some a) (hpa : ¬ priv a) : l₁.find? p = some a := by
  revert ha
  induction hp with
  | nil => intro ha; simp at ha
  | keep b _ ih =>
    intro ha
    by_cases hb : p b = true
    · rw [List.find?_cons_of_pos hb] at ha ⊢
      exact ha
    · rw [List.find?_cons_of_neg hb] at ha ⊢
      exact ih ha
  | skip b hb' _ ih =>
    intro ha
    by_cases hb : p b = true
    · rw [List.find?_cons_of_pos hb, Option.some.injEq] at ha
      exact absurd (ha ▸ hb') hpa
    · rw [List.find?_cons_of_neg hb] at ha
      exact ih ha

/-- The list without private entries is part of the full list. -/
theorem PubSub.subset {α : Type} {priv : α → Prop} {l₁ l₂ : List α} (hp : PubSub priv l₁ l₂) :
    ∀ a ∈ l₁, a ∈ l₂ := by
  induction hp with
  | nil => exact fun _ h ↦ h
  | keep b _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih a ha)
  | skip b _ _ ih => exact fun a ha ↦ List.mem_cons_of_mem _ (ih a ha)

/-- No match in the full list, none in the list without private entries. -/
theorem PubSub.find?_none {α : Type} {priv : α → Prop} {l₁ l₂ : List α} (hp : PubSub priv l₁ l₂) (p : α → Bool)
    (h : l₂.find? p = none) : l₁.find? p = none := by
  rw [List.find?_eq_none] at h ⊢
  exact fun a ha ↦ h a (hp.subset a ha)

/-! ## Lookups in a list without private entries -/

section Lookup

variable {S : Type} [DecidableEq S]

/-- `forwardLookup` is the first edge from the point. -/
theorem forwardLookup_eq_find (L : List (S × S)) (x : S) :
    Common.forwardLookup L x = (L.find? fun e ↦ decide (e.1 = x)).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = x
    · simp [Common.forwardLookup, h]
    · simp [Common.forwardLookup, h, ih]

/-- `inverseLookup` is the first edge into the point. -/
theorem inverseLookup_eq_find (L : List (S × S)) (y : S) :
    Common.inverseLookup L y = (L.find? fun e ↦ decide (e.2 = y)).map Prod.fst := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : b = y
    · simp [Common.inverseLookup, h]
    · simp [Common.inverseLookup, h, ih]

variable {priv : S × S → Prop} {l₁ l₂ : List (S × S)}

theorem PubSub.forwardLookup_eq (hp : PubSub priv l₁ l₂) {x y : S} (h : Common.forwardLookup l₂ x = some y)
    (hpriv : ¬ priv (x, y)) : Common.forwardLookup l₁ x = some y := by
  rw [forwardLookup_eq_find, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hx : e.1 = x := by simpa using List.find?_some he
  have e' : e = (x, e.2) := by rw [← hx]
  rw [e'] at he hpriv
  rw [forwardLookup_eq_find, hp.find?_eq _ he hpriv]
  rfl

theorem PubSub.forwardLookup_none (hp : PubSub priv l₁ l₂) {x : S} (h : Common.forwardLookup l₂ x = none) :
    Common.forwardLookup l₁ x = none := by
  rw [forwardLookup_eq_find, Option.map_eq_none_iff] at h ⊢
  exact hp.find?_none _ h

theorem PubSub.inverseLookup_eq (hp : PubSub priv l₁ l₂) {x y : S} (h : Common.inverseLookup l₂ y = some x)
    (hpriv : ¬ priv (x, y)) : Common.inverseLookup l₁ y = some x := by
  rw [inverseLookup_eq_find, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hy : e.2 = y := by simpa using List.find?_some he
  have e' : e = (e.1, y) := by rw [← hy]
  rw [e'] at he hpriv
  rw [inverseLookup_eq_find, hp.find?_eq _ he hpriv]
  rfl

theorem PubSub.inverseLookup_none (hp : PubSub priv l₁ l₂) {y : S} (h : Common.inverseLookup l₂ y = none) :
    Common.inverseLookup l₁ y = none := by
  rw [inverseLookup_eq_find, Option.map_eq_none_iff] at h ⊢
  exact hp.find?_none _ h

end Lookup

/-! ## Taint -/

/-- **A path tainted by one of the proofs** (each its states before and after). -/
def Tainted (proofs : List (MemWorld × MemWorld)) (path : List Common.KBlock320) : Prop :=
  ∃ p ∈ proofs, taintedBy p.1 p.2 path = true

/-- **A call from one of the proofs**, in the state `P`. -/
def FromProofs (proofs : List (MemWorld × MemWorld)) (P : MemWorld) (q : Rpm.PermutationQuery) : Prop :=
  ∃ p ∈ proofs, memFromProof p.1 p.2 P q = true

/-- **A private edge**: a proof added it, or its end is a rooted state with a tainted path. -/
def PrivEdge (proofs : List (MemWorld × MemWorld)) (P : MemWorld) (e : Common.KState320 × Common.KState320) : Prop :=
  (∃ p ∈ proofs, e ∈ addedEdges p.1 p.2) ∨ ∃ c ∈ P.sim.chains, c.1 = e.2 ∧ Tainted proofs c.2

theorem Tainted.mono {proofs proofs' : List (MemWorld × MemWorld)} (h : ∀ p ∈ proofs, p ∈ proofs')
    {path : List Common.KBlock320} (ht : Tainted proofs path) : Tainted proofs' path := by
  obtain ⟨p, hp, ht⟩ := ht
  exact ⟨p, h p hp, ht⟩

/-- A path extending a tainted one is tainted. -/
theorem taintedBy_append {before after : MemWorld} {β : List Common.KBlock320}
    (h : taintedBy before after β = true) (l : List Common.KBlock320) : taintedBy before after (β ++ l) = true := by
  simp only [taintedBy, List.any_eq_true, List.mem_inits] at h ⊢
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, hp.trans (List.prefix_append _ _), hf⟩

theorem Tainted.append {proofs : List (MemWorld × MemWorld)} {β : List Common.KBlock320} (h : Tainted proofs β)
    (l : List Common.KBlock320) : Tainted proofs (β ++ l) := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨p, hp, taintedBy_append ht l⟩

/-- The path of a rooted state a proof added is tainted. -/
theorem taintedBy_of_added {before after : MemWorld} {c : Common.KState320 × List Common.KBlock320}
    (hc : c ∈ addedChains before after) : taintedBy before after c.2 = true := by
  simp only [taintedBy, List.any_eq_true, List.mem_inits, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨c.2, List.prefix_refl _, Or.inl ⟨c, hc, rfl⟩⟩

/-- The padded path of a message whose `H` answer a proof changed is tainted. -/
theorem taintedBy_of_changed {before after : MemWorld} {m : Spec.Bytes}
    (hm : ¬ after.cache (.inl m) = before.cache (.inl m)) :
    taintedBy before after (Common.padding320.pad m) = true := by
  have hu : Common.padding320.unpad (Common.padding320.pad m) = some m :=
    (Common.Padding.unpad_eq_some_iff _ _ _).mpr rfl
  simp only [taintedBy, List.any_eq_true, List.mem_inits, Bool.or_eq_true]
  refine ⟨Common.padding320.pad m, List.prefix_refl _, Or.inr ?_⟩
  rw [hu]
  simpa using hm

/-- A private edge stays private as the rooted states grow. -/
theorem PrivEdge.of_chains {proofs : List (MemWorld × MemWorld)} {P P' : MemWorld}
    (hsub : ∀ c ∈ P.sim.chains, c ∈ P'.sim.chains) {e : Common.KState320 × Common.KState320}
    (he : PrivEdge proofs P e) : PrivEdge proofs P' e := by
  rcases he with he | ⟨c, hc, hce, ht⟩
  · exact Or.inl he
  · exact Or.inr ⟨c, hsub c hc, hce, ht⟩

/-! ## Steps of the simulator's state -/

theorem stepW_fwd_root {w : MemWorld} {x s : Common.KState320} {β : List Common.KBlock320}
    (hl : Common.forwardLookup w.sim.edges x = none) (hc : Common.chainOf w.sim.chains x = some (s, β))
    (a : Common.KState320) :
    (stepW w (.forward x) a).sim = ⟨(x, a) :: w.sim.edges, (a, β ++ [Common.blockTo s x]) :: w.sim.chains⟩ := by
  show Common.replayStep w.sim (.forward x, a) = _
  simp only [Common.replayStep, hl, hc]

theorem stepW_fwd_free {w : MemWorld} {x : Common.KState320} (hl : Common.forwardLookup w.sim.edges x = none)
    (hc : Common.chainOf w.sim.chains x = none) (a : Common.KState320) :
    (stepW w (.forward x) a).sim = ⟨(x, a) :: w.sim.edges, w.sim.chains⟩ := by
  show Common.replayStep w.sim (.forward x, a) = _
  simp only [Common.replayStep, hl, hc]

theorem stepW_inv_free {w : MemWorld} {y : Common.KState320} (hl : Common.inverseLookup w.sim.edges y = none)
    (a : Common.KState320) : (stepW w (.inverse y) a).sim = ⟨(a, y) :: w.sim.edges, w.sim.chains⟩ := by
  show Common.replayStep w.sim (.inverse y, a) = _
  simp only [Common.replayStep, hl]

theorem fCache_inl (c : RomCache) (x a : Common.KState320) (m : Spec.Bytes) : fCache c x a (.inl m) = c (.inl m) := by
  unfold fCache
  split
  · rfl
  · simp

/-- **`H`'s cache after a step**: as before, but at the message the new call's path pads. -/
theorem cacheStep_inl (w : MemWorld) (x a : Common.KState320) (m' : Spec.Bytes) :
    cacheStep w (.forward x) a (.inl m') = w.cache (.inl m') ∨
      ∃ s β, Common.chainOf w.sim.chains x = some (s, β) ∧
        Common.padding320.pad m' = β ++ [Common.blockTo s x] := by
  rcases hl : Common.forwardLookup w.sim.edges x with _ | y
  · rcases hc : Common.chainOf w.sim.chains x with _ | ⟨s, β⟩
    · left
      simp only [cacheStep, hl, hc]
      exact fCache_inl _ _ _ _
    · rcases hu : Common.padding320.unpad (β ++ [Common.blockTo s x]) with _ | m
      · left
        simp only [cacheStep, hl, hc, hu]
        exact fCache_inl _ _ _ _
      · by_cases hm : m' = m
        · subst hm
          exact Or.inr ⟨s, β, rfl, (Common.Padding.unpad_eq_some_iff _ _ _).mp hu⟩
        · left
          simp only [cacheStep, hl, hc, hu]
          split
          · rfl
          · simp [hm]
  · left
    simp only [cacheStep, hl]

/-- **States whose lookups agree step `H`'s cache alike** at a message where their caches agree. -/
theorem cacheStep_inl_congr {P T : MemWorld} {q : Common.PermutationQuery Common.KState320} (hA : Agree P T q)
    {a : Common.KState320} {m' : Spec.Bytes} (hm : P.cache (.inl m') = T.cache (.inl m')) :
    cacheStep P q a (.inl m') = cacheStep T q a (.inl m') := by
  cases q with
  | inverse y => exact hm
  | forward x =>
    obtain ⟨hl, hrest⟩ := hA
    rcases hlP : Common.forwardLookup P.sim.edges x with _ | y
    · have hlT : Common.forwardLookup T.sim.edges x = none := by rw [← hl, hlP]
      obtain ⟨hc, -, hH⟩ := hrest hlP
      rcases hcP : Common.chainOf P.sim.chains x with _ | ⟨s, β⟩
      · have hcT : Common.chainOf T.sim.chains x = none := by rw [← hc, hcP]
        simp only [cacheStep, hlP, hlT, hcP, hcT, fCache_inl]
        exact hm
      · have hcT : Common.chainOf T.sim.chains x = some (s, β) := by rw [← hc, hcP]
        rcases hu : Common.padding320.unpad (β ++ [Common.blockTo s x]) with _ | m
        · simp only [cacheStep, hlP, hlT, hcP, hcT, hu, fCache_inl]
          exact hm
        · have hPT := hH s β m hcP hu
          simp only [cacheStep, hlP, hlT, hcP, hcT, hu]
          rcases hd : P.cache (.inl m) with _ | d
          · rw [hd] at hPT
            rw [← hPT]
            by_cases hmm : m' = m
            · subst hmm; simp
            · simp [hmm, hm]
          · rw [hd] at hPT
            rw [← hPT]
            exact hm
    · have hlT : Common.forwardLookup T.sim.edges x = some y := by rw [← hl, hlP]
      simp only [cacheStep, hlP, hlT]
      exact hm

/-- **The public part `T` of the simulator's state `P`**: `P`'s edges and rooted states without some private ones,
in order; `P`'s `H` answers at every message whose padded path is untainted; `F` queried at inputs with an edge
only, in both. -/
structure Inv (proofs : List (MemWorld × MemWorld)) (P T : MemWorld) : Prop where
  edges : PubSub (PrivEdge proofs P) T.sim.edges P.sim.edges
  chains : PubSub (fun c ↦ Tainted proofs c.2) T.sim.chains P.sim.chains
  hcache : ∀ m, ¬ Tainted proofs (Common.padding320.pad m) → P.cache (.inl m) = T.cache (.inl m)
  fP : FInv P
  fT : FInv T

/-- A state is its own public part, before any proof. -/
theorem inv_nil {T : MemWorld} (h : FInv T) : Inv [] T T :=
  ⟨PubSub.refl _ _, PubSub.refl _ _, fun _ _ ↦ rfl, h, h⟩

/-- A call from no proof: every proof's rule is false. -/
theorem memFromProof_false {proofs : List (MemWorld × MemWorld)} {P : MemWorld} {q : Rpm.PermutationQuery}
    (hq : ¬ FromProofs proofs P q) : ∀ p ∈ proofs, memFromProof p.1 p.2 P q = false := by
  intro p hp
  cases h : memFromProof p.1 p.2 P q
  · rfl
  · exact absurd ⟨p, hp, h⟩ hq

/-- An edge from no proof is public. -/
theorem not_privEdge {proofs : List (MemWorld × MemWorld)} {P : MemWorld} {x y : Common.KState320}
    (h : ∀ p ∈ proofs, edgeFromProof p.1 p.2 P x y = false) : ¬ PrivEdge proofs P (x, y) := by
  rintro (⟨p, hp, he⟩ | ⟨c, hc, hce, ⟨p, hp, ht⟩⟩)
  · have := h p hp
    simp only [edgeFromProof, Bool.or_eq_false_iff] at this
    have h1 := this.1
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 he
  · have := h p hp
    simp only [edgeFromProof, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
      decide_eq_true_eq, not_and] at this
    exact this.2 c hc hce ht

/-- **A call from no proof has the same lookups in the state and its public part.** -/
theorem agree_of_inv {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : ¬ FromProofs proofs P q) : Agree P T (toLanes q) := by
  have hno := memFromProof_false hq
  cases q with
  | forward x =>
    show Agree P T (.forward (LeanPcs.state320Equiv x))
    rcases hlP : Common.forwardLookup P.sim.edges (LeanPcs.state320Equiv x) with _ | y
    · have hlT := h.edges.forwardLookup_none hlP
      refine ⟨hlP.trans hlT.symm, fun _ ↦ ?_⟩
      have hcP : P.cache (.inr (LeanPcs.state320Equiv x)) = none := by
        by_contra hc
        exact (Common.fwdLookup_eq_none_iff.mp hlP) (h.fP _ hc)
      have hcT : T.cache (.inr (LeanPcs.state320Equiv x)) = none := by
        by_contra hc
        exact (Common.fwdLookup_eq_none_iff.mp hlT) (h.fT _ hc)
      rcases hc : Common.chainOf P.sim.chains (LeanPcs.state320Equiv x) with _ | ⟨s, β⟩
      · have hcT' : Common.chainOf T.sim.chains (LeanPcs.state320Equiv x) = none := h.chains.find?_none _ hc
        exact ⟨hcT'.symm, by rw [hcP, hcT], fun _ _ _ h' _ ↦ by simp at h'⟩
      · have hnt : ¬ Tainted proofs (β ++ [Common.blockTo s (LeanPcs.state320Equiv x)]) := by
          rintro ⟨p, hp, ht⟩
          have := hno p hp
          simp only [memFromProof, hlP, hc] at this
          rw [this] at ht
          exact Bool.false_ne_true ht
        have hnt' : ¬ Tainted proofs β := fun ht ↦ hnt (ht.append _)
        have hcT' : Common.chainOf T.sim.chains (LeanPcs.state320Equiv x) = some (s, β) :=
          h.chains.find?_eq _ hc hnt'
        refine ⟨hcT'.symm, by rw [hcP, hcT], fun s' β' m h' hu ↦ ?_⟩
        rw [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        apply h.hcache
        rw [(Common.Padding.unpad_eq_some_iff _ _ _).mp hu]
        exact hnt
    · have hpub : ¬ PrivEdge proofs P (LeanPcs.state320Equiv x, y) := not_privEdge fun p hp ↦ by
        have := hno p hp
        simpa only [memFromProof, hlP] using this
      have hlT := h.edges.forwardLookup_eq hlP hpub
      exact ⟨hlP.trans hlT.symm, fun h' ↦ by rw [hlP] at h'; exact absurd h' (by simp)⟩
  | inverse y =>
    show Common.inverseLookup P.sim.edges (LeanPcs.state320Equiv y) =
      Common.inverseLookup T.sim.edges (LeanPcs.state320Equiv y)
    rcases hlP : Common.inverseLookup P.sim.edges (LeanPcs.state320Equiv y) with _ | x
    · rw [h.edges.inverseLookup_none hlP]
    · have hpub : ¬ PrivEdge proofs P (x, LeanPcs.state320Equiv y) := not_privEdge fun p hp ↦ by
        have := hno p hp
        simpa only [memFromProof, hlP] using this
      rw [h.edges.inverseLookup_eq hlP hpub]

/-- **A call from no proof, answered alike in both states**, keeps the relation. -/
theorem inv_forwarded {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : ¬ FromProofs proofs P q) (a : Common.KState320) :
    Inv proofs (stepW P (toLanes q) a) (stepW T (toLanes q) a) := by
  have hA := agree_of_inv h hq
  have hc : ∀ m, ¬ Tainted proofs (Common.padding320.pad m) →
      (stepW P (toLanes q) a).cache (.inl m) = (stepW T (toLanes q) a).cache (.inl m) :=
    fun m hm ↦ cacheStep_inl_congr hA (h.hcache m hm)
  have hfP := fInv_stepW h.fP (toLanes q) a
  have hfT := fInv_stepW h.fT (toLanes q) a
  cases q with
  | forward x =>
    obtain ⟨hl, hrest⟩ : Agree P T (.forward (LeanPcs.state320Equiv x)) := hA
    rcases hlP : Common.forwardLookup P.sim.edges (LeanPcs.state320Equiv x) with _ | y
    · have hlT : Common.forwardLookup T.sim.edges (LeanPcs.state320Equiv x) = none := by rw [← hl, hlP]
      obtain ⟨hch, -, -⟩ := hrest hlP
      rcases hcP : Common.chainOf P.sim.chains (LeanPcs.state320Equiv x) with _ | ⟨s, β⟩
      · have hcT : Common.chainOf T.sim.chains (LeanPcs.state320Equiv x) = none := by rw [← hch, hcP]
        have eP := stepW_fwd_free hlP hcP a
        have eT := stepW_fwd_free hlT hcT a
        refine ⟨?_, ?_, hc, hfP, hfT⟩
        · show PubSub _ (stepW T (.forward _) a).sim.edges (stepW P (.forward _) a).sim.edges
          rw [eP, eT]
          exact .keep _ (h.edges.mono fun e he ↦ he.of_chains fun c hc' ↦ by
            show c ∈ (stepW P (.forward _) a).sim.chains
            rw [eP]; exact hc')
        · show PubSub _ (stepW T (.forward _) a).sim.chains (stepW P (.forward _) a).sim.chains
          rw [eP, eT]
          exact h.chains
      · have hcT : Common.chainOf T.sim.chains (LeanPcs.state320Equiv x) = some (s, β) := by rw [← hch, hcP]
        have eP := stepW_fwd_root hlP hcP a
        have eT := stepW_fwd_root hlT hcT a
        refine ⟨?_, ?_, hc, hfP, hfT⟩
        · show PubSub _ (stepW T (.forward _) a).sim.edges (stepW P (.forward _) a).sim.edges
          rw [eP, eT]
          exact .keep _ (h.edges.mono fun e he ↦ he.of_chains fun c hc' ↦ by
            show c ∈ (stepW P (.forward _) a).sim.chains
            rw [eP]; exact List.mem_cons_of_mem _ hc')
        · show PubSub _ (stepW T (.forward _) a).sim.chains (stepW P (.forward _) a).sim.chains
          rw [eP, eT]
          exact .keep _ h.chains
    · have hlT : Common.forwardLookup T.sim.edges (LeanPcs.state320Equiv x) = some y := by rw [← hl, hlP]
      show Inv proofs (stepW P (.forward _) a) (stepW T (.forward _) a)
      rw [stepW_of_forwardLookup hlP, stepW_of_forwardLookup hlT]
      exact h
  | inverse y =>
    have hl : Common.inverseLookup P.sim.edges (LeanPcs.state320Equiv y) =
        Common.inverseLookup T.sim.edges (LeanPcs.state320Equiv y) := hA
    rcases hlP : Common.inverseLookup P.sim.edges (LeanPcs.state320Equiv y) with _ | x
    · have hlT : Common.inverseLookup T.sim.edges (LeanPcs.state320Equiv y) = none := by rw [← hl, hlP]
      have eP := stepW_inv_free hlP a
      have eT := stepW_inv_free hlT a
      refine ⟨?_, ?_, hc, hfP, hfT⟩
      · show PubSub _ (stepW T (.inverse _) a).sim.edges (stepW P (.inverse _) a).sim.edges
        rw [eP, eT]
        exact .keep _ (h.edges.mono fun e he ↦ he.of_chains fun c hc' ↦ by
          show c ∈ (stepW P (.inverse _) a).sim.chains
          rw [eP]; exact hc')
      · show PubSub _ (stepW T (.inverse _) a).sim.chains (stepW P (.inverse _) a).sim.chains
        rw [eP, eT]
        exact h.chains
    · have hlT : Common.inverseLookup T.sim.edges (LeanPcs.state320Equiv y) = some x := by rw [← hl, hlP]
      show Inv proofs (stepW P (.inverse _) a) (stepW T (.inverse _) a)
      rw [stepW_of_inverseLookup hlP, stepW_of_inverseLookup hlT]
      exact h

/-- **A call from a proof, answered in the state alone**, keeps the relation. -/
theorem inv_private {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : FromProofs proofs P q) (a : Common.KState320) :
    Inv proofs (stepW P (toLanes q) a) T := by
  obtain ⟨p, hp, hm⟩ := hq
  cases q with
  | forward x =>
    show Inv proofs (stepW P (.forward (LeanPcs.state320Equiv x)) a) T
    rcases hlP : Common.forwardLookup P.sim.edges (LeanPcs.state320Equiv x) with _ | y
    · rcases hcP : Common.chainOf P.sim.chains (LeanPcs.state320Equiv x) with _ | ⟨s, β⟩
      · simp [memFromProof, hlP, hcP] at hm
      · have ht : Tainted proofs (β ++ [Common.blockTo s (LeanPcs.state320Equiv x)]) :=
          ⟨p, hp, by simpa only [memFromProof, hlP, hcP] using hm⟩
        have eP := stepW_fwd_root hlP hcP a
        refine ⟨?_, ?_, ?_, fInv_stepW h.fP _ a, h.fT⟩
        · rw [eP]
          refine .skip _ (Or.inr ⟨(a, β ++ [Common.blockTo s (LeanPcs.state320Equiv x)]), ?_, rfl, ht⟩)
            (h.edges.mono fun e he ↦ he.of_chains fun c hc' ↦ ?_)
          · rw [eP]; exact List.mem_cons_self
          · rw [eP]; exact List.mem_cons_of_mem _ hc'
        · rw [eP]
          exact .skip _ ht h.chains
        · intro m hm'
          show cacheStep P (.forward _) a (.inl m) = T.cache (.inl m)
          rcases cacheStep_inl P (LeanPcs.state320Equiv x) a m with h1 | ⟨s', β', hc', hpad⟩
          · rw [h1]; exact h.hcache m hm'
          · rw [hcP, Option.some.injEq, Prod.mk.injEq] at hc'
            obtain ⟨rfl, rfl⟩ := hc'
            exact absurd (hpad ▸ ht) hm'
    · rw [stepW_of_forwardLookup hlP]
      exact h
  | inverse y =>
    show Inv proofs (stepW P (.inverse (LeanPcs.state320Equiv y)) a) T
    rcases hlP : Common.inverseLookup P.sim.edges (LeanPcs.state320Equiv y) with _ | x
    · simp [memFromProof, hlP] at hm
    · rw [stepW_of_inverseLookup hlP]
      exact h

/-- **A simulated proof, made in the state alone**, keeps the relation, the proof added to the list. -/
theorem inv_proof {proofs : List (MemWorld × MemWorld)} {P T P' : MemWorld} (h : Inv proofs P T) (he : Ext P P') :
    Inv (proofs ++ [(P, P')]) P' T := by
  obtain ⟨⟨N, hN⟩, ⟨M, hM⟩, hF⟩ := he
  have hsub : ∀ p ∈ proofs, p ∈ proofs ++ [(P, P')] := fun p hp ↦ List.mem_append_left _ hp
  have hnew : (P, P') ∈ proofs ++ [(P, P')] := List.mem_append_right _ (List.mem_singleton_self _)
  have hAE : addedEdges P P' = N := by
    rw [addedEdges, hN, List.length_append, Nat.add_sub_cancel]
    exact List.take_left' rfl
  have hAC : addedChains P P' = M := by
    rw [addedChains, hM, List.length_append, Nat.add_sub_cancel]
    exact List.take_left' rfl
  refine ⟨?_, ?_, ?_, hF h.fP, h.fT⟩
  · rw [hN]
    refine PubSub.skips (h.edges.mono fun e he ↦ ?_) N fun e he ↦ Or.inl ⟨(P, P'), hnew, by rw [hAE]; exact he⟩
    rcases he with ⟨p, hp, he⟩ | ⟨c, hc, hce, ht⟩
    · exact Or.inl ⟨p, hsub p hp, he⟩
    · exact Or.inr ⟨c, by rw [hM]; exact List.mem_append_right _ hc, hce, ht.mono hsub⟩
  · rw [hM]
    exact PubSub.skips (h.chains.mono fun c hc ↦ Tainted.mono hsub hc) M fun c hc ↦
      ⟨(P, P'), hnew, taintedBy_of_added (by rw [hAC]; exact hc)⟩
  · intro m hm
    have h1 : ¬ Tainted proofs (Common.padding320.pad m) := fun ht ↦ hm (ht.mono hsub)
    rw [← h.hcache m h1]
    by_contra hne
    exact hm ⟨(P, P'), hnew, taintedBy_of_changed hne⟩

end Membership.Se

/-- info: 'Membership.Se.agree_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.agree_of_inv

/-- info: 'Membership.Se.inv_forwarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.inv_forwarded

/-- info: 'Membership.Se.inv_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.inv_private

/-- info: 'Membership.Se.inv_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.inv_proof

end
