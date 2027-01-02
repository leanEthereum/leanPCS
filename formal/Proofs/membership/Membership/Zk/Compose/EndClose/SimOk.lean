-- New here: the indifferentiability simulator's bookkeeping holds on every run of the game.
module

public import Membership.Zk.Compose.EndClose.Verifier

/-!
# The simulator's bookkeeping

Every state the game reaches from the first one keeps the indifferentiability simulator's paths apart (`SimOk`): a
path roots one state, a nonempty rooted path extends a rooted one by a block whose absorption is an edge, and every
point of `F` the cache answers is an edge (`simOk_init`, `simOk_of_mem_support_runS`). So the simulator asks `H` or
`F` at distinct points for distinct inputs (`simKey_injective`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open OracleComp OracleSpec
open scoped ENNReal

/-- **The simulator's paths**: a path roots one state; a nonempty rooted path extends a rooted one by a block whose
absorption is an edge. -/
structure ChainsOk (s : RomSim) : Prop where
  root : (Common.KState320.zero, []) ∈ s.chains
  paths : ∀ p ∈ s.chains, ∀ q ∈ s.chains, p.2 = q.2 → p.1 = q.1
  edge : ∀ p ∈ s.chains, p.2 ≠ [] → ∃ q ∈ s.chains, ∃ B, p.2 = q.2 ++ [B] ∧
    Common.forwardLookup s.edges (Common.absorb q.1 B) ≠ none

/-- **The simulator's bookkeeping**: its paths (`ChainsOk`), and every point of `F` the cache answers is an edge. -/
structure SimOk (s : RomSim) (c : RomCache) : Prop extends ChainsOk s where
  inr : ∀ x, c (.inr x) ≠ none → Common.forwardLookup s.edges x ≠ none

/-- An event that implies another on the support is at most as likely. -/
theorem prEvent_le_of_support {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x ∈ support mx, p x → q x) : Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x] := by
  classical
  have h0 : Pr{let x ← mx}[p x ∧ ¬q x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support mx (fun x ↦ p x ∧ ¬q x) fun x hx hpq ↦ hpq.2 (h x hx hpq.1)
  calc Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x ∨ (p x ∧ ¬q x)] := prEvent_mono _ _ _ fun x hx ↦ by tauto
    _ ≤ Pr{let x ← mx}[q x] + Pr{let x ← mx}[p x ∧ ¬q x] := prEvent_or_le _ _ _
    _ = Pr{let x ← mx}[q x] := by rw [h0, add_zero]

/-- The chain `chainOf` finds is rooted, at the input's capacity. -/
theorem chainOf_mem {chains : List (Common.KState320 × List Common.KBlock320)} {x r : Common.KState320}
    {β : List Common.KBlock320} (h : Common.chainOf chains x = some (r, β)) : (r, β) ∈ chains ∧ r.2 = x.2 := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2⟩

/-- An edge more keeps every forward call answered. -/
theorem forwardLookup_cons_ne_none {edges : Common.PermutationEdges Common.KState320} {x y z : Common.KState320}
    (h : Common.forwardLookup edges z ≠ none) : Common.forwardLookup ((x, y) :: edges) z ≠ none := by
  by_cases e : x = z
  · subst e
    rw [forwardLookup_cons_self]
    simp
  · rwa [forwardLookup_cons_of_ne e]

/-- An answered input is an edge. -/
theorem mem_of_lookup : ∀ (edges : Common.PermutationEdges Common.KState320) (x y : Common.KState320),
    Common.forwardLookup edges x = some y → (x, y) ∈ edges
  | [], _, _, h => by simp [Common.forwardLookup] at h
  | (a, b) :: edges, x, y, h => by
    by_cases e : a = x
    · subst e
      rw [forwardLookup_cons_self] at h
      cases h
      exact List.mem_cons_self
    · rw [forwardLookup_cons_of_ne e] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup edges x y h)

/-- The first states keep the bookkeeping. -/
theorem simOk_init : SimOk (Common.SimState.init Common.KState320.zero) ∅ where
  root := List.mem_singleton_self _
  paths p hp q hq _ := by
    simp only [Common.SimState.init, List.mem_singleton] at hp hq
    rw [hp, hq]
  edge p hp hne := by
    simp only [Common.SimState.init, List.mem_singleton] at hp
    exact absurd (by rw [hp]) hne
  inr _ h := (h rfl).elim

/-- **A new edge, no new rooted state**, for the paths. -/
theorem ChainsOk.unrooted {s : RomSim} (h : ChainsOk s) {x y : Common.KState320} :
    ChainsOk ⟨(x, y) :: s.edges, s.chains⟩ where
  root := h.root
  paths := h.paths
  edge p hp hne := by
    obtain ⟨q, hq, B, e, hl⟩ := h.edge p hp hne
    exact ⟨q, hq, B, e, forwardLookup_cons_ne_none hl⟩

/-- **A new edge, no new rooted state**, the cache changed at most at `F`'s point of the input. -/
theorem SimOk.unrooted {s : RomSim} {c c' : RomCache} (h : SimOk s c) {x y : Common.KState320}
    (hk : ∀ z, z ≠ x → c' (.inr z) = c (.inr z)) : SimOk ⟨(x, y) :: s.edges, s.chains⟩ c' where
  toChainsOk := h.toChainsOk.unrooted
  inr z hz := by
    by_cases e : z = x
    · subst e
      rw [forwardLookup_cons_self]
      simp
    · rw [hk z e] at hz
      exact forwardLookup_cons_ne_none (h.inr z hz)

/-- **A new edge from a rooted input, rooted in turn**, for the paths. -/
theorem ChainsOk.rooted {s : RomSim} (h : ChainsOk s) {x y r : Common.KState320}
    {β : List Common.KBlock320} (hx : Common.forwardLookup s.edges x = none)
    (hch : Common.chainOf s.chains x = some (r, β)) :
    ChainsOk ⟨(x, y) :: s.edges, (y, β ++ [Common.blockTo r x]) :: s.chains⟩ := by
  obtain ⟨hrβ, hrx⟩ := chainOf_mem hch
  have hnew : ∀ q ∈ s.chains, q.2 ≠ β ++ [Common.blockTo r x] := by
    intro q hq e
    obtain ⟨q', hq', B, e', hl⟩ := h.edge q hq (by rw [e]; simp)
    rw [e] at e'
    obtain ⟨h1, h2⟩ := List.append_inj' e' rfl
    have hB : Common.blockTo r x = B := by simpa using h2
    have hr : q'.1 = r := h.paths q' hq' (r, β) hrβ h1.symm
    rw [← hB, hr, Common.absorb_blockTo hrx] at hl
    exact hl hx
  refine ⟨List.mem_cons_of_mem _ h.root, ?_, ?_⟩
  · intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact absurd e.symm (hnew q hq)
    · exact absurd e (hnew p hp)
    · exact h.paths p hp q hq e
  · intro p hp hne
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨(r, β), List.mem_cons_of_mem _ hrβ, Common.blockTo r x, rfl, ?_⟩
      show Common.forwardLookup ((x, y) :: s.edges) (Common.absorb r (Common.blockTo r x)) ≠ none
      rw [Common.absorb_blockTo hrx, forwardLookup_cons_self]
      simp
    · obtain ⟨q, hq, B, e, hl⟩ := h.edge p hp hne
      exact ⟨q, List.mem_cons_of_mem _ hq, B, e, forwardLookup_cons_ne_none hl⟩

/-- **A new edge from a rooted input, rooted in turn**, the cache changed at most at `F`'s point of the input. -/
theorem SimOk.rooted {s : RomSim} {c c' : RomCache} (h : SimOk s c) {x y r : Common.KState320}
    {β : List Common.KBlock320} (hx : Common.forwardLookup s.edges x = none)
    (hch : Common.chainOf s.chains x = some (r, β)) (hk : ∀ z, z ≠ x → c' (.inr z) = c (.inr z)) :
    SimOk ⟨(x, y) :: s.edges, (y, β ++ [Common.blockTo r x]) :: s.chains⟩ c' where
  toChainsOk := h.toChainsOk.rooted hx hch
  inr z hz := by
    by_cases e : z = x
    · subst e
      show Common.forwardLookup ((z, y) :: s.edges) z ≠ none
      rw [forwardLookup_cons_self]
      simp
    · rw [hk z e] at hz
      exact forwardLookup_cons_ne_none (h.inr z hz)

/-- **A step of the simulator keeps the bookkeeping.** -/
theorem SimOk.simStep {s : RomSim} {c : RomCache} (h : SimOk s c) (q : Common.PermutationQuery Common.KState320)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) : SimOk w.1.2 w.2 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact h.unrooted fun _ _ ↦ rfl
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact h
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact h.unrooted fun z hz ↦ (Common.roStep_support _ c hv).2.2 _ (by simpa using hz)
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          exact h.rooted hx hch fun z hz ↦ (Common.roStep_support _ c hv).2.2 _ (by simpa using hz)
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, ec, -, rfl⟩ := hw
          exact h.rooted hx hch fun z _ ↦ (Common.roStep_support _ c hv).2.2 _ (by simp)
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact h

/-- **A step of the simulator keeps its paths**, whatever the cache. -/
theorem ChainsOk.simStep {s : RomSim} {c : RomCache} (h : ChainsOk s) (q : Common.PermutationQuery Common.KState320)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) : ChainsOk w.1.2 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact h.unrooted
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact h
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, rfl⟩ := hw
        exact h.unrooted
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, rfl⟩ := hw
          exact h.rooted hx hch
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, ec, -, rfl⟩ := hw
          exact h.rooted hx hch
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact h

/-- **A call of the game keeps the bookkeeping.** -/
theorem SimOk.query {s : RomSim} {c : RomCache} (h : SimOk s c) (t : LSpec.Domain) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), SimOk w.1.2 w.2 := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact h
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨h.toChainsOk, fun z hz ↦
      h.inr z (by rwa [(Common.roStep_support _ c hv).2.2 _ (by simp)] at hz)⟩
  · rw [runS_permQuery] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact h.simStep _ hv
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨h.toChainsOk, fun z hz ↦
      h.inr z (by rwa [QueryCache.cacheQuery_of_ne c _ (by simp)] at hz)⟩
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact h

/-- **Every run keeps the bookkeeping.** -/
theorem simOk_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) :
    ∀ {s : RomSim} {c : RomCache}, SimOk s c → ∀ w ∈ support (runS X s c), SimOk w.1.2 w.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s c h w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact h
  | query_bind t k ih =>
    intro s c h w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    exact ih v.1.1 (h.query t v hv) w hw

/-! ## Distinct inputs, distinct points -/

/-- The point the simulator asks at: `F` at the input, or `H` at the message its rooted path pads. -/
theorem simKey_cases (s : RomSim) (x : Common.KState320) :
    simKey s x = .inr x ∨ ∃ r β m, Common.chainOf s.chains x = some (r, β) ∧
      Common.padding320.unpad (β ++ [Common.blockTo r x]) = some m ∧ simKey s x = .inl m := by
  rcases hc : Common.chainOf s.chains x with _ | ⟨r, β⟩
  · exact Or.inl (by simp only [simKey, hc])
  · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
    · exact Or.inl (by simp only [simKey, hc, hm])
    · exact Or.inr ⟨r, β, m, rfl, hm, by simp only [simKey, hc, hm]⟩

/-- **The simulator asks at distinct points for distinct inputs**, whatever their capacities. -/
theorem simKey_injective {s : RomSim} {c : RomCache} (h : SimOk s c) {x x' : Common.KState320}
    (e : simKey s x = simKey s x') : x = x' := by
  rcases simKey_cases s x with hx | ⟨r, β, m, hc, hm, hx⟩ <;>
    rcases simKey_cases s x' with hx' | ⟨r', β', m', hc', hm', hx'⟩ <;> rw [hx, hx'] at e
  · exact Sum.inr.inj e
  · cases e
  · cases e
  · obtain rfl := Sum.inl.inj e
    have e1 := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm).symm.trans
      ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm')
    obtain ⟨hβ, hB⟩ := List.append_inj' e1 rfl
    have hB' : Common.blockTo r x = Common.blockTo r' x' := by simpa using hB
    obtain ⟨hrm, hrx⟩ := chainOf_mem hc
    obtain ⟨hrm', hrx'⟩ := chainOf_mem hc'
    obtain rfl : r = r' := h.paths _ hrm _ hrm' hβ
    have e2 : x.1 = x'.1 := by
      have := congrArg (Common.rxor r.1) hB'
      simpa only [Common.blockTo, Common.rxor_cancel] using this
    exact Prod.ext e2 (hrx.symm.trans hrx')

end LeanPcs.Zk.Masked

end
