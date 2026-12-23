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

set_option warningAsError false -- WIP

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
  sorry

/-- No match in the full list, none in the list without private entries. -/
theorem PubSub.find?_none {α : Type} {priv : α → Prop} {l₁ l₂ : List α} (hp : PubSub priv l₁ l₂) (p : α → Bool)
    (h : l₂.find? p = none) : l₁.find? p = none := by
  sorry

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
theorem inv_nil {T : MemWorld} (h : FInv T) : Inv [] T T := by
  sorry

/-- **A call from no proof has the same lookups in the state and its public part.** -/
theorem agree_of_inv {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : ¬ FromProofs proofs P q) : Agree P T (toLanes q) := by
  sorry

/-- **A call from no proof, answered alike in both states**, keeps the relation. -/
theorem inv_forwarded {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : ¬ FromProofs proofs P q) (a : Common.KState320) :
    Inv proofs (stepW P (toLanes q) a) (stepW T (toLanes q) a) := by
  sorry

/-- **A call from a proof, answered in the state alone**, keeps the relation. -/
theorem inv_private {proofs : List (MemWorld × MemWorld)} {P T : MemWorld} (h : Inv proofs P T)
    {q : Rpm.PermutationQuery} (hq : FromProofs proofs P q) (a : Common.KState320) :
    Inv proofs (stepW P (toLanes q) a) T := by
  sorry

/-- **A simulated proof, made in the state alone**, keeps the relation, the proof added to the list. -/
theorem inv_proof {proofs : List (MemWorld × MemWorld)} {P T P' : MemWorld} (h : Inv proofs P T) (he : Ext P P') :
    Inv (proofs ++ [(P, P')]) P' T := by
  sorry

end Membership.Se

end
