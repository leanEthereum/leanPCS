-- New here: a call answered by membership's simulator, as a draw then the bookkeeping of its answer.
module

public import Membership.Zk.Compose.End.Sim
public import PcsUse.Couple

/-!
# A call answered by membership's simulator

Membership's simulator answers a call of `π` or `π⁻¹` by the indifferentiability simulator over the two lazily
sampled random oracles (`memSimulator`). Its answer is drawn as the simulator's step draws it (`drawW`: an edge's
answer, the random oracle `H`'s digest completed by fresh bits, `F`'s answer, or a fresh state), and its new state is
a function of the answer (`stepW`: the simulator's bookkeeping `Common.replayStep`, and the answer cached):

* **`run_askL_perm`**, **`answer_eq`**: a call is `drawW`, then `stepW`;
* **`drawW_congr`**: two states draw alike when their lookups for the call agree (`Agree`);
* **`fDom_stepW`**: `F` stays queried at inputs with an edge only (`Common.FDom`).
-/

@[expose] public section

set_option warningAsError false -- WIP

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose

/-- **A call of `π`, `π⁻¹` on the simulator's lanes.** -/
def toLanes : Rpm.PermutationQuery → Common.PermutationQuery Common.KState320
  | .forward x => .forward (LeanPcs.state320Equiv x)
  | .inverse y => .inverse (LeanPcs.state320Equiv y)

/-- **The answer to a call, on lanes, drawn as the simulator's step draws it.** -/
noncomputable def drawW (w : MemWorld) : Common.PermutationQuery Common.KState320 → ProbComp Common.KState320
  | .forward x => Prod.fst <$> Common.fwdStep2 Common.padding320 x (w.sim, w.cache)
  | .inverse y => Prod.fst <$> Common.invStep2 y (w.sim, w.cache)

/-- `F`'s answer `a` at `x` cached, unless it was. -/
def fCache (c : RomCache) (x a : Common.KState320) : RomCache :=
  match c (.inr x) with
  | some _ => c
  | none => c.cacheQuery (.inr x) a

/-- **The cache after a call answered `a`**: a new call `π x` caches `H`'s digest at the message its path pads, or
`F`'s answer at `x`, unless cached already. -/
def cacheStep (w : MemWorld) : Common.PermutationQuery Common.KState320 → Common.KState320 → RomCache
  | .forward x, a =>
    match Common.forwardLookup w.sim.edges x with
    | some _ => w.cache
    | none =>
      match Common.chainOf w.sim.chains x with
      | some (s, β) =>
        match Common.padding320.unpad (β ++ [Common.blockTo s x]) with
        | some m =>
          match w.cache (.inl m) with
          | some _ => w.cache
          | none => w.cache.cacheQuery (.inl m) a.1.1
        | none => fCache w.cache x a
      | none => fCache w.cache x a
  | .inverse _, _ => w.cache

/-- **The simulator's state after a call answered `a`**: its bookkeeping replayed, the answer cached. -/
def stepW (w : MemWorld) (q : Common.PermutationQuery Common.KState320) (a : Common.KState320) : MemWorld :=
  ⟨Common.replayStep w.sim (q, a), cacheStep w q a⟩

/-- **A call of `π`, `π⁻¹` in the simulator's world** is its answer drawn, then the state stepped. -/
theorem run_askL_perm (w : MemWorld) (q : Rpm.PermutationQuery) :
    w.run (askL (.permutation q)) =
      (fun a ↦ (LeanPcs.state320Equiv.symm a, stepW w (toLanes q) a)) <$> drawW w (toLanes q) := by
  sorry

/-- **Membership's simulator answers a call** by `drawW`, then `stepW`. -/
theorem answer_eq (fake : Spec.Membership.Statement → OracleComp LSpec (Option Spec.Membership.Proof))
    (w : MemWorld) (q : Rpm.PermutationQuery) :
    (memSimulator fake).answer w q =
      (fun a ↦ (LeanPcs.state320Equiv.symm a, stepW w (toLanes q) a)) <$>
        Rpm.Coins.ofProbComp (drawW w (toLanes q)) := by
  show Rpm.Coins.ofProbComp (w.run (askL (.permutation q))) = _
  rw [run_askL_perm, PcsUse.ofProbComp_map]

/-- **Two states' lookups for a call agree**: the edge answering it; for a new call `π x`, the rooted state of its
capacity, `F` at `x`, and `H` at the message its path pads. -/
def Agree (P T : MemWorld) : Common.PermutationQuery Common.KState320 → Prop
  | .forward x =>
    Common.forwardLookup P.sim.edges x = Common.forwardLookup T.sim.edges x ∧
      (Common.forwardLookup P.sim.edges x = none →
        Common.chainOf P.sim.chains x = Common.chainOf T.sim.chains x ∧ P.cache (.inr x) = T.cache (.inr x) ∧
          ∀ s β m, Common.chainOf P.sim.chains x = some (s, β) →
            Common.padding320.unpad (β ++ [Common.blockTo s x]) = some m → P.cache (.inl m) = T.cache (.inl m))
  | .inverse y => Common.inverseLookup P.sim.edges y = Common.inverseLookup T.sim.edges y

/-- **States whose lookups agree draw alike.** -/
theorem drawW_congr {P T : MemWorld} {q : Common.PermutationQuery Common.KState320} (h : Agree P T q) :
    drawW P q = drawW T q := by
  sorry

/-- **`F` queried at inputs with an edge only**, in a state of the simulator. -/
def FInv (w : MemWorld) : Prop := Common.FDom w.sim w.cache

theorem fInv_start : FInv MemWorld.start := by
  sorry

/-- **A step keeps `F` queried at inputs with an edge only.** -/
theorem fInv_stepW {w : MemWorld} (h : FInv w) (q : Common.PermutationQuery Common.KState320)
    (a : Common.KState320) : FInv (stepW w q a) := by
  sorry

/-- A call answered by an edge leaves the state as it is. -/
theorem stepW_of_forwardLookup {w : MemWorld} {x y : Common.KState320}
    (h : Common.forwardLookup w.sim.edges x = some y) (a : Common.KState320) : stepW w (.forward x) a = w := by
  sorry

theorem stepW_of_inverseLookup {w : MemWorld} {x y : Common.KState320}
    (h : Common.inverseLookup w.sim.edges y = some x) (a : Common.KState320) : stepW w (.inverse y) a = w := by
  sorry

/-- An answer drawn for a call answered by an edge is the edge's. -/
theorem drawW_of_forwardLookup {w : MemWorld} {x y : Common.KState320}
    (h : Common.forwardLookup w.sim.edges x = some y) : drawW w (.forward x) = pure y := by
  sorry

end Membership.Se

end
