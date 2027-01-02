module

public import VerifierCircuit.Proof.BusTablePhase
public import VerifierCircuit.Proof.WalkFoldAllocation

/-! # Builder invariants for replaying the Keccak reduction

The arithmetic steps suffice for the row, slice and layer calculations. Allocation supplies them here.
The finisher supplies them in `FinishReplayPrimitives`. -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A builder invariant preserved by the arithmetic of a Keccak layer. -/
class KeccakSteps (I : Builder → Prop) : Prop where
  allocated {s} : I s → Allocated s
  add {s : Builder} (hs : I s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReplayFor I s (a.add b) ValBound
  mul {s : Builder} (hs : I s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReplayFor I s (a.mul b) ValBound
  sum {s : Builder} (hs : I s) (xs : List Val) (hx : ListBound xs s) :
    ReplayFor I s (sum xs) ValBound
  kernel {s : Builder} (hs : I s) (pt : List Val) (hp : ListBound pt s) :
    ReplayFor I s (eqKernel pt) ListBound
  dot {s : Builder} (hs : I s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) (len : xs.length = ys.length) : ReplayFor I s (dot xs ys) ValBound
  poly {s : Builder} (hs : I s) (xs : List Val) (hx : ListBound xs s)
    (r : Val) (hr : ValBound r s) : ReplayFor I s (polyEval xs r) ValBound
  powers {s : Builder} (hs : I s) (r : Val) (hr : ValBound r s) (n : Nat) :
    ReplayFor I s (powers r n) ListBound
  eqEval {s : Builder} (hs : I s) (xs ys : List Val) (hx : ListBound xs s) (hy : ListBound ys s)
    (len : xs.length = ys.length) : ReplayFor I s (eqEval xs ys) ValBound
  multilinear {s : Builder} (hs : I s) (xs pt : List Val)
    (hx : ListBound xs s) (hp : ListBound pt s) (hn : xs.length = 2^pt.length) :
    ReplayFor I s (multilinearEval xs pt) ValBound

instance : KeccakSteps Allocated where
  allocated := id
  add := add_replay
  mul := mul_replay
  sum := sum_replay
  kernel := eqKernel_replay
  dot := dot_replay
  poly := polyEval_replay
  powers := powers_replay
  eqEval := eqEval_replay
  multilinear := multilinearEval_replay

/-- List traversal and weight construction use just the arithmetic replay rules. -/
def KeccakSteps.rules {I : Builder → Prop} [KeccakSteps I] : ReplayRules I where
  run := ReplayFor I
  pure := ReplayFor.pure
  bind := ReplayFor.bind
  add := KeccakSteps.add
  mul := KeccakSteps.mul

/-- A second postcondition for the same run can be taken from its allocation replay. -/
theorem ReplayFor.post {I : Builder → Prop} {α : Type} {s : Builder} {f : Build α} {P Q : α → Builder → Prop}
    (h : ReplayFor I s f P) (q : Replay s f Q) : ReplayFor I s f Q := by
  obtain ⟨x,b,r,hb,e,_⟩ := h
  obtain ⟨y,c,t,_,_,hy⟩ := q
  rw [r] at t
  cases t
  exact ⟨x,b,r,hb,e,hy⟩

/-- Map a list while preserving the invariant. -/
theorem ReplayFor.listMap {I : Builder → Prop} [KeccakSteps I]
    {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : I s)
    (liftP : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ b, I b → s.values.size ≤ b.values.size → ReplayFor I b (f a) P) :
    ReplayFor I s (xs.mapM f) (fun ys c => ∀ y ∈ ys, P y c) :=
  (KeccakSteps.rules (I := I)).listMap xs hs liftP step

/-- Fold a list while preserving the invariant. -/
theorem ReplayFor.listFold {I : Builder → Prop} [KeccakSteps I]
    {α β : Type} (xs : List α) (a : β) {f : β → α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : I s) (ha : P a s)
    (step : ∀ x ∈ xs, ∀ b, I b → s.values.size ≤ b.values.size → ∀ y, P y b → ReplayFor I b (f y x) P) :
    ReplayFor I s (xs.foldlM f a) P :=
  (KeccakSteps.rules (I := I)).listFold xs a hs ha step

end VerifierCircuit.Proof
