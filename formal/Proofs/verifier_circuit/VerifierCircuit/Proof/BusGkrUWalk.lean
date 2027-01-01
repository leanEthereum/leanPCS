module

public import VerifierCircuit.Proof.BusGkrURead
public import Spec.VerifierCircuit.Universal.Bus

/-! # The bus GKR of a range as a root and a loop of slots

The universal GKR reads its roots, runs the root layer (`rootWalk`) and then the slots (`slotsWalk`), and cuts its point
to the largest depth of the range (`gkrU_grouped`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (GkrSlots)

/-- A GKR state of `n` values and `m` point coordinates, each bounded. -/
abbrev GkrStateBound (n m : Nat) (p : List Val × List Val) (b : Builder) : Prop :=
  (p.1.length = n ∧ ∀ x ∈ p.1, ValBound x b) ∧ (p.2.length = m ∧ ∀ x ∈ p.2, ValBound x b)

/-- The cells of a GKR state, read. -/
abbrev readGkrState (w : Word → UInt64) (p : List Val × List Val) : List E × List E :=
  (p.1.map (eval w), p.2.map (eval w))

/-- A GKR state with two zero coordinates appended is bounded. -/
theorem GkrStateBound.zeros {n m : Nat} {p : List Val × List Val} {b : Builder} (h : GkrStateBound n m p b) :
    GkrStateBound n (m + 2) (p.1, p.2 ++ [.constant 0, .constant 0]) b :=
  ⟨h.1, by simp [h.2.1], fun x mem => (List.mem_append.mp mem).elim (h.2.2 x) fun mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact constant_bound 0 b⟩

/-- The rounds of a layer after the root are bounded where the selector of the last round and the point are. -/
theorem layerRounds_bound {b : Builder} {even last : Val} {init : List Val} (he : ValBound even b)
    (hp : ∀ x ∈ init ++ [last], ValBound x b) :
    ∀ r ∈ init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)],
      ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b := by
  intro r mem
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
  rcases mem with ⟨p, mem, rfl⟩ | rfl
  · exact ⟨constant_bound 1 b, fun x hx => by cases hx; exact hp p (by simp [mem])⟩
  · exact ⟨he, fun x hx => by cases hx; exact hp _ (by simp)⟩

/-- The children of a step of three trees, the tree reads written out. -/
theorem children_trees (a b c claim combiner : Val) (step : Nat) :
    Universal.children [a, b, c] claim combiner step = (do
      let x ← paddedTree a (2 ^ step)
      let y ← paddedTree b (2 ^ step)
      let z ← paddedTree c (2 ^ step)
      let products ← liftM ([x, y, z].mapM product)
      claim.assertEq (← polyEval products combiner)
      let y' ← Transcript.samples step
      let values ← liftM ([x, y, z].mapM (multilinearEval · y'))
      return (values, y' ++ List.replicate (2 - step) (.constant 0))) := by
  change ([a, b, c].mapM (paddedTree · (2 ^ step)) >>= _) = _
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]

private theorem forIn_yield {α β : Type} (f : α → β → Walk β) :
    ∀ (xs : List α) (init : β),
      forIn xs init (fun a b => f a b >>= fun x => pure (ForInStep.yield x)) = xs.foldlM (fun b a => f a b) init
  | [], _ => rfl
  | x :: xs, init => by
    simp only [List.forIn_cons, List.foldlM_cons, bind_assoc, pure_bind]
    exact congrArg _ (funext fun b => forIn_yield f xs b)

theorem KeepsUnits.children (values : List Val) (claim combiner : Val) (step : Nat) :
    KeepsUnits (Universal.children values claim combiner step) :=
  (KeepsUnits.mapM (fun _ => KeepsUnits.paddedTree _ _) (values)).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.samples _).bind fun _ =>
      (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

/-- The root layer of the universal GKR is its combiner, then the unit of one variable and the unit of two. -/
def rootWalk (even : Val) (values : List Val) : Walk (List Val × List Val) := do
  let combiner ← Transcript.sample
  let claim ← liftM (polyEval values combiner)
  let odd ← liftM ((Val.constant 1).add even)
  let root ← Transcript.switched odd (values, [.constant 0, .constant 0]) (Universal.children values claim combiner 1)
  Transcript.switched even root (Universal.children values claim combiner 2)

/-- The slots after the root. -/
def slotsWalk (even : Val) (actives : List Val) (p : List Val × List Val) : Walk (List Val × List Val) :=
  actives.foldlM (fun p a => Transcript.switched a (p.1, p.2 ++ [.constant 0, .constant 0])
    (Universal.layer even p.1 p.2)) p

theorem gkrU_grouped (slots : GkrSlots) : Universal.verifyGkrGrandProducts slots = (do
    let shared ← Transcript.nextScalar
    let count ← Transcript.nextScalar
    let root ← rootWalk slots.even [shared, shared, count]
    let final ← slotsWalk slots.even slots.active root
    pure (count, final.2.take slots.depth, final.1)) := by
  unfold Universal.verifyGkrGrandProducts rootWalk slotsWalk
  simp only [bind_assoc, ← forIn_yield]

end VerifierCircuit.Proof
