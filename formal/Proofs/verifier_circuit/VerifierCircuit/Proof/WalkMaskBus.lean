module

public import Spec.Verifier.Bus
public import Spec.Verifier.RingSwitch
import Common.FieldLaws

/-! # The stock bus and ring switch at the largest size of a box

The table sumcheck of a box runs the largest round count with the inactive rounds first, so the class's point is
the prefix of the reversed challenges. Past it the circuit's factor is the masked challenge plus the inactive mask,
`0 + 1`, so the class's table weights are the weights at the point continued by ones (`tableWeights_extended`). The bus
GKR walks one step of one layer when the depth is odd, then steps of two layers (`gkrLayers_schedule`). The ring weight
ignores coordinates that are zero in both points (`ringWeight_zeros`), so the rearranged opening point of a box gives
the class's weight (`ringWeight_rearranged`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (GkrState gkrLayers gkrStep ringWeight tableWeights)
open LeanVM.Protocol.Compile (VerifierProgram)

private def tableStep (heights : List Nat) (equality : List E) (weights : List E) (entry : E × Nat) : List E :=
  List.zipWith (fun weight height ↦ weight * if entry.2 < height then 1 + equality.getD entry.2 0 + entry.1
    else entry.1) weights heights

private theorem tableWeights_fold (heights : List Nat) (equality point : List E) :
    tableWeights heights equality point = point.zipIdx.foldl (tableStep heights equality) (heights.map fun _ ↦ 1) :=
  rfl

private theorem getD_zeros (values : List E) (m k : Nat) :
    (values ++ List.replicate m 0).getD k 0 = values.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases inside : k < values.length
  · rw [List.getElem?_append_left inside]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, List.getElem?_eq_none (by omega)]
    split <;> rfl

private theorem tableStep_one (heights : List Nat) (equality weights : List E) (k : Nat)
    (above : ∀ h ∈ heights, h ≤ k) (length : weights.length = heights.length) :
    tableStep heights equality weights (1, k) = weights := by
  induction heights generalizing weights with
  | nil => simp [List.eq_nil_of_length_eq_zero length, tableStep]
  | cons h heights ih =>
    cases weights with
    | nil => simp at length
    | cons w weights =>
      have below : ¬k < h := by have := above h List.mem_cons_self; omega
      have rest := ih weights (fun h' hm => above h' (List.mem_cons_of_mem _ hm)) (by simpa using length)
      simp only [tableStep] at rest ⊢
      simp only [List.zipWith_cons_cons, below, ite_false, mul_one, rest]

private theorem tableStep_length (heights : List Nat) (equality : List E) (entries : List (E × Nat))
    (weights : List E) (length : weights.length = heights.length) :
    (entries.foldl (tableStep heights equality) weights).length = heights.length := by
  induction entries generalizing weights with
  | nil => exact length
  | cons entry entries ih => exact ih _ (by simp [tableStep, length])

private theorem tableStep_ones (heights : List Nat) (equality weights : List E) (n k : Nat)
    (above : ∀ h ∈ heights, h ≤ k) (length : weights.length = heights.length) :
    ((List.replicate n 1).zipIdx k).foldl (tableStep heights equality) weights = weights := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.zipIdx_cons, List.foldl_cons, tableStep_one _ _ _ _ above length]
    exact ih (k + 1) fun h hm => Nat.le_succ_of_le (above h hm)

/-- The table weights at the point continued by ones, against the equality point continued by zeros, are the
class's weights when no table is taller than the point. -/
theorem tableWeights_extended (heights : List Nat) (equality point : List E) (m n : Nat)
    (tall : ∀ h ∈ heights, h ≤ point.length) :
    tableWeights heights (equality ++ List.replicate m 0) (point ++ List.replicate n 1) =
      tableWeights heights equality point := by
  rw [tableWeights_fold, tableWeights_fold, List.zipIdx_append, List.foldl_append]
  have same : tableStep heights (equality ++ List.replicate m 0) = tableStep heights equality := by
    funext weights entry
    simp only [tableStep, getD_zeros]
  rw [same]
  exact tableStep_ones _ _ _ _ _ (by simpa using tall)
    (tableStep_length heights equality point.zipIdx _ (by simp))

/-- The steps of the bus GKR walk down `depth` layers. A step of one layer comes first when the depth is odd, then
steps of two layers. -/
def gkrSchedule (depth : Nat) : List Nat :=
  (if depth % 2 = 1 then [1] else []) ++ List.replicate (depth / 2) 2

private theorem gkrLayers_even (n : Nat) (s : GkrState) :
    gkrLayers (2 * n) s = (List.replicate n 2).foldlM (fun s step ↦ gkrStep step s) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, gkrLayers, ite_eq_right (by omega), List.replicate_succ,
      List.foldlM_cons]
    simp only [ih]

/-- The bus GKR walk is its schedule of steps. -/
theorem gkrLayers_schedule (depth : Nat) (s : GkrState) :
    gkrLayers depth s = (gkrSchedule depth).foldlM (fun s step ↦ gkrStep step s) s := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, depth = 2 * n ∨ depth = 2 * n + 1 := ⟨depth / 2, by omega⟩
  · rw [gkrLayers_even, gkrSchedule, ite_eq_right (by omega), List.nil_append, show 2 * n / 2 = n by omega]
  · rw [gkrSchedule, ite_eq_left (by omega), List.singleton_append, List.foldlM_cons, show (2 * n + 1) / 2 = n by omega]
    cases n with
    | zero => rfl
    | succ n =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, gkrLayers, ite_eq_left (by omega)]
      simp only [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, gkrLayers_even]

private theorem zip_zeros (a b a' b' : List E) (n : Nat) (length : a.length = b.length) (c : E) :
    ((a ++ List.replicate n 0 ++ a').zip (b ++ List.replicate n 0 ++ b')).foldl
      (fun product (value, challenge) ↦ product * (1 + value + challenge)) c =
    ((a ++ a').zip (b ++ b')).foldl (fun product (value, challenge) ↦ product * (1 + value + challenge)) c := by
  rw [List.zip_append (by simp [length]), List.zip_append length, List.zip_append length, List.foldl_append,
    List.foldl_append, List.foldl_append, List.zip_replicate']
  congr 1
  generalize List.foldl _ c (a.zip b) = d
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem squares_zeros (a a' : List E) (n : Nat) :
    (a ++ List.replicate n 0 ++ a').map (fun value ↦ value * value) =
      a.map (fun value ↦ value * value) ++ List.replicate n 0 ++ a'.map (fun value ↦ value * value) := by
  simp [List.map_replicate]

/-- Coordinates zero in both points of the ring weight give the factor `1 + 0 + 0 = 1` in each term, and squares keep
them zero. -/
theorem ringWeight_zeros (r point r' point' coefficients : List E) (n : Nat) (length : r.length = point.length) :
    ringWeight (r ++ List.replicate n 0 ++ r') (point ++ List.replicate n 0 ++ point') coefficients =
      ringWeight (r ++ r') (point ++ point') coefficients := by
  unfold ringWeight
  suffices ∀ (total : E) (r r' : List E), r.length = point.length →
      (coefficients.foldl (fun (acc : E × List E) c ↦
        ((acc.1 + (acc.2.zip (point ++ List.replicate n 0 ++ point')).foldl
          (fun product (value, challenge) ↦ product * (1 + value + challenge)) c), acc.2.map fun value ↦ value * value))
        (total, r ++ List.replicate n 0 ++ r')).1 =
      (coefficients.foldl (fun (acc : E × List E) c ↦
        ((acc.1 + (acc.2.zip (point ++ point')).foldl
          (fun product (value, challenge) ↦ product * (1 + value + challenge)) c), acc.2.map fun value ↦ value * value))
        (total, r ++ r')).1 from this 0 r r' length
  induction coefficients with
  | nil => intro total r r' _; rfl
  | cons c coefficients ih =>
    intro total r r' length
    simp only [List.foldl_cons]
    rw [zip_zeros _ _ _ _ _ length, squares_zeros, ih _ _ _ (by simp [length])]
    simp

/-- The ring weight at the rearranged point of a box. The opening point `step ++ slot` with `n` zeros between, and
the stack point's first `step.length` coordinates, `n` zeros and its next `k` coordinates, give the class's weight at
the stack point's first `step.length + k` coordinates. -/
theorem ringWeight_rearranged (step slot x coefficients : List E) (n k : Nat) (fits : step.length ≤ x.length) :
    ringWeight (step ++ List.replicate n 0 ++ slot)
        (x.take step.length ++ List.replicate n 0 ++ (x.drop step.length).take k) coefficients =
      ringWeight (step ++ slot) (x.take (step.length + k)) coefficients := by
  rw [ringWeight_zeros _ _ _ _ _ _ (by simp; omega), List.take_add]

end VerifierCircuit.Proof
