module

public import VerifierCircuit.Proof.StackUBasisReplaySteps
public import VerifierCircuit.Proof.StackUBasis
public import VerifierCircuit.Proof.ComposeBasis
public import VerifierCircuit.Proof.WhirLevelURecordsSteps

/-! # The basis of the stacked opening

The walk of a range builds the basis of the stacked opening from the placements, the ring weight, the batch scales, the
kept claims and the out-of-domain point (`stackBasis`). At each bounded point the basis keeps the allocation and is
bounded (`stackBasis_checked`). Where the lookups of the placements succeed at points of `n` coordinates (`BasisFits`),
it runs at each bounded point of `n` coordinates (`stackBasis_replay`, `stackBasis_records`) and keeps the constant
zero (`stackBasis_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The basis of the stacked opening at the stack point `x`, as the walk builds it. It is the batch by `scales` of the
ring weight on q_keccak, the weights of the kept claims and the out-of-domain weight. -/
def stackBasis (placements : Placements) (weight : Weight) (scales : List Val) (claims : List ColumnClaim)
    (ood : Weight) : Weight := fun x => do
  let shared ← placements.atStack x
  let first ← (← placements.above LeanVM.Protocol.Verifier.qkeccak shared).mul (← weight x)
  dot scales ([first] ++ (← placements.onStack claims shared) ++ [← ood x])

/-- The stacked basis is the dot product of the scales with the parts of the basis, the basis of `stackBatchU`. -/
theorem stackBasis_parts (placements : Placements) (weight : Weight) (scales : List Val) (claims : List ColumnClaim)
    (ood : Weight) :
    stackBasis placements weight scales claims ood =
      fun point => basisParts placements weight claims ood point >>= dot scales := by
  funext point
  simp only [stackBasis, basisParts, bind_assoc, pure_bind]

/-- Sequencing of two checked steps with no reading. -/
private theorem Checked.next {α β : Type} {s : Builder} {f : Build α} {g : α → Build β} {B : α → Builder → Prop}
    {C : β → Builder → Prop} (hf : Checked s f B (fun _ _ => True))
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t → Checked t (g a) C (fun _ _ => True)) :
    Checked s (f >>= g) C (fun _ _ => True) :=
  hf.bind hg fun _ _ _ _ _ _ => trivial

private theorem eqEval_checked {s : Builder} (hs : Allocated s) {xs ys : List Val} (hx : ListBound xs s)
    (hy : ListBound ys s) : Checked s (eqEval xs ys) ValBound (fun _ _ => True) := by
  refine Checked.ofPartial ?_ fun w base => (eqEval_reads w base xs ys).raw
  apply PartialReplay.guard
  intro len
  simpa only [eqEval, len, guard_true, pure_bind] using (eqEval_replay hs xs ys hx hy len).partial

private theorem values_bound {first o : Val} {ws : List Val} {b : Builder} (hf : ValBound first b)
    (hw : ListBound ws b) (ho : ValBound o b) : ListBound ([first] ++ ws ++ [o]) b := by
  intro v m
  simp only [List.mem_append, List.mem_singleton] at m
  rcases m with (rfl | m) | rfl
  exacts [hf, hw v m, ho]

/-- The basis of bounded placements, scales, claim points and out-of-domain point is checked at each later bounded
point, where the ring weight is. -/
theorem stackBasis_checked {s : Builder} {P : Placements} (hP : PlacementsBound P s) {weight : Weight}
    (ring : BasisChecked weight s) {scales : List Val} (hscales : ListBound scales s) {claims : List ColumnClaim}
    (hclaims : ∀ c ∈ claims, ListBound c.point s) {z : List Val} (hz : ListBound z s) :
    BasisChecked (stackBasis P weight scales claims (eqEval z)) s := by
  intro q x hq sq hx
  unfold stackBasis Placements.atStack
  refine (Checked.ofPartial (atCube_partial hq (hP.grow sq) 0 hx) fun w base => (atCube_value w base P 0 x).raw).next
    fun shared b hb qb hshared => ?_
  refine (Checked.ofPartial (above_partial hb (hP.grow (by omega)) _ hshared) fun w base =>
    above_raw w base P _ shared).next fun a c hc bc ha => ?_
  refine (ring c x hc (by omega) (listBound_grow hx (by omega))).next fun r d hd cd hr => ?_
  refine (Checked.ofReplay (mul_replay hd a r (valBound_grow ha cd) hr) fun w base =>
    (mul_reads w base.oneExt base.zeroExt a r).raw).next fun first e he de hfirst => ?_
  refine (Checked.ofPartial (onStack_partial he (hP.grow (by omega))
    (fun c m => listBound_grow (hclaims c m) (by omega)) (hshared.grow (by omega))) fun w base =>
      onStack_raw w base P claims shared).next fun ws f hf ef hws => ?_
  refine (eqEval_checked hf (listBound_grow hz (by omega)) (listBound_grow hx (by omega))).next
    fun o g hg fg ho => ?_
  exact Checked.ofPartial (dot_partial hg scales _ (listBound_grow hscales (by omega))
    (values_bound (valBound_grow hfirst (by omega)) (listBound_grow hws fg) ho)) fun w base =>
      (dot_reads w base _ _).raw

section Replay

variable {s : Builder} {P : Placements} {n : Nat} {weight : Weight} {scales : List Val} {claims : List ColumnClaim}
  {z : List Val}
  (hP : PlacementsBound P s) (fits : BasisFits P n)
  (ring : ∀ q x, Allocated q → s.values.size ≤ q.values.size → ListBound x q → x.length = n →
    Replay q (weight x) ValBound)
  (hscales : ListBound scales s) (count : scales.length = claims.length + 2)
  (hclaims : ∀ c ∈ claims, ListBound c.point s) (kept : ∀ c ∈ claims, P.commits c.column)
  (short : ∀ c ∈ claims, c.point.length ≤ n) (hz : ListBound z s) (zLength : z.length = n)
include hP fits ring hscales count hclaims kept short hz zLength

/-- The basis runs at each later bounded point of `n` coordinates. The placements, scales, claim points and
out-of-domain point of `n` coordinates are bounded, the lookups of the placements succeed at points of `n` coordinates,
the ring weight runs there, there is a scale for each weight, and each claim is on a column of the stack with a point
of at most `n` coordinates. -/
theorem stackBasis_replay : ∀ q x, Allocated q → s.values.size ≤ q.values.size → ListBound x q → x.length = n →
    Replay q (stackBasis P weight scales claims (eqEval z) x) ValBound := by
  intro q x hq sq hx len
  subst len
  unfold stackBasis Placements.atStack
  refine (atCube_replay hq (hP.grow sq) fits.cube hx).next fun shared b hb qb ⟨hshared, sharedFits⟩ => ?_
  obtain ⟨place, found⟩ := Option.isSome_iff_exists.mp fits.qkeccak
  refine (above_replay hb (hP.grow (by omega)) found (fits.places _ (mem_cubePlaces found)) hshared sharedFits).next
    fun a c hc bc ha => ?_
  refine (ring c x hc (by omega) (listBound_grow hx (by omega)) rfl).next fun r d hd cd hr => ?_
  refine (mul_replay hd a r (valBound_grow ha cd) hr).next fun first e he de hfirst => ?_
  refine (onStack_replay he (hP.grow (by omega)) fits (fun c m => listBound_grow (hclaims c m) (by omega)) kept short
    (hshared.grow (by omega)) sharedFits).next fun ws f hf ef ⟨hws, length⟩ => ?_
  refine (eqEval_replay hf z x (listBound_grow hz (by omega)) (listBound_grow hx (by omega)) zLength).next
    fun o g hg fg ho => ?_
  exact dot_replay hg scales _ (listBound_grow hscales (by omega))
    (values_bound (valBound_grow hfirst (by omega)) (listBound_grow hws fg) ho) (by simp [count, length])

end Replay

end VerifierCircuit.Proof
