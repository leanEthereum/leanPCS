-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The proof is legacy
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/FlockEnd.lean's (`diffsFlockK`), on the code link's relations
-- (`relsAt`: the ring-switch relation `⟨[q_flock at p, twist ringTwist], targetE slices map⟩`).
module

public import Pi1.Ids.BWeight
public import Pi1.Ids.Build

@[expose] public section

/-!
# `diffsFlock`: the ring-switch relation gives Flock's claim on `q_flock`

The verifier's ring-switch relation `⟨[q_flock at p, twist ringTwist], targetE slices map⟩` is the last of `C1`'s
relations at `t` (`ringRel_mem`). Its difference is `Σ_u W(u) C_1(u) + targetE slices map`, `W` its term's weight on
the batch's cube at the merged point. **`diffsFlock_of`**: given **`RingInner D`** (the ring term's inner product
with `C1` is `Σ_k d_k q̂(φ^k(p))`, legacy `ringInner` with `termWExtend`, `towerWeight`), the differences vanishing
give `FlockEndHoldsK`: `targetE = towerTarget` at Flock's 64 slices and map of 6 (`TowerNet.targetE_eq`, the
lengths from `FlockGood`), and Flock's result is `kOutT`'s, its ring end read off the last round (`kOutT_snd`).
-/

namespace Pi1.Ids

open LeanVM.Parameters LeanVM.Protocol UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Finset

/-- **The ring term's inner product with `C1`** at the batch's cube: `Σ_k d_k q̂(φ^k(p))`, `p` Flock's point, `d_k`
the map's tower-order coefficients, the term read at its merged point. -/
def RingInner (D : Dep) : Prop :=
  ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (t : E) (vals : List E),
    CountsFit D.shape s.2 → FlockGood D.κ fd →
    ∑ u ∈ range (2 ^ batchV D.shape), termW (layoutOf D.shape .c1) (ringMapAt D.κ fd) (batchV D.shape) .qflock
        (mergedPoint (mine (relsAt D s ch fd t vals) .c1) (flockPointAt D.κ fd)) ringTwist u *
        stE c1 (layoutOf D.shape .c1).vars u =
      ∑ k ∈ range 64, (Flock.towerCoefficients (ringMapAt D.κ fd)).getD k 0 *
        mleE (qf D.shape D.κ c1) (twist (flockPointAt D.κ fd) k)

/-- The verifier's ring-switch relation. -/
def ringRel (D : Dep) (fd : Done) : Relation E :=
  ⟨[⟨.qflock, flockPointAt D.κ fd, ringTwist, 1⟩], targetE (flockLast D.κ fd).1.2 (ringMapAt D.κ fd)⟩

/-- **The ring-switch relation is one of `C1`'s.** -/
theorem ringRel_mem (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    ringRel D fd ∈ mine (relsAt D s ch fd t vals) .c1 := by
  refine List.mem_filter.mpr ⟨?_, rfl⟩
  unfold relsAt
  dsimp only
  rw [Array.toList_push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Flock's ring end**, read off its last round. -/
theorem kOutT_snd (κ : ℕ) (samp : Done → List E) (d : Done) :
    (UniKeccakSound.KF.kOutT κ samp d).2 =
      .ring (FlockSound.Uni.rd (d.drop (28 + κ)) 0).2
        (Flock.towerTarget (FlockSound.Uni.rd (d.drop (28 + κ)) 0).1.2 (FlockSound.Uni.rd (d.drop (28 + κ)) 0).2) :=
  rfl

theorem rd_last (κ : ℕ) (fd : Done) : FlockSound.Uni.rd (fd.drop (28 + κ)) 0 = flockLast κ fd := by
  rw [FlockSound.Uni.rd_drop]
  rfl

variable {F : _root_.KeccakVm.KeccakFlockSpec} (hT : UniKeccakSound.KF.TerminalSpecK F)

/-- **`diffsFlock`**, given the ring term's inner product (`RingInner`). -/
theorem diffsFlock_of (D : Dep) (hI : RingInner D) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E)
    (vals : List E) (hz : ∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) :
    UniKeccakSound.FlockEndHoldsK (qf D.shape D.κ c1) ((Pi1.Piop.kFlockRbr3 F hT D.κ).prog.out fd []) := by
  classical
  unfold diffs at hz
  split_ifs at hz with hg
  swap
  · exact absurd (hz [1] (List.mem_singleton_self _) 1 (List.mem_singleton_self _)) one_ne_zero
  have h0 := hz _ (List.mem_map.mpr ⟨.c1, by simp [commitments], rfl⟩) _
    (List.mem_map_of_mem (ringRel_mem D s ch fd t vals))
  simp only [relDiff, ringRel, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    stackFor] at h0
  rw [hI s c1 ch fd t vals hg.1 hg.2.1, TowerNet.targetE_eq _ _ hg.2.1.2.1 hg.2.1.2.2] at h0
  rw [Pi1.Piop.kFlockRbr3_prog]
  show UniKeccakSound.FlockEndHoldsK (qf D.shape D.κ c1) (UniKeccakSound.KF.kOutT D.κ (UniKeccakSound.KF.sampRec3 D.κ) fd)
  unfold UniKeccakSound.FlockEndHoldsK
  rw [kOutT_snd, rd_last]
  exact CharTwo.add_eq_zero.mp h0

end Pi1.Ids

end

/-- info: 'Pi1.Ids.diffsFlock_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.diffsFlock_of
