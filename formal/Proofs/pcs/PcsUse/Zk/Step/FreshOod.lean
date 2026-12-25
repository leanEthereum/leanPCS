module

public import PcsUse.Zk.Step.LazyRun
public import LeanPcs.Common.Keccak
public import LeanPcs.Common.TwoHash.Indiff.Support
public import LeanPcs.Zk.Step.Fresh
public import PcsUse.Zk.Calls
public import LeanPcs.Protocol.Compile.Rom.Encoding
public import LeanPcs.Zk.Step.FreshOod

/-!
# The out-of-domain point of a root, in the random-oracle model

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Step/FreshOod.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

Each coordinate of the out-of-domain point of a root is one call of `π`, at a state that holds
the root and the coordinate's index in one Keccak-padded block absorbed from the zero state
(`oodPointWith_eq`, `oodInput`, `oodCoord`). On bytes that state has the zero capacity
(`oodState_cap`) and determines the root and the index (`oodState_inj`).

* `prEvent_oodCoord_inK`: the coordinate read from a uniform state lies in `K` with probability
  at most `2^-128`.
* `prEvent_not_settled_le`: from a state at which the inputs of a list are new (`Ready`), the
  calls of `π` at them leave every input an edge whose answer has its coordinate outside `K`
  (`Settled`), except with probability `2^-128 + 2^-512` for each input.
* `runS_settled`: from such a state, the calls are answered again by the same states.
* `prEvent_ood_twice_le`: so the point computed twice has, the second time, a coordinate in `K`
  with at most that probability.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The point as calls of `π` -/

/-! ## The inputs on bytes -/

/-! ## A coordinate in `K` -/

/-! ## The calls of the point -/

/-- The coordinates read at the inputs `u b` for `b :: bs`: one forward step at `u b`, then those of
`bs`. -/
theorem runS_mapM_oodCoord_cons {ι : Type} (u : ι → KeccakState) (b : ι) (bs : List ι)
    (s : RomSim) (c : RomCache) :
    runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
      simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
        (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
          runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
  rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
  simp only [bind_map_left, bind_pure_comp, runS_map]

/-- **The calls of `π` at new inputs of one capacity settle them**: from a state at which the
inputs are new and distinct, the calls leave each input an edge whose answer has its coordinate
outside `K`, except with probability `coordError` for each. -/
theorem prEvent_not_settled_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b))] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ hd
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using hd
  | cons b bs ih =>
    intro done s c hnd hcap hready hsettled
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_oodCoord_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun y : Common.KState320 ↦ y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true) _
      (ε := bs.length * coordError) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      obtain ⟨hr, hs⟩ := ready_settled_next hx.1 (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) hsettled (hnext y).1 (hnext y).2.1
        (hnext y).2.2 (fun h ↦ hy (Or.inl h)) (Bool.eq_false_iff.mpr fun h ↦ hy (Or.inr h))
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr hs
      simpa only [List.append_assoc, List.singleton_append] using this
    · have hp : Pr{let y ← $ᵗ Common.KState320}[
          y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true] ≤ coordError :=
        (prEvent_or_le _ _ _).trans (by
          rw [coordError, add_comm]
          exact add_le_add prEvent_oodCoord_inK (prEvent_cap_eq cap))
      calc _ ≤ coordError + bs.length * coordError := add_le_add hp le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * coordError := by
          rw [List.length_cons]
          push_cast
          ring

/-- **Inputs answered outside `K` are answered again by the same states**, and nothing
changes. -/
theorem runS_settled {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache),
      Settled s (bs.map fun b ↦ state320Equiv (u b)) →
      ∃ ys : List E,
        runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c = pure ((ys, s), c) ∧
          ∀ y ∈ ys, inK y = false
  | [], s, c, _ => ⟨[], by rw [List.mapM_nil, runS_pure], by simp⟩
  | b :: bs, s, c, h => by
    obtain ⟨y, hy, hk⟩ := h (state320Equiv (u b)) (by simp)
    obtain ⟨ys, hrun, hys⟩ := runS_settled u bs s c fun x hx ↦
      h x (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx)
    refine ⟨oodCoord (state320Equiv.symm y) :: ys, ?_, ?_⟩
    · rw [List.mapM_cons, runS_bind, runS_map, runS_perm, simStep_hit c hy]
      simp only [map_pure, pure_bind, bind_pure_comp, runS_map, hrun]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [hk, hys z hz]

/-- **The point computed twice from new inputs, then a continuation.** An event that the
continuation never meets when no coordinate of the second point is in `K` has probability at most
`coordError` for each coordinate. -/
theorem prEvent_ood_twice_le {ι α : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (bs : List ι) (s : RomSim) (c : RomCache)
    (hnd : (bs.map fun b ↦ state320Equiv (u b)).Nodup)
    (hcap : ∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap)
    (hready : Ready s c (bs.map fun b ↦ state320Equiv (u b)))
    (K : List E → List E → OracleComp LSpec α) (q : α → Prop)
    (hK : ∀ (p1 p2 : List E) (s' : RomSim) (c' : RomCache), (∀ y ∈ p2, inK y = false) →
      Pr{let w ← runS (K p1 p2) s' c'}[q w.1.1] = 0) :
    Pr{let w ← runS ((bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) >>= fun p1 ↦
        (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) >>= fun p2 ↦ K p1 p2) s c}[q w.1.1] ≤
      bs.length * coordError := by
  rw [runS_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _
    (fun w ↦ ¬ Settled w.1.2 (bs.map fun b ↦ state320Equiv (u b))) _ fun w hw ↦ ?_).trans ?_
  · obtain ⟨ys, hrun, hys⟩ := runS_settled u bs w.1.2 w.2 (not_not.mp hw)
    rw [runS_bind, hrun, pure_bind]
    exact hK _ _ _ _ hys
  · have := prEvent_not_settled_le u cap bs [] s c hnd hcap hready
      fun _ h ↦ absurd h List.not_mem_nil
    simpa only [List.nil_append] using this

end LeanPcs.Zk.Masked

end
