module

public import Recursion.Complete.Needs.Staged
public import Base.Evm.Words

/-!
# The public reads' length

A plan whose adapted circuit reads three claim hashes and nothing else gives `120` bytes of public reads
(`Spec.Pi2.Plan.reads`): five big-endian limbs a hash, no root, no element (`plan_reads_length`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters

theorem mem_replicate_hash {r : Read} {n : ℕ} (h : r ∈ List.replicate n Read.hash) : r = .hash :=
  (List.mem_replicate.mp h).2

/-- **Three claim hashes and nothing else read: `120` bytes.** -/
theorem plan_reads_length (p : Plan) (w : Array K) (h : (adapt p.layout).reads = List.replicate 3 .hash) :
    (p.reads w).length = 120 := by
  have hr : (adapt p.layout).reads = List.replicate p.layout.hashed.length Read.hash ++
      List.replicate p.layout.publicCounts.1 Read.root ++
      (List.range p.layout.publicCounts.2).map fun e ↦
        if p.layout.narrow.contains e then Read.narrow else Read.scalar := rfl
  rw [hr] at h
  have hroot : p.layout.publicCounts.1 = 0 := by
    by_contra hne
    have : Read.root ∈ List.replicate 3 Read.hash := by
      rw [← h]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨hne, rfl⟩))
    cases mem_replicate_hash this
  have hel : p.layout.publicCounts.2 = 0 := by
    by_contra hne
    have hm : (if p.layout.narrow.contains 0 then Read.narrow else Read.scalar) ∈ List.replicate 3 Read.hash := by
      rw [← h]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.pos_of_ne_zero hne), rfl⟩)
    have := mem_replicate_hash hm
    split at this <;> cases this
  have hh : p.layout.hashed.length = 3 := by
    have := congrArg List.length h
    simp only [hroot, List.replicate_zero, List.append_nil, List.contains_eq_mem, decide_eq_true_eq, hel,
        List.range_zero, List.map_nil, List.length_replicate, List.reduceReplicate, List.length_cons, List.length_nil,
        zero_add, Nat.reduceAdd] at this
    exact this
  unfold Plan.reads
  simp only [List.length_append, List.length_flatMap, hroot, hel, hh]
  simp [portLimbs_length, Layout.Source.limbs, List.range_succ]

end Recursion.Complete

/-- info: 'Recursion.Complete.plan_reads_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.plan_reads_length

end
