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
      List.replicate p.layout.publicCounts.2 Read.scalar := rfl
  rw [hr] at h
  have hroot : p.layout.publicCounts.1 = 0 := by
    by_contra hne
    have : Read.root ∈ List.replicate 3 Read.hash := by
      rw [← h]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨hne, rfl⟩))
    cases mem_replicate_hash this
  have hel : p.layout.publicCounts.2 = 0 := by
    by_contra hne
    have hm : Read.scalar ∈ List.replicate 3 Read.hash := by
      rw [← h]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨hne, rfl⟩)
    cases mem_replicate_hash hm
  have hh : p.layout.hashed.length = 3 := by
    have := congrArg List.length h
    simp only [hroot, List.replicate_zero, List.append_nil, hel, List.length_replicate, List.reduceReplicate,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    exact this
  unfold Plan.reads
  simp only [List.length_append, List.length_flatMap, hroot, hel, hh]
  simp [portLimbs_length, Layout.Source.limbs, List.range_succ]

end Recursion.Complete

end
