module

public import Pi1.Proof.HonestFront
public import Pi1.Proof.HonestCore
public import Pi1.Proof.Copy

/-!
# The honest `C2` makes `I_glob` zero

If `I_X` and `I_T` are zero at every `t` and `α` is no pole, `I_glob` is the product of its denominators times
`Σ_k r_k / (α + p_k)` over the terms of the positions and of the record table (`global_eq_terms`, the regrouping of
`sum_terms_eq_zero`). If the copy constraints and the shuffle hold, this sum is zero (`sum_copyTerms_eq_zero`). The
positions' pushes are their pulls after the bijection `σ`, which keeps the values, and the record table's pushes are
its pulls after `π`, which keeps the fields. So each pair cancels in characteristic `2`.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {L : Layout} {S : ℕ → ℕ → E} {ports : List E} {σ : ℕ → ℕ}

/-- **No term has the pole `α`** if `α` is not a pole of the layout. -/
theorem copyPole_ne (hcl : CopyLayout L S σ) (hcopy : CopyHolds L S ports σ) {α : E} (hα : α ∉ poles L) :
    ∀ k ∈ copyTerms L, α + copyPole L S σ k ≠ 0 := by
  obtain ⟨-, π, -, hπ⟩ := hcopy
  intro k hk he
  rw [CharTwo.add_eq_zero] at he
  refine hα (mem_image.mpr ?_)
  simp only [copyTerms, mem_union, mem_product, mem_insert, mem_singleton, mem_range] at hk
  rcases k with ⟨a, n⟩
  rcases hk with ⟨rfl | rfl, hn⟩ | ⟨rfl | rfl, hn⟩
  · exact ⟨n, mem_union_left _ hn, he.symm⟩
  · exact ⟨σ n, mem_union_left _ (hcl.perm.mapsTo hn), he.symm⟩
  · exact ⟨L.records.offset + n, mem_union_right _ (mem_Ico.mpr ⟨by omega, by omega⟩), he.symm⟩
  · exact ⟨L.records.offset + π n, mem_union_right _ (mem_Ico.mpr ⟨by omega, by have := (hπ n hn).1; omega⟩),
      (hπ n hn).2.1.symm.trans he.symm⟩

/-- **`I_glob` is the product of its denominators times the terms' sum**, if `I_X = 0` and `I_T = 0` at every `t` and
`α` is no pole. -/
theorem global_eq_terms (hL : CopyLayout L S σ) {S' : ℕ → ℕ → E} (hS : ∀ g, g ≠ c2 → S' g = S g) {α ζ : E}
    (hblock : ∀ t, ∀ X ∈ L.blocks, blockIdentity S' ⟨α, ζ, 0, t, 0⟩ X = 0)
    (hshuf : ∀ t, shuffleIdentity S' L ⟨α, ζ, 0, t, 0⟩ = 0)
    (hpole : ∀ k ∈ copyTerms L, α + copyPole L S σ k ≠ 0) :
    globalIdentity S' L ⟨α, ζ, 0, 0, 0⟩ ports = (denominators L ⟨α, ζ, 0, 0, 0⟩).prod *
      ∑ k ∈ copyTerms L, copyNumer L S ports ζ k / (α + copyPole L S σ k) := by
  have hD : ∀ d ∈ denominators L ⟨α, ζ, 0, 0, 0⟩, d ≠ 0 := fun d hd ↦ by
    rcases mem_denominators _ hd with ⟨X, hX, rfl⟩ | rfl | ⟨j, hj, rfl | rfl⟩
    · exact pull_ne_zero (hL.aligned.2 X hX) (block_vars_le hL hX) fun i hi ↦
        (pole_position hpole (block_row_mem hX hi)).1
    · exact pull_ne_zero hL.aligned.1 hL.records.le fun x hx ↦ (pole_record hpole hx).1
    · exact (pole_position hpole (port_mem hj)).1
    · rw [hL.ports j hj]
      exact (pole_position hpole (port_mem hj)).2
  have hports : ∑ j ∈ range L.ports.length, (ports.getD j 0 / (α + ofK (tag (L.«public» + j))) +
      ports.getD j 0 / (α + ofK (L.ports.getD j 0))) = ∑ j ∈ range L.ports.length,
      (positionValue L S ports (L.«public» + j) / (α + ofK (tag (L.«public» + j))) +
        positionValue L S ports (L.«public» + j) / (α + ofK (tag (σ (L.«public» + j))))) :=
    sum_congr rfl fun j hj ↦ by
      rw [positionValue_port hL.disjoint.1 S ports (mem_range.mp hj), hL.ports j (mem_range.mp hj)]
  rw [global_eq ports hD]
  congr 1
  rw [List.map_congr_left fun X hX ↦ block_part hL hS ports hblock hpole hX, pull_part hL hS hpole,
    push_part hL hS hshuf hpole, hports, sum_copyTerms]
  simp only [copyNumer_position, copyNumer_record, copyPole_eq]
  rw [sum_positions hL.disjoint.1 fun p ↦ positionValue L S ports p / (α + ofK (tag p)) +
    positionValue L S ports p / (α + ofK (tag (σ p)))]
  simp only [sum_add_distrib]
  ring

/-- **The terms' sum is zero** if the copy constraints and the shuffle hold. -/
theorem sum_copyTerms_eq_zero (hL : CopyLayout L S σ) (hcopy : CopyHolds L S ports σ) (α ζ : E) :
    ∑ k ∈ copyTerms L, copyNumer L S ports ζ k / (α + copyPole L S σ k) = 0 := by
  obtain ⟨hv, π, hπ, hπ'⟩ := hcopy
  set m := L.records.vars
  have hpush : ∑ n ∈ positions L, positionValue L S ports n / (α + ofK (tag (σ n))) =
      ∑ n ∈ positions L, positionValue L S ports n / (α + ofK (tag n)) :=
    (sum_congr rfl fun n hn ↦ by rw [hv n hn]).trans
      (sum_nbij σ (fun _ h ↦ hL.perm.mapsTo h) hL.perm.injOn hL.perm.surjOn fun _ _ ↦ rfl)
  have himage : (range (2 ^ m)).image π = range (2 ^ m) :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun y hy ↦ mem_range.mpr (hπ' y (mem_range.mp hy)).1)
      (by rw [card_image_of_injOn hπ])
  have hshuffle : ∑ y ∈ range (2 ^ m), rowFields L S ζ (2 ^ m + y) / (α + polyAt S L.records.ord (ofK (tag y))) =
      ∑ x ∈ range (2 ^ m), rowFields L S ζ x / (α + ofK (tag (L.records.offset + x))) := by
    conv_rhs => rw [← himage]
    rw [sum_image hπ]
    refine sum_congr rfl fun y hy ↦ ?_
    obtain ⟨-, hord, hfields⟩ := hπ' y (mem_range.mp hy)
    have hrow : rowFields L S ζ (2 ^ m + y) = rowFields L S ζ (π y) := by simp only [rowFields, hfields]
    rw [hord, hrow]
  rw [sum_copyTerms]
  simp only [copyNumer_position, copyNumer_record, copyPole_eq]
  rw [sum_add_distrib, sum_add_distrib, hpush, hshuffle, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
    add_zero]

/-- **The honest `C2` makes `I_X` and `I_T` zero** at every `t`, if `α` is not a pole. -/
theorem copyIdentities_honest {s : Setup} {α ζ γ : E} (hL : C2Layout s.layout) (hcl : CopyLayout s.layout S σ)
    (hcopy : CopyHolds s.layout S ports σ) (hα : α ∉ poles s.layout) (t η : E) :
    (∀ X ∈ s.layout.blocks, blockIdentity (honestStacks s S α ζ γ) ⟨α, ζ, γ, t, η⟩ X = 0) ∧
      shuffleIdentity (honestStacks s S α ζ γ) s.layout ⟨α, ζ, γ, t, η⟩ = 0 := by
  have hpole := copyPole_ne hcl hcopy hα
  exact ⟨blockIdentity_honest hL (fun X hX i hi ↦ by
      rw [hcl.sigma X hX i hi]
      exact (pole_position hpole (block_row_mem hX hi)).2) t η,
    shuffleIdentity_honest hL (fun y hy ↦ (pole_record hpole hy).2) t η⟩

end Pi1.Proof.Honest

end
