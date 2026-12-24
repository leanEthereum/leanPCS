module

public import Pi2.Complete.Witness.Poly

/-!
# π2's honest witness: the copy argument balanced

From the layout's facts (soundness's `layoutCheck`) and a witness satisfying the compiled layout whose unreached
positions hold zero and whose ports' fingerprints are their public values, π2's relation with every public term holds
(`satAll_of`, `Pi2.Sound.SatAll`); it gives the relation the verifier's public side keeps (`satisfies_of_satAll`,
`Pi2.Piop.Satisfies`), the terms it leaves out being zero.
-/

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Pi2.Circuit

variable {L : Layout.Circuit}

/-- **A port's push is its limbs' fingerprint.** -/
theorem pushesAt_port (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true) (hS : shapeOk (adapt L) = true)
    (hPo : portsOk L = true) (S : Shape (adapt L)) {wP : E[X]} {w : Nat → K}
    (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x)) {J : Nat} (hJ : J < L.ports.length) (γ : E) :
    pushesAt (adapt L) wP γ (L.ports.getD J default).position =
      (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x))
        (gammasOf (VerifierSpec.of (adapt L)) γ) := by
  obtain ⟨hpos, hform, -⟩ := portsOk_port hPo hJ
  have hrN : L.logWidth ≤ L.logN := by
    have := shapeOk_spec hS
    rw [adapt_logRow, adapt_logN] at this
    omega
  obtain ⟨q, hq, hin⟩ := block_pair hP (by rw [hform]; intro h; cases h)
  obtain ⟨-, hformq, hrole⟩ := pair_block hB hP hS hq hin
  rw [Pi2.Piop.pushesAt_inPair (adapt L) wP S γ hq hpos hin, hformq, hform, hrole]
  simp only [adaptFormula]
  refine Pi2.Piop.Formula_eval_congr _ (fun x hx ↦ ?_) _
  have hx' : x < 2 ^ L.logWidth := by
    have := S.inRow q hq x
    rw [hformq, hform] at this
    exact this hx
  unfold portLimb
  simp only [Lay.width]
  rw [xor_row _ _ _ hx']
  exact hw _ (row_cell_lt hrN hpos hx')

/-- **π2's relation with every public term**, from the layout's facts and a witness satisfying the compiled layout
whose unreached positions hold zero and whose ports' fingerprints are their public values at every `γ`. -/
theorem satAll_of (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true) (hS : shapeOk (adapt L) = true)
    (hK : L.kappa.all (·.2 == 0) = true) (hsig : sigmaOk L = true) (hPo : portsOk L = true)
    {wP : E[X]} {w : Nat → K} (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x)) (hsat : Lay.Satisfied L w)
    (hport : ∀ i < 2 ^ L.logN, Lay.IsPort L i → 2 ^ L.logN ≤ L.sigma.getD i 0)
    (hunr : ∀ k < 2 ^ L.logN, (∀ i < 2 ^ L.logN, L.sigma.getD i 0 ≠ k) → w k = 0) {scalars : List E}
    (hfp : ∀ J < L.ports.length, ∀ γ, (portFormula (List.range (L.ports.getD J default).source.limbs)).eval
      (fun x ↦ kE (portLimb L w J x)) (gammasOf (VerifierSpec.of (adapt L)) γ) =
        (L.portValue L.publicCounts.1 (L.ports.getD J default).source).eval (at! scalars.toArray)
          (gammasOf (VerifierSpec.of (adapt L)) γ)) :
    SatAll (adapt L) (fun i ↦ L.sigma.getD i 0) scalars wP := by
  have hS' : Shape (adapt L) := shape_of hS hK
  obtain ⟨hσlt, hσinj, hσhit⟩ := sigmaOk_spec hsig
  have hV : CopyValid (2 ^ L.logN) (fun i ↦ L.sigma.getD i 0) L.ports.length (tauAll (adapt L)) := by
    refine ⟨hσinj, fun i hi ↦ ?_, fun j hj j' hj' he ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hlt : L.sigma.getD i 0 < 2 ^ L.logN
      · exact Or.inl hlt
      · have := hσlt i hi
        refine Or.inr ⟨L.sigma.getD i 0 - 2 ^ L.logN, by omega, ?_⟩
        rw [tauAll_adapt (by omega)]
        omega
    · rw [tauAll_adapt hj, tauAll_adapt hj'] at he; omega
    · rw [tauAll_adapt hj]; omega
    · obtain ⟨i, hi, e⟩ := hσhit j hj
      exact ⟨i, hi, by rw [e, tauAll_adapt hj]⟩
  intro γ
  rw [adapt_logN, pubJ_adapt]
  refine (Pi2.Piop.balanced_iff _ _ _ hV).mpr ⟨fun i hi hs ↦ ?_, fun k hk hno ↦ ?_, fun i hi J hJ he ↦ ?_⟩
  · have hnp : ¬ Lay.IsPort L i := fun h ↦ by have := hport i hi h; omega
    rw [hw _ hs, pushesAt_eq hB hP hS hK hS' hw γ hi hnp]
    exact congrArg kE (hsat i hi hnp hs)
  · rw [hw k hk, hunr k hk hno]; rfl
  · obtain ⟨hpos, -, hpσ⟩ := portsOk_port hPo hJ
    rw [tauAll_adapt hJ] at he
    have hi' : i = (L.ports.getD J default).position := hσinj i hi _ hpos (by rw [he, hpσ])
    rw [hi', pushesAt_port hB hP hS hPo hS' hw hJ γ, hfp J hJ γ]
    unfold pubAll
    rw [adapt_publicTerm hJ]

/-! ## The public side the verifier keeps -/

theorem sum_if_tag (l : List PublicTerm) (k : Nat) (f : Lin → E) (hf : ∀ v : Lin, v.isZero = true → f v = 0) :
    ∑ j ∈ range ((l.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm)).length,
        (if (((l.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm)).getD j default).tag = k
          then f (((l.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm)).getD j default).value
          else 0) =
      ∑ j ∈ range l.length, (if (l.getD j default).tag = k then f (l.getD j default).value else 0) := by
  rw [Pi2.Sound.sum_range_getD _ _ (fun t : PortTerm ↦ if t.tag = k then f t.value else 0),
    Pi2.Sound.sum_range_getD _ _ (fun t : PublicTerm ↦ if t.tag = k then f t.value else 0), List.map_map]
  refine Pi2.Sound.sum_map_filter _ _ _ fun t _ ht ↦ ?_
  simp only [Function.comp_apply]
  rw [hf _ (by simpa using ht), ite_self]

/-- **The relation the verifier's public side keeps**, from the relation with every public term: the terms it leaves
out are zero. -/
theorem satisfies_of_satAll {c : Circuit} {σ : Nat → Nat} {scalars : List E} {wP : E[X]}
    (h : SatAll c σ scalars wP) : Satisfies c σ scalars.toArray wP := by
  have hpt : (VerifierSpec.of c).portTerms =
      (c.publicTerms.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm) := rfl
  intro γ k hk
  have hk' : k ∈ Pi2.Piop.tags (2 ^ c.logN) (pubJ c) (tauAll c) := by
    rcases Finset.mem_union.mp hk with h1 | h1
    · exact Finset.mem_union_left _ h1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      refine Finset.mem_union_right _ ?_
      have hj' := Finset.mem_range.mp hj
      unfold tauOf
      rw [hpt] at hj' ⊢
      rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
      obtain ⟨hm, -⟩ := List.mem_filter.mp (List.getElem_mem (l := c.publicTerms.filter _)
        (by simpa using hj'))
      obtain ⟨J, hJ, hJe⟩ := List.getElem_of_mem hm
      refine Finset.mem_image.mpr ⟨J, Finset.mem_range.mpr hJ, ?_⟩
      unfold tauAll
      rw [List.getD_eq_getElem _ _ hJ, hJe]
  refine Eq.trans ?_ (h γ k hk')
  unfold residue
  congr 1
  unfold pubAt pubOf tauOf pubJ tauAll pubAll
  rw [hpt]
  exact sum_if_tag c.publicTerms k (fun v ↦ v.eval (at! scalars.toArray) (gammasOf (VerifierSpec.of c) γ))
    fun v hv ↦ Pi2.Sound.Lin.eval_of_isZero hv _ _

end Pi2.Complete

end

/-- info: 'Pi2.Complete.satAll_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.satAll_of

/-- info: 'Pi2.Complete.satisfies_of_satAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.satisfies_of_satAll
