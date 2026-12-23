-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's pushes (`docs/night/rlcvp.md` §1: `P_v` over every
-- group, the ports' too), the analogue of `Lemmas/Push.lean`'s `push_side`, without `Φ`, `1_S` and the ports' fraction.
import RecStatement.Lemmas.Push
import RecPiop.Rounds7

/-!
# π2v7's push side at `t`

In π2v7 every group pulls into the pushes' sum `A/B` (`pushAB7`: `intTerm` at every group, a port's too: its formula is
its fingerprint on the cells), and there is no second fraction (no `Φ`, `1_S`, `R_n/R_d`). **`push_side7`**: under
`SpecOf`, at `t ∉ V_m`, `B ≠ 0` and `P_v(t)` over every pair (`RecPiop.Circuit.pvAllAt`) is `v_0 + w_m A/B`.
-/

set_option linter.unusedSectionVars false

namespace RecStatement

open Finset RecPiop

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

/-- **π2v7's pushes' sum** `(A, B)`: every group's `N_g (E_g + v_0)/D_g` accumulated as one fraction. -/
def pushAB7 (S : CoreSpec F) (gs cells : List F) (v0 : F) (fracs : List (F × F)) : F × F :=
  let r := ((S.groups.zip fracs).map (intTerm gs cells v0)).foldl accStep none
  ((r.map (·.1)).getD 0, (r.map (·.2)).getD 1)

section Push7

variable {n : ℕ} {S : CoreSpec F} {G : RecPiop.Circuit F} {B : QuotientSecurity.CantorBasis F n}
  {pairOf : ℕ → Block × ℕ} {portOf : ℕ → ℕ} {pubOf : List F → ℕ → List F}

theorem pairs_split (f : Block × ℕ → F) :
    ∑ p ∈ G.intPairs, f p + ∑ p ∈ G.portPairs, f p = ∑ p ∈ G.pairs, f p := by
  unfold Circuit.intPairs Circuit.portPairs
  rw [← Finset.sum_filter_add_sum_filter_not G.pairs (fun p ↦ (G.regionRole p.1 p.2).isPort = false)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp

/-- **The push side at `t`** (π2v7): `B ≠ 0` and `P_v(t) = v_0 + w_m A/B` over every pair. -/
theorem push_side7 (hS : SpecOf S G B pairOf portOf pubOf) (hV : G.Valid) (inp : Inputs F)
    (ht : QuotientSecurity.sq^[G.logN] inp.t ≠ 0) :
    (pushAB7 S (powersList inp.γ (S.maxGamma + 1)) (S.run inp).cells ((S.run inp).cells.getD 0 0)
        ((S.groups).map fun g ↦ fraction (groupDens S (ztOf S inp.t) g))).2 ≠ 0 ∧
      G.pvAllAt (Heap.omega B) (cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t) inp.γ inp.t =
        cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t 0 +
          QuotientSecurity.sq^[G.logN] inp.t *
            (pushAB7 S (powersList inp.γ (S.maxGamma + 1)) (S.run inp).cells ((S.run inp).cells.getD 0 0)
              ((S.groups).map fun g ↦ fraction (groupDens S (ztOf S inp.t) g))).1 /
          (pushAB7 S (powersList inp.γ (S.maxGamma + 1)) (S.run inp).cells ((S.run inp).cells.getD 0 0)
              ((S.groups).map fun g ↦ fraction (groupDens S (ztOf S inp.t) g))).2 := by
  set v := cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t with hv
  set wm := QuotientSecurity.sq^[G.logN] inp.t with hwm
  set zt := ztOf S inp.t with hzt
  set gs := powersList inp.γ (S.maxGamma + 1) with hgs
  set cells := (S.run inp).cells with hcells
  set d := pairDen S zt with hd
  have hW : 0 < 2 ^ G.logW := Nat.two_pow_pos _
  have hcell : ∀ x < 2 ^ G.logW, cells.getD x 0 = v x := fun x hx ↦ run_cells hS hV inp hx
  have hdi : ∀ i < S.pairs.length, d i ≠ 0 ∧ (G.ind (Heap.omega B) (pairOf i)).eval inp.t = wm / d i :=
    fun i hi ↦ pairDen_ind hS hV ht hi
  set fr : GroupF F → F × F := fun g ↦ fraction (groupDens S zt g) with hfr
  have hgr : ∀ g ∈ S.groups, (fr g).2 = (g.pairs.map d).prod ∧
      (fr g).1 = (g.pairs.map d).prod * ((g.pairs.map d).map (·⁻¹)).sum ∧ (g.pairs.map d).prod ≠ 0 := by
    intro g hg
    have hne : ∀ x ∈ g.pairs.map d, x ≠ 0 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact (hdi i (mem_groups_lt hS hg hi)).1
    obtain ⟨h1, h2⟩ := fraction_spec (g.pairs.map d) hne
    exact ⟨h1, h2, List.prod_ne_zero fun h0 ↦ hne 0 h0 rfl⟩
  have hsingle : SingleOne (S.groups.zip (S.groups.map fr)) := by
    rw [zip_map_self]
    intro gf hgf hlen
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hgf
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
    show (fraction (groupDens S zt g)).1 = 1
    rw [groupDens_eq, hi]
    rfl
  set L := S.groups.map (fun g ↦ (g, fr g)) with hL
  have hLd : ∀ xd ∈ L.map (intTerm gs cells (cells.getD 0 0)), xd.2 ≠ 0 := by
    intro xd hxd
    obtain ⟨gf, hgf, rfl⟩ := List.mem_map.mp hxd
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgf
    rw [show (intTerm gs cells (cells.getD 0 0) (g, fr g)).2 = (fr g).2 from rfl, (hgr g hg).1]
    exact (hgr g hg).2.2
  obtain ⟨hA2, hA1⟩ := accFold_getD _ hLd
  have hAB : pushAB7 S gs cells (cells.getD 0 0) (S.groups.map fr) =
      (((L.map (intTerm gs cells (cells.getD 0 0))).foldl accStep none).map (·.1) |>.getD 0,
        ((L.map (intTerm gs cells (cells.getD 0 0))).foldl accStep none).map (·.2) |>.getD 1) := by
    unfold pushAB7
    rw [hL, ← zip_map_self]
  have hv0 : cells.getD 0 0 = v 0 := hcell 0 hW
  have hden0 : (pushAB7 S gs cells (cells.getD 0 0) (S.groups.map fr)).2 ≠ 0 := by
    rw [hAB]
    show (((L.map (intTerm gs cells (cells.getD 0 0))).foldl accStep none).map (·.2)).getD 1 ≠ 0
    rw [hA2]
    exact List.prod_ne_zero fun h0 ↦ by
      obtain ⟨xd, hxd, he⟩ := List.mem_map.mp h0
      exact hLd xd hxd he
  refine ⟨hden0, ?_⟩
  set h : ℕ → F := fun i ↦
    ((G.regionRole (pairOf i).1 (pairOf i).2).value inp.γ (v 0) (fun c ↦ v ((pairOf i).2 ^^^ c)) + v 0) *
      (d i)⁻¹ with hh
  have hsum : ((L.map (intTerm gs cells (cells.getD 0 0))).map fun xd ↦ xd.1 / xd.2).sum =
      ∑ i ∈ range S.pairs.length, h i := by
    rw [List.map_map, hL, List.map_map]
    calc _ = (S.groups.map fun g ↦ (g.pairs.map h).sum).sum := congrArg List.sum (List.map_congr_left fun g hg ↦ by
          obtain ⟨h1, h2, h3⟩ := hgr g hg
          simp only [Function.comp, intTerm]
          rw [h2, h1, mul_comm _ (_ + _), mul_mul_div_cancel _ _ _ h3, List.map_map, ← List.sum_map_mul_left]
          refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
          simp only [Function.comp, hh]
          congr 1
          rw [hS.group_formula g hg i hi inp.γ (fun x ↦ cells.getD x 0), hv0]
          congr 1
          refine Role.value_congr _ _ (fun _ ↦ rfl) fun c hc ↦ ?_
          have hp' := hS.pair_mem i (mem_groups_lt hS hg hi)
          exact hcell _ (Nat.xor_lt_two_pow (Circuit.mem_pairs.mp hp').2.1 (Circuit.regionRole_reads_lt hV hp' hc)))
      _ = ∑ i ∈ range S.pairs.length, h i := by
          rw [← sum_flatMap_map, (hS.groups_perm.map h).sum_eq, list_range_sum]
  have hbij : ∑ p ∈ G.pairs, (G.ind (Heap.omega B) p).eval inp.t *
      ((G.regionRole p.1 p.2).value inp.γ (v 0) (fun c ↦ v (p.2 ^^^ c)) + v 0) =
      ∑ i ∈ range S.pairs.length, wm * h i := by
    symm
    refine Finset.sum_nbij pairOf (fun i hi ↦ hS.pair_mem i (Finset.mem_range.mp hi))
      (fun i hi j hj hij ↦ hS.pair_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)
      (fun p hp ↦ ?_) (fun i hi ↦ ?_)
    · obtain ⟨i, hi, rfl⟩ := hS.pair_surj p hp
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · simp only [hh]
      rw [(hdi i (Finset.mem_range.mp hi)).2]
      field_simp
  unfold Circuit.pvAllAt Circuit.pvAt
  have hs := pairs_split (G := G) (fun p ↦ (G.ind (Heap.omega B) p).eval inp.t *
      ((G.regionRole p.1 p.2).value inp.γ (v 0) (fun c ↦ v (p.2 ^^^ c)) + v 0))
  rw [hAB]
  show _ = v 0 + wm * (((L.map (intTerm gs cells (cells.getD 0 0))).foldl accStep none).map (·.1)).getD 0 /
    (((L.map (intTerm gs cells (cells.getD 0 0))).foldl accStep none).map (·.2)).getD 1
  rw [hA1, hA2, hsum]
  have hP : ((L.map (intTerm gs cells (cells.getD 0 0))).map (·.2)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ by
      obtain ⟨xd, hxd, he⟩ := List.mem_map.mp h0
      exact hLd xd hxd he
  generalize ((L.map (intTerm gs cells (cells.getD 0 0))).map (·.2)).prod = P at hP ⊢
  rw [show wm * (P * ∑ i ∈ range S.pairs.length, h i) / P = wm * ∑ i ∈ range S.pairs.length, h i by
    field_simp, Finset.mul_sum, ← hbij, ← hs, add_assoc]

end Push7

end RecStatement
