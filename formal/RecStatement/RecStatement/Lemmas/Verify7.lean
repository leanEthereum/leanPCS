-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's verifier arithmetic at `t`
-- (`docs/night/rlcvp.md` §1), the analogue of `Core.lean`'s `run` and `Lemmas/Main.lean`'s `checks_claims_iff`.
import RecStatement.Lemmas.Push7
import RecStatement.Lemmas.Main
import RecPiop.Verifier7

/-!
# π2v7's verifier at `t`: the claim on `Q` is the identity

`CoreSpec.run7` is `pi2::verifier::reduce`'s arithmetic after the transcript, for π2v7: the cells, the groups' fractions,
the pushes' sum `A/B` over **every** group (`pushAB7`), the public side `c(α) = C_n/C_d` (`phiFrac` at `α` over the
public terms `(tag, value)`: `Σ_J F_J/(α + ω_{N+J})`), `c_h = (α + t)(α + σ')` (`σ' = inp.s`, `κ' = inp.ξ`), `Y_1`,
`Y_2`, `num_1` (`RecPiop.num17`) and `Q`'s claim's value; **one product `all` carries the nonzero checks**.
**Deviation, no value changed**: the inverses are the field's (`z_0 = t w_m/Y_1` is taken directly; the Rust's come from the
one inversion `all⁻¹`, equal when `all ≠ 0`, as `RecStatement.Lemmas.Main.run_invs` shows for π2v4).

**`checks_claims_iff7`**: under `SpecOf` (the groups, the pairs, the points) and `PubSide7` (the public terms are the
ports' fingerprints at the outside tags), at `t ∉ V_m` and `α` not a tag, **the checks pass and `Q`'s claim holds iff
`RecPiop.Circuit.QClaim7`'s nonzero conditions and its equation do**, with `P_v(t)` over every pair (`push_side7`) and
`c(α)` the public side's sum (`RecPiop.Circuit.cOf`).
-/

set_option linter.unusedSectionVars false

namespace RecStatement

open Finset RecPiop

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

/-- **The public side's terms are the ports' fingerprints at the outside tags.** -/
structure PubSide7 (S : CoreSpec F) (G : RecPiop.Circuit F) (pubOf : List F → ℕ → List F) (terms : List (ℕ × LinF F))
    (portOf : ℕ → ℕ) : Prop where
  port_lt : ∀ J < terms.length, portOf J < G.nP
  port_inj : ∀ J < terms.length, ∀ J' < terms.length, portOf J = portOf J' → J = J'
  tag : ∀ J < terms.length, (terms.getD J (0, ⟨[], none⟩)).1 = G.N + portOf J
  value : ∀ J < terms.length, ∀ (pubs : List F) (γ : F),
    (terms.getD J (0, ⟨[], none⟩)).2.eval (powersList γ (S.maxGamma + 1)) (fun c ↦ pubs.getD c 0) =
      G.pubFp γ (pubOf pubs) (portOf J)
  zero_ports : ∀ j < G.nP, (∀ J < terms.length, portOf J ≠ j) → ∀ (pubs : List F) (γ : F),
    G.pubFp γ (pubOf pubs) j = 0

theorem list_sum_range {α : Type} (l : List α) (g : α → F) (d : α) :
    (l.map g).sum = ∑ J ∈ range l.length, g (l.getD J d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- **The public side's fraction is `c(α)`**, where no tag is `α`. -/
theorem cFrac7 {S : CoreSpec F} {G : RecPiop.Circuit F} {pubOf : List F → ℕ → List F} {terms : List (ℕ × LinF F)}
    {portOf : ℕ → ℕ} (hP : PubSide7 S G pubOf terms portOf) (pubs : List F) (γ α : F)
    (hα : ∀ yl ∈ terms, α + S.ω yl.1 ≠ 0) :
    (phiFrac S.ω (powersList γ (S.maxGamma + 1)) pubs α terms).2 ≠ 0 ∧
      (phiFrac S.ω (powersList γ (S.maxGamma + 1)) pubs α terms).1 /
          (phiFrac S.ω (powersList γ (S.maxGamma + 1)) pubs α terms).2 =
        G.cOf S.ω (pubOf pubs) γ α := by
  obtain ⟨h2, h1⟩ := phiFrac_spec S.ω (powersList γ (S.maxGamma + 1)) pubs α terms hα
  have hne : (phiFrac S.ω (powersList γ (S.maxGamma + 1)) pubs α terms).2 ≠ 0 := by
    rw [h2]
    exact List.prod_ne_zero fun h0 ↦ by
      obtain ⟨yl, hyl, he⟩ := List.mem_map.mp h0
      exact hα yl hyl he
  refine ⟨hne, ?_⟩
  rw [h1, mul_div_cancel_left₀ _ hne, list_sum_range _ _ (0, (⟨[], none⟩ : LinF F))]
  unfold Circuit.cOf
  have hsub : (range terms.length).image portOf ⊆ range G.nP := fun j hj ↦ by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hP.port_lt J (Finset.mem_range.mp hJ))
  have hinj : Set.InjOn portOf (range terms.length : Set ℕ) := fun J hJ J' hJ' he ↦
    hP.port_inj J (Finset.mem_range.mp hJ) J' (Finset.mem_range.mp hJ') he
  rw [← Finset.sum_subset hsub (f := fun j ↦ G.pubFp γ (pubOf pubs) j / (α + S.ω (G.N + j))), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJ' := Finset.mem_range.mp hJ
    rw [hP.value J hJ' pubs γ, ← hP.tag J hJ']
  · intro j hj hnot
    rw [hP.zero_ports j (Finset.mem_range.mp hj) (fun J hJ he ↦ hnot (Finset.mem_image.mpr
      ⟨J, Finset.mem_range.mpr hJ, he⟩)) pubs γ, zero_div]


/-- **What π2v7's verifier computes** (the values the claim on `Q` and the checks read). -/
structure Out7 (F : Type) where
  wm : F
  ch : F
  y1 : F
  y2 : F
  A : F
  B : F
  cn : F
  cd : F
  num1 : F
  all : F
  z0 : F
  z1 : F
  value : F

/-- **The arithmetic of π2v7's `reduce`** after the transcript (`terms`: the public side's `(tag, value)`). -/
def CoreSpec.run7 (S : CoreSpec F) (terms : List (ℕ × LinF F)) (inp : Inputs F) : Out7 F :=
  let t := inp.t
  let w := digitsList t (S.logN + 1)
  let cells := cellsList S.ω w S.logRow inp.a
  let v0 := cells.getD 0 0
  let zt := (List.range (S.maxLogRows + 1)).map fun s ↦ zHat S.c s t
  let fracs := S.groups.map fun g ↦ fraction (groupDens S zt g)
  let gs := powersList inp.γ (S.maxGamma + 1)
  let wm := w.getD S.logN 0
  let ab := pushAB7 S gs cells v0 fracs
  let cc := phiFrac S.ω gs inp.scalars inp.α terms
  let ch := ch7 inp.α inp.s t
  let y1 := ch + t * wm
  let y2 := ch + t * (wm * wm)
  let num1 := num17 cc.1 cc.2 ab.1 ab.2 wm t inp.α inp.s inp.ξ v0
  { wm := wm, ch := ch, y1 := y1, y2 := y2, A := ab.1, B := ab.2, cn := cc.1, cd := cc.2, num1 := num1,
    all := y1 * y2 * ab.2 * wm * cc.2 * ch, z0 := t * wm * y1⁻¹, z1 := t * (wm * wm) * y2⁻¹,
    value := S.scale * t * ch * num1 * (wm * y1 * y2 * ab.2 * cc.2)⁻¹ }

section Main7

variable {n : ℕ} {S : CoreSpec F} {G : RecPiop.Circuit F} {B : QuotientSecurity.CantorBasis F n}
  {pairOf : ℕ → Block × ℕ} {portOf : ℕ → ℕ} {pubOf : List F → ℕ → List F} {terms : List (ℕ × LinF F)}

/-- **The checks and the claim on `Q` are the identity** (π2v7): the one product `all` is nonzero and the value is the
slots' combination at `(z_0, z_1)` (`H`, `q = q_0 + w_m q_1`, `G`) exactly when `Q`'s claim (`QClaim7`, at `P_v(t)` over
every pair and `c(α)` the public side's sum) holds. -/
theorem checks_claims_iff7 (hS : SpecOf S G B pairOf portOf pubOf) (hV : G.Valid)
    (hP : PubSide7 S G pubOf terms portOf) (inp : Inputs F) (ht : QuotientSecurity.sq^[G.logN] inp.t ≠ 0)
    (hα : ∀ yl ∈ terms, inp.α + S.ω yl.1 ≠ 0) (hscale : S.scale ≠ 0) (H q0 q1 G' : F) :
    ((S.run7 terms inp).all ≠ 0 ∧
      (S.run7 terms inp).value = S.scale * (inp.t * (S.run7 terms inp).wm⁻¹) *
        ((1 + (S.run7 terms inp).z0) * (1 + (S.run7 terms inp).z1) * H +
          (S.run7 terms inp).z0 * (1 + (S.run7 terms inp).z1) * q0 +
          (1 + (S.run7 terms inp).z0) * (S.run7 terms inp).z1 * q1 +
          (S.run7 terms inp).z0 * (S.run7 terms inp).z1 * G')) ↔
      G.QClaim7 (Heap.omega B) (G.cOf (Heap.omega B) (pubOf inp.scalars) inp.γ inp.α)
        (cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t) inp.s inp.ξ inp.α inp.γ inp.t H
        (q0 + QuotientSecurity.sq^[G.logN] inp.t * q1) G' := by
  have hZ : (G.zV (Heap.omega B)).eval inp.t = QuotientSecurity.sq^[G.logN] inp.t :=
    Circuit.zV_eval_eq G B hS.hn inp.t
  have hwm : (digitsList inp.t (S.logN + 1)).getD S.logN 0 = QuotientSecurity.sq^[G.logN] inp.t := by
    rw [digitsList_getD inp.t (by rw [hS.logN]; omega), hS.logN]
  have ht0 : inp.t ≠ 0 := fun h ↦ ht (by rw [← hZ, h]; exact Circuit.zV_eval_zero (Points.ofCantor B))
  obtain ⟨hBne, hpv⟩ := push_side7 hS hV inp ht
  have hω : S.ω = Heap.omega B := hS.omega
  obtain ⟨hcd, hcn⟩ := cFrac7 hP inp.scalars inp.γ inp.α hα
  have hv0 : (S.run inp).cells.getD 0 0 =
      cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t 0 := run_cells hS hV inp (Nat.two_pow_pos _)
  set wm := QuotientSecurity.sq^[G.logN] inp.t with hwmd
  set v := cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t with hvd
  set ab := pushAB7 S (powersList inp.γ (S.maxGamma + 1)) (S.run inp).cells ((S.run inp).cells.getD 0 0)
    ((S.groups).map fun g ↦ fraction (groupDens S (ztOf S inp.t) g)) with habd
  set cc := phiFrac S.ω (powersList inp.γ (S.maxGamma + 1)) inp.scalars inp.α terms with hccd
  have e_wm : (S.run7 terms inp).wm = wm := hwm
  have e_ch : (S.run7 terms inp).ch = ch7 inp.α inp.s inp.t := rfl
  have e_y1 : (S.run7 terms inp).y1 = ch7 inp.α inp.s inp.t + inp.t * wm := by
    show ch7 inp.α inp.s inp.t + inp.t * (digitsList inp.t (S.logN + 1)).getD S.logN 0 = _
    rw [hwm]
  have e_y2 : (S.run7 terms inp).y2 = ch7 inp.α inp.s inp.t + inp.t * (wm * wm) := by
    show ch7 inp.α inp.s inp.t + inp.t * ((digitsList inp.t (S.logN + 1)).getD S.logN 0 *
      (digitsList inp.t (S.logN + 1)).getD S.logN 0) = _
    rw [hwm]
  have e_B : (S.run7 terms inp).B = ab.2 := rfl
  have e_A : (S.run7 terms inp).A = ab.1 := rfl
  have e_cd : (S.run7 terms inp).cd = cc.2 := rfl
  have e_cn : (S.run7 terms inp).cn = cc.1 := rfl
  have e_all : (S.run7 terms inp).all = (ch7 inp.α inp.s inp.t + inp.t * wm) * (ch7 inp.α inp.s inp.t + inp.t * (wm * wm)) * ab.2 * wm * cc.2 *
      ch7 inp.α inp.s inp.t := by
    show _ * _ * _ * (digitsList inp.t (S.logN + 1)).getD S.logN 0 * _ * _ = _
    rw [hwm]; rfl
  have e_z0 : (S.run7 terms inp).z0 = inp.t * wm * (ch7 inp.α inp.s inp.t + inp.t * wm)⁻¹ := by
    show inp.t * (digitsList inp.t (S.logN + 1)).getD S.logN 0 * _ = _
    rw [hwm]
  have e_z1 : (S.run7 terms inp).z1 = inp.t * (wm * wm) * (ch7 inp.α inp.s inp.t + inp.t * (wm * wm))⁻¹ := by
    show inp.t * ((digitsList inp.t (S.logN + 1)).getD S.logN 0 * (digitsList inp.t (S.logN + 1)).getD S.logN 0) * _ = _
    rw [hwm]
  have e_val : (S.run7 terms inp).value = value7 S.scale cc.1 cc.2 ab.1 ab.2 wm inp.t inp.α inp.s inp.ξ (v 0) := by
    show S.scale * inp.t * ch7 inp.α inp.s inp.t * num17 cc.1 cc.2 ab.1 ab.2
      ((digitsList inp.t (S.logN + 1)).getD S.logN 0) inp.t inp.α inp.s inp.ξ ((S.run inp).cells.getD 0 0) *
      (_ * _ * _ * ab.2 * cc.2)⁻¹ = _
    rw [hwm, hv0]
    unfold value7
    rw [← e_y1, ← e_y2]
  have hcOf : G.cOf (Heap.omega B) (pubOf inp.scalars) inp.γ inp.α = cc.1 / cc.2 := by rw [← hω]; exact hcn.symm
  have hpv' : G.pvAllAt (Heap.omega B) v inp.γ inp.t = v 0 + wm * ab.1 / ab.2 := hpv
  unfold Circuit.QClaim7
  rw [hZ, hcOf, hpv', e_val, e_wm, e_z0, e_z1, e_all]
  have key := fun h1 h2 h3 ↦ claim7_iff (scale := S.scale) (Cn := cc.1) (Cd := cc.2) (A := ab.1) (B := ab.2)
    (wm := wm) (t := inp.t) (α := inp.α) (σ' := inp.s) (κ' := inp.ξ) (v0 := v 0) (H := H) (q0 := q0) (q1 := q1)
    (G := G') hscale ht0 ht hBne hcd h1 h2 h3
  have hm : inp.t * wm * wm = inp.t * (wm * wm) := mul_assoc _ _ _
  rw [hm]
  constructor
  · rintro ⟨hall, hval⟩
    have h1 := left_ne_zero_of_mul hall
    have hch := right_ne_zero_of_mul hall
    have h2 := left_ne_zero_of_mul h1
    have h3 := left_ne_zero_of_mul h2
    have h4 := left_ne_zero_of_mul h3
    have hY1 := left_ne_zero_of_mul h4
    have hY2 := right_ne_zero_of_mul h4
    exact ⟨ht, hch, hY1, hY2, (key hch hY1 hY2).mp hval⟩
  · rintro ⟨-, hch, hY1, hY2, heq⟩
    exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hY1 hY2) hBne) ht) hcd) hch,
      (key hch hY1 hY2).mpr heq⟩

/-- **The same with `RecPiop.Post27`**, for any tables' model `Mo` (π2v7): its `H`, `G` at `t` the slots' values, its `A` at
`t` the digits' (`q_0 + w_m q_1`), the setup's `σ`, `κ`, `W`'s true fold values; the fold values `a` (`2^r` of them), `κ' =
inp.ξ` and `σ' = inp.s` the round's message (`a ++ [κ', σ']`), `α, γ` round `0`'s, `t` round `1`'s, `ρ` round `2`'s. The setup's
claim is `κ' + ρ σ' = κ(t) + ρ σ(t)`. -/
theorem checks_claims_iff_post27 {St M : Type} (hS : SpecOf S G B pairOf portOf pubOf) (hV : G.Valid)
    (hP : PubSide7 S G pubOf terms portOf) (inp : Inputs F) (hα : ∀ yl ∈ terms, inp.α + S.ω yl.1 ≠ 0)
    (hscale : S.scale ≠ 0) (Mo : Model7 G (Heap.omega B) M) (pubOf' : St → ℕ → List F) (s : St)
    (hpub : pubOf' s = pubOf inp.scalars) (cW cQ : M) (ha : inp.a.length = 2 ^ G.logW) (q0t q1t : F)
    (hq : (Mo.qP cQ).eval inp.t = q0t + QuotientSecurity.sq^[G.logN] inp.t * q1t)
    (ht : QuotientSecurity.sq^[G.logN] inp.t ≠ 0) :
    ((S.run7 terms inp).all ≠ 0 ∧
        (S.run7 terms inp).value = S.scale * (inp.t * (S.run7 terms inp).wm⁻¹) *
          ((1 + (S.run7 terms inp).z0) * (1 + (S.run7 terms inp).z1) * (Mo.hP cQ).eval inp.t +
            (S.run7 terms inp).z0 * (1 + (S.run7 terms inp).z1) * q0t +
            (1 + (S.run7 terms inp).z0) * (S.run7 terms inp).z1 * q1t +
            (S.run7 terms inp).z0 * (S.run7 terms inp).z1 * (Mo.gP cQ).eval inp.t) ∧
        inp.ξ + inp.ρ * inp.s = Mo.setup.κP.eval inp.t + inp.ρ * Mo.setup.σP.eval inp.t ∧
        (S.run inp).fold = foldAt G.logW (Mo.fold cW inp.t) inp.ρ) ↔
      (QuotientSecurity.sq^[G.logN] inp.t ≠ 0 ∧
        Post27 G (Heap.omega B) Mo pubOf' s cW [inp.α, inp.γ] cQ [inp.t] (inp.a ++ [inp.ξ, inp.s]) [inp.ρ]) := by
  have key := checks_claims_iff7 hS hV hP inp ht hα hscale ((Mo.hP cQ).eval inp.t) q0t q1t ((Mo.gP cQ).eval inp.t)
  have hfv : ∀ k < 2 ^ G.logW, foldVals (inp.a ++ [inp.ξ, inp.s]) k = inp.a.getD k 0 := by
    intro k hk
    unfold foldVals
    rw [List.getD_append _ _ _ _ (by omega)]
  have hkap : kapOf G.logW (inp.a ++ [inp.ξ, inp.s]) = inp.ξ := by
    unfold kapOf
    rw [List.getD_append_right _ _ _ _ (by omega), ha, Nat.sub_self]
    rfl
  have hsig : sigOf G.logW (inp.a ++ [inp.ξ, inp.s]) = inp.s := by
    unfold sigOf
    rw [List.getD_append_right _ _ _ _ (by omega), ha, show 2 ^ G.logW + 1 - 2 ^ G.logW = 1 by omega]
    rfl
  have hcells : cellsOf G.logW (Heap.omega B) (foldVals (inp.a ++ [inp.ξ, inp.s])) inp.t =
      cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t :=
    funext fun x ↦ cellsOf_congr G.logW (Heap.omega B) hfv inp.t x
  have hfold : foldAt G.logW (foldVals (inp.a ++ [inp.ξ, inp.s])) inp.ρ =
      foldAt G.logW (fun k ↦ inp.a.getD k 0) inp.ρ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hfv k (Finset.mem_range.mp hk)]
  unfold Post27 ag
  simp only [List.getD_cons_zero, List.getD_cons_succ, hkap, hsig, hcells, hfold, hpub]
  rw [← hq] at key
  rw [run_fold hS inp]
  constructor
  · rintro ⟨hall, hval, hst, hf⟩
    exact ⟨ht, hst, key.mp ⟨hall, hval⟩, hf⟩
  · rintro ⟨-, hst, hQ, hf⟩
    obtain ⟨hall, hval⟩ := key.mpr hQ
    exact ⟨hall, hval, hst, hf⟩

theorem phiFrac_snd (ω : ℕ → F) (gs pubs : List F) (wr : F) (ts : List (ℕ × LinF F)) :
    (phiFrac ω gs pubs wr ts).2 = (ts.map fun yl ↦ wr + ω yl.1).prod := by
  cases ts with
  | nil => rfl
  | cons yl ts =>
    obtain ⟨y, l⟩ := yl
    simp only [phiFrac]
    rw [foldl_phi_snd]
    simp

/-- **The one product `all ≠ 0` carries `t ∉ V_m` and that `α` is no tag.** -/
theorem run7_all_facts (hS : SpecOf S G B pairOf portOf pubOf) (inp : Inputs F)
    (h : (S.run7 terms inp).all ≠ 0) :
    QuotientSecurity.sq^[G.logN] inp.t ≠ 0 ∧ ∀ yl ∈ terms, inp.α + S.ω yl.1 ≠ 0 := by
  have hwm : (digitsList inp.t (S.logN + 1)).getD S.logN 0 = QuotientSecurity.sq^[G.logN] inp.t := by
    rw [digitsList_getD inp.t (by rw [hS.logN]; omega), hS.logN]
  have e : (S.run7 terms inp).all = _ * _ * _ * (digitsList inp.t (S.logN + 1)).getD S.logN 0 *
      (phiFrac S.ω (powersList inp.γ (S.maxGamma + 1)) inp.scalars inp.α terms).2 * _ := rfl
  rw [e] at h
  have h1 := left_ne_zero_of_mul h
  have hcd := right_ne_zero_of_mul h1
  have h2 := left_ne_zero_of_mul h1
  have hw := right_ne_zero_of_mul h2
  refine ⟨by rw [← hwm]; exact hw, fun yl hyl h0 ↦ hcd ?_⟩
  rw [phiFrac_snd]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨yl, hyl, h0⟩)

end Main7

end RecStatement

/-- info: 'RecStatement.checks_claims_iff7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecStatement.checks_claims_iff7

/-- info: 'RecStatement.push_side7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecStatement.push_side7

/-- info: 'RecStatement.cFrac7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecStatement.cFrac7

/-- info: 'RecStatement.checks_claims_iff_post27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecStatement.checks_claims_iff_post27
