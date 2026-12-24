-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Tables
import Base.Ntt.Novel

/-!
# The honest claims hold

* **`revealedAt_eq`**: the values the prover reveals at `s` (`revealedAt`, its novel-basis evaluations
  `novelEval`, `novelEval_eq`) are `ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s)` and `σ_u(s), σ_v(s)`;
* **`holds_of_consistentAt`**: where `claimsAt` returns claims at the true values of `W`'s message and the index, and
  `T`'s message satisfies F1's identity at `s`, the three claims hold of `W`, the committed index words and `T`
  (`accepts_of_claims` the other way: every step there is an equation between nonzero multiples).
-/

@[expose] public section

set_option maxRecDepth 20000

open Finset Polynomial

namespace Membership.Completeness

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.Claims ( Holds iw)
open Base.Ntt (cubeIdx cubeIdx_lt)

attribute [local irreducible] Spec.Membership.membershipBuilder Spec.Membership.membership

/-! ## `novelEval` -/

/-- One step of `novelEval`'s fold. -/
def stepE (cur : Array E) (d : E) : Array E :=
  Array.ofFn (n := cur.size / 2) fun j ↦ cur.getD (2 * j.val) 0 + d * cur.getD (2 * j.val + 1) 0

/-- `digitsEval` is linear in its table. -/
theorem digitsEval_add_smul {m : ℕ} (f g : (Fin m → Bool) → E) (a : E) (w : Fin m → E) :
    digitsEval (fun b ↦ f b + a * g b) w = digitsEval f w + a * digitsEval g w := by
  unfold digitsEval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The fold of `novelEval`** evaluates the novel-basis polynomial of an array of `2^L` entries at digits `w`. -/
theorem foldl_stepE : ∀ (L : ℕ) (w : Fin L → E) (cur : Array E), cur.size = 2 ^ L →
    ((List.ofFn w).foldl stepE cur).getD 0 0 = digitsEval (fun b : Fin L → Bool ↦ cur.getD (cubeIdx b) 0) w
  | 0, w, cur, _ => by
    simp [digitsEval, Base.Ntt.cubeIdx]
  | L + 1, w, cur, h => by
    have hs : (stepE cur (w 0)).size = 2 ^ L := by
      unfold stepE; rw [Array.size_ofFn, h, pow_succ]; omega
    rw [List.ofFn_succ, List.foldl_cons, foldl_stepE L _ _ hs, Membership.Claims.digitsEval_cons,
      ← digitsEval_add_smul]
    congr 1
    funext b
    have hb := cubeIdx_lt b
    unfold stepE
    rw [Base.Novel.getD_ofFn _ (by rw [h, pow_succ]; omega), Base.Ntt.cubeIdx_cons,
      Base.Ntt.cubeIdx_cons]
    simp [Nat.add_comm]

/-- **`novelEval` at the digits `w`** is `digitsEval` of the entries `first + step · j`. -/
theorem novelEval_eq (coeffs : Array K) (first step L : ℕ) (w : Fin L → E) :
    novelEval coeffs first step (List.ofFn w) =
      digitsEval (fun b : Fin L → Bool ↦ ofK (coeffs.getD (first + step * cubeIdx b) 0)) w := by
  unfold novelEval
  rw [List.length_ofFn]
  rw [show (fun (cur : Array E) (d : E) ↦ Array.ofFn (n := cur.size / 2) fun j ↦
      cur.getD (2 * j.val) 0 + d * cur.getD (2 * j.val + 1) 0) = stepE from rfl,
    foldl_stepE L w _ (by rw [Array.size_ofFn])]
  congr 1
  funext b
  rw [Base.Novel.getD_ofFn _ (cubeIdx_lt b)]

/-! ## The digits -/

/-- `chain x n` lists the iterates `sq^[k] x` for `k < n`. -/
theorem chain_eq {F : Type} [Field F] : ∀ (n : ℕ) (x : F),
    Spec.Membership.chain x n = List.ofFn fun k : Fin n ↦ QuotientSecurity.sq^[(k : ℕ)] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Spec.Membership.chain, chain_eq n, List.ofFn_succ]
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ, Function.iterate_succ_apply]
    rfl

/-- `chain x (n + 1)` without its head lists `sq^[k+1] x` for `k < n`. -/
theorem chain_drop_one {F : Type} [Field F] (n : ℕ) (x : F) :
    (Spec.Membership.chain x (n + 1)).drop 1 = List.ofFn fun k : Fin n ↦ QuotientSecurity.sq^[(k : ℕ) + 1] x := by
  rw [chain_eq, List.ofFn_succ, List.drop_one, List.tail_cons]
  rfl

/-! ## The revealed values -/

/-- A polynomial of `K`-coefficients read over `E`, at `x`: its two halves at the digits `w₁(x) … w₂₂(x)`. -/
theorem eval_tab (coeffs : Array K) (x : E) :
    (Membership.F1.mapE (tablePoly (tab (m := 23) coeffs))).eval x =
      digitsEval (fun b : Fin 22 → Bool ↦ ofK (coeffs.getD (2 * cubeIdx b) 0))
          (fun k ↦ QuotientSecurity.sq^[(k : ℕ) + 1] x) +
        x * digitsEval (fun b : Fin 22 → Bool ↦ ofK (coeffs.getD (1 + 2 * cubeIdx b) 0))
          (fun k ↦ QuotientSecurity.sq^[(k : ℕ) + 1] x) := by
  show (Polynomial.map (algebraMap K E) (tablePoly (tab (m := 23) coeffs))).eval x = _
  rw [Membership.Claims.map_tablePoly, tablePoly_eval, Membership.Claims.digitsEval_cons]
  simp only [tab, Base.Ntt.cubeIdx_cons, Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  rfl

/-- The same at all `23` digits. -/
theorem eval_tab' (coeffs : Array K) (x : E) :
    (Membership.F1.mapE (tablePoly (tab (m := 23) coeffs))).eval x =
      digitsEval (fun b : Fin 23 → Bool ↦ ofK (coeffs.getD (cubeIdx b) 0))
        (fun k ↦ QuotientSecurity.sq^[(k : ℕ)] x) := by
  show (Polynomial.map (algebraMap K E) (tablePoly (tab (m := 23) coeffs))).eval x = _
  rw [Membership.Claims.map_tablePoly, tablePoly_eval]
  rfl

/-- `revealedAt` on the deployed index, its `let`s unfolded. -/
theorem revealedAt_def (uC vC : Array K) (s : E) :
    revealedAt deployedIndex uC vC s =
      let A (c : Array K) : E := novelEval c 0 2 ((Spec.Membership.chain s 23).drop 1)
      let B (c : Array K) : E := novelEval c 1 2 ((Spec.Membership.chain s 23).drop 1)
      [A uC + s * B uC, A vC + (s + 1) * B vC, (A uC + (s + 1) * B uC) + (A vC + s * B vC),
        novelEval deployedIndex.sigmaU 0 1 (Spec.Membership.chain s 23),
        novelEval deployedIndex.sigmaV 0 1 (Spec.Membership.chain s 23)] := by
  unfold revealedAt
  rw [deployedIndex_vars]

/-- **The revealed values at `s`**: `ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s)`, `σ_u(s)`, `σ_v(s)` of the first message
and the deployed index. -/
theorem revealedAt_eq (u v : Array K) (s : E) :
    revealedAt deployedIndex (coefficients 23 0 u) (coefficients 23 0 v) s =
      [(Membership.F1.mapE (msg₁ u v).u).eval s, (Membership.F1.mapE (msg₁ u v).v).eval (s + 1),
        (Membership.F1.mapE (msg₁ u v).u).eval (s + 1) + (Membership.F1.mapE (msg₁ u v).v).eval s,
        (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s,
        (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s] := by
  have hd : ∀ x : E, (fun k : Fin 22 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (x + 1)) =
      fun k : Fin 22 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] x :=
    fun x ↦ funext fun k ↦ Membership.Claims.sq_iterate_succ_add_one k x
  have hA : ∀ (c : Array K) (f : ℕ), novelEval c f 2 ((Spec.Membership.chain s 23).drop 1) =
      digitsEval (fun b : Fin 22 → Bool ↦ ofK (c.getD (f + 2 * cubeIdx b) 0))
        (fun k ↦ QuotientSecurity.sq^[(k : ℕ) + 1] s) := fun c f ↦ by
    rw [chain_drop_one, novelEval_eq]
  have hS : ∀ c : Array K, novelEval c 0 1 (Spec.Membership.chain s 23) =
      digitsEval (fun b : Fin 23 → Bool ↦ ofK (c.getD (cubeIdx b) 0)) (fun k ↦ QuotientSecurity.sq^[(k : ℕ)] s) :=
    fun c ↦ by rw [chain_eq, novelEval_eq]; simp only [zero_add, one_mul]
  have hu : (msg₁ u v).u = tablePoly (tab (m := 23) (coefficients 23 0 u)) := rfl
  have hv : (msg₁ u v).v = tablePoly (tab (m := 23) (coefficients 23 0 v)) := rfl
  have hσu : (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU =
      tablePoly (tab (m := 23) deployedIndex.sigmaU) := rfl
  have hσv : (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV =
      tablePoly (tab (m := 23) deployedIndex.sigmaV) := rfl
  rw [revealedAt_def, hu, hv, hσu, hσv, eval_tab, eval_tab, eval_tab, eval_tab, hd, eval_tab', eval_tab']
  simp only [hA, hS, zero_add]

/-! ## The claims -/

variable {st : Statement} {α s t r x c sum nU nV : E} {cl : Claims}

/-- The multilinear extension at `s`'s coordinates is the table's polynomial at `s` over `normProd s`, off a
degenerate `s`. -/
theorem mle_coordFn (ND : Membership.Claims.NonDeg α s t nU nV) (c : (Fin 23 → Bool) → E) :
    mle c (Membership.Claims.coordFn s) = (tablePoly c).eval s / Membership.Claims.normProd s :=
  mle_eq_tablePoly_eval c s (fun k => ND.one_add k k.isLt)

/-- **The witness claim holds** of `W` where `x, c, sum` are the true values of `W`'s message at `s`, off a
degenerate `s`. -/
theorem witness_holds (W : Vector K (2 ^ 26)) (ND : Membership.Claims.NonDeg α s t nU nV)
    (hx : x = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval s)
    (hc : c = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval (s + 1))
    (hsum : sum = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval (s + 1) +
      (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval s) :
    Holds W (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).witness := by
  have hN1 := Membership.Claims.normProd'_ne_zero ND.one_add
  have hpt : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).witness.point =
      List.ofFn (Fin.insertNth (19 : Fin 26) 1 (Fin.insertNth (19 : Fin 25) 0 (Membership.Claims.witnessData s t) :
        Fin 25 → E) : Fin 26 → E) := Membership.Claims.witnessPoint_eq s t
  rw [Membership.Claims.holds_iff_mle W _ _ hpt, Membership.Claims.witness_mle,
    Membership.Claims.witness_data_mle W s t ND.one_add]
  have hval : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).witness.value =
      (Membership.Claims.normProd' s)⁻¹ * (1 + t + s)⁻¹ * ((1 + t * t) * x + t * t * c + (t + t * t) * sum) := by
    rw [← Membership.Claims.nRest_eq]; rfl
  rw [hval]
  have hw := Membership.Claims.wRead_trueVals Membership.F0.wiring W s t (Membership.F1.conicC0 t s)
  have hk := Membership.F1.wRead_conic t s ND.conic
    (Membership.F1.trueVals (Membership.Claims.readW Membership.F0.wiring W).1 s)
  unfold Membership.F1.conicC0 at hw hk
  rw [hw] at hk
  simp only [Membership.F1.trueVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hk
  rw [← hx, ← hc, ← hsum] at hk
  have hT := ND.conic
  rw [div_eq_iff hN1]
  apply mul_left_cancel₀ hT
  rw [hk]
  field_simp

/-- **The wiring claim holds** of the committed index words where `nU, nV` are `σ_u(s), σ_v(s)` of the deployed
index, off a degenerate `s`. -/
theorem wiring_holds (ND : Membership.Claims.NonDeg α s t nU nV)
    (hu : nU = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s)
    (hv : nV = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s) :
    Holds iw (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).wiring := by
  have hcE := mle_coordFn ND
  have hpt : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).wiring.point =
      List.ofFn (Fin.snoc (Membership.Claims.coordFn s) r : Fin 24 → E) := Membership.Claims.wiringPoint_eq s r
  rw [Membership.Claims.holds_iff_mle iw _ _ hpt, Membership.Claims.wiring_mle, hcE, hcE]
  have hval : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).wiring.value =
      (Membership.Claims.normProd s)⁻¹ * ((1 + r) * nU + r * nV) := by
    rw [← Membership.Claims.nAll_eq]; rfl
  rw [hval, hu, hv]
  have hsu : (Membership.F1.mapE (E := E)
      (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s =
      (tablePoly fun b ↦ ofK (Membership.Claims.suTab b)).eval s := by
    show (Polynomial.map (algebraMap K E) (tablePoly Membership.Claims.suTab)).eval s = _
    rw [Membership.Claims.map_tablePoly]; rfl
  have hsv : (Membership.F1.mapE (E := E)
      (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s =
      (tablePoly fun b ↦ ofK (Membership.Claims.svTab b)).eval s := by
    show (Polynomial.map (algebraMap K E) (tablePoly Membership.Claims.svTab)).eval s = _
    rw [Membership.Claims.map_tablePoly]; rfl
  rw [hsu, hsv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **The copy claim holds** of `T` where `x, c, sum, nU, nV` are the true values at `s` and `T`'s message
satisfies F1's identity at `s`, off a degenerate `s`. -/
theorem copy_holds (W : Vector K (2 ^ 26)) (T : Vector K (2 ^ 28)) (ND : Membership.Claims.NonDeg α s t nU nV)
    (hx : x = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval s)
    (hc : c = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval (s + 1))
    (hsum : sum = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval (s + 1) +
      (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval s)
    (hu : nU = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s)
    (hv : nV = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s)
    (hcons : Membership.F1.ConsistentAt5 y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (Membership.Claims.readW Membership.F0.wiring W).1
      (Membership.Claims.readT Membership.F0.wiring T).1 α s) :
    Holds T (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).copy := by
  have hcE := mle_coordFn ND
  -- F1's identity at `s`, through the copy check with the true values
  have hcc := (Membership.F1.copyCheck_true y3 _ _ _ _ α s).mpr hcons
  rw [← hu, ← hv] at hcc
  unfold Membership.F1.trueTriple at hcc
  rw [← hx, ← hc] at hcc
  unfold Membership.F1.copyCheck at hcc
  dsimp only at hcc
  have hg : algebraMap K E ((Membership.Claims.params Membership.F0.wiring).γ + 1) = Membership.Claims.gammaE := by
    rw [← Membership.Claims.gamma1_eq]; rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hcc
  rw [show Membership.F0.stmtOf st = fun k ↦ anchorValues st.words k.val from rfl] at hcc
  rw [← hsum, Membership.Claims.kap_eq (wiring := Membership.F0.wiring) (fun _ ↦ rfl) st.words s x ND.pins,
    Membership.Claims.vRows1_eval, hg] at hcc
  simp only [Membership.F1.qPoly, Membership.F1.xhPoly, Membership.F1.zeta, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Membership.Claims.vT'_eval, Membership.Claims.readT_A₀,
    Membership.Claims.readT_A₁, Membership.Claims.readT_B₀, Membership.Claims.readT_B₁] at hcc
  have hpt : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).copy.point =
      List.ofFn (Membership.Claims.copyFn s limbCoordinates.1.1 limbCoordinates.1.2
        (Membership.Claims.wk s 23 * s * (1 + Membership.Claims.wk s 23 * s)⁻¹)
        ((α + s) * (α + nU) * ((α + s + Membership.Claims.gammaE) * (α + nV)) *
          (Membership.Claims.wk s 23 * s + (α + s) * (α + nU) *
            ((α + s + Membership.Claims.gammaE) * (α + nV)))⁻¹)) :=
    Membership.Claims.copyPoint_eq _ _ _ _ _
  rw [Membership.Claims.holds_iff_mle T _ _ hpt]
  unfold Membership.Claims.copyFn
  rw [Membership.Claims.copy_mle]
  dsimp only
  rw [Membership.Claims.slots_mle, Membership.Claims.slots_mle, Membership.Claims.slots_mle,
    Membership.Claims.slots_mle, hcE, hcE, hcE, hcE]
  have hval : (Membership.Claims.claimsBody st.words α s t r x c sum nU nV).copy.value =
      limbCoordinates.2 * (Membership.Claims.normProd s)⁻¹ * (1 + Membership.Claims.wk s 23 * s)⁻¹ * s *
        (x * (s + nU) * ((α + s + Membership.Claims.gammaE) * (α + nV)) +
          c * (s + Membership.Claims.gammaE + nV) * ((α + s) * (α + nU)) +
          y3 * (Membership.Claims.wk s 23 * Membership.Claims.pinnedAt st.words s x *
            ((α + s + Membership.Claims.gammaE) * (α + nV)) +
            Membership.Claims.rowsNextAt s * (sum + c + x * c))) *
        (Membership.Claims.wk s 23 * s + (α + s) * (α + nU) *
          ((α + s + Membership.Claims.gammaE) * (α + nV)))⁻¹ := by
    rw [← Membership.Claims.nAll_eq]; rfl
  rw [hval, Membership.Claims.wk_eq s (by norm_num)]
  have hz := ND.zeta
  have hcp := ND.copy
  rw [Membership.Claims.one_add_div_self hz, Membership.Claims.one_add_div_add hcp]
  set z := QuotientSecurity.sq^[23] s
  set dd := (α + s) * (α + nU) * ((α + s + Membership.Claims.gammaE) * (α + nV))
  set R := x * (s + nU) * ((α + s + Membership.Claims.gammaE) * (α + nV)) +
    c * (s + Membership.Claims.gammaE + nV) * ((α + s) * (α + nU)) +
    y3 * (z * Membership.Claims.pinnedAt st.words s x * ((α + s + Membership.Claims.gammaE) * (α + nV)) +
      Membership.Claims.rowsNextAt s * (sum + c + x * c))
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have key : z * s * ((tablePoly (Membership.Claims.tCol T false false)).eval s +
        z * s * (tablePoly (Membership.Claims.tCol T true false)).eval s) +
      dd * ((tablePoly (Membership.Claims.tCol T false true)).eval s +
        z * s * (tablePoly (Membership.Claims.tCol T true true)).eval s) = s * R := by
    linear_combination hcc - s * R * two
  linear_combination (z * s + dd)⁻¹ * (1 + z * s)⁻¹ * limbCoordinates.2 * (Membership.Claims.normProd s)⁻¹ * key


/-- **The three claims hold** where `claimsAt` returns them at the true values of `W`'s message and the deployed
index at `s`, and `T`'s message satisfies F1's identity at `s`. -/
theorem holds_of_consistentAt (W : Vector K (2 ^ 26)) (T : Vector K (2 ^ 28))
    (h : claimsAt logRows st.words α s t r x c sum nU nV = some cl)
    (hx : x = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval s)
    (hc : c = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval (s + 1))
    (hsum : sum = (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.u).eval (s + 1) +
      (Membership.F1.mapE (Membership.Claims.readW Membership.F0.wiring W).1.v).eval s)
    (hu : nU = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s)
    (hv : nV = (Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s)
    (hcons : Membership.F1.ConsistentAt5 y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (Membership.Claims.readW Membership.F0.wiring W).1
      (Membership.Claims.readT Membership.F0.wiring T).1 α s) :
    Holds W cl.witness ∧ Holds iw cl.wiring ∧ Holds T cl.copy := by
  rw [Membership.Claims.claimsAt_eq] at h
  split_ifs at h with hdeg
  obtain rfl := (Option.some.inj h).symm
  have ND := Membership.Claims.nonDeg_of hdeg
  exact ⟨witness_holds W ND hx hc hsum, wiring_holds ND hu hv, copy_holds W T ND hx hc hsum hu hv hcons⟩

end Membership.Completeness

/-- info: 'Membership.Completeness.revealedAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.revealedAt_eq

/-- info: 'Membership.Completeness.holds_of_consistentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.holds_of_consistentAt

end
