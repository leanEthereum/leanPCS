module

public import Pi2.Contract.Values
import Base.Facts

/-!
# The reduction with the block fold (S32)

The replay's `reduceBlockR` simulates `Spec.Pi2.reduceBlockWith` at Keccak-f[1600]: `at_t`'s indicators by runs
(`runGroupR_is`), `block_cells` (`blockCellsR_is`), `block_atoms` (`blockAtomsR_is`), `formula_weighted` and
`pushes_weighted` (`weightedR_is`, `pushesWeightedR_is`), `σ(t)` solved, and the claims (`Sim.reduceBlock`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm Spec.Field LeanPcs.Field LeanPcs.Common

/-- `o · x`, `x` if `o` is none. -/
def optMul (o : Option E) (x : E) : E :=
  match o with
  | none => x
  | some n => n * x

/-- A run's numerator, none if it is one. -/
def numOf (c : K) : Option E := if c = 1 then none else some (kE c)

/-- A group's running fraction with one more run. -/
def combine (acc : Option (Option E × E)) (n : Option E) (d : E) : Option (Option E × E) :=
  some (match acc with
    | none => (n, d)
    | some (an, ad) => (some (optMul an d + optMul n ad), ad * d))

/-- One run's step of a group's indicators, on `E` (`at_t`). -/
def runStep (spec : VerifierSpec) (zt : Array E) (acc : Option (Option E × E)) (run : IndicatorRun) :
    Option (Option E × E) :=
  let pair := spec.pairs.getD run.pair default
  combine acc (numOf (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K)))
    (run.steps.foldl (fun z kap ↦ z * (z + kE kap)) (at! zt pair.logRows + kE pair.z))

/-- A group's indicators by runs, on `E`. -/
def runGroup (spec : VerifierSpec) (zt : Array E) (runs : List IndicatorRun) : Option E × E :=
  (runs.foldl (runStep spec zt) none).getD (none, 1)

theorem atT_eq (spec : VerifierSpec) (scalars : Array E) (alpha gamma t : E) : atT spec scalars alpha gamma t =
    ⟨digits t spec.logN, blockVanishing spec t, spec.runs.map (runGroup spec (blockVanishing spec t)),
      at! (powers gamma (spec.maxGamma + 1)),
      (publicSide spec scalars alpha (at! (powers gamma (spec.maxGamma + 1)))).1,
      (publicSide spec scalars alpha (at! (powers gamma (spec.maxGamma + 1)))).2⟩ := by
  unfold atT runGroup runStep combine numOf optMul
  rfl

/-- The sum plan's atoms, on `E`. -/
def atomsE (plan : SumPlan) (p q : Array E) : Array E :=
  let atoms := plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p
  plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b)) atoms

/-- The atoms, if the spec has a sum plan. -/
def atomsOf (spec : VerifierSpec) (p q : Array E) : Array E :=
  match spec.sums with
  | none => #[]
  | some plan => atomsE plan p q

/-- A group's value in the block fold's last check, on `E`. -/
def groupWeighted (spec : VerifierSpec) (atoms : Array E) (gammas : Nat → E) (p q : Array E) (k : E) (g : Group)
    (gi : Nat) : E :=
  match spec.sums.bind fun plan ↦ plan.groups.getD gi none with
  | some (constant, set) => set.foldl (fun acc a ↦ acc + at! atoms a) 0 + k * kE constant
  | none => g.formula.weighted (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) gammas k

theorem pushesWeighted_eq (spec : VerifierSpec) (at_ : AtT) (p q : Array E) (k : E) :
    pushesWeighted spec at_ p q k =
      fractionOf (kappaShareWeighted spec (at! at_.zt 0) k ((spec.groups.zip at_.groups).zipIdx.foldl (fun acc x ↦
        addFraction acc (optMul x.1.2.1 (groupWeighted spec (atomsOf spec p q) at_.gammas p q k x.1.1 x.2 +
          at! p 0)) x.1.2.2) none)) := by
  unfold pushesWeighted groupWeighted atomsOf atomsE optMul
  rcases spec.sums with _ | plan <;> rfl

theorem blockCells_eq (we be : Array E) (r : Nat) : blockCells we be r =
    (((List.range (r - 1)).reverse.foldl (fun layer l ↦ layer.zipIdx.flatMap (Ctx.parentCells we l)) [be, be]).map
      fun v ↦ at! v 0).toArray := rfl

/-- The reduction's result with the block fold. -/
def blockResult (spec : VerifierSpec) (head : Head) (b : Array E) (x rho sigmaT : E) (quotient : Spec.Pi2.Claim) :
    Reduced :=
  let w := digits head.t spec.logN
  let r := spec.logRow
  { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
    publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
    witnessOod := head.witnessOod, quotientOod := head.quotientOod
    witness := witnessByValues b rho (w.set! (r - 1) (at! w (r - 1) + x)) (r - 1) spec.logN, quotient
    setup := (padded (w.toList.take spec.logN) (stackVars spec.logN).2.2, sigmaT) }

theorem reduceBlockWith_eq (spec : VerifierSpec) (head : Head) :
    reduceBlockWith keccakPerm spec head =
      (nextScalars 4 >>= fun c ↦ sampleWith keccakPerm >>= fun x ↦ nextScalars (2 ^ (spec.logRow - 1)) >>= fun bs ↦
        sampleWith keccakPerm >>= fun rho ↦
        let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
        let u := blockCells at_.w bs.toArray spec.logRow
        let atoms := blockAtoms u x
        let nd := pushesWeighted spec at_ atoms.1 u atoms.2
        let solve := head.t * at_.cDen * nd.2 * at! atoms.1 0
        requireNonzero solve >>= fun _ ↦
        let sigmaT := head.t + (c.getD 0 0 + x * (c.getD 1 0 + x * (c.getD 2 0 + x * c.getD 3 0)) +
          head.t * at_.cDen * at_.w.back! * (head.alpha + head.t) * nd.1) * solve⁻¹
        quotientClaim at_.w head.alpha head.t sigmaT nd.2 at_.cDen
            (fun z _ _ cH ↦ z * cH * at_.cNum * nd.2 + (c.getD 1 0 + c.getD 2 0 + c.getD 3 0)) >>= fun quotient ↦
          Pure.pure (blockResult spec head bs.toArray x rho sigmaT quotient)) := rfl

/-- `γ`'s first power is one. -/
theorem powers_zero (x : E) (n : Nat) : at! (powers x (n + 1)) 0 = 1 := by
  have key : ∀ (l : List Nat) (out : Array E) (p : E), out[0]? = some 1 →
      (l.foldl (fun (acc : Array E × E) (_ : Nat) ↦ (acc.1.push acc.2, acc.2 * x)) (out, p)).1[0]? = some 1 := by
    intro l
    induction l with
    | nil => intro out p h; exact h
    | cons a l ih =>
      intro out p h
      rw [List.foldl_cons]
      apply ih
      have hs : 0 < out.size := by
        rcases Nat.eq_zero_or_pos out.size with h0 | h0
        · rw [Array.getElem?_eq_none (by omega)] at h; cases h
        · exact h0
      dsimp only
      rw [Array.getElem?_push]
      split
      · omega
      · exact h
  have e : powers x (n + 1) = ((List.range n).map Nat.succ |>.foldl
      (fun (acc : Array E × E) (_ : Nat) ↦ (acc.1.push acc.2, acc.2 * x)) (#[1], 1 * x)).1 := by
    unfold powers
    rw [List.range_succ_eq_map, List.foldl_cons]
    rfl
  rw [at!, e, Array.getD_eq_getD_getElem?, key _ _ _ rfl]
  rfl
namespace Ctx

variable (C : Ctx)

/-- An optional node. -/
def OptIs : Option Nat → Option E → Prop
  | none, none => True
  | some i, some e => C.Is i e
  | _, _ => False

/-- A group's running fraction by runs. -/
def RunAcc : Option (Option Nat × Nat) → Option (Option E × E) → Prop
  | none, none => True
  | some (n, d), some (ne, de) => C.OptIs n ne ∧ C.Is d de
  | _, _ => False

theorem optMulR_is {o : Option Nat} {oe : Option E} (ho : C.OptIs o oe) {x : Nat} {xe : E} (hx : C.Is x xe) :
    Holds (optMulR C.ix o x) fun k ↦ C.Is k (optMul oe xe) := by
  rcases o with _ | n <;> rcases oe with _ | ne <;> simp only [OptIs] at ho
  · exact Holds.some hx
  · exact C.mul_is ho hx

theorem runStepR_is (spec : VerifierSpec) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte)
    {acc : Option (Option Nat × Nat)} {accE : Option (Option E × E)} (h : C.RunAcc acc accE) (run : IndicatorRun) :
    Holds (runStepR C.ix spec zt acc run) fun r ↦ C.RunAcc r (runStep spec zte accE run) := by
  unfold runStepR runStep
  apply Holds.bind
  refine (C.atR_is hz _).weaken fun a ha ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun b hb ↦ ?_
  apply Holds.bind
  refine (C.add_is ha hb).weaken fun x hx ↦ ?_
  apply Holds.bind
  refine (holds_foldlM (R := C.Is) (F := fun z kap ↦ z * (z + kE kap)) _ (fun kap _ z ze hz' ↦ ?_) _ _ hx).weaken
    fun d hd ↦ ?_
  · apply Holds.bind
    refine (C.cnst_is _).weaken fun c hc ↦ ?_
    apply Holds.bind
    exact (C.add_is hz' hc).weaken fun s hs ↦ C.mul_is hz' hs
  apply Holds.bind
  have hn : Holds (numOfR C.ix (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K))) fun n ↦
      C.OptIs n (numOf (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K))) := by
    unfold numOfR numOf
    split_ifs
    · exact Holds.some trivial
    · exact Holds.map (C.cnst_is _)
  refine hn.weaken fun n hn' ↦ ?_
  unfold combineR combine
  rcases acc with _ | ⟨an, ad⟩ <;> rcases accE with _ | ⟨ane, ade⟩ <;> simp only [RunAcc] at h
  · exact Holds.some ⟨hn', hd⟩
  · apply Holds.bind
    refine (C.optMulR_is h.1 hd).weaken fun l hl ↦ ?_
    apply Holds.bind
    refine (C.optMulR_is hn' h.2).weaken fun r hr ↦ ?_
    apply Holds.bind
    refine (C.add_is hl hr).weaken fun s hs ↦ ?_
    apply Holds.bind
    exact (C.mul_is h.2 hd).weaken fun m hm ↦ Holds.pure ⟨hs, hm⟩

theorem runGroupR_is (spec : VerifierSpec) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte)
    (runs : List IndicatorRun) :
    Holds (runGroupR C.ix spec zt runs) fun r ↦ C.OptIs r.1 (runGroup spec zte runs).1 ∧
      C.Is r.2 (runGroup spec zte runs).2 := by
  unfold runGroupR runGroup
  apply Holds.bind
  refine (holds_foldlM (R := C.RunAcc) (F := runStep spec zte) _ (fun run _ acc accE h ↦
    C.runStepR_is spec hz h run) none none trivial).weaken fun acc hacc ↦ ?_
  generalize List.foldl (runStep spec zte) none runs = accE at hacc ⊢
  rcases acc with _ | ⟨n, d⟩ <;> rcases accE with _ | ⟨ne, de⟩ <;> simp only [RunAcc] at hacc
  · exact Holds.none
  · exact Holds.some ⟨hacc.1, hacc.2⟩

/-! ## `formula_weighted`, `pushes_weighted`, `block_cells`, `block_atoms` -/

variable {gs : Array Nat} {ge : Array E}

theorem addConstR_is (hg : C.IsA gs ge) {x : Nat} {xe : E} (hx : C.Is x xe) (c : Option Coeff)
    {y : Nat → Option Nat} {ye : E → E} (hy : ∀ {n : Nat} {e : E}, C.Is n e → Holds (y n) fun r ↦ C.Is r (ye e)) :
    Holds (addConstR C.ix gs x c y) fun r ↦ C.Is r (match c with
      | none => xe
      | some c => xe + ye (c.eval (at! ge))) := by
  unfold addConstR
  rcases c with _ | c
  · exact Holds.pure hx
  · apply Holds.bind
    refine (C.coeffR_is hg c).weaken fun cc hcc ↦ ?_
    apply Holds.bind
    refine (hy hcc).weaken fun m hm ↦ ?_
    exact C.add_is hx hm

theorem coeffMulR_is (hg : C.IsA gs ge) (hg0 : at! ge 0 = 1) (c : Coeff) {x : Nat} {xe : E} (hx : C.Is x xe) :
    Holds (coeffMulR C.ix gs c x) fun r ↦ C.Is r (c.eval (at! ge) * xe) := by
  unfold coeffMulR
  by_cases h1 : c.isOne = true
  · have hc : c = Coeff.one := by simpa [Coeff.isOne] using h1
    have hce : c.eval (at! ge) = 1 := by
      rw [hc]
      show (1 : E) * at! ge 0 = 1
      rw [hg0, one_mul]
    simp only [h1, ↓reduceIte]
    rw [hce, one_mul]
    exact Holds.pure hx
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    apply Holds.bind
    refine (C.coeffR_is hg c).weaken fun cc hcc ↦ ?_
    exact C.mul_is hcc hx

omit C in
/-- A product's term in `Formula.weighted`, on `E`. -/
def weightedProduct (p q gammas : Nat → E) (k : E) (a b : Lin) : E :=
  let aP := (⟨a.terms, none⟩ : Lin).eval p gammas
  let x := aP * (⟨b.terms, none⟩ : Lin).eval q gammas
  let x := match b.constant with
    | none => x
    | some bc => x + bc.eval gammas * aP
  match a.constant with
  | none => x
  | some ac =>
    let x := x + ac.eval gammas * (⟨b.terms, none⟩ : Lin).eval p gammas
    match b.constant with
    | none => x
    | some bc => x + k * ac.eval gammas * bc.eval gammas

theorem weightedProductR_is (hg : C.IsA gs ge) {p q : Nat → Option Nat} {pe qe : Nat → E}
    (hp : ∀ i, Holds (p i) fun k ↦ C.Is k (pe i)) (hq : ∀ i, Holds (q i) fun k ↦ C.Is k (qe i))
    {k : Nat} {ke : E} (hk : C.Is k ke) (a b : Lin) :
    Holds (weightedProductR C.ix p q gs k a b) fun r ↦ C.Is r (weightedProduct pe qe (at! ge) ke a b) := by
  unfold weightedProductR weightedProduct
  apply Holds.bind
  refine (C.linR_is hg ⟨a.terms, none⟩ hp).weaken fun aP haP ↦ ?_
  apply Holds.bind
  refine (C.linR_is hg ⟨b.terms, none⟩ hq).weaken fun bQ hbQ ↦ ?_
  apply Holds.bind
  refine (C.mul_is haP hbQ).weaken fun x0 hx0 ↦ ?_
  apply Holds.bind
  refine (C.addConstR_is hg hx0 b.constant (ye := (· * _)) fun hn ↦ C.mul_is hn haP).weaken fun x1 hx1 ↦ ?_
  rcases hac : a.constant with _ | ac
  · exact Holds.pure hx1
  · apply Holds.bind
    refine (C.coeffR_is hg ac).weaken fun ca hca ↦ ?_
    apply Holds.bind
    refine (C.linR_is hg ⟨b.terms, none⟩ hp).weaken fun bP hbP ↦ ?_
    apply Holds.bind
    refine (C.mul_is hca hbP).weaken fun m hm ↦ ?_
    apply Holds.bind
    refine (C.add_is hx1 hm).weaken fun x2 hx2 ↦ ?_
    refine (C.addConstR_is hg hx2 b.constant (ye := fun e ↦ ke * ac.eval (at! ge) * e) fun hn ↦ ?_).weaken
      fun r hr ↦ ?_
    · apply Holds.bind
      refine (C.coeffR_is hg ac).weaken fun ca' hca' ↦ ?_
      apply Holds.bind
      refine (C.mul_is hk hca').weaken fun m1 hm1 ↦ ?_
      exact C.mul_is hm1 hn
    · generalize b.constant = ob at hr ⊢
      rcases ob with _ | bc <;> exact hr

theorem weightedR_is (hg : C.IsA gs ge) (hg0 : at! ge 0 = 1) (f : Formula) {p q : Nat → Option Nat}
    {pe qe : Nat → E} (hp : ∀ i, Holds (p i) fun k ↦ C.Is k (pe i)) (hq : ∀ i, Holds (q i) fun k ↦ C.Is k (qe i))
    {k : Nat} {ke : E} (hk : C.Is k ke) :
    Holds (weightedR C.ix f p q gs k) fun r ↦ C.Is r (f.weighted pe qe (at! ge) ke) := by
  unfold weightedR Formula.weighted
  apply Holds.bind
  refine (C.linR_is hg ⟨f.lin.terms, none⟩ hp).weaken fun i0 hi0 ↦ ?_
  apply Holds.bind
  refine (C.addConstR_is hg hi0 f.lin.constant (ye := (ke * ·)) fun hn ↦ C.mul_is hk hn).weaken
    fun init hinit ↦ ?_
  have hinit' : C.Is init ((⟨f.lin.terms, none⟩ : Lin).eval pe (at! ge) + match f.lin.constant with
      | none => 0
      | some c => ke * c.eval (at! ge)) := by
    generalize f.lin.constant = oc at hinit ⊢
    rcases oc with _ | c
    · rw [add_zero]; exact hinit
    · exact hinit
  refine holds_foldlM (R := C.Is) _ (fun ⟨c, a, b⟩ _ acc accE h ↦ ?_) _ _ hinit'
  show Holds _ fun r ↦ C.Is r (accE + c.eval (at! ge) * weightedProduct pe qe (at! ge) ke a b)
  apply Holds.bind
  refine (C.weightedProductR_is hg hp hq hk a b).weaken fun x hx ↦ ?_
  apply Holds.bind
  refine (C.coeffMulR_is hg hg0 c hx).weaken fun m hm ↦ ?_
  exact C.add_is h hm

theorem plannedWeightedR_is {atoms : Array Nat} {atomsE : Array E} (ha : C.IsA atoms atomsE) (constant : K)
    (set : List Nat) {k : Nat} {ke : E} (hk : C.Is k ke) :
    Holds (plannedWeightedR C.ix atoms constant set k) fun r ↦
      C.Is r (set.foldl (fun acc a ↦ acc + at! atomsE a) 0 + ke * kE constant) := by
  unfold plannedWeightedR
  apply Holds.bind
  refine (C.cnst_is 0).weaken fun z hz ↦ ?_
  apply Holds.bind
  refine (holds_foldlM (R := C.Is) (F := fun acc a ↦ acc + at! atomsE a) _ (fun a _ x xe h ↦ ?_) _ _
    hz).weaken fun sum hsum ↦ ?_
  · apply Holds.bind
    exact (C.atR_is ha a).weaken fun v hv ↦ C.add_is h hv
  · split_ifs with h0 h1
    · subst h0
      refine Holds.pure ?_
      rw [show kE 0 = 0 from map_zero ofKHom, mul_zero, add_zero]
      exact hsum
    · subst h1
      rw [show kE 1 = 1 from map_one ofKHom, mul_one]
      exact C.add_is hsum hk
    · apply Holds.bind
      refine (C.cnst_is _).weaken fun c hc ↦ ?_
      apply Holds.bind
      refine (C.mul_is hk hc).weaken fun m hm ↦ ?_
      exact C.add_is hsum hm

theorem kappaShareWeightedR_is (spec : VerifierSpec) {t : Nat} {te : E} (ht : C.Is t te) {k : Nat} {ke : E}
    (hk : C.Is k ke) {acc : Option (Nat × Nat)} {accE : Option (E × E)} (h : C.IsF acc accE) :
    Holds (kappaShareWeightedR C.ix spec t k acc) fun r ↦ C.IsF r (kappaShareWeighted spec te ke accE) := by
  unfold kappaShareWeightedR kappaShareWeighted
  refine holds_foldlM (R := C.IsF) _ (fun ⟨pair, kap⟩ _ a b h ↦ ?_) _ _ h
  apply Holds.bind
  refine (C.cnst_is _).weaken fun v hv ↦ ?_
  apply Holds.bind
  refine (C.mul_is hk hv).weaken fun m hm ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun z hz ↦ ?_
  apply Holds.bind
  refine (C.add_is ht hz).weaken fun d hd ↦ ?_
  exact C.addFractionR_is h hm hd

theorem atomsR_is (plan : SumPlan) {p q : Array Nat} {pe qe : Array E} (hp : C.IsA p pe) (hq : C.IsA q qe) :
    Holds (atomsR C.ix plan p q) fun a ↦ C.IsA a (atomsE plan pe qe) := by
  unfold atomsR atomsE
  apply Holds.bind
  refine (holds_foldlM (R := C.IsA) (F := fun (atoms : Array E) (ab : Nat × Nat) ↦
      atoms.push (at! pe ab.1 * at! qe ab.2)) _ (fun ab _ x xe h ↦ ?_) _ _ hp).weaken fun at1 h1 ↦ ?_
  · apply Holds.bind
    refine (C.atR_is hp ab.1).weaken fun u hu ↦ ?_
    apply Holds.bind
    refine (C.atR_is hq ab.2).weaken fun v hv ↦ ?_
    apply Holds.bind
    exact (C.mul_is hu hv).weaken fun m hm ↦ Holds.pure (Ctx.IsA.push C h hm)
  · refine holds_foldlM (R := C.IsA) (F := fun (atoms : Array E) (ab : Nat × Nat) ↦
      atoms.push (at! atoms ab.1 + at! atoms ab.2)) _ (fun ab _ x xe h ↦ ?_) _ _ h1
    apply Holds.bind
    refine (C.atR_is h ab.1).weaken fun u hu ↦ ?_
    apply Holds.bind
    refine (C.atR_is h ab.2).weaken fun v hv ↦ ?_
    apply Holds.bind
    exact (C.add_is hu hv).weaken fun m hm ↦ Holds.pure (Ctx.IsA.push C h hm)

theorem groupWeightedR_is (spec : VerifierSpec) {atoms : Array Nat} {atomsE : Array E} (ha : C.IsA atoms atomsE)
    (hg : C.IsA gs ge) (hg0 : at! ge 0 = 1) {p q : Array Nat} {pe qe : Array E} (hp : C.IsA p pe) (hq : C.IsA q qe)
    {k : Nat} {ke : E} (hk : C.Is k ke) (grp : Group) (gi : Nat) :
    Holds (groupWeightedR C.ix spec atoms gs p q k grp gi) fun r ↦
      C.Is r (groupWeighted spec atomsE (at! ge) pe qe ke grp gi) := by
  unfold groupWeightedR groupWeighted
  rcases spec.sums.bind fun plan ↦ plan.groups.getD gi none with _ | ⟨constant, set⟩
  · exact C.weightedR_is hg hg0 grp.formula (fun c ↦ C.atR_is hp _) (fun c ↦ C.atR_is hq _) hk
  · exact C.plannedWeightedR_is ha constant set hk

theorem pushesWeightedR_is (spec : VerifierSpec) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte)
    (hg : C.IsA gs ge) (hg0 : at! ge 0 = 1) {groups : List (Option Nat × Nat)} {groupsE : List (Option E × E)}
    (hgr : List.Forall₂ (fun (r : Option Nat × Nat) (e : Option E × E) ↦ C.OptIs r.1 e.1 ∧ C.Is r.2 e.2) groups
      groupsE) {p q : Array Nat} {pe qe : Array E} (hp : C.IsA p pe) (hq : C.IsA q qe) {k : Nat} {ke : E}
    (hk : C.Is k ke) (at_ : AtT) (hzt : at_.zt = zte) (hgs : at_.gammas = at! ge) (hgroups : at_.groups = groupsE) :
    Holds (pushesWeightedR C.ix spec zt gs groups p q k) fun r ↦
      C.Is r.1 (pushesWeighted spec at_ pe qe ke).1 ∧ C.Is r.2 (pushesWeighted spec at_ pe qe ke).2 := by
  rw [pushesWeighted_eq, hzt, hgs, hgroups]
  unfold pushesWeightedR
  apply Holds.bind
  refine (C.atR_is hp 0).weaken fun v0 hv0 ↦ ?_
  apply Holds.bind
  refine (show Holds (atomsOfR C.ix spec p q) fun a ↦ C.IsA a (atomsOf spec pe qe) from ?_).weaken
    fun atoms hatoms ↦ ?_
  · unfold atomsOf atomsOfR
    rcases spec.sums with _ | plan
    · exact Holds.pure List.Forall₂.nil
    · exact C.atomsR_is plan hp hq
  apply Holds.bind
  refine (holds_foldlM₂ (R := C.IsF) (S := fun (x : (Group × (Option Nat × Nat)) × Nat)
      (y : (Group × (Option E × E)) × Nat) ↦ (x.1.1 = y.1.1 ∧ (C.OptIs x.1.2.1 y.1.2.1 ∧
      C.Is x.1.2.2 y.1.2.2)) ∧ x.2 = y.2)
    (F := fun (acc : Option (E × E)) (x : (Group × (Option E × E)) × Nat) ↦ addFraction acc
      (optMul x.1.2.1 (groupWeighted spec (atomsOf spec pe qe) (at! ge) pe qe ke x.1.1 x.2 + at! pe 0)) x.1.2.2)
    (Base.forall₂_zipIdx (forall₂_zip spec.groups hgr) 0) (fun x y hxy acc accE h ↦ ?_) none none trivial).weaken
    fun acc hacc ↦ ?_
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hxy
    rw [← h1, ← h4]
    apply Holds.bind
    refine (C.groupWeightedR_is spec hatoms hg hg0 hp hq hk x.1.1 x.2).weaken fun e he ↦ ?_
    apply Holds.bind
    refine (C.add_is he hv0).weaken fun v hv ↦ ?_
    apply Holds.bind
    exact (C.optMulR_is h2 hv).weaken fun t ht ↦ C.addFractionR_is h ht h3
  · apply Holds.bind
    refine (C.atR_is hz 0).weaken fun z0 hz0 ↦ ?_
    apply Holds.bind
    refine (C.kappaShareWeightedR_is spec hz0 hk hacc).weaken fun acc' hacc' ↦ ?_
    exact C.fractionOfR_is hacc'

theorem blockCellsR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {b : Array Nat} {be : Array E}
    (hb : C.IsA b be) (r : Nat) : Holds (blockCellsR C.ix w b r) fun k ↦ C.IsA k (blockCells we be r) := by
  rw [blockCells_eq]
  unfold blockCellsR
  apply Holds.bind
  refine (holds_foldlM (R := List.Forall₂ C.IsA)
    (F := fun layer l ↦ layer.zipIdx.flatMap (parentCells we l)) _ (fun l _ layer layerE h ↦ ?_) _ _
    (List.Forall₂.cons hb (List.Forall₂.cons hb List.Forall₂.nil))).weaken fun layers hl ↦ ?_
  · apply Holds.bind
    refine (holds_mapM₂ (Base.forall₂_zipIdx h 0) (R := List.Forall₂ C.IsA) (F := parentCells we l)
      fun p pe hpe ↦ C.parentCellsR_is hw l hpe.1 hpe.2).weaken fun next hn ↦ Holds.pure ?_
    rw [List.flatMap_def]
    exact forall₂_flatten hn
  · refine Holds.map ?_
    refine (holds_mapM₂ hl (R := C.Is) (F := fun v ↦ at! v 0) fun v ve hv ↦ C.atR_is hv 0).weaken
      fun ks hks ↦ ?_
    simpa [IsA] using hks

theorem blockAtomsR_is {u : Array Nat} {ue : Array E} (hu : C.IsA u ue) {x : Nat} {xe : E} (hx : C.Is x xe) :
    Holds (blockAtomsR C.ix u x) fun r ↦ C.IsA r.1 (blockAtoms ue xe).1 ∧ C.Is r.2 (blockAtoms ue xe).2 := by
  have hsize : u.size = ue.size := by have := hu.length_eq; simpa using this
  unfold blockAtomsR blockAtoms
  apply Holds.bind
  refine (C.cnst_is 1).weaken fun one hone ↦ ?_
  apply Holds.bind
  refine (C.add_is hone hx).weaken fun l0 hl0 ↦ ?_
  apply Holds.bind
  refine (holds_mapM₂ (Base.forall₂_zipIdx hu 0) (R := C.Is)
    (F := fun (vc : E × Nat) ↦ if vc.2 < ue.size / 2 then (1 + xe) * vc.1 else xe * vc.1)
    fun vc ve h ↦ ?_).weaken fun ps hps ↦ ?_
  · obtain ⟨v, c⟩ := vc
    obtain ⟨ve, c'⟩ := ve
    obtain ⟨hv, hc⟩ := h
    dsimp only at hc ⊢
    subst hc
    rw [hsize]
    split_ifs
    · exact C.mul_is hl0 hv
    · exact C.mul_is hx hv
  · refine Holds.pure ⟨?_, hl0⟩
    simp only [IsA, Array.toList_map, Array.toList_zipIdx]
    exact hps
omit C in
theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {lE : List β} (h : List.Forall₂ R l lE) (i : Nat)
    {a : α} {b : β} (hab : R a b) : List.Forall₂ R (l.set i a) (lE.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons hxy _ ih =>
    rcases i with _ | i
    · exact List.Forall₂.cons hab (by assumption)
    · exact List.Forall₂.cons hxy (ih i)

theorem IsA.set! {is : Array Nat} {es : Array E} (h : C.IsA is es) (i : Nat) {k : Nat} {e : E} (hk : C.Is k e) :
    C.IsA (is.set! i k) (es.set! i e) := by
  simp only [IsA, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  exact forall₂_set h i hk

/-! ## The reduction -/

/-- The block fold's four coefficients `c₀ … c₃` read off `P`'s scalars, and `Θ = c₁ + c₂ + c₃`. -/
theorem blockCoeffsR_is {cs : List Nat} {cse : List E} (hcs : C.IsL cs cse) :
    Holds (do
      let c0 ← cs[0]?
      let c1 ← cs[1]?
      let c2 ← cs[2]?
      let c3 ← cs[3]?
      pure (c0, c1, c2, c3, ← add C.ix (← add C.ix c1 c2) c3)) fun t ↦
      C.Is t.1 (cse.getD 0 0) ∧ C.Is t.2.1 (cse.getD 1 0) ∧ C.Is t.2.2.1 (cse.getD 2 0) ∧
        C.Is t.2.2.2.1 (cse.getD 3 0) ∧ C.Is t.2.2.2.2 (cse.getD 1 0 + cse.getD 2 0 + cse.getD 3 0) := by
  apply Holds.bind
  refine (C.getElem?_is hcs 0).weaken fun c0 h0 ↦ ?_
  apply Holds.bind
  refine (C.getElem?_is hcs 1).weaken fun c1 h1 ↦ ?_
  apply Holds.bind
  refine (C.getElem?_is hcs 2).weaken fun c2 h2 ↦ ?_
  apply Holds.bind
  refine (C.getElem?_is hcs 3).weaken fun c3 h3 ↦ ?_
  apply Holds.bind
  refine (C.add_is h1 h2).weaken fun s hs ↦ ?_
  apply Holds.bind
  exact (C.add_is hs h3).weaken fun th hth ↦ Holds.pure ⟨h0, h1, h2, h3, hth⟩

/-- **Horner's rule on the nodes**: `P(x) = c₀ + x (c₁ + x (c₂ + x c₃))`. -/
theorem hornerR_is {c0 c1 c2 c3 x : Nat} {e0 e1 e2 e3 xe : E} (h0 : C.Is c0 e0) (h1 : C.Is c1 e1) (h2 : C.Is c2 e2)
    (h3 : C.Is c3 e3) (hx : C.Is x xe) :
    Holds (do add C.ix c0 (← mul C.ix x (← add C.ix c1 (← mul C.ix x (← add C.ix c2 (← mul C.ix x c3))))))
      fun l ↦ C.Is l (e0 + xe * (e1 + xe * (e2 + xe * e3))) := by
  apply Holds.bind
  refine (C.mul_is hx h3).weaken fun m1 hm1 ↦ ?_
  apply Holds.bind
  refine (C.add_is h2 hm1).weaken fun a1 ha1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hx ha1).weaken fun m2 hm2 ↦ ?_
  apply Holds.bind
  refine (C.add_is h1 hm2).weaken fun a2 ha2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hx ha2).weaken fun m3 hm3 ↦ ?_
  exact C.add_is h0 hm3

/-- **The block fold's pushes and `σ(t)`'s factors** on the nodes: from `at_t`'s nodes, the half row `b` and `x`, the
cells `u` and atoms `p, k` (`block_cells`, `block_atoms`) give the pushes `num / den` (`pushes_weighted`), the solved
factor `t C_d den p₀` and `y_c = t C_d w_m (α + t)`. -/
theorem blockSolveR_is (spec : VerifierSpec) {h : HeadR} {he : Head} (ha : C.Is h.alpha he.alpha)
    (ht : C.Is h.t he.t) (at_ : AtT) {w zt : Array Nat} {groups : List (Option Nat × Nat)} {cDen : Nat}
    (hw : C.IsA w at_.w) (hzt : C.IsA zt at_.zt) (hgammas : C.IsA gs ge) (hg0 : at! ge 0 = 1)
    (hgs : at_.gammas = at! ge)
    (hgroups : List.Forall₂ (fun (r : Option Nat × Nat) (e : Option E × E) ↦ C.OptIs r.1 e.1 ∧ C.Is r.2 e.2) groups
      at_.groups) (hcd : C.Is cDen at_.cDen) {b : Array Nat} {be : Array E} (hB : C.IsA b be) {x : Nat} {xe : E}
    (hx : C.Is x xe) :
    Holds (do
      let u ← blockCellsR C.ix w b spec.logRow
      let (p, k) ← blockAtomsR C.ix u x
      let (num, den) ← pushesWeightedR C.ix spec zt gs groups p u k
      let zm ← w.back?
      let yc ← mul C.ix (← mul C.ix (← mul C.ix h.t cDen) zm) (← add C.ix h.alpha h.t)
      let solve ← mul C.ix (← mul C.ix (← mul C.ix h.t cDen) den) (← atR p 0)
      pure (num, den, solve, yc)) fun y ↦
      C.Is y.1 (pushesWeighted spec at_ (blockAtoms (blockCells at_.w be spec.logRow) xe).1
        (blockCells at_.w be spec.logRow) (blockAtoms (blockCells at_.w be spec.logRow) xe).2).1 ∧
      C.Is y.2.1 (pushesWeighted spec at_ (blockAtoms (blockCells at_.w be spec.logRow) xe).1
        (blockCells at_.w be spec.logRow) (blockAtoms (blockCells at_.w be spec.logRow) xe).2).2 ∧
      C.Is y.2.2.1 (he.t * at_.cDen * (pushesWeighted spec at_ (blockAtoms (blockCells at_.w be spec.logRow) xe).1
        (blockCells at_.w be spec.logRow) (blockAtoms (blockCells at_.w be spec.logRow) xe).2).2 *
          at! (blockAtoms (blockCells at_.w be spec.logRow) xe).1 0) ∧
      C.Is y.2.2.2 (he.t * at_.cDen * at_.w.back! * (he.alpha + he.t)) := by
  apply Holds.bind
  refine (C.blockCellsR_is hw hB _).weaken fun u hu ↦ ?_
  apply Holds.bind
  refine (C.blockAtomsR_is hu hx).weaken fun pk hpk ↦ ?_
  obtain ⟨p, k⟩ := pk
  obtain ⟨hp, hk⟩ := hpk
  dsimp only at hp hk ⊢
  apply Holds.bind
  refine (C.pushesWeightedR_is spec hzt hgammas hg0 hgroups hp hu hk at_ rfl hgs rfl).weaken fun nd hnd ↦ ?_
  obtain ⟨num, den⟩ := nd
  obtain ⟨hnum, hden⟩ := hnd
  dsimp only at hnum hden ⊢
  apply Holds.bind
  refine (C.back?_is hw).weaken fun zm hzm ↦ ?_
  apply Holds.bind
  refine (C.mul_is ht hcd).weaken fun y1 hy1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hy1 hzm).weaken fun y2 hy2 ↦ ?_
  apply Holds.bind
  refine (C.add_is ha ht).weaken fun at' hat' ↦ ?_
  apply Holds.bind
  refine (C.mul_is hy2 hat').weaken fun yc hyc ↦ ?_
  apply Holds.bind
  refine (C.mul_is ht hcd).weaken fun s1 hs1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hs1 hden).weaken fun s2 hs2 ↦ ?_
  apply Holds.bind
  refine (C.atR_is hp 0).weaken fun p0 hp0 ↦ ?_
  apply Holds.bind
  exact (C.mul_is hs2 hp0).weaken fun solve hsolve ↦ Holds.pure ⟨hnum, hden, hsolve, hyc⟩

/-- **`σ(t)` solved** on the nodes: `t + (P(x) + y_c · num) / solve`. -/
theorem blockSigmaR_is {t last yc num solve : Nat} {te lastE ycE numE solveE : E} (ht : C.Is t te)
    (hlast : C.Is last lastE) (hyc : C.Is yc ycE) (hnum : C.Is num numE) (hsolve : C.Is solve solveE) :
    Holds (do add C.ix t (← mul C.ix (← add C.ix last (← mul C.ix yc num)) (← inverseR C.ix solve)))
      fun s ↦ C.Is s (te + (lastE + ycE * numE) * solveE⁻¹) := by
  apply Holds.bind
  refine (C.mul_is hyc hnum).weaken fun m1 hm1 ↦ ?_
  apply Holds.bind
  refine (C.add_is hlast hm1).weaken fun a1 ha1 ↦ ?_
  apply Holds.bind
  refine (C.inverseR_is hsolve).weaken fun inv hinv ↦ ?_
  apply Holds.bind
  refine (C.mul_is ha1 hinv).weaken fun m2 hm2 ↦ ?_
  exact C.add_is ht hm2

theorem atTR_is (spec : VerifierSpec) {h : HeadR} {he : Head} (hh : C.HeadRel h he) :
    Holds (atTR C.ix spec h) fun x ↦
      C.IsA x.1 (atT spec he.scalars.toArray he.alpha he.gamma he.t).w ∧
      C.IsA x.2.1 (atT spec he.scalars.toArray he.alpha he.gamma he.t).zt ∧
      List.Forall₂ (fun (r : Option Nat × Nat) (e : Option E × E) ↦ C.OptIs r.1 e.1 ∧ C.Is r.2 e.2) x.2.2.1
        (atT spec he.scalars.toArray he.alpha he.gamma he.t).groups ∧
      C.IsA x.2.2.2.1 (powers he.gamma (spec.maxGamma + 1)) ∧
      (atT spec he.scalars.toArray he.alpha he.gamma he.t).gammas = at! (powers he.gamma (spec.maxGamma + 1)) ∧
      C.Is x.2.2.2.2.1 (atT spec he.scalars.toArray he.alpha he.gamma he.t).cNum ∧
      C.Is x.2.2.2.2.2 (atT spec he.scalars.toArray he.alpha he.gamma he.t).cDen := by
  obtain ⟨hsc, -, -, -, -, -, ha, hg, ht⟩ := hh
  rw [atT_eq]
  unfold atTR
  apply Holds.bind
  refine (C.digitsR_is ht _).weaken fun w hw ↦ ?_
  apply Holds.bind
  refine (C.blockVanishingR_is spec ht).weaken fun zt hzt ↦ ?_
  apply Holds.bind
  refine (holds_mapM (R := fun (r : Option Nat × Nat) (e : Option E × E) ↦ C.OptIs r.1 e.1 ∧ C.Is r.2 e.2) _
    fun runs _ ↦
    C.runGroupR_is spec hzt runs).weaken fun groups hgroups ↦ ?_
  apply Holds.bind
  refine (C.powersR_is hg _).weaken fun gammas hgammas ↦ ?_
  apply Holds.bind
  refine (C.publicSideR_is hgammas spec (sc := h.scalars.toArray) (se := he.scalars.toArray)
    (by simpa [IsA] using hsc) ha).weaken fun cs hcs ↦ ?_
  obtain ⟨cNum, cDen⟩ := cs
  exact Holds.pure ⟨hw, hzt, hgroups, hgammas, rfl, hcs.1, hcs.2⟩

/-- **The reduction with the block fold.** -/
theorem Sim.reduceBlock (spec : VerifierSpec) (hr : 2 ≤ spec.logRow) {h : HeadR} {he : Head}
    (hh : C.HeadRel h he) : C.Sim (reduceBlockR C.ix spec h) (reduceBlockWith keccakPerm spec he) C.RedRel := by
  have hh' := hh
  obtain ⟨hsc, hhs, hwr, hqr, hwo, hqo, ha, hgam, ht⟩ := hh'
  refine Sim.congr_right C (fun c ↦ by rw [reduceBlockWith_eq]) ?_
  unfold reduceBlockR
  -- `P`'s coefficients, `x` and `P(x)`
  refine Sim.bind C (Sim.nextScalars C 4) (fun _ ↦ by rmono) fun cs cse hcs ↦ ?_
  refine Sim.liftL C (C.blockCoeffsR_is hcs) (fun _ ↦ by rmono) fun t ht' ↦ ?_
  obtain ⟨c0, c1, c2, c3, theta⟩ := t
  obtain ⟨h0, h1, h2, h3, hth⟩ := ht'
  dsimp only
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun x xe hx ↦ ?_
  refine Sim.liftL C (C.hornerR_is h0 h1 h2 h3 hx) (fun _ ↦ by rmono) fun last hlast ↦ ?_
  -- the half row, `ρ` and `at_t`
  refine Sim.bind C (Sim.nextScalars C _) (fun _ ↦ by rmono) fun bs bse hbs ↦ ?_
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun rho rhoe hrho ↦ ?_
  have hB : C.IsA bs.toArray bse.toArray := by simpa [IsA] using hbs
  refine Sim.liftL C (C.atTR_is spec hh) (fun _ ↦ by rmono) fun y hy ↦ ?_
  obtain ⟨w, zt, groups, gammas, cNum, cDen⟩ := y
  obtain ⟨hw, hzt, hgroups, hgammas, hgs, hcn, hcd⟩ := hy
  dsimp only
  generalize hat : atT spec he.scalars.toArray he.alpha he.gamma he.t = at_ at hw hzt hgroups hgs hcn hcd ⊢
  have hwd : at_.w = digits he.t spec.logN := by rw [← hat, atT_eq]
  -- the pushes and `σ(t)`
  refine Sim.liftL C (C.blockSolveR_is spec ha ht at_ hw hzt hgammas (powers_zero _ _) hgs hgroups hcd hB hx)
    (fun _ ↦ by rmono) fun y hy ↦ ?_
  generalize blockCells at_.w bse.toArray spec.logRow = ue at hy ⊢
  generalize blockAtoms ue xe = atomsE at hy ⊢
  generalize pushesWeighted spec at_ atomsE.1 ue atomsE.2 = nd at hy ⊢
  obtain ⟨num, den, solve, yc⟩ := y
  obtain ⟨hnum, hden, hsolve, hyc⟩ := hy
  dsimp only
  refine Sim.bind C (Sim.requireNonzero C hsolve.1) (fun _ ↦ by rmono) fun _ _ _ ↦ ?_
  refine Sim.liftL C (C.blockSigmaR_is ht hlast hyc hnum hsolve) (fun _ ↦ by rmono) fun sigmaT hsig ↦ ?_
  -- the claims
  refine Sim.bind C (Sim.quotientClaim C hw ha ht hsig hden hcd ?_) (fun _ ↦ RMono.lift _) fun q qe hq ↦ ?_
  · intro z aT aS cH ze aTe aSe cHe hz _ _ hcH
    apply Holds.bind
    refine (C.mul_is hz hcH).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hm1 hcn).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hm2 hden).weaken fun m3 hm3 ↦ ?_
    exact C.add_is hm3 hth
  refine Sim.lift C ?_
  rw [hwd] at hw
  apply Holds.bind
  refine (C.atR_is hw _).weaken fun wr hwr' ↦ ?_
  apply Holds.bind
  refine (C.add_is hwr' hx).weaken fun wx hwx ↦ ?_
  apply Holds.bind
  refine (C.witnessByValuesR_is hB hrho (Ctx.IsA.set! C hw _ hwx) (by omega) spec.logN).weaken fun wit hwit ↦ ?_
  apply Holds.bind
  refine (C.paddedR_is (List.forall₂_take _ hw) _).weaken fun sp hsp ↦ ?_
  exact Holds.pure ⟨hhs, hwr, hqr, hwo, hqo, hwit, hq, ⟨hsp, hsig⟩⟩
/-- **The verifier's reduction**, either fold. -/
theorem Sim.reduce (spec : VerifierSpec) (hreads : ∀ r ∈ spec.reads, r = .hash)
    (hr : 2 ≤ spec.logRow) {st : List Nat} {ste : List E} (hst : C.IsL st ste) :
    C.Sim (reduceR C.ix spec st) (reduceAnyWith keccakPerm spec ste) C.RedRel := by
  unfold reduceR reduceAnyWith
  refine Sim.bind C (Sim.readPublic C hreads hst) (fun _ ↦ by rmono) fun pub pubE hpub ↦ ?_
  obtain ⟨sc, hs, rts⟩ := pub
  obtain ⟨sce, hse, rtse⟩ := pubE
  obtain ⟨hsc, hhs, hrts, hrtse⟩ := hpub
  simp only at hsc hhs hrts hrtse ⊢
  refine Sim.bind C (Sim.nextRoot C) (fun _ ↦ by rmono) fun wr wre hwr ↦ ?_
  obtain ⟨_, wp⟩ := wr
  obtain ⟨_, wb⟩ := wre
  simp only at hwr ⊢
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun wo woe hwo ↦ ?_
  refine Sim.bind C (Sim.samplePair C) (fun _ ↦ by rmono) fun ag age hag ↦ ?_
  obtain ⟨al, ga⟩ := ag
  obtain ⟨ale, gae⟩ := age
  obtain ⟨hal, hga⟩ := hag
  simp only at hal hga ⊢
  refine Sim.bind C (Sim.nextRoot C) (fun _ ↦ by rmono) fun qr qre hqr ↦ ?_
  obtain ⟨_, qp⟩ := qr
  obtain ⟨_, qb⟩ := qre
  simp only at hqr ⊢
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun qo qoe hqo ↦ ?_
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun t te ht ↦ ?_
  rcases hf : spec.fold
  · exact Sim.reduceValues C spec (by omega) ⟨hsc, hhs, hwr, hqr, hwo, hqo, hal, hga, ht⟩
  · exact Sim.reduceBlock C spec hr ⟨hsc, hhs, hwr, hqr, hwo, hqo, hal, hga, ht⟩

end Ctx

end Pi2.Contract

end
