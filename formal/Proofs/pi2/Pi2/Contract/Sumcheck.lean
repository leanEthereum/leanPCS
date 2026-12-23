module

public import Pi2.Contract.Values

/-!
# The reduction with the sumcheck fold (S32)

The replay's `reduceSumcheckR` simulates `Spec.Pi2.reduceSumcheckWith` at Keccak-f[1600]: the sumcheck's rounds
(`Sim.sumcheckRounds`, the verifier's `for` loop as a fold, `Sim.forIn`), `at_t`'s indicators by runs
(`runGroupR_is`), `eq_cells` (`eqCellsR_is`), `formula_bilinear` and `pushes_bilinear` (`bilinearR_is`,
`pushesBilinearR_is`), `σ(t)` solved, and the claims (`Sim.reduceSumcheck`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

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

/-- A parent's two children in `eq_cells`, on `E`. -/
def eqParent (w : Array E) (rho : List E) (l : Nat) : E × Nat → List E
  | (parent, k) =>
    let f := 1 + at! w l + rho.getD l 0 + kE (point (2 * k))
    let even := parent * f
    [even, even + parent]

theorem eqCells_eq (w : Array E) (rho : List E) (root : E) : eqCells w rho root =
    ((List.range rho.length).reverse.foldl (fun layer l ↦ layer.zipIdx.flatMap (eqParent w rho l)) [root]).toArray :=
  rfl

/-- The sum plan's atoms, on `E`. -/
def atomsE (plan : SumPlan) (p q : Array E) : Array E :=
  let atoms := plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p
  plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b)) atoms

/-- A group's value in the last round, on `E`. -/
def groupValue (spec : VerifierSpec) (atoms : Array E) (gammas : Nat → E) (p q : Array E) (g : Group) (gi : Nat) :
    E :=
  match spec.sums.bind fun plan ↦ plan.groups.getD gi none with
  | some (constant, set) => set.foldl (fun acc a ↦ acc + at! atoms a) (kE constant)
  | none => g.formula.bilinear (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) gammas

/-- The atoms, if the spec has a sum plan. -/
def atomsOf (spec : VerifierSpec) (p q : Array E) : Array E :=
  match spec.sums with
  | none => #[]
  | some plan => atomsE plan p q

theorem pushesBilinear_eq (spec : VerifierSpec) (at_ : AtT) (p q : Array E) : pushesBilinear spec at_ p q =
    fractionOf (kappaShare spec (at! at_.zt 0) ((spec.groups.zip at_.groups).zipIdx.foldl (fun acc x ↦
      addFraction acc (optMul x.1.2.1 (groupValue spec (atomsOf spec p q) at_.gammas p q x.1.1 x.2 + at! p 0))
        x.1.2.2) none)) := by
  unfold pushesBilinear groupValue atomsOf atomsE optMul
  rcases spec.sums with _ | plan <;> rfl

/-- The reduction's result with the sumcheck fold. -/
def sumcheckResult (spec : VerifierSpec) (head : Head) (r1 r2 : List E) (g1 g2 e1 e2 sigmaT : E)
    (quotient : Spec.Pi2.Claim) : Reduced :=
  let w := digits head.t spec.logN
  let witnessPoint := fun (rho : List E) ↦
    padded (rho ++ (w.toList.drop spec.logRow).take (spec.logN - spec.logRow)) (stackVars spec.logN).1
  { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
    publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
    witnessOod := head.witnessOod, quotientOod := head.quotientOod
    witness := (witnessPoint r1, g1 * e1), quotient
    setup := (padded (w.toList.take spec.logN) (stackVars spec.logN).2.2, sigmaT),
    witness2 := some (witnessPoint r2, g2 * e2) }

theorem reduceSumcheckWith_eq (spec : VerifierSpec) (head : Head) :
    reduceSumcheckWith keccakPerm spec head =
      (Spec.Pi2.sumcheckRounds keccakPerm (2 * spec.logRow) >>= fun tpl ↦ nextScalar >>= fun g1 ↦
        nextScalar >>= fun g2 ↦
        let r1 := tpl.2.1.toList.take spec.logRow
        let r2 := tpl.2.1.toList.drop spec.logRow
        let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
        let p := eqCells at_.w r1 g1
        let q := eqCells at_.w r2 g2
        let nd := pushesBilinear spec at_ p q
        let e1 := r1.foldl (fun acc x ↦ acc * (1 + x)) 1
        let e2 := r2.foldl (fun acc x ↦ acc * (1 + x)) 1
        let yc := head.t * at_.cDen * at_.w.back! * (head.alpha + head.t)
        let solve := e1 * e2 * head.t * at_.cDen * nd.2 * at! p 0
        let sigmaT := head.t + (tpl.2.2 + e1 * e2 * yc * nd.1) * solve⁻¹
        requireNonzero solve >>= fun _ ↦
        quotientClaim at_.w head.alpha head.t sigmaT nd.2 at_.cDen (fun z _ _ cH ↦ z * cH * at_.cNum * nd.2 + tpl.1)
          >>= fun quotient ↦ Pure.pure (sumcheckResult spec head r1 r2 g1 g2 e1 e2 sigmaT quotient)) := rfl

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

/-! ## `eq_cells`, `formula_bilinear`, `pushes_bilinear` -/

theorem eqParentR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {rho : List Nat} {rhoe : List E}
    (hr : C.IsL rho rhoe) (l : Nat) {p : Nat × Nat} {pe : E × Nat} (hp : C.Is p.1 pe.1) (hk : p.2 = pe.2) :
    Holds (eqParentR C.ix w rho l p) fun cs ↦ C.IsL cs (eqParent we rhoe l pe) := by
  obtain ⟨parent, k⟩ := p
  obtain ⟨pe, k'⟩ := pe
  simp only at hp hk
  subst hk
  unfold eqParentR eqParent
  apply Holds.bind
  refine (C.cnst_is 1).weaken fun one hone ↦ ?_
  apply Holds.bind
  refine (C.atR_is hw l).weaken fun x hx ↦ ?_
  apply Holds.bind
  refine (C.add_is hone hx).weaken fun a1 ha1 ↦ ?_
  apply Holds.bind
  refine (C.getElem?_is hr l).weaken fun y hy ↦ ?_
  apply Holds.bind
  refine (C.add_is ha1 hy).weaken fun a2 ha2 ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun c hc ↦ ?_
  apply Holds.bind
  refine (C.add_is ha2 hc).weaken fun f hf ↦ ?_
  apply Holds.bind
  refine (C.mul_is hp hf).weaken fun ev hev ↦ ?_
  apply Holds.bind
  exact (C.add_is hev hp).weaken fun od hod ↦ Holds.pure (List.Forall₂.cons hev (List.Forall₂.cons hod
    List.Forall₂.nil))

theorem eqCellsR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {rho : List Nat} {rhoe : List E}
    (hr : C.IsL rho rhoe) {root : Nat} {roote : E} (hroot : C.Is root roote) :
    Holds (eqCellsR C.ix w rho root) fun k ↦ C.IsA k (eqCells we rhoe roote) := by
  rw [eqCells_eq]
  unfold eqCellsR
  rw [hr.length_eq]
  apply Holds.bind
  refine (holds_foldlM (R := C.IsL) (F := fun layer l ↦ layer.zipIdx.flatMap (eqParent we rhoe l)) _
    (fun l _ layer layerE h ↦ ?_) _ _ (List.Forall₂.cons hroot List.Forall₂.nil)).weaken
    fun layers hl ↦ Holds.pure (by simpa [IsA] using hl)
  apply Holds.bind
  refine (holds_mapM₂ (forall₂_zipIdx h 0) (R := C.IsL) (F := eqParent we rhoe l)
    fun p pe hpe ↦ C.eqParentR_is hw hr l hpe.1 hpe.2).weaken fun next hn ↦ Holds.pure ?_
  rw [List.flatMap_def]
  exact forall₂_flatten hn

variable {gs : Array Nat} {ge : Array E}

theorem bilinearR_is (hg : C.IsA gs ge) (f : Formula) {p q : Nat → Option Nat} {pe qe : Nat → E}
    (hp : ∀ i, Holds (p i) fun k ↦ C.Is k (pe i)) (hq : ∀ i, Holds (q i) fun k ↦ C.Is k (qe i)) :
    Holds (bilinearR C.ix f p q gs) fun k ↦ C.Is k (f.bilinear pe qe (at! ge)) := by
  unfold bilinearR Formula.bilinear
  apply Holds.bind
  refine (C.linR_is hg f.lin hp).weaken fun init hinit ↦ ?_
  refine holds_foldlM (R := C.Is) _ (fun ⟨c, a, b⟩ _ acc accE h ↦ ?_) _ _ hinit
  apply Holds.bind
  refine (C.linR_is hg a hp).weaken fun la hla ↦ ?_
  apply Holds.bind
  refine (C.linR_is hg b hq).weaken fun lb hlb ↦ ?_
  apply Holds.bind
  refine (C.mul_is hla hlb).weaken fun x hx ↦ ?_
  rcases hac : a.constant with _ | ac
  · simp only [hac]
    apply Holds.bind
    apply Holds.pure
    apply Holds.bind
    refine (C.coeffR_is hg c).weaken fun k hk ↦ ?_
    apply Holds.bind
    exact (C.mul_is hk hx).weaken fun m hm ↦ C.add_is h hm
  · simp only [hac]
    apply Holds.bind
    refine (C.coeffR_is hg ac).weaken fun k hk ↦ ?_
    apply Holds.bind
    refine (C.linR_is hg ⟨b.terms, none⟩ hp).weaken fun u hu ↦ ?_
    apply Holds.bind
    refine (C.linR_is hg ⟨b.terms, none⟩ hq).weaken fun v hv ↦ ?_
    apply Holds.bind
    refine (C.add_is hu hv).weaken fun s hs ↦ ?_
    apply Holds.bind
    refine (C.mul_is hk hs).weaken fun m hm ↦ ?_
    apply Holds.bind
    refine (C.add_is hx hm).weaken fun x' hx' ↦ ?_
    apply Holds.bind
    refine (C.coeffR_is hg c).weaken fun k2 hk2 ↦ ?_
    apply Holds.bind
    exact (C.mul_is hk2 hx').weaken fun m2 hm2 ↦ C.add_is h hm2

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

theorem groupValueR_is (spec : VerifierSpec) {atoms : Array Nat} {atomsE : Array E} (ha : C.IsA atoms atomsE)
    (hg : C.IsA gs ge) {p q : Array Nat} {pe qe : Array E} (hp : C.IsA p pe) (hq : C.IsA q qe) (grp : Group)
    (gi : Nat) :
    Holds (groupValueR C.ix spec atoms gs p q grp gi) fun k ↦ C.Is k (groupValue spec atomsE (at! ge) pe qe grp gi) := by
  unfold groupValueR groupValue
  rcases spec.sums.bind fun plan ↦ plan.groups.getD gi none with _ | ⟨constant, set⟩
  · exact C.bilinearR_is hg grp.formula (fun c ↦ C.atR_is hp _) (fun c ↦ C.atR_is hq _)
  · unfold plannedR
    apply Holds.bind
    refine (C.cnst_is _).weaken fun c hc ↦ ?_
    refine holds_foldlM (R := C.Is) _ (fun a _ x xe h ↦ ?_) _ _ hc
    apply Holds.bind
    exact (C.atR_is ha a).weaken fun v hv ↦ C.add_is h hv

theorem pushesBilinearR_is (spec : VerifierSpec) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte)
    (hg : C.IsA gs ge) {groups : List (Option Nat × Nat)} {groupsE : List (Option E × E)}
    (hgr : List.Forall₂ (fun (r : Option Nat × Nat) (e : Option E × E) ↦ C.OptIs r.1 e.1 ∧ C.Is r.2 e.2) groups groupsE) {p q : Array Nat}
    {pe qe : Array E} (hp : C.IsA p pe) (hq : C.IsA q qe) (at_ : AtT) (hzt : at_.zt = zte) (hgs : at_.gammas = at! ge)
    (hgroups : at_.groups = groupsE) :
    Holds (pushesBilinearR C.ix spec zt gs groups p q) fun r ↦
      C.Is r.1 (pushesBilinear spec at_ pe qe).1 ∧ C.Is r.2 (pushesBilinear spec at_ pe qe).2 := by
  rw [pushesBilinear_eq, hzt, hgs, hgroups]
  unfold pushesBilinearR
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
    (F := fun (acc : Option (E × E)) (x : (Group × (Option E × E)) × Nat) ↦ addFraction acc (optMul x.1.2.1 (groupValue spec (atomsOf spec pe qe) (at! ge) pe qe x.1.1 x.2 +
      at! pe 0)) x.1.2.2)
    (forall₂_zipIdx (forall₂_zip spec.groups hgr) 0) (fun x y hxy acc accE h ↦ ?_) none none trivial).weaken
    fun acc hacc ↦ ?_
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hxy
    rw [← h1, ← h4]
    apply Holds.bind
    refine (C.groupValueR_is spec hatoms hg hp hq x.1.1 x.2).weaken fun e he ↦ ?_
    apply Holds.bind
    refine (C.add_is he hv0).weaken fun v hv ↦ ?_
    apply Holds.bind
    exact (C.optMulR_is h2 hv).weaken fun t ht ↦ C.addFractionR_is h ht h3
  · apply Holds.bind
    refine (C.atR_is hz 0).weaken fun z0 hz0 ↦ ?_
    apply Holds.bind
    refine (C.kappaShareR_is spec hz0 hacc).weaken fun acc' hacc' ↦ ?_
    exact C.fractionOfR_is hacc'

/-- **A `for` loop whose every step yields** is simulated by a fold. -/
theorem Sim.forIn {α β γ : Type} {fR : α → γ → RecM α} {F : γ → β → ChanM Id (ForInStep β)} {R : α → β → Prop}
    (l : List γ) (hm : ∀ a x, RMono (fR a x))
    (hf : ∀ x ∈ l, ∀ a b, R a b → C.Sim (fR a x) (F x b) fun a' s ↦ ∃ b', s = .yield b' ∧ R a' b') :
    ∀ a b, R a b → C.Sim (l.foldlM fR a) (forIn l b F) R := by
  induction l with
  | nil => exact fun a b h ↦ Sim.pure C h
  | cons x l ih =>
    intro a b h
    simp only [List.foldlM_cons, List.forIn_cons]
    refine Sim.bind C (hf x List.mem_cons_self a b h) (fun a' ↦ RMono.foldlM l hm a') fun a' s ⟨b', hs, hR⟩ ↦ ?_
    subst hs
    exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) a' b' hR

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

/-- The sumcheck loop's state: the round's coefficients, the sum, the point. -/
def RoundRel (st : (Nat × Nat × Nat) × Nat × Array Nat) (se : (E × E × E) × E × Array E) : Prop :=
  C.Is st.1.1 se.1.1 ∧ C.Is st.1.2.1 se.1.2.1 ∧ C.Is st.1.2.2 se.1.2.2 ∧ C.Is st.2.1 se.2.1 ∧ C.IsA st.2.2 se.2.2

/-- **A round's challenge and sum.** -/
theorem Sim.roundTail (vars round : Nat) {co : Nat × Nat × Nat} {coe : E × E × E} (hco : C.Is co.1 coe.1 ∧
    C.Is co.2.1 coe.2.1 ∧ C.Is co.2.2 coe.2.2) {pt : Array Nat} {pte : Array E} (hpt : C.IsA pt pte) :
    C.Sim (do
        let x ← sampleR C.ix
        let sum ← Pi2.Contract.lift do
          add C.ix co.1 (← mul C.ix x (← add C.ix co.2.1 (← mul C.ix x co.2.2)))
        Pure.pure (co, sum, pt.set! (vars - 1 - round) x))
      (do
        let x ← sampleWith keccakPerm
        let pointX := pte.set! (vars - 1 - round) x
        match coe with
        | (c0, c1, c2) => Pure.pure (ForInStep.yield (coe, c0 + x * (c1 + x * c2), pointX)))
      fun a' s ↦ ∃ b', s = .yield b' ∧ C.RoundRel a' b' := by
  obtain ⟨c0, c1, c2⟩ := coe
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun x xe hx ↦ ?_
  refine Sim.liftL C (Q := fun s ↦ C.Is s (c0 + xe * (c1 + xe * c2))) ?_ (fun _ ↦ RMono.pure _) fun sum hs ↦ ?_
  · apply Holds.bind
    refine (C.mul_is hx hco.2.2).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.add_is hco.2.1 hm1).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hx hm2).weaken fun m3 hm3 ↦ ?_
    exact C.add_is hco.1 hm3
  · exact Sim.pure C ⟨_, rfl, hco.1, hco.2.1, hco.2.2, hs, Ctx.IsA.set! C hpt _ hx⟩

/-- **The sumcheck's rounds.** -/
theorem Sim.sumcheckRounds (vars : Nat) :
    C.Sim (sumcheckRoundsR C.ix vars) (Spec.Pi2.sumcheckRounds keccakPerm vars) fun r e ↦
      C.Is r.1 e.1 ∧ C.IsA r.2.1 e.2.1 ∧ C.Is r.2.2 e.2.2 := by
  unfold sumcheckRoundsR Spec.Pi2.sumcheckRounds
  refine Sim.bind C (Sim.nextScalars C 3) (fun _ ↦ by rmono) fun first fe hf ↦ ?_
  refine Sim.liftL C (Q := fun t ↦ C.Is t.1 (fe.getD 0 0) ∧ C.Is t.2.1 (fe.getD 1 0) ∧ C.Is t.2.2.1 (fe.getD 2 0) ∧
      C.Is t.2.2.2.1 (fe.getD 1 0 + fe.getD 2 0) ∧ C.Is t.2.2.2.2 0) ?_ (fun _ ↦ by rmono) fun t ht ↦ ?_
  · apply Holds.bind
    refine (C.getElem?_is hf 0).weaken fun f0 h0 ↦ ?_
    apply Holds.bind
    refine (C.getElem?_is hf 1).weaken fun f1 h1 ↦ ?_
    apply Holds.bind
    refine (C.getElem?_is hf 2).weaken fun f2 h2 ↦ ?_
    apply Holds.bind
    refine (C.add_is h1 h2).weaken fun th hth ↦ ?_
    apply Holds.bind
    exact (C.cnst_is 0).weaken fun z hz ↦ Holds.pure ⟨h0, h1, h2, hth, hz⟩
  obtain ⟨f0, f1, f2, theta, z0⟩ := t
  obtain ⟨h0, h1, h2, hth, hz⟩ := ht
  dsimp only
  refine Sim.bind C (Sim.forIn C (R := C.RoundRel) _ (fun st r ↦ RMono.roundR C.ix vars st r) (fun round _ st se h ↦ ?_)
    _ _ ⟨h0, h1, h2, hth, by simpa [IsA] using forall₂_replicate hz vars⟩) (fun _ ↦ RMono.pure _)
    fun st se h ↦ Sim.pure C ⟨hth, h.2.2.2.2, h.2.2.2.1⟩
  unfold roundR
  dsimp only
  by_cases hr : round > 0
  · simp only [hr, ↓reduceIte]
    refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun c0 c0e h0 ↦ ?_
    refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun c2 c2e h2 ↦ ?_
    refine Sim.liftL C (C.add_is h.2.2.2.1 h2) (fun _ ↦ by rmono) fun c1 hc1 ↦ ?_
    exact Sim.roundTail C vars round (co := (c0, c1, c2)) (coe := (c0e, se.2.1 + c2e, c2e)) ⟨h0, hc1, h2⟩ h.2.2.2.2
  · simp only [hr, ↓reduceIte]
    exact Sim.roundTail C vars round ⟨h.1, h.2.1, h.2.2.1⟩ h.2.2.2.2

/-! ## The reduction -/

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

/-- **The reduction with the sumcheck fold.** -/
theorem Sim.reduceSumcheck (spec : VerifierSpec) {h : HeadR} {he : Head} (hh : C.HeadRel h he) :
    C.Sim (reduceSumcheckR C.ix spec h) (reduceSumcheckWith keccakPerm spec he) C.RedRel := by
  have hh' := hh
  obtain ⟨hsc, hhs, hwr, hqr, hwo, hqo, ha, hgam, ht⟩ := hh'
  refine Sim.congr_right C (fun c ↦ by rw [reduceSumcheckWith_eq]) ?_
  unfold reduceSumcheckR
  refine Sim.bind C (Sim.sumcheckRounds C _) (fun _ ↦ by rmono) fun tpl tple htpl ↦ ?_
  obtain ⟨theta, pointX, last⟩ := tpl
  obtain ⟨thetaE, pointXE, lastE⟩ := tple
  obtain ⟨hth, hpx, hlast⟩ := htpl
  dsimp only
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun g1 g1e hg1 ↦ ?_
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun g2 g2e hg2 ↦ ?_
  refine Sim.liftL C (C.atTR_is spec hh) (fun _ ↦ by rmono) fun x hx ↦ ?_
  obtain ⟨w, zt, groups, gammas, cNum, cDen⟩ := x
  obtain ⟨hw, hzt, hgroups, hgammas, hgs, hcn, hcd⟩ := hx
  dsimp only
  have hr1 : C.IsL (pointX.toList.take spec.logRow) (pointXE.toList.take spec.logRow) := List.forall₂_take _ hpx
  have hr2 : C.IsL (pointX.toList.drop spec.logRow) (pointXE.toList.drop spec.logRow) := List.forall₂_drop _ hpx
  generalize hat : atT spec he.scalars.toArray he.alpha he.gamma he.t = at_ at hw hzt hgroups hgs hcn hcd ⊢
  have hwd : at_.w = digits he.t spec.logN := by rw [← hat, atT_eq]
  generalize pointXE.toList.take spec.logRow = r1e at hr1 ⊢
  generalize pointXE.toList.drop spec.logRow = r2e at hr2 ⊢
  have hfold : ∀ {rs : List Nat} {re : List E}, C.IsL rs re → ∀ {one : Nat}, C.Is one 1 →
      Holds (rs.foldlM (fun acc x ↦ do mul C.ix acc (← add C.ix one x)) one) fun k ↦
        C.Is k (re.foldl (fun acc x ↦ acc * (1 + x)) 1) := fun hrs one hone ↦
    holds_foldlM₂ (R := C.Is) hrs (fun x y hxy a b hab ↦ by
      apply Holds.bind
      exact (C.add_is hone hxy).weaken fun s hs ↦ C.mul_is hab hs) _ _ hone
  refine Sim.liftL C (Q := fun x ↦
      C.Is x.1 (pushesBilinear spec at_ (eqCells at_.w r1e g1e) (eqCells at_.w r2e g2e)).1 ∧
      C.Is x.2.1 (pushesBilinear spec at_ (eqCells at_.w r1e g1e) (eqCells at_.w r2e g2e)).2 ∧
      C.Is x.2.2.1 (r1e.foldl (fun acc x ↦ acc * (1 + x)) 1) ∧
      C.Is x.2.2.2.1 (r2e.foldl (fun acc x ↦ acc * (1 + x)) 1) ∧
      C.Is x.2.2.2.2.1 (r1e.foldl (fun acc x ↦ acc * (1 + x)) 1 * r2e.foldl (fun acc x ↦ acc * (1 + x)) 1 * he.t *
        at_.cDen * (pushesBilinear spec at_ (eqCells at_.w r1e g1e) (eqCells at_.w r2e g2e)).2 *
        at! (eqCells at_.w r1e g1e) 0) ∧
      C.Is x.2.2.2.2.2.1 (he.t * at_.cDen * at_.w.back! * (he.alpha + he.t)) ∧
      C.Is x.2.2.2.2.2.2 (r1e.foldl (fun acc x ↦ acc * (1 + x)) 1 * r2e.foldl (fun acc x ↦ acc * (1 + x)) 1))
    ?_ (fun _ ↦ by rmono) fun x hx ↦ ?_
  · apply Holds.bind
    refine (C.eqCellsR_is hw hr1 hg1).weaken fun p hp ↦ ?_
    apply Holds.bind
    refine (C.eqCellsR_is hw hr2 hg2).weaken fun q hq ↦ ?_
    apply Holds.bind
    refine (C.pushesBilinearR_is spec hzt hgammas hgroups hp hq at_ rfl hgs rfl).weaken fun nd hnd ↦ ?_
    obtain ⟨num, den⟩ := nd
    dsimp only
    apply Holds.bind
    refine (C.cnst_is 1).weaken fun one hone ↦ ?_
    apply Holds.bind
    refine (hfold hr1 hone).weaken fun e1 he1 ↦ ?_
    apply Holds.bind
    refine (hfold hr2 hone).weaken fun e2 he2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is he1 he2).weaken fun e12 he12 ↦ ?_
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
    refine (C.mul_is he12 ht).weaken fun s1 hs1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hs1 hcd).weaken fun s2 hs2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hs2 hnd.2).weaken fun s3 hs3 ↦ ?_
    apply Holds.bind
    refine (C.atR_is hp 0).weaken fun p0 hp0 ↦ ?_
    apply Holds.bind
    exact (C.mul_is hs3 hp0).weaken fun solve hsolve ↦ Holds.pure ⟨hnd.1, hnd.2, he1, he2, hsolve, hyc, he12⟩
  obtain ⟨num, den, e1, e2, solve, yc, e12⟩ := x
  obtain ⟨hnum, hden, he1, he2, hsolve, hyc, he12⟩ := hx
  dsimp only
  refine Sim.bind C (Sim.requireNonzero C hsolve.1) (fun _ ↦ by rmono) fun _ _ _ ↦ ?_
  refine Sim.liftL C (Q := fun s ↦ C.Is s (he.t + (lastE + r1e.foldl (fun acc x ↦ acc * (1 + x)) 1 *
      r2e.foldl (fun acc x ↦ acc * (1 + x)) 1 * (he.t * at_.cDen * at_.w.back! * (he.alpha + he.t)) *
      (pushesBilinear spec at_ (eqCells at_.w r1e g1e) (eqCells at_.w r2e g2e)).1) *
      (r1e.foldl (fun acc x ↦ acc * (1 + x)) 1 * r2e.foldl (fun acc x ↦ acc * (1 + x)) 1 * he.t * at_.cDen *
        (pushesBilinear spec at_ (eqCells at_.w r1e g1e) (eqCells at_.w r2e g2e)).2 *
        at! (eqCells at_.w r1e g1e) 0)⁻¹)) ?_ (fun _ ↦ by rmono) fun sigmaT hsig ↦ ?_
  · apply Holds.bind
    refine (C.mul_is he12 hyc).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hm1 hnum).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.add_is hlast hm2).weaken fun a1 ha1 ↦ ?_
    apply Holds.bind
    refine (C.inverseR_is hsolve).weaken fun inv hinv ↦ ?_
    apply Holds.bind
    refine (C.mul_is ha1 hinv).weaken fun m3 hm3 ↦ ?_
    exact C.add_is ht hm3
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
  refine (C.paddedR_is (List.rel_append hr1 (List.forall₂_take _ (List.forall₂_drop _ hw))) _).weaken
    fun w1 hw1 ↦ ?_
  apply Holds.bind
  refine (C.paddedR_is (List.rel_append hr2 (List.forall₂_take _ (List.forall₂_drop _ hw))) _).weaken
    fun w2 hw2 ↦ ?_
  apply Holds.bind
  refine (C.paddedR_is (List.forall₂_take _ hw) _).weaken fun sp hsp ↦ ?_
  apply Holds.bind
  refine (C.mul_is hg1 he1).weaken fun v1 hv1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hg2 he2).weaken fun v2 hv2 ↦ ?_
  exact Holds.pure ⟨hhs, hwr, hqr, hwo, hqo, ⟨hw1, hv1⟩, hq, ⟨hsp, hsig⟩, ⟨hw2, hv2⟩⟩

/-- **The verifier's reduction**, either fold. -/
theorem Sim.reduce (spec : VerifierSpec) (hreads : ∀ r ∈ spec.reads, r = .hash)
    (hr : spec.fold = .values → 1 ≤ spec.logRow) {st : List Nat} {ste : List E} (hst : C.IsL st ste) :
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
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun al ale hal ↦ ?_
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun ga gae hga ↦ ?_
  refine Sim.bind C (Sim.nextRoot C) (fun _ ↦ by rmono) fun qr qre hqr ↦ ?_
  obtain ⟨_, qp⟩ := qr
  obtain ⟨_, qb⟩ := qre
  simp only at hqr ⊢
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun qo qoe hqo ↦ ?_
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun t te ht ↦ ?_
  rcases hf : spec.fold
  · exact Sim.reduceValues C spec (hr hf) ⟨hsc, hhs, hwr, hqr, hwo, hqo, hal, hga, ht⟩
  · exact Sim.reduceSumcheck C spec ⟨hsc, hhs, hwr, hqr, hwo, hqo, hal, hga, ht⟩

end Ctx

end Pi2.Contract

end
