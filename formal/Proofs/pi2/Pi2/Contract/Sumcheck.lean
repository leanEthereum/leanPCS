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

end Ctx

end Pi2.Contract

end
