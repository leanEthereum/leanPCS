module

public import Pi2.Contract.Quotient

/-!
# The reduction with the fold values (D8t)

`Spec.Pi2.reduceValuesWith` at Keccak-f[1600], its blocks named (`reduceValuesWith_eq`: the groups' indicators
`groupFraction`, the pushes `pushes`), and the replay's `reduceValuesR` simulating it (`Sim.reduceValues`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- A group's indicators summed, on `E`. -/
def groupFraction (spec : VerifierSpec) (zt : Array E) (g : Group) : E × E :=
  let dens := g.pairs.map fun p ↦ let sp := spec.pairs.getD p default; at! zt sp.logRows + kE sp.z
  (dens.drop 1).foldl (fun (n, d) x ↦ (n * x + d, d * x)) ((1 : E), dens.headD 0)

/-- The pushes' fraction and `v_0`, on `E`. -/
def pushes (spec : VerifierSpec) (cells : Array E) (gammas : Nat → E) (zt : Array E) (groups : List (E × E)) :
    E × E × E :=
  let v0 := at! cells 0
  let acc := (spec.groups.zip groups).foldl (fun acc (g, (numerator, denominator)) ↦
    let value := g.formula.eval (fun c ↦ at! cells (c ^^^ g.role)) gammas + v0
    addFraction acc (if g.pairs.length = 1 then value else numerator * value) denominator) none
  let nd := fractionOf (kappaShare spec (at! zt 0) acc)
  (v0, nd.1, nd.2)

/-- The witness and setup claims and the reduction's result, from the head and what was read and drawn after it. -/
def valuesResult (spec : VerifierSpec) (head : Head) (a : Array E) (sigmaT rho : E) (quotient : Spec.Pi2.Claim) :
    Reduced :=
  let w := digits head.t spec.logN
  { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
    publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
    witnessOod := head.witnessOod, quotientOod := head.quotientOod
    witness := witnessByValues a rho w spec.logRow spec.logN, quotient
    setup := (padded (w.toList.take spec.logN) (stackVars spec.logN).2.2, sigmaT), witness2 := none }

theorem reduceValuesWith_eq (spec : VerifierSpec) (head : Head) :
    reduceValuesWith keccakPerm spec head =
      (nextScalars (2 ^ spec.logRow) >>= fun as ↦ nextScalar >>= fun sigmaT ↦ sampleWith keccakPerm >>= fun rho ↦
        let w := digits head.t spec.logN
        let cells := foldCells w as.toArray spec.logRow
        let zt := blockVanishing spec head.t
        let gammas := powers head.gamma (spec.maxGamma + 1)
        let cs := publicSide spec head.scalars.toArray head.alpha (at! gammas)
        let ps := pushes spec cells (at! gammas) zt (spec.groups.map (groupFraction spec zt))
        quotientClaim w head.alpha head.t sigmaT ps.2.2 cs.2 (fun z aT aS cH ↦
            z * cH * cs.1 * ps.2.2 + head.t * cs.2 * (ps.2.2 * (ps.1 * aS + ps.1 * aT) + z * ps.2.1 * aT)) >>=
          fun quotient ↦ Pure.pure (valuesResult spec head as.toArray sigmaT rho quotient)) := rfl

theorem holds_foldlM₂ {α β γ δ : Type} {f : α → γ → Option α} {F : β → δ → β} {S : γ → δ → Prop}
    {R : α → β → Prop} {l : List γ} {lE : List δ} (hl : List.Forall₂ S l lE)
    (hf : ∀ x y, S x y → ∀ a b, R a b → Holds (f a x) fun a' ↦ R a' (F b y)) :
    ∀ a b, R a b → Holds (l.foldlM f a) fun a' ↦ R a' (lE.foldl F b) := by
  induction hl with
  | nil => exact fun a b h ↦ Holds.some h
  | cons hxy _ ih =>
    intro a b h
    simp only [List.foldlM_cons, List.foldl_cons]
    apply Holds.bind
    exact (hf _ _ hxy a b h).weaken fun a' h' ↦ ih a' _ h'

theorem forall₂_zip {α β γ : Type} {R : β → γ → Prop} (gs : List α) {l₁ : List β} {l₂ : List γ}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ (fun x y ↦ x.1 = y.1 ∧ R x.2 y.2) (gs.zip l₁) (gs.zip l₂) := by
  induction h generalizing gs with
  | nil => simp
  | cons hxy _ ih =>
    rcases gs with _ | ⟨g, gs⟩
    · simp
    · exact List.Forall₂.cons ⟨rfl, hxy⟩ (ih gs)

namespace Ctx

variable (C : Ctx)

/-- Nodes standing for a pair of elements. -/
def IsP (p : Nat × Nat) (e : E × E) : Prop := C.Is p.1 e.1 ∧ C.Is p.2 e.2

theorem groupFractionR_is (spec : VerifierSpec) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte) (g : Group) :
    Holds (groupFractionR C.ix spec zt g) fun p ↦ C.IsP p (groupFraction spec zte g) := by
  unfold groupFractionR groupFraction
  apply Holds.bind
  refine (holds_mapM (R := C.Is) (F := fun p ↦ let sp := spec.pairs.getD p default; at! zte sp.logRows + kE sp.z)
    _ fun p _ ↦ ?_).weaken fun dens hd ↦ ?_
  · apply Holds.bind
    refine (C.atR_is hz _).weaken fun x hx ↦ ?_
    apply Holds.bind
    refine (C.cnst_is _).weaken fun c hc ↦ C.add_is hx hc
  apply Holds.bind
  refine (C.cnst_is 1).weaken fun one hone ↦ ?_
  apply Holds.bind
  intro d0 hd0
  generalize (g.pairs.map fun p ↦ let sp := spec.pairs.getD p default; at! zte sp.logRows + kE sp.z) = densE at hd ⊢
  have hh : C.Is d0 (densE.headD 0) := by
    rcases hd with _ | ⟨hx, _⟩
    · cases hd0
    · cases hd0; exact hx
  exact holds_foldlM₂ (R := C.IsP) (F := fun (nd : E × E) x ↦ (nd.1 * x + nd.2, nd.2 * x))
    (List.forall₂_drop 1 hd) (fun x y hxy a b h ↦ by
      apply Holds.bind
      refine (C.mul_is h.1 hxy).weaken fun m hm ↦ ?_
      apply Holds.bind
      refine (C.add_is hm h.2).weaken fun n hn ↦ ?_
      apply Holds.bind
      exact (C.mul_is h.2 hxy).weaken fun dd hdd ↦ Holds.pure ⟨hn, hdd⟩) _ _ ⟨hone, hh⟩

theorem pushesR_is (spec : VerifierSpec) {cells : Array Nat} {ce : Array E} (hc : C.IsA cells ce)
    {gs : Array Nat} {ge : Array E} (hg : C.IsA gs ge) {zt : Array Nat} {zte : Array E} (hz : C.IsA zt zte)
    {groups : List (Nat × Nat)} {groupsE : List (E × E)} (hgr : List.Forall₂ C.IsP groups groupsE) :
    Holds (pushesR C.ix spec cells gs zt groups) fun r ↦
      C.Is r.1 (pushes spec ce (at! ge) zte groupsE).1 ∧ C.Is r.2.1 (pushes spec ce (at! ge) zte groupsE).2.1 ∧
        C.Is r.2.2 (pushes spec ce (at! ge) zte groupsE).2.2 := by
  unfold pushesR pushes
  apply Holds.bind
  refine (C.atR_is hc 0).weaken fun v0 hv0 ↦ ?_
  apply Holds.bind
  refine (holds_foldlM₂ (R := C.IsF) (F := fun (acc : Option (E × E)) (x : Group × (E × E)) ↦
      let value := x.1.formula.eval (fun c ↦ at! ce (c ^^^ x.1.role)) (at! ge) + at! ce 0
      addFraction acc (if x.1.pairs.length = 1 then value else x.2.1 * value) x.2.2)
    (forall₂_zip spec.groups hgr) (fun x y hxy a b h ↦ ?_) none none (by simp [IsF])).weaken fun acc hacc ↦ ?_
  · obtain ⟨grp, n, d⟩ := x
    obtain ⟨grp', ne, de⟩ := y
    obtain ⟨rfl, hn, hd⟩ := hxy
    simp only at hn hd ⊢
    apply Holds.bind
    refine (C.formulaR_is hg grp.formula (cellE := fun c ↦ at! ce (c ^^^ grp.role))
      fun c ↦ C.atR_is hc _).weaken fun f hf ↦ ?_
    apply Holds.bind
    refine (C.add_is hf hv0).weaken fun value hvalue ↦ ?_
    by_cases h1 : grp.pairs.length = 1
    · simp only [h1, ↓reduceIte]
      apply Holds.bind
      exact Holds.pure (C.addFractionR_is h hvalue hd)
    · simp only [h1, ↓reduceIte]
      apply Holds.bind
      exact (C.mul_is hn hvalue).weaken fun t ht ↦ C.addFractionR_is h ht hd
  · apply Holds.bind
    refine (C.atR_is hz 0).weaken fun z0 hz0 ↦ ?_
    apply Holds.bind
    refine (C.kappaShareR_is spec hz0 hacc).weaken fun acc' hacc' ↦ ?_
    apply Holds.bind
    refine (C.fractionOfR_is hacc').weaken fun nd hnd ↦ ?_
    obtain ⟨n, d⟩ := nd
    exact Holds.pure ⟨hv0, hnd.1, hnd.2⟩

/-- The replay's head stands for the verifier's. -/
def HeadRel (h : HeadR) (he : Head) : Prop :=
  C.IsL h.scalars he.scalars ∧ List.Forall₂ C.At h.hashes he.hashes ∧ C.At h.witnessRoot he.witnessRoot ∧
    C.At h.quotientRoot he.quotientRoot ∧ C.Is h.witnessOod he.witnessOod ∧ C.Is h.quotientOod he.quotientOod ∧
    C.Is h.alpha he.alpha ∧ C.Is h.gamma he.gamma ∧ C.Is h.t he.t

/-- A claim's nodes. -/
def ClaimIs (c : List Nat × Nat) (ce : Spec.Pi2.Claim) : Prop := C.IsL c.1 ce.1 ∧ C.Is c.2 ce.2

/-- An optional claim's nodes. -/
def OptClaimIs : Option (List Nat × Nat) → Option Spec.Pi2.Claim → Prop
  | none, none => True
  | some c, some ce => C.ClaimIs c ce
  | _, _ => False

/-- **What the replay leaves stands for what the verifier's reduction leaves.** -/
def RedRel (R : ReducedR) (r : Reduced) : Prop :=
  List.Forall₂ C.At R.head.hashes r.hashes ∧ C.At R.head.witnessRoot r.witnessRoot ∧
    C.At R.head.quotientRoot r.quotientRoot ∧ C.Is R.head.witnessOod r.witnessOod ∧
    C.Is R.head.quotientOod r.quotientOod ∧ C.ClaimIs R.witness r.witness ∧ C.ClaimIs R.quotient r.quotient ∧
    C.ClaimIs R.setup r.setup ∧ C.OptClaimIs R.witness2 r.witness2

/-- **The reduction with the fold values.** -/
theorem Sim.reduceValues (spec : VerifierSpec) (hr : 1 ≤ spec.logRow) {h : HeadR} {he : Head}
    (hh : C.HeadRel h he) : C.Sim (reduceValuesR C.ix spec h) (reduceValuesWith keccakPerm spec he) C.RedRel := by
  obtain ⟨hsc, hhs, hwr, hqr, hwo, hqo, ha, hg, ht⟩ := hh
  refine Sim.congr_right C (fun c ↦ by rw [reduceValuesWith_eq]) ?_
  unfold reduceValuesR
  refine Sim.bind C (Sim.nextScalars C _) (fun _ ↦ by rmono) fun as asE has ↦ ?_
  refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun sigmaT sigmaTE hs ↦ ?_
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun rho rhoE hrho ↦ ?_
  have hA : C.IsA as.toArray asE.toArray := by simpa [IsA] using has
  refine Sim.liftL C (Q := fun x ↦ C.IsA x.1 (digits he.t spec.logN) ∧
      C.IsA x.2.1 (foldCells (digits he.t spec.logN) asE.toArray spec.logRow) ∧
      C.IsA x.2.2.1 (blockVanishing spec he.t) ∧
      List.Forall₂ C.IsP x.2.2.2.1 (spec.groups.map (groupFraction spec (blockVanishing spec he.t))) ∧
      C.IsA x.2.2.2.2.1 (powers he.gamma (spec.maxGamma + 1)) ∧
      C.Is x.2.2.2.2.2.1 (publicSide spec he.scalars.toArray he.alpha (at! (powers he.gamma (spec.maxGamma + 1)))).1 ∧
      C.Is x.2.2.2.2.2.2 (publicSide spec he.scalars.toArray he.alpha (at! (powers he.gamma (spec.maxGamma + 1)))).2)
    ?_ (fun _ ↦ by rmono) fun x hx ↦ ?_
  · apply Holds.bind
    refine (C.digitsR_is ht _).weaken fun w hw ↦ ?_
    apply Holds.bind
    refine (C.foldCellsR_is hw hA _).weaken fun cells hcells ↦ ?_
    apply Holds.bind
    refine (C.blockVanishingR_is spec ht).weaken fun zt hzt ↦ ?_
    apply Holds.bind
    refine (holds_mapM (R := C.IsP) _ fun g _ ↦ C.groupFractionR_is spec hzt g).weaken fun groups hgroups ↦ ?_
    apply Holds.bind
    refine (C.powersR_is hg _).weaken fun gammas hgammas ↦ ?_
    apply Holds.bind
    refine (C.publicSideR_is hgammas spec (sc := h.scalars.toArray) (se := he.scalars.toArray)
      (by simpa [IsA] using hsc) ha).weaken fun cs hcs ↦ ?_
    obtain ⟨cNum, cDen⟩ := cs
    exact Holds.pure ⟨hw, hcells, hzt, hgroups, hgammas, hcs.1, hcs.2⟩
  obtain ⟨w, cells, zt, groups, gammas, cNum, cDen⟩ := x
  obtain ⟨hw, hcells, hzt, hgroups, hgammas, hcn, hcd⟩ := hx
  simp only
  refine Sim.liftL C (C.pushesR_is spec hcells hgammas hzt hgroups) (fun _ ↦ by rmono) fun vnd hvnd ↦ ?_
  obtain ⟨v0, num, den⟩ := vnd
  obtain ⟨hv0, hnum, hden⟩ := hvnd
  simp only
  refine Sim.bind C (Sim.quotientClaim C hw ha ht hs hden hcd ?_) (fun _ ↦ RMono.lift _) fun q qe hq ↦ ?_
  · intro z aT aS cH ze aTe aSe cHe hz haT haS hcH
    apply Holds.bind
    refine (C.mul_is hz hcH).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hm1 hcn).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hm2 hden).weaken fun l hl ↦ ?_
    apply Holds.bind
    refine (C.mul_is hv0 haS).weaken fun a1 ha1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hv0 haT).weaken fun a2 ha2 ↦ ?_
    apply Holds.bind
    refine (C.add_is ha1 ha2).weaken fun a3 ha3 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hden ha3).weaken fun a4 ha4 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hz hnum).weaken fun a5 ha5 ↦ ?_
    apply Holds.bind
    refine (C.mul_is ha5 haT).weaken fun a6 ha6 ↦ ?_
    apply Holds.bind
    refine (C.add_is ha4 ha6).weaken fun inner hinner ↦ ?_
    apply Holds.bind
    refine (C.mul_is ht hcd).weaken fun a7 ha7 ↦ ?_
    apply Holds.bind
    refine (C.mul_is ha7 hinner).weaken fun a8 ha8 ↦ ?_
    exact C.add_is hl ha8
  refine Sim.lift C ?_
  apply Holds.bind
  refine (C.witnessByValuesR_is hA hrho hw hr spec.logN).weaken fun wit hwit ↦ ?_
  apply Holds.bind
  refine (C.paddedR_is (List.forall₂_take _ hw) _).weaken fun sp hsp ↦ ?_
  exact Holds.pure ⟨hhs, hwr, hqr, hwo, hqo, hwit, hq, ⟨hsp, hs⟩, trivial⟩

/-- **The verifier's reduction**, D8t's. -/
theorem Sim.reduce (spec : VerifierSpec) (hfold : spec.fold = .values) (hreads : ∀ r ∈ spec.reads, r = .hash)
    (hr : 1 ≤ spec.logRow) {st : List Nat} {ste : List E} (hst : C.IsL st ste) :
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
  rw [hfold]
  exact Sim.reduceValues C spec hr ⟨hsc, hhs, hwr, hqr, hwo, hqo, hal, hga, ht⟩

end Ctx

end Pi2.Contract

end
