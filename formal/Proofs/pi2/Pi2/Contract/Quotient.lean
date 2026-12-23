module

public import Pi2.Contract.Reads

/-!
# The claim on `Q`

`quotient_claim` in two parts around its one check: what it computes before the inversion (`quotientPre`), the
product it requires nonzero, and the claim after (`quotientPost`), on `E` (`quotientClaim_eq`: the verifier's
`Spec.Pi2.quotientClaim`, unfolded) and on the replay's nodes (`Replay.lean`'s `quotientPreR`, `quotientPostR`); the
replay simulates it (`Sim.quotientClaim`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- `quotient_claim` before its inversion, on `E`. -/
def quotientPre (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) : QPre E :=
  let z := at! w (w.size - 1)
  let aT := alpha + t
  let aS := alpha + sigmaT
  let cH := aT * aS
  let tz := t * z
  let y1 := cH + tz
  let y2 := cH + tz * z
  let n1 := num1 z aT aS cH
  let p1 := z * y1
  let p2 := p1 * y2
  let p3 := p2 * den
  let p4 := p3 * cDen
  ⟨z, aT, aS, cH, tz, y1, y2, n1, p1, p2, p3, p4, p4 * cH⟩

/-- `quotient_claim` after its inversion, on `E`. -/
def quotientPost (w : Array E) (t den cDen : E) (q : QPre E) : Spec.Pi2.Claim :=
  let mm := w.size - 1
  let invAll := q.all⁻¹
  let invP4 := invAll * q.cH
  let invP3 := invP4 * cDen
  let invP2 := invP3 * den
  let invY2 := invP2 * q.p1
  let invP1 := invP2 * q.y2
  let invY1 := invP1 * q.z
  let invZ := invP1 * q.y1
  let wInvs := ((List.range mm).reverse.foldl (fun (acc : List E) l ↦ (1 + at! w l) * acc.headD 0 :: acc) [invZ])
  let z0 := q.tz * invY1
  let z1 := q.tz * q.z * invY2
  let value := extension.2 * t * q.cH * q.n1 * invP4
  let u := (List.range mm).map fun l ↦ 1 + wInvs.getD l 0 + wInvs.getD (l + 1) 0
  (padded (u ++ [z0, z1, extension.1.1, extension.1.2]) (stackVars mm).2.1, value)

theorem quotientClaim_eq (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) :
    quotientClaim (m := Id) w alpha t sigmaT den cDen num1 =
      (requireNonzero (quotientPre w alpha t sigmaT den cDen num1).all >>= fun _ ↦
        Pure.pure (quotientPost w t den cDen (quotientPre w alpha t sigmaT den cDen num1))) := rfl

namespace Ctx

variable (C : Ctx)

/-- The nodes of `quotient_claim`'s first part. -/
def IsQ (q : QPre Nat) (qe : QPre E) : Prop :=
  C.Is q.z qe.z ∧ C.Is q.aT qe.aT ∧ C.Is q.aS qe.aS ∧ C.Is q.cH qe.cH ∧ C.Is q.tz qe.tz ∧ C.Is q.y1 qe.y1 ∧
    C.Is q.y2 qe.y2 ∧ C.Is q.n1 qe.n1 ∧ C.Is q.p1 qe.p1 ∧ C.Is q.p2 qe.p2 ∧ C.Is q.p3 qe.p3 ∧ C.Is q.p4 qe.p4 ∧
    C.Is q.all qe.all

/-- A `num₁` on nodes that computes one on `E`. -/
def NumIs (num1 : Nat → Nat → Nat → Nat → Option Nat) (num1E : E → E → E → E → E) : Prop :=
  ∀ z aT aS cH ze aTe aSe cHe, C.Is z ze → C.Is aT aTe → C.Is aS aSe → C.Is cH cHe →
    Holds (num1 z aT aS cH) fun k ↦ C.Is k (num1E ze aTe aSe cHe)

theorem quotientPreR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {alpha t sigmaT den cDen : Nat}
    {alphaE tE sigmaTE denE cDenE : E} (ha : C.Is alpha alphaE) (ht : C.Is t tE) (hs : C.Is sigmaT sigmaTE)
    (hd : C.Is den denE) (hc : C.Is cDen cDenE) {num1 : Nat → Nat → Nat → Nat → Option Nat}
    {num1E : E → E → E → E → E} (hn : C.NumIs num1 num1E) :
    Holds (quotientPreR C.ix w alpha t sigmaT den cDen num1) fun q ↦
      C.IsQ q (quotientPre we alphaE tE sigmaTE denE cDenE num1E) := by
  have hsize : w.size = we.size := by have := hw.length_eq; simpa using this
  unfold quotientPreR quotientPre
  apply Holds.bind
  refine (C.atR_is hw _).weaken fun z hz ↦ ?_
  rw [hsize] at hz
  apply Holds.bind
  refine (C.add_is ha ht).weaken fun aT haT ↦ ?_
  apply Holds.bind
  refine (C.add_is ha hs).weaken fun aS haS ↦ ?_
  apply Holds.bind
  refine (C.mul_is haT haS).weaken fun cH hcH ↦ ?_
  apply Holds.bind
  refine (C.mul_is ht hz).weaken fun tz htz ↦ ?_
  apply Holds.bind
  refine (C.add_is hcH htz).weaken fun y1 hy1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is htz hz).weaken fun tzz htzz ↦ ?_
  apply Holds.bind
  refine (C.add_is hcH htzz).weaken fun y2 hy2 ↦ ?_
  apply Holds.bind
  refine (hn _ _ _ _ _ _ _ _ hz haT haS hcH).weaken fun n1 hn1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hz hy1).weaken fun p1 hp1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hp1 hy2).weaken fun p2 hp2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hp2 hd).weaken fun p3 hp3 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hp3 hc).weaken fun p4 hp4 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hp4 hcH).weaken fun all hall ↦ ?_
  exact Holds.pure ⟨hz, haT, haS, hcH, htz, hy1, hy2, hn1, hp1, hp2, hp3, hp4, hall⟩

theorem quotientPostR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {t den cDen : Nat}
    {tE denE cDenE : E} (ht : C.Is t tE) (hd : C.Is den denE) (hc : C.Is cDen cDenE) {q : QPre Nat}
    {qe : QPre E} (hq : C.IsQ q qe) :
    Holds (quotientPostR C.ix w t den cDen q) fun r ↦
      C.IsL r.1 (quotientPost we tE denE cDenE qe).1 ∧ C.Is r.2 (quotientPost we tE denE cDenE qe).2 := by
  have hsize : w.size = we.size := by have := hw.length_eq; simpa using this
  obtain ⟨hz, haT, haS, hcH, htz, hy1, hy2, hn1, hp1, hp2, hp3, hp4, hall⟩ := hq
  unfold quotientPostR quotientPost
  rw [hsize]
  apply Holds.bind
  refine (C.inverseR_is hall).weaken fun invAll hinvAll ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvAll hcH).weaken fun invP4 hinvP4 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP4 hc).weaken fun invP3 hinvP3 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP3 hd).weaken fun invP2 hinvP2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP2 hp1).weaken fun invY2 hinvY2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP2 hy2).weaken fun invP1 hinvP1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP1 hz).weaken fun invY1 hinvY1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hinvP1 hy1).weaken fun invZ hinvZ ↦ ?_
  apply Holds.bind
  refine (C.cnst_is 1).weaken fun one hone ↦ ?_
  apply Holds.bind
  refine (holds_foldlM (R := fun (acc : List Nat) (accE : List E) ↦ C.IsL acc accE ∧ acc ≠ [])
    (F := fun (acc : List E) l ↦ (1 + at! we l) * acc.headD 0 :: acc) _
    (fun l _ acc accE h ↦ ?_) _ _ ⟨List.Forall₂.cons hinvZ List.Forall₂.nil, by simp⟩).weaken fun wInvs hwi ↦ ?_
  · apply Holds.bind
    refine (C.atR_is hw l).weaken fun x hx ↦ ?_
    apply Holds.bind
    refine (C.add_is hone hx).weaken fun s hs ↦ ?_
    have hhead : C.Is (acc.headD 0) (accE.headD 0) := by
      obtain ⟨h1, h2⟩ := h
      rcases acc with _ | ⟨a, acc⟩
      · exact absurd rfl h2
      · rcases h1 with _ | ⟨ha, _⟩
        exact ha
    apply Holds.bind
    refine (C.mul_is hs hhead).weaken fun m hm ↦ Holds.pure ⟨List.Forall₂.cons hm h.1, by simp⟩
  have hwl : wInvs.length = (we.size - 1) + 1 := by
    rw [hwi.1.length_eq]
    have key : ∀ (ls : List Nat) (acc : List E),
        (ls.foldl (fun (acc : List E) l ↦ (1 + at! we l) * acc.headD 0 :: acc) acc).length =
          acc.length + ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons x ls ih => intro acc; simp only [List.foldl_cons, ih, List.length_cons]; omega
    rw [key]
    simp only [List.length_cons, List.length_nil, List.length_reverse, List.length_range]
    omega
  apply Holds.bind
  refine (C.mul_is htz hinvY1).weaken fun z0 hz0 ↦ ?_
  apply Holds.bind
  refine (C.mul_is htz hz).weaken fun tzz htzz ↦ ?_
  apply Holds.bind
  refine (C.mul_is htzz hinvY2).weaken fun z1 hz1 ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun sc hsc ↦ ?_
  apply Holds.bind
  refine (C.mul_is hsc ht).weaken fun v1 hv1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hv1 hcH).weaken fun v2 hv2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hv2 hn1).weaken fun v3 hv3 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hv3 hinvP4).weaken fun value hvalue ↦ ?_
  apply Holds.bind
  refine (holds_mapM (R := C.Is) _ fun l hl ↦ C.add3_is hone (C.getD_is hwi.1 (by simp at hl; omega))
    (C.getD_is hwi.1 (by simp at hl; omega))).weaken fun u hu ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun e0 he0 ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun e1 he1 ↦ ?_
  apply Holds.bind
  refine (C.paddedR_is (List.rel_append hu (List.Forall₂.cons hz0 (List.Forall₂.cons hz1
    (List.Forall₂.cons he0 (List.Forall₂.cons he1 List.Forall₂.nil))))) _).weaken fun pt hpt ↦ ?_
  exact Holds.pure ⟨hpt, hvalue⟩

/-- **The claim on `Q`.** -/
theorem Sim.quotientClaim {w : Array Nat} {we : Array E} (hw : C.IsA w we) {alpha t sigmaT den cDen : Nat}
    {alphaE tE sigmaTE denE cDenE : E} (ha : C.Is alpha alphaE) (ht : C.Is t tE) (hs : C.Is sigmaT sigmaTE)
    (hd : C.Is den denE) (hc : C.Is cDen cDenE) {num1 : Nat → Nat → Nat → Nat → Option Nat}
    {num1E : E → E → E → E → E} (hn : C.NumIs num1 num1E) :
    C.Sim (quotientClaimR C.ix w alpha t sigmaT den cDen num1)
      (Spec.Pi2.quotientClaim (m := Id) we alphaE tE sigmaTE denE cDenE num1E) fun r e ↦ C.IsL r.1 e.1 ∧ C.Is r.2 e.2 := by
  refine Sim.congr_right C (fun c ↦ by rw [quotientClaim_eq]) ?_
  unfold quotientClaimR
  refine Sim.liftL C (C.quotientPreR_is hw ha ht hs hd hc hn)
    (fun _ ↦ RMono.bind (RMono.requireNonzeroR _) fun _ ↦ RMono.lift _) fun q hq ↦ ?_
  have hall : C.Is q.all (quotientPre we alphaE tE sigmaTE denE cDenE num1E).all := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hq
    exact h
  refine Sim.bind C (Sim.requireNonzero C hall.1) (fun _ ↦ RMono.lift _) fun _ _ _ ↦ ?_
  exact Sim.lift C (C.quotientPostR_is hw ht hd hc hq)

end Ctx

theorem RMono.quotientClaimR (ix : Index) (w : Array Nat) (alpha t sigmaT den cDen : Nat)
    (num1 : Nat → Nat → Nat → Nat → Option Nat) : RMono (quotientClaimR ix w alpha t sigmaT den cDen num1) := by
  unfold Pi2.Contract.quotientClaimR
  rmono

macro_rules
  | `(tactic| rmono) => `(tactic| exact RMono.quotientClaimR _ _ _ _ _ _ _ _)

theorem RMono.roundR (ix : Index) (vars : Nat) (st : (Nat × Nat × Nat) × Nat × Array Nat) (round : Nat) :
    RMono (roundR ix vars st round) := by
  unfold Pi2.Contract.roundR
  dsimp only
  split <;> rmono

macro_rules
  | `(tactic| rmono) => `(tactic| exact RMono.roundR _ _ _ _)

theorem RMono.sumcheckRoundsR (ix : Index) (vars : Nat) : RMono (sumcheckRoundsR ix vars) := by
  unfold Pi2.Contract.sumcheckRoundsR
  exact RMono.bind (RMono.nextScalarsR ix 3) fun _ ↦ RMono.bind (RMono.lift _) fun _ ↦
    RMono.bind (RMono.foldlM _ (fun st r ↦ RMono.roundR ix vars st r) _) fun _ ↦ RMono.pure _

macro_rules
  | `(tactic| rmono) => `(tactic| exact RMono.sumcheckRoundsR _ _)

theorem RMono.reduceValuesR (ix : Index) (spec : VerifierSpec) (head : HeadR) :
    RMono (reduceValuesR ix spec head) := by
  unfold Pi2.Contract.reduceValuesR
  rmono

theorem RMono.reduceSumcheckR (ix : Index) (spec : VerifierSpec) (head : HeadR) :
    RMono (reduceSumcheckR ix spec head) := by
  unfold Pi2.Contract.reduceSumcheckR
  rmono

macro_rules
  | `(tactic| rmono) => `(tactic| exact RMono.reduceValuesR _ _ _)

macro_rules
  | `(tactic| rmono) => `(tactic| exact RMono.reduceSumcheckR _ _ _)

end Pi2.Contract

end
