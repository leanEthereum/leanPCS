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

end Ctx

end Pi2.Contract

end
