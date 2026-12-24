-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bus model of `Pi1.Ids.Build` (legacy
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Bus.lean's `BusModelK` at the Keccak VM, `IdsMain/Discharge.lean`).
module

public import Pi1.Ids.RealizeC
public import Pi1.Ids.Cvec

@[expose] public section

/-!
# Round `0`'s bus model on the Keccak VM, and `mainOfPolys`

**`busModel D hp hlb hs`**: the bus model (`Pi1.Piop.BusModelG`) of the Keccak VM's instance read off `C1`
(`instK`, `stackK`, `inputK`): the heap read off `C1` (`hdOf`, well formed: `hdOf_wf`; realizing the bus where the
copies hold: `hdOf_realizes`), the copies `CopiesK`, the bus bound `busBound` (`busCount_push_pull`), the constraint
vectors `cvecOf` on the `2^{r_W}` rows, of length at most `ncvOf` (`length_constraintsP`), whose vanishing gives the
instance's constraints, nonzero counts, public lines and the copies (`cvec_ok`).

**`mainOfPolys`**: the identities as polynomials give `MainOK` (`mainOK_of_polys`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Piop

theorem cvecOf_len (D : Dep) (s : St4) (c : Stk) (x : ℕ) : (cvecOf D s c x).length ≤ ncvOf := by
  unfold cvecOf
  split_ifs
  · rw [List.length_map]; exact length_constraintsP _ _ _
  · simp [ncvOf]

/-- **Round `0`'s bus model on the Keccak VM.** -/
noncomputable def busModel (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) :
    BusModelG (instK D hp) (stackK D hp) (inputK D hp) where
  hd := hdOf D
  wf := hdOf_wf D hs
  Copies := CopiesK D
  realizes s c hcp := hdOf_realizes D hp s c hlb hs hcp
  N := busBound D.shape
  hpush s _ hcp := (busCount_push_pull D hp hlb s (countsFit_nat (Pi1.Sound.Inst.heights_length hs) hcp.1)).1
  hpull s _ hcp := (busCount_push_pull D hp hlb s (countsFit_nat (Pi1.Sound.Inst.heights_length hs) hcp.1)).2
  nrows := 2 ^ D.shape.constraintVars
  cvec := cvecOf D
  ncv := ncvOf
  cvec_len := cvecOf_len D
  cvec_ok s c hall := cvec_ok D hp hs s c hall

theorem busModel_N (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) : (busModel D hp hlb hs).N = busBound D.shape := rfl

theorem busModel_ncv (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) : (busModel D hp hlb hs).ncv = ncvOf := rfl

theorem busModel_copies (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) : (busModel D hp hlb hs).Copies = CopiesK D := rfl

theorem ncvOf_eq : ncvOf = 174 := by decide

/-- **`mainOfPolys`**: the identities as polynomials give round `0`'s state. -/
theorem mainOfPolys (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) :
    ∀ s c1 ch fd c2, (∀ Q ∈ polys D s c1 ch fd c2, Q = 0) →
      (busModel D hp hlb hs).MainOK s c1 (expandCh ch) := by
  intro s c1 ch fd c2 h
  obtain ⟨h1, h2⟩ := mainOK_of_polys D hs s c1 ch fd c2 h
  exact ⟨h1, h2⟩

end Pi1.Ids

end

/-- info: 'Pi1.Ids.mainOfPolys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.mainOfPolys

/-- info: 'Pi1.Ids.busModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.busModel
