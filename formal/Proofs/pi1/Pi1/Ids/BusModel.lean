-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bus model of `Pi1.Ids.Build` (legacy
-- formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Bus.lean's `BusModelK` at the Keccak VM, `IdsMain/Discharge.lean`).
module

public import Pi1.Ids.RealizeC

@[expose] public section

/-!
# Round `0`'s bus model on the Keccak VM, and `mainOfPolys`

**`busModel D hp hlb hs hcv`**: the bus model (`Pi1.Piop.BusModelG`) of the Keccak VM's instance read off `C1`
(`instK`, `stackK`, `inputK`): the heap read off `C1` (`hdOf`, well formed: `hdOf_wf`; realizing the bus where the
copies hold: `hdOf_realizes`), the copies `CopiesK`, the bus bound `busBound` (`busCount_push_pull`), the constraint
vectors `cvecOf` on the `2^{r_W}` rows, of length at most `ncvOf` (`length_constraintsP`), and the constraint vectors'
reading `hcv : CvecOk D hp` (their vanishing gives the instance's constraints, nonzero counts, public lines and the
copies).

**`mainOfPolys`**: the identities as polynomials give `MainOK` (`mainOK_of_polys`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Piop

/-- **The constraint vectors' reading**: where they vanish on `V_{r_W}`, the Keccak VM's constraints vanish, its counts
are nonzero, its public lines hold, and the copies hold (legacy `CvecOkK`, `KvConstraintsK`). -/
def CvecOk (D : Dep) (hp : D.program.Valid) : Prop :=
  ∀ (s : St4) (c : Stk), (∀ x < 2 ^ D.shape.constraintVars, ∀ v ∈ cvecOf D s c x, v = 0) →
    (instK D hp s).ConstraintsVanish (stackK D hp s c) ∧ (instK D hp s).CountsNonzero (stackK D hp s c) ∧
      (instK D hp s).PublicLinesHold (inputK D hp s) (stackK D hp s c) ∧ CopiesK D s c

theorem cvecOf_len (D : Dep) (s : St4) (c : Stk) (x : ℕ) : (cvecOf D s c x).length ≤ ncvOf := by
  unfold cvecOf
  split_ifs
  · rw [List.length_map]; exact length_constraintsP _ _ _
  · simp [ncvOf]

/-- **Round `0`'s bus model on the Keccak VM.** -/
noncomputable def busModel (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) (hcv : CvecOk D hp) :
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
  cvec_ok := hcv

theorem busModel_N (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) (hcv : CvecOk D hp) : (busModel D hp hlb hs hcv).N = busBound D.shape := rfl

theorem busModel_ncv (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) (hcv : CvecOk D hp) : (busModel D hp hlb hs hcv).ncv = ncvOf := rfl

theorem busModel_copies (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) (hcv : CvecOk D hp) : (busModel D hp hlb hs hcv).Copies = CopiesK D := rfl

theorem ncvOf_eq : ncvOf = 174 := by decide

/-- **`mainOfPolys`**: the identities as polynomials give round `0`'s state. -/
theorem mainOfPolys (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (hs : D.shape ∈ Security.Pi1.shapes) (hcv : CvecOk D hp) :
    ∀ s c1 ch fd c2, (∀ Q ∈ polys D s c1 ch fd c2, Q = 0) →
      (busModel D hp hlb hs hcv).MainOK s c1 (expandCh ch) := by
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
