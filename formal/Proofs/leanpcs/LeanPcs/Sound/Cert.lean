module

public import LeanPcs.Params.Deployed
public import LeanPcs.Ladder
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec
public import LeanVM.Protocol.Compile.SpecRules.Basic
public import Mathlib.Tactic.GCongr
public import LeanVM.Protocol.Compile.SpecRules.Bind
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanVM.Protocol.Compile.SpecRules.Cert

/-!
# The doom certificate of leanPCS's verifier

The random-oracle engine takes a verifier program from the empty history with a doom certificate
(`CertG`). leanPCS's verifier runs `verifyWhir` on a statement: a commitment and a claim. The
program of the certificate reads the statement first.

* `rootReads`, `pcsProgramOn`, `pcsProgramI`: the commitment of level `0`, then the point and the
  value as scalars (`rootHistory`), then the opening, returning its trace (`verifyWhirG`). The
  verifier's run starts after the statement.
* `Static shape W₀ point value`: **the static condition**: some candidate of the committed word
  `W₀` at level `0`'s threshold (`thr0`) satisfies the claim. `StaticG shape h`: the history `h`
  holds a root history, and whenever its root history is that of a word and a claim, they are
  `Static`.
* `pcsSpecOn`: the program from the empty history. After the statement the doom is "`StaticG`, or
  every candidate violates the claim", which holds whatever the statement; from the
  second the opening does not return (`deployedOpeningSpec`), so an accepting return satisfies
  `StaticG`.
* `pcsCert : CertG (pcsProgramI shape) (StaticG shape)` and `pcsCert_bound`: every group's escape,
  after the grind before it, is at most `pcsEps = 2^-160`.
-/

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol
  LeanVM.Protocol.Compile LeanVM.Prover LeanPcs.Protocol.Whir.Sound
  LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd

@[expose] public section

variable (shape : Shape)

/-! ## The program -/

/-- The height of the tree of level `0`: `2^(n − 6 + ν_0)` leaves. -/
def rootHeight : ℕ := shape.n - laneBits + shape.logInvRate

/-- **The statement's part of the program**: the commitment of level `0`, the point and the
value. -/
def rootReads : VerifierProgram (List E × E) :=
  readCommitment (rootHeight shape) (2 ^ laneBits) >>= fun _ ↦
  readScalars shape.n >>= fun point ↦
  readScalar >>= fun value ↦
  VerifierProgram.ret (point, value)

/-- **The program of an opening on `levels`**: the statement, then the opening of its claim,
accepting where the opening returns. -/
def pcsProgramOn (levels : List Level) : VerifierProgram Bool :=
  (rootReads shape).bind fun r ↦
    (verifyWhirG levels shape.n r.1 r.2).bind fun _ ↦ VerifierProgram.ret true

/-- **The program of an opening at a shape**, on the levels of its ladder. -/
def pcsProgramI : VerifierProgram Bool :=
  pcsProgramOn shape ((Spec.LeanPcs.ladder shape.n shape.logInvRate).getD [])

/-- **The root history of a statement**: the commitment of the word `W₀`, then the statement's
scalars. -/
def rootHistory (W₀ : Word) (point : List E) (value : E) : List Ev :=
  Ev.commit (rootHeight shape) (2 ^ laneBits) W₀ :: (point ++ [value]).map Ev.read

/-- The length of a root history: the commitment, the point and the value. -/
def rootLen (n : ℕ) : ℕ := n + 2

theorem length_rootHistory (W₀ : Word) (point : List E) (value : E)
    (hpoint : point.length = shape.n) :
    (rootHistory shape W₀ point value).length = rootLen shape.n := by
  simp only [rootHistory, rootLen, List.length_cons, List.length_map, List.length_append, hpoint,
    List.length_nil]

/-- The commitment of a root history. -/
theorem commits_rootHistory (W₀ : Word) (point : List E) (value : E) :
    commits (rootHistory shape W₀ point value) = [(rootHeight shape, 2 ^ laneBits, W₀)] := by
  have h : ∀ l : List E, commits (l.map Ev.read) = [] := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih => exact ih
  rw [rootHistory, commits, h]

variable {shape} in
/-- **A root history names its statement**: root histories of points of equal lengths are equal
only for the same word, point and value. -/
theorem rootHistory_inj {W₀ W₀' : Word} {point point' : List E} {value value' : E}
    (hpoint : point.length = point'.length)
    (h : rootHistory shape W₀ point value = rootHistory shape W₀' point' value') :
    W₀ = W₀' ∧ point = point' ∧ value = value' := by
  simp only [rootHistory, List.cons.injEq, Ev.commit.injEq, true_and] at h
  obtain ⟨hW, hl⟩ := h
  have hl' := List.map_injective_iff.mpr (fun _ _ h ↦ Ev.read.inj h) hl
  obtain ⟨h1, h2⟩ := List.append_inj hl' hpoint
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨hW, h1, h2⟩

/-! ## The static condition -/

/-- **The static condition** of a committed word and a claim: some candidate of the word at level
`0`'s threshold satisfies the claim. -/
def Static (W₀ : Word) (point : List E) (value : E) : Prop :=
  ∃ q ∈ Candidates shape.n shape.logInvRate (thr0 shape) W₀,
    StackClaim.Holds shape.n (eqEval point, value) q

/-- **The static condition of a history**: it holds a root history, and whenever its root history
is that of the word `W₀` and a claim, they are `Static`. -/
def StaticG (h : List Ev) : Prop :=
  rootLen shape.n ≤ h.length ∧ ∀ (W₀ : Word) (point : List E) (value : E),
    WellShaped (2 ^ laneBits) W₀ → point.length = shape.n →
    h.take (rootLen shape.n) = rootHistory shape W₀ point value →
    Static shape W₀ point value

/-- The static condition is one of the root history: later events keep it. -/
theorem staticG_append (h l : List Ev) (hs : StaticG shape h) : StaticG shape (h ++ l) :=
  ⟨by simp; have := hs.1; omega, by rw [List.take_append_of_le_length hs.1]; exact hs.2⟩

/-! ## The statement -/

/-- A scalar, the history recorded. -/
noncomputable def readTrack {εmax T : ENNReal} (I : List Ev → Prop) (hT : T ≤ εmax) :
    Compile.Spec readScalar I (fun x h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) εmax 0 T :=
  Spec.readE (fun h₀ _ hI ↦ ⟨h₀, hI, rfl⟩) hT

/-- `n` scalars, the history recorded. -/
noncomputable def readNTrack {εmax : ENNReal} (I : List Ev → Prop) :
    (n : ℕ) → Compile.Spec (readScalars n) I
      (fun xs h ↦ xs.length = n ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) εmax 0 0
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read)
      (T := 0) []).mono (fun h hI ↦ ⟨rfl, h, hI, by simp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (readTrack I zero_le).bind' fun x ↦
      (readNTrack (fun h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) n).bind' fun xs ↦
        (Spec.ret (Post := fun xs h ↦ xs.length = n + 1 ∧
            ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) (T := 0) (x :: xs)).mono
          (fun h hp ↦ by
            obtain ⟨hl, h'', ⟨h', hI, rfl⟩, rfl⟩ := hp
            exact ⟨by simp [hl], h', hI, by simp⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- After the statement: the history is the root history of a well-shaped word and the scalars
read. -/
def RootAt (r : List E × E) (h : List Ev) : Prop :=
  ∃ W₀ : Word, WellShaped (2 ^ laneBits) W₀ ∧ r.1.length = shape.n ∧
    h = rootHistory shape W₀ r.1 r.2

/-- **The statement's part**: from the empty history, `rootReads` leaves the root history of a
well-shaped word and the scalars it returns; its last scalar may be followed by a group of lead
`T`. -/
noncomputable def rootReadsSpec {εmax T : ENNReal} (hT : T ≤ εmax) :
    Compile.Spec (rootReads shape) (fun h ↦ h = []) (fun r h ↦ RootAt shape r h) εmax 0 T :=
  (Spec.commitP (Pre := fun h ↦ h = [])
    (Post := fun _ h ↦ ∃ W₀ : Word, WellShaped (2 ^ laneBits) W₀ ∧
      h = [Ev.commit (rootHeight shape) (2 ^ laneBits) W₀]) _ _
    (fun h₀ W hp hW ↦ ⟨W, hW, by rw [hp]; rfl⟩) zero_le).bind' fun _ ↦
  (readNTrack _ shape.n).bind' fun point ↦
  (readTrack _ hT).bind' fun value ↦
  (Spec.ret (Post := fun r h ↦ RootAt shape r h) (T := T) (point, value)).mono
    (fun h hp ↦ by
      obtain ⟨h2, ⟨hl1, h1, ⟨W₀, hW, rfl⟩, rfl⟩, rfl⟩ := hp
      exact ⟨W₀, hW, hl1, by simp [rootHistory]⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The opening -/

variable {shape}

/-- **The doom after the statement**: unless the static condition holds, every candidate of the
committed word violates the claim. -/
theorem openingPre_of_root (r : List E × E) {h : List Ev} (hr : RootAt shape r h)
    (hS : ¬ StaticG shape h) :
    OpeningPre shape.n shape.logInvRate (thr0 shape) (eqEval r.1, r.2) (fun _ ↦ True)
      (commits h) := by
  obtain ⟨W₀, hW, h1, rfl⟩ := hr
  have hlen := length_rootHistory shape W₀ r.1 r.2 h1
  rw [commits_rootHistory]
  refine ⟨⟨rfl, W₀, rfl, hW⟩, fun q hq _ hc ↦ ?_⟩
  refine hS ⟨hlen.ge, fun W₀' point value _ hp heq ↦ ?_⟩
  rw [List.take_of_length_le hlen.le] at heq
  obtain ⟨rfl, rfl, rfl⟩ := rootHistory_inj (h1.trans hp.symm) heq
  rw [wordOf_eq (i := 0) rfl] at hq
  exact ⟨q, hq, hc⟩

variable (shape) in
/-- **The opening after the statement**: it returns only where the static condition holds. -/
noncomputable def bodySpec (hv : shape.Valid) {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) (r : List E × E) :
    Compile.Spec (verifyWhirG levels shape.n r.1 r.2) (fun h ↦ RootAt shape r h)
      (fun _ h ↦ False ∨ StaticG shape h) pcsEps 0 0 :=
  if hl : r.1.length = shape.n then
    (orInvSpec ((deployedOpeningSpec hv hc r.1 r.2 hl fun _ ↦ True).mono
        (Pre' := fun h ↦ RootAt shape r h ∧ ¬ StaticG shape h)
        (Post' := fun _ _ ↦ False)
        (fun _ hp ↦ openingPre_of_root r hp.1 hp.2)
        (fun tr h hg ↦ by
          obtain ⟨q, -, hq⟩ := traceGood_cands hv (fun _ ↦ True) tr (commits h) hg
          exact hq trivial)
        le_rfl le_rfl le_rfl)
      (StaticG shape) (staticG_append shape)).mono
      (fun h hp ↦ by
        by_cases hS : StaticG shape h
        · exact Or.inr hS
        · exact Or.inl ⟨hp, hS⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hl (by
      obtain ⟨W₀, -, h1, -⟩ := hp
      exact h1))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

variable (shape) in
/-- **The specification of the program on the levels of a valid shape**, from the empty history:
every group at most `pcsEps` after its grind, and an accepting return satisfies the static
condition. -/
noncomputable def pcsSpecOn (hv : shape.Valid) {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) :
    Compile.Spec (pcsProgramOn shape levels) (fun h ↦ h = [])
      (fun b h ↦ b = false ∨ StaticG shape h) pcsEps 0 0 :=
  (rootReadsSpec shape zero_le).bind fun r ↦
  (bodySpec shape hv hc r).bind fun _ ↦
  (Spec.ret (Post := fun b h ↦ b = false ∨ StaticG shape h) (T := 0) true).mono
    (fun _ hp ↦ Or.inr (hp.elim False.elim id)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The program of a valid shape is the program on its levels. -/
theorem pcsProgramI_eq {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) :
    pcsProgramOn shape levels = pcsProgramI shape := by
  rw [pcsProgramI, hc]
  rfl

variable (shape) in
/-- **The specification of the program of a valid shape** from the empty history. -/
noncomputable def pcsSpec0 (hv : shape.Valid) :
    Compile.Spec (pcsProgramI shape) (fun h ↦ h = []) (fun b h ↦ b = false ∨ StaticG shape h)
      pcsEps 0 0 :=
  Spec.congr (pcsProgramI_eq (ladder_facts hv).choose_spec.1)
    (pcsSpecOn shape hv (ladder_facts hv).choose_spec.1)

/-- A specification from the empty history, read from no history: its potential is the same. -/
theorem monoFalse_V {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax : ENNReal}
    (S : Compile.Spec P (fun h ↦ h = []) Post εmax 0 0) (h₀ l : List Ev) :
    (S.mono (Pre' := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).V
      h₀ l = S.V h₀ l := rfl

variable (shape) in
/-- The specification of the program of a valid shape, as a certificate reads it. -/
noncomputable def pcsSpecF (hv : shape.Valid) :
    Compile.Spec (pcsProgramI shape) (fun _ ↦ False) (fun b h ↦ b = false ∨ StaticG shape h)
      pcsEps 0 0 :=
  (pcsSpec0 shape hv).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

variable (shape) in
/-- **The doom certificate of leanPCS's verifier**: from doom, it accepts only where the static
condition holds. -/
noncomputable def pcsCert (hv : shape.Valid) : CertG (pcsProgramI shape) (StaticG shape) :=
  (pcsSpecF shape hv).toCertG

/-- **The certificate's bound**: every group's escape, after the grind before it, is at most
`pcsEps = 2^-160`. -/
theorem pcsCert_bound (hv : shape.Valid) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * (pcsCert shape hv).ε h ≤ pcsEps :=
  Spec.toCertG_bound (pcsSpecF shape hv) (fun _ ↦ by
    rw [pcsSpecF, monoFalse_V]
    exact ((pcsSpec0 shape hv).start_V [] rfl).trans zero_le) h

end
end LeanPcs
