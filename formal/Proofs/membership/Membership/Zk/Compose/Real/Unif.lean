-- New here: the deployed prover on uniform tables and the masked prover, coupled.
module

public import Membership.Zk.Compose.Real.Points

/-!
# `UnifCoupling`

**`unifCoupling_holds`**: at every permutation fixed from the start, the reporting deployed prover on uniform tables
and `hybW1`'s masked prover are coupled so that the masked one makes the deployed one's proof off the reported runs;
so `RealClosePre` follows from `DeployedBad` alone (`realClosePre_of_bad`).

The deployed index is a closed term whose evaluation the kernel must never start (its rows, its wiring), so both
provers are taken at any index (`maskedG`, `maskedProverWith_eq_G`) and coupled there (`unifCoupling_at`), step by step:
the index's commitment, the padding (the same draw), `W`'s mask table (the deployed prover's draw is the masked prover's
first, `wTable_layout`), `W`'s commitment (`maskedCommitH_first` off a reported out-of-domain point), `α`, `T`'s data,
`T`'s mask table (`tTable_eq`, through `tDataOf ∘ tWordsOf`), `T`'s commitment, the claims (their points are the
layouts', `claimsAt_layoutPoints`), and the openings (`openings_coupled`: the stopped opening is the honest one off a
reported opening, `zkProveStopH_some`, and none where it is none, `zkProveStopH_none`).
-/

@[expose] public section

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

/-! ## The masked prover at any index -/

section G

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α) (index : Index)

/-- `columnsFrom` at an index and cells. -/
def columnsG (cells padding : Array K) : Columns :=
  let uv := columnsOf index cells padding
  ⟨uv.1, uv.2, coefficients (wDataVars - 1) 0 uv.1, coefficients (wDataVars - 1) 0 uv.2⟩

/-- `tDataAt` at an index. -/
def tDataAtG (statement : Statement) (cols : Columns) (alpha : E) : Option TData :=
  let np := 2 ^ (wDataVars - 1)
  let hC := hCoefficients index cols.u cols.v alpha
  let qd := quotientCoefficients index statement.words cols.uC cols.vC hC alpha
  tableData np qd.1 qd.2 hC (index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0)

/-- `prefixWith` at an index and cells. -/
def prefixG (cells : Array K) : m (Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩) × Columns) := do
  let idx ← Prover.commitH H π ⟨index.vars, Spec.Frame.logInvRate⟩ (toWords index.vars index.table)
  let padding ← lift (Security.Membership.uniformDraw Spec.Chacha.streamPadding
    (3 * (2 ^ index.circuit.logRows - index.circuit.usedRows)))
  return (idx, columnsG index cells padding.toArray)

/-- `claimsWith` at an index. -/
def claimsG (statement : Statement) (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    m (List E × Option (Commitments × Claims)) := do
  let (s, _) ← (chain.absorbAll [(rootHalves (digestBytes tCom.root)).1, (rootHalves (digestBytes tCom.root)).2,
    tCom.oodValue]).sampleWith π
  let revealed := revealedAt index cols.uC cols.vC s
  let r ← verifyWith π indexCom statement (streamOf wCom tCom revealed) index.circuit.logRows
  return (revealed, r)

/-- `indexOpenWith` at an index. -/
def indexOpenG (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (r : Option (Commitments × Claims)) : m (Option Spec.Bytes) :=
  match idx, r with
  | some c, some (_, claims) => Prover.proveH H π c (toPoint _ claims.wiring.point) grindTries
  | _, _ => pure none

/-- `proofOfAll` at an index. -/
def proofOfAllG (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩)) (data : Option TData)
    (wCom tCom : Commitment) (revealed : List E) (r : Option (Commitments × Claims)) (wO iO tO : Option Spec.Bytes) :
    Option Proof :=
  match idx, data, r, wO, iO, tO with
  | some c, some _, some (commitments, claims), some wO, some iO, some tO =>
    some (proofOf c.commitment wCom tCom revealed commitments claims wO iO tO)
  | _, _, _, _, _, _ => none

/-- `indexComOf` at an index. -/
def indexComOfG (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩)) : Commitment :=
  (idx.map (·.commitment)).getD default

/-- **`hybW1`'s prover at an index and cells** (`maskedProverWith` at `deployedIndex` and a witness's cells:
`maskedProverWith_eq_G`). -/
noncomputable def maskedG (statement : Statement) (cells : Array K) : m (Option (Option Proof)) := do
  let (idx, cols) ← prefixG H π lift index cells
  let wMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  match ← @maskedCommitH wZkLayout _ _ H π wDataVars Spec.Frame.logInvRate (wDataOf cols) wMasks with
  | none => pure none
  | some wC =>
    let (alpha, ch) ← alphaWith π statement (indexComOfG index idx) wC.commitment
    let data := tDataAtG index statement cols alpha
    let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
    match ← @maskedCommitH tZkLayout _ _ H π tDataVars Spec.Frame.logInvRate (tWordsOf data) tMasks with
    | none =>
      let _ ← @zkProveStopH wZkLayout _ _ H π _ _ wC default grindTries
      pure none
    | some tC =>
      let (revealed, r) ← claimsG π index statement (indexComOfG index idx) wC.commitment tC.commitment ch cols
      let wO ← @zkProveStopH wZkLayout _ _ H π _ _ wC
        (match r with
          | some (_, claims) => wPointOf claims.witness.point
          | none => default) grindTries
      let iO ← indexOpenG H π index idx r
      let tO ← @zkProveStopH tZkLayout _ _ H π _ _ tC
        (match r with
          | some (_, claims) => tPointOf claims.copy.point
          | none => default) grindTries
      pure (some (proofOfAllG index idx data wC.commitment tC.commitment revealed r wO iO tO))

end G

/-! ## `maskedProverWith` is `maskedG` at the deployed index -/

theorem tDataAt_eq_G (st : Statement) (cols : Columns) (alpha : E) :
    tDataAt st cols alpha = tDataAtG deployedIndex st cols alpha := rfl

theorem prefixWith_eq_G {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320)
    (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α) (w : Witness) :
    prefixWith H π lift w = prefixG H π lift deployedIndex (cells deployedIndex.circuit w) := rfl

theorem indexComOf_eq_G (idx : Option (Prover.Committed indexShapeD)) :
    indexComOf idx = indexComOfG deployedIndex idx := rfl

theorem proofOfAll_eq_G (idx : Option (Prover.Committed indexShapeD)) (data : Option TData)
    (wCom tCom : Commitment) (revealed : List E) (r : Option (Commitments × Claims)) (wO iO tO : Option Spec.Bytes) :
    proofOfAll idx data wCom tCom revealed r wO iO tO =
      proofOfAllG deployedIndex idx data wCom tCom revealed r wO iO tO := by
  rcases idx with _ | _ <;> rcases data with _ | _ <;> rcases r with _ | ⟨_, _⟩ <;> rcases wO with _ | _ <;>
    rcases iO with _ | _ <;> rcases tO with _ | _ <;> rfl

theorem indexOpenWith_eq_G {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320)
    (π : KeccakState → m KeccakState) (idx : Option (Prover.Committed indexShapeD))
    (r : Option (Commitments × Claims)) : indexOpenWith H π idx r = indexOpenG H π deployedIndex idx r := by
  rcases idx with _ | _ <;> rcases r with _ | ⟨_, _⟩ <;> rfl

theorem claimsWith_eq_G {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (st : Statement)
    (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    claimsWith π st indexCom wCom tCom chain cols = claimsG π deployedIndex st indexCom wCom tCom chain cols := by
  unfold claimsWith claimsG
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨_, _⟩
  rfl

/-- **`hybW1`'s prover is `maskedG` at the deployed index and the witness's cells.** -/
theorem maskedProverWith_eq_G {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320)
    (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α) (st : Statement) (w : Witness) :
    maskedProverWith H π lift st w = maskedG H π lift deployedIndex st (cells deployedIndex.circuit w) := by
  unfold maskedProverWith maskedG
  rw [prefixWith_eq_G]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨idx, cols⟩
  refine bind_congr fun wm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | wC
  · rfl
  dsimp only
  rw [indexComOf_eq_G]
  refine bind_congr fun a ↦ ?_
  rcases a with ⟨alpha, ch⟩
  dsimp only
  rw [tDataAt_eq_G]
  refine bind_congr fun tm ↦ bind_congr fun c ↦ ?_
  rcases c with _ | tC
  · rfl
  dsimp only
  rw [claimsWith_eq_G]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨revealed, r⟩
  simp only [indexOpenWith_eq_G, proofOfAll_eq_G]
  rcases r with _ | ⟨_, _⟩ <;> rfl

/-! ## Couplings -/

section Rel

variable {α β γ : Type}

/-- A pure value is coupled with any computation where it relates to every output. -/
theorem relTriple_pure_left_all {a : α} {y : ProbComp β} {R : α → β → Prop} (h : ∀ b, R a b) :
    RelTriple (pure a : ProbComp α) y R := by
  have := relTriple_bind (R := fun _ _ ↦ True) (relTriple_true (pure () : ProbComp Unit) y)
    (fun _ b _ ↦ relTriple_pure_pure (spec₁ := unifSpec) (spec₂ := unifSpec) (h b))
  simpa only [pure_bind, bind_pure] using this

/-- An extra draw on the right. -/
theorem relTriple_bind_right {x : ProbComp α} {y : ProbComp β} {g : β → ProbComp γ} {R : α → γ → Prop}
    (h : ∀ b, RelTriple x (g b) R) : RelTriple x (y >>= g) R := by
  have := relTriple_bind (R := fun _ _ ↦ True) (relTriple_true (pure () : ProbComp Unit) y) (fun _ b _ ↦ h b)
  simpa only [pure_bind] using this

/-- A reported run is coupled with anything. -/
theorem relTriple_map_bad {x : ProbComp (Option Proof × Bool)} {y : ProbComp (Option (Option Proof))} :
    RelTriple ((fun r ↦ (r.1, true || r.2)) <$> x) y fun pb r ↦ pb.2 = true ∨ r = some pb.1 := by
  rw [← id_map y]
  exact relTriple_map (relTriple_post_const fun _ _ ↦ Or.inl rfl)

theorem map_false_or {x : ProbComp (α × Bool)} : (fun r ↦ (r.1, false || r.2)) <$> x = x := by
  simp only [Bool.false_or, Prod.mk.eta, id_map']

end Rel

/-! ## The pieces at functions for the oracles -/

theorem claimsG_pure {m : Type → Type} [Monad m] [LawfulMonad m] (p : KeccakState → KeccakState) (index : Index)
    (st : Statement) (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    claimsG (m := m) (fun x ↦ pure (p x)) index st indexCom wCom tCom chain cols =
      pure (claimsG (m := Id) p index st indexCom wCom tCom chain cols).run := by
  unfold claimsG
  simp only [Completeness.sampleWith_pure, Completeness.verifyWith_pure, pure_bind]
  rfl

theorem indexOpenG_pure {m : Type → Type} [Monad m] [LawfulMonad m] (h : List UInt8 → Digest320)
    (p : KeccakState → KeccakState) (index : Index)
    (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩)) (r : Option (Commitments × Claims)) :
    indexOpenG (m := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) index idx r =
      pure (indexOpenG (m := Id) h p index idx r).run := by
  rcases idx with _ | _ <;> rcases r with _ | ⟨_, _⟩ <;> simp only [indexOpenG, proveH_pure] <;> rfl

theorem indexComOfG_some (index : Index) (ic : Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩) :
    indexComOfG index (some ic) = ic.commitment := rfl

theorem alphaWith_run (p : KeccakState → KeccakState) (st : Statement) (c wCom : Commitment) :
    (alphaWith (m := Id) p st c wCom).run =
      (Chain.sampleWith (m := Id) p ((Chain.initWith (m := Id) p (label c st)).run.absorbAll
        [(rootHalves (digestBytes wCom.root)).1,
        (rootHalves (digestBytes wCom.root)).2, wCom.oodValue])).run := rfl

theorem claimsG_run (p : KeccakState → KeccakState) (index : Index) (st : Statement) (indexCom wCom tCom : Commitment)
    (chain : Chain) (cols : Columns) :
    (claimsG (m := Id) p index st indexCom wCom tCom chain cols).run =
      (revealedAt index cols.uC cols.vC (Chain.sampleWith (m := Id) p (chain.absorbAll
          [(rootHalves (digestBytes tCom.root)).1, (rootHalves (digestBytes tCom.root)).2, tCom.oodValue])).run.1,
        (verifyWith (m := Id) p indexCom st (streamOf wCom tCom (revealedAt index cols.uC cols.vC
          (Chain.sampleWith (m := Id) p (chain.absorbAll [(rootHalves (digestBytes tCom.root)).1,
            (rootHalves (digestBytes tCom.root)).2, tCom.oodValue])).run.1)) index.circuit.logRows).run) := rfl

theorem unifWTbl_eq (σ : Equiv.Perm KeccakState) (data : Array K) :
    unifWTbl σ data = (fun masks : Vector K (2 ^ (wDataVars + 2)) ↦ wTable (wDataVars + 2) data
      (wMaskLow (wDataVars + 2) masks.toArray) (wMaskHigh (wDataVars + 2) masks.toArray)) <$>
        (uniformTable (wDataVars + 2)).toProbComp := by
  rw [unifWTbl, atPerm_liftCoins_map, atPerm_liftCoins]

theorem unifTTbl_eq (σ : Equiv.Perm KeccakState) (data : TData) :
    unifTTbl σ data = (fun masks : Vector K (2 ^ (tDataVars + 2)) ↦
      tTable tKernel data (tMaskWords tKernel masks.toArray)) <$> (uniformTable (tDataVars + 2)).toProbComp := by
  rw [unifTTbl, atPerm_liftCoins_map, atPerm_liftCoins]

theorem atPerm_draws_zk (σ : Equiv.Perm KeccakState) {α : Type} (c : Rpm.Coins α) :
    atPerm σ (Rpm.liftCoins (draws zkAttempts c)) =
      c.toProbComp >>= fun a ↦ c.toProbComp >>= fun b ↦ pure [a, b] := by
  rw [show zkAttempts = 2 from rfl, atPerm_draws_two, atPerm_liftCoins]

/-- `W`'s table of a data array of `2^24` words is the layout's. -/
theorem wTable_layout (c : Array K) (hs : c.size = 2 ^ wDataVars) (a : Vector K (2 ^ (wDataVars + 2))) :
    toWords (wDataVars + 2) (wTable (wDataVars + 2) c (wMaskLow (wDataVars + 2) a.toArray)
        (wMaskHigh (wDataVars + 2) a.toArray)) =
      @ZkLayout.table wZkLayout wDataVars (toWords wDataVars c) a := by
  have e := @toWords_wTable wZkLayout Membership.Zk.W.w_isWLayout (toWords wDataVars c) a
  rwa [toWords_toArray_of_size hs] at e

/-- `W`'s data at an index of `2^22` rows (the two columns' coefficients) has `2^24` words. -/
theorem wData_size {index : Index} (hlog : index.circuit.logRows = logRows) (cells padding : Array K) :
    (coefficients (wDataVars - 1) 0 (columnsOf index cells padding).1 ++
      coefficients (wDataVars - 1) 0 (columnsOf index cells padding).2).size = 2 ^ wDataVars := by
  simp only [columnsOf, Array.size_append, Base.Ntt.coefficients_size, Array.size_ofFn, hlog]
  rfl

theorem ofFn_getD_lt {α : Type} {n : Nat} (f : Fin n → α) {i : Nat} (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `T`'s data read back from its words (`tDataOf ∘ tWordsOf`) has the words `tTable` reads. -/
theorem tDataOf_word_lt (d : TData) (f g x : Nat) (hx : x < 2 ^ kernelBits tKernel) :
    (tDataOf (tWordsOf (some d)).toArray).word tKernel f g x = d.word tKernel f g x := by
  have hk : kernelBits tKernel = 20 := rfl
  have hsl : slotLimb f < 3 := by unfold slotLimb; split_ifs <;> omega
  rw [hk] at hx
  unfold TData.word
  split_ifs with hg hb
  · have hg8 : g / 8 < 3 := by omega
    have hi : (g % 8) * 2 ^ kernelBits tKernel + x < 2 ^ (kernelBits tKernel + 3) := by rw [hk]; omega
    simp only [tDataOf, ofFn_getD_lt _ _ hg8, ofFn_getD_lt _ _ hsl, ofFn_getD_lt _ _ hi, tWordsOf, Vector.toArray_ofFn]
    have hk' : (3 * (g / 8) + slotLimb f) * 2 ^ (kernelBits tKernel + 3) + ((g % 8) * 2 ^ kernelBits tKernel + x) <
        tDataLen := by rw [tDataLen, hk]; omega
    rw [ofFn_getD_lt _ _ hk']
    have hc : (3 * (g / 8) + slotLimb f) * 2 ^ (20 + 3) + ((g % 8) * 2 ^ 20 + x) < 9 * 2 ^ (20 + 3) := by omega
    simp only [Option.getD_some, hk, hc, ↓reduceIte]
    have e1 : ((3 * (g / 8) + slotLimb f) * 2 ^ (20 + 3) + ((g % 8) * 2 ^ 20 + x)) / 2 ^ (20 + 3) / 3 = g / 8 := by
      omega
    have e2 : ((3 * (g / 8) + slotLimb f) * 2 ^ (20 + 3) + ((g % 8) * 2 ^ 20 + x)) / 2 ^ (20 + 3) % 3 =
        slotLimb f := by omega
    have e3 : ((3 * (g / 8) + slotLimb f) * 2 ^ (20 + 3) + ((g % 8) * 2 ^ 20 + x)) % 2 ^ (20 + 3) =
        (g % 8) * 2 ^ 20 + x := by omega
    rw [e1, e2, e3]
  · have hb' : 9 * 2 ^ (kernelBits tKernel + 3) + slotLimb f < tDataLen := by rw [tDataLen]; omega
    have hc : ¬ 9 * 2 ^ (kernelBits tKernel + 3) + slotLimb f < 9 * 2 ^ (kernelBits tKernel + 3) := by omega
    simp only [tDataOf, ofFn_getD_lt _ _ hsl, tWordsOf, Vector.toArray_ofFn, ofFn_getD_lt _ _ hb', Option.getD_some, hc,
      ↓reduceIte, Nat.add_sub_cancel_left]
  · rfl

/-- `T`'s data read back from its words, as `tTable` reads it. -/
theorem tTable_tDataOf (d : TData) (masks : Nat → Nat → Array K) :
    tTable tKernel (tDataOf (tWordsOf (some d)).toArray) masks = tTable tKernel d masks := by
  simp only [tTable, tDataOf_word_lt d _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- **`T`'s table**: the deployed prover's is the layout's. -/
theorem tTable_eq (d : TData) (a : Vector K (2 ^ (tDataVars + 2))) :
    toWords (wDataVars + 4) (tTable tKernel d (tMaskWords tKernel a.toArray)) =
      @ZkLayout.table tZkLayout tDataVars (tWordsOf (some d)) a := by
  rw [← @toWords_tTable tZkLayout Membership.Zk.T.t_isTLayout, tTable_tDataOf]
  rfl

/-- `T`'s point of a copy claim's point. -/
theorem tPoint_eq' {P : List E} (hP : P.length = 23) (z1 z2 : E) :
    Membership.Zk.T.tPt (tPointOf (P.take 20 ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ P.drop 20 ++
      [z1, z2])) =
      toPoint 28 (P.take 20 ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ P.drop 20 ++ [z1, z2]) := by
  have := tPoint_eq (A := P.take 20) (B := P.drop 20 ++ [z1, z2]) (by simp; omega) (by simp; omega)
  simpa only [List.append_assoc] using this

/-- **The claims' points** are the layouts' points of their data points. -/
theorem claimsAt_layoutPoints {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : claimsAt logRows words α s t r x c sum nU nV = some cl) :
    @ZkLayout.point wZkLayout wDataVars (wPointOf cl.witness.point) = toPoint (wDataVars + 2) cl.witness.point ∧
      @ZkLayout.point tZkLayout tDataVars (tPointOf cl.copy.point) = toPoint (wDataVars + 4) cl.copy.point := by
  have hl := (Membership.Claims.claimsAt_lengths h).1
  rw [Membership.Claims.claimsAt_eq] at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  have hw : (Membership.Claims.claimsBody words α s t r x c sum nU nV).witness.point =
      List.ofFn (Fin.insertNth (19 : Fin 26) 1 (Fin.insertNth (19 : Fin 25) 0 (Membership.Claims.witnessData s t) :
        Fin 25 → E) : Fin 26 → E) := Membership.Claims.witnessPoint_eq s t
  refine ⟨wPoint_eq hl ?_ ?_, tPoint_eq' (by simp) _ _⟩
  · rw [hw, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  · rw [hw, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl

/-- No reported out-of-domain point: its coordinates are outside `K`. -/
theorem oodAll_of_oodBad (p : KeccakState → KeccakState) {shape : LeanPcs.Shape} (c : Committed shape)
    (hb : (oodBad (m := Id) p c).run = false) :
    (oodPointWith (M := Id) p shape c.commitment.root).all (fun x ↦ !inK x) = true := by
  revert hb
  unfold oodBad
  generalize oodPointWith (M := Id) p shape c.commitment.root = z
  intro hb
  have hb' : (!(z.all fun x ↦ !inK x)) = false := hb
  simpa using hb'

section Stop

variable [ZkLayout] [ZkLayoutFacts] (H : List UInt8 → Id Digest320) (π : KeccakState → Id KeccakState)

/-- The stopped opening gives none where the honest proof is none. -/
theorem zkProveStopH_none {n l : Nat} (hv : ZkLayout.Valid n l) (c : Committed ⟨n + 2, l⟩) (q : Vector E n)
    (fuel : Nat)
    (hp : (proveH H π c (ZkLayout.point q) fuel).run = none) : (zkProveStopH H π c q fuel).run = none := by
  rw [Id.run, ← zkProveH_eq_stop H π hv c q fuel]
  unfold maskedProveH
  split
  · rfl
  · have hp' : proveH H π c (ZkLayout.point q) fuel = none := hp
    simp only [hp']
    rfl

/-- The stopped opening is the honest proof where the run is not reported. -/
theorem zkProveStopH_some {n l : Nat} (hv : ZkLayout.Valid n l) (c : Committed ⟨n + 2, l⟩) (q : Vector E n)
    (fuel : Nat)
    {proof : Spec.Bytes} (hh : ZkLayout.hides q = wHides q)
    (hp : (proveH H π c (ZkLayout.point q) fuel).run = some proof)
    (hb : (openBad H π c (ZkLayout.point q) q proof).run = false) : (zkProveStopH H π c q fuel).run = some proof := by
  have hb' : (!wHides q || match (verifyFoldsH H π ⟨n + 2, l⟩ c.commitment (c.claimAt (ZkLayout.point q)) proof :
      Option (List E)) with
    | none => true
    | some folds => !((folds.take Whir.initialFold).all fun x ↦ !inK x)) = false := hb
  cases hf : (verifyFoldsH H π ⟨n + 2, l⟩ c.commitment (c.claimAt (ZkLayout.point q)) proof : Option (List E)) with
  | none =>
    rw [hf] at hb'
    simp at hb'
  | some folds =>
    rw [hf] at hb'
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hb'
    have hb := hb'
    exact zkProveStopH_eq_proveH H π hv c q fuel (by rw [hh]; exact hb.1) hp hf (by simpa using hb.2)

end Stop

theorem run_some {α : Type} (a : α) : Id.run (some a : Id (Option α)) = some a := rfl

/-! ## The coupling -/

/-- **The openings coupled**: at functions for the oracles and at claims whose points are the layouts' points of their
data points (`claimsAt_layoutPoints`), the reporting prover's openings (`openingsHFG`) are reported or make the proof
that `maskedG`'s stopped openings make (`zkProveStopH_none`, `zkProveStopH_some`). -/
theorem openings_coupled (h : List UInt8 → Digest320) (p : KeccakState → KeccakState) (index : Index)
    (ic : Committed ⟨index.vars, Spec.Frame.logInvRate⟩) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩)
    (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (data : TData) (revealed : List E) (cm : Commitments)
    (cl : Claims)
    (hwp : @ZkLayout.point wZkLayout wDataVars (wPointOf cl.witness.point) = toPoint (wDataVars + 2) cl.witness.point)
    (htp : @ZkLayout.point tZkLayout tDataVars (tPointOf cl.copy.point) = toPoint (wDataVars + 4) cl.copy.point) :
    RelTriple
      (openingsHFG (m := ProbComp) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) ic wC tC cm cl
        (digestBytes wC.commitment.root ++ digestBytes tC.commitment.root ++
          ([wC.commitment.oodValue, tC.commitment.oodValue] ++ revealed).flatMap elementBytes))
      (pure (some (proofOfAllG index (some ic) (some data) wC.commitment tC.commitment revealed (some (cm, cl))
        (@zkProveStopH wZkLayout Id _ h p _ _ wC (wPointOf cl.witness.point) grindTries).run
        (indexOpenG (m := Id) h p index (some ic) (some (cm, cl))).run
        (@zkProveStopH tZkLayout Id _ h p _ _ tC (tPointOf cl.copy.point) grindTries).run)) :
        ProbComp (Option (Option Proof)))
      fun pb r ↦ pb.2 = true ∨ r = some pb.1 := by
  unfold openingsHFG
  simp only [proveH_pure, openBad_pure, pure_bind]
  dsimp only [indexOpenG]
  rcases hwo : (proveH (M := Id) h p wC (toPoint (wDataVars + 2) cl.witness.point) grindTries).run with _ | wO
  · rw [@zkProveStopH_none wZkLayout Membership.Zk.W.w_facts h p wDataVars _ ⟨rfl, rfl⟩ wC _ grindTries
      (by rw [hwp]; exact hwo)]
    exact relTriple_pure_pure (Or.inr rfl)
  dsimp only
  cases hwb : (openBad (m := Id) h p wC (toPoint (wDataVars + 2) cl.witness.point) (wPointOf cl.witness.point) wO).run
  · rw [map_false_or, @zkProveStopH_some wZkLayout Membership.Zk.W.w_facts h p wDataVars _ ⟨rfl, rfl⟩
      wC _ grindTries wO rfl (by rw [hwp]; exact hwo) (by rw [hwp]; exact hwb)]
    rcases hio : (proveH (M := Id) h p ic (toPoint index.vars cl.wiring.point) grindTries).run with _ | iO
    · exact relTriple_pure_pure (Or.inr rfl)
    rcases hto : (proveH (M := Id) h p tC (toPoint (tDataVars + 2) cl.copy.point) grindTries).run with _ | tO
    · rw [@zkProveStopH_none tZkLayout Membership.Zk.T.t_facts h p tDataVars _ ⟨rfl, rfl⟩ tC _ grindTries
        (by rw [htp]; exact hto)]
      exact relTriple_pure_pure (Or.inr rfl)
    dsimp only
    cases htob : (openBad (m := Id) h p tC (toPoint (tDataVars + 2) cl.copy.point) (tPointOf cl.copy.point) tO).run
    · rw [@zkProveStopH_some tZkLayout Membership.Zk.T.t_facts h p tDataVars _ ⟨rfl, rfl⟩ tC _ grindTries
        tO rfl (by rw [htp]; exact hto) (by rw [htp]; exact htob)]
      exact relTriple_pure_pure (Or.inr rfl)
    · exact relTriple_pure_pure (Or.inl rfl)
  · exact relTriple_map_bad

/-- **The coupling at any index** of `2^22` rows: the reporting deployed prover on uniform tables (`unifWTbl`,
`unifTTbl`) and `maskedG`. -/
theorem unifCoupling_at (σ : Equiv.Perm KeccakState) (h : List UInt8 → Digest320) (p : KeccakState → KeccakState)
    (index : Index) (hlog : index.circuit.logRows = logRows) (st : Statement) (cells : Array K) :
    RelTriple
      (proveCellsHFG (fun x ↦ pure (h x)) (fun x ↦ pure (p x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ) wDataVars
        index st cells)
      (maskedG (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) (fun c ↦ atPerm σ c) index st cells)
      fun pb r ↦ pb.2 = true ∨ r = some pb.1 := by
  unfold proveCellsHFG maskedG prefixG
  simp only [commitH_pure, oodBad_pure, Completeness.initWith_pure,
    Completeness.sampleWith_pure, Completeness.verifyWith_pure, maskedCommitH_pure,
    zkProveStopH_pure, alphaWith_pure, claimsG_pure, indexOpenG_pure, pure_bind, bind_assoc]
  -- the index's commitment
  split
  next ic hI =>
    simp only [hI, indexComOfG_some, alphaWith_run, claimsG_run, columnsG, tDataAtG, wDataOf, streamOf]
    -- the padding: the same draw
    refine relTriple_bind (relTriple_refl _) fun pad _ hp ↦ ?_
    obtain rfl := hp
    -- `W`'s mask table: the deployed prover's draw is the masked prover's first
    simp only [unifWTbl_eq, atPerm_draws_zk, bind_map_left, bind_assoc, pure_bind]
    refine relTriple_bind (relTriple_refl _) fun a _ ha ↦ ?_
    obtain rfl := ha
    refine relTriple_bind_right fun b ↦ ?_
    rw [wTable_layout _ (wData_size hlog cells pad.toArray) a]
    -- `W`'s commitment: the masked prover's first attempt, off a reported out-of-domain point
    split
    next wC hW =>
      cases hb : (oodBad (m := Id) p wC).run
      · rw [map_false_or]
        have hm := @maskedCommitH_first wZkLayout h p wDataVars Spec.Frame.logInvRate ⟨rfl, rfl⟩ _ a [b] wC hW
          (oodAll_of_oodBad p wC hb)
        simp only [hm, run_some]
        -- `α` and `T`'s data, reported where none
        generalize (Chain.sampleWith (m := Id) p _).run = ac
        obtain ⟨alpha, ch⟩ := ac
        generalize hD : tableData _ _ _ _ _ = od
        rcases od with _ | data
        · exact relTriple_pure_left_all fun _ ↦ Or.inl rfl
        -- `T`'s mask table and commitment, as `W`'s
        simp only [unifTTbl_eq, bind_map_left]
        refine relTriple_bind (relTriple_refl _) fun a' _ ha ↦ ?_
        obtain rfl := ha
        refine relTriple_bind_right fun b' ↦ ?_
        rw [tTable_eq]
        split
        next tC hTc =>
          cases htb : (oodBad (m := Id) p tC).run
          · rw [map_false_or]
            have hmT := @maskedCommitH_first tZkLayout h p tDataVars Spec.Frame.logInvRate ⟨rfl, rfl⟩ _ a' [b'] tC
              hTc (oodAll_of_oodBad p tC htb)
            rw [hmT, show Id.run (some tC : Id (Option (Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩))) =
              some tC from rfl]
            dsimp only
            -- the claims, whose points are the layouts', and the openings
            generalize (Chain.sampleWith (m := Id) p (ch.absorbAll _)).run.1 = s
            generalize hV : (Spec.Membership.verifyWith (m := Id) p ic.commitment st _ index.circuit.logRows).run = ov
            rcases ov with _ | ⟨cm, cl⟩
            · exact relTriple_pure_pure (Or.inr rfl)
            obtain ⟨_, _, _, _, _, _, _, _, _, hcl⟩ := verifyWith_claimsAt (hlog ▸ hV)
            obtain ⟨hwp, htp⟩ := claimsAt_layoutPoints hcl
            exact openings_coupled h p index ic wC tC data _ cm cl hwp htp
          · exact relTriple_map_bad
        next => exact relTriple_pure_left_all fun _ ↦ Or.inl rfl
      · exact relTriple_map_bad
    next => exact relTriple_pure_left_all fun _ ↦ Or.inl rfl
  next => exact relTriple_pure_left_all fun _ ↦ Or.inl rfl

/-- **`UnifCoupling` holds.** -/
theorem unifCoupling_holds : UnifCoupling := by
  intro σ st w
  rw [atPerm_maskedRpm, maskedProverWith_eq_G, show deployedIndex.vars = wDataVars from rfl]
  exact unifCoupling_at σ _ _ deployedIndex rfl st (cells deployedIndex.circuit w)

/-- **The first step, from the deployed prover's bad runs alone.** -/
theorem realClosePre_of_bad (hb : DeployedBad) : RealClosePre :=
  realClosePre_of_unif unifCoupling_holds hb

/-- info: 'Membership.Zk.Compose.unifCoupling_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unifCoupling_holds

/-- info: 'Membership.Zk.Compose.realClosePre_of_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realClosePre_of_bad

end Membership.Zk.Compose

end
