-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The construction is legacy
-- `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Build.lean`'s (`uniIdsK`) and `Ids3/Model3.lean`'s (`uniIdsK3`), for
-- π1-rec4's transcript read as π1-rec3's, from named bridges.
module

public import Pi1.Ids.Limbs
public import Pi1.Piop.Bus
public import Pi1.Piop.Sound4b

@[expose] public section

/-!
# π1-rec4's identity model, constructed from named bridges

**`ids4 D hT B P br`**: the identity model `Pi1.Piop.UniIdsK3` of π1-rec4 at a deployment `D`, for Flock on the
Keccak-f block `F` (`kFlockRbr3 F hT κ`), from the data of `Pi1.Ids.Model` (the relations' differences, the batch,
the merge polynomial, `q_flock`), round `0`'s bus model `B` (`Pi1.Piop.BusModelG`: the heap and the constraint
vectors read off `C1`), the identities as polynomials `P`, and the bridges `br : Bridges4` — each a `Prop` about the
verifier's (`Pi1.Sound.Code`), the Keccak VM's or the deployment's definitions:

* `batchSmall`: the batch over at most `64` variables (so every limb's below `2^62`, `limbsSmall_of`), where the
  batch's algebra (`Pi1.Ids.weightAtLinear`, `Pi1.Ids.combineEq`, proved) gives the batch's start;
* `relOf`: `MainHolds` and Flock's predicate on `q_flock` give round `0`'s relation;
* `diffsEval`: the relations at `t` vanishing give the identities at `t`; `mainOfPolys`: the identities as
  polynomials give `MainOK`; `diffsFlock`: the ring-switch relation gives Flock's claim on `q_flock`;
* `degBound`, `relCount`: the identities' degrees, the relations' number; `zbNe`, `zbDeg`: the merge polynomial;
* `vars`: the batch's variables `2 np + 1`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop Finset
open scoped ENNReal

variable {F : _root_.KeccakVm.KeccakFlockSpec} (D : Dep) (hT : UniKeccakSound.KF.TerminalSpecK F)

/-- **The bridges** of π1-rec4's identity model at a deployment. -/
structure Bridges4 (rel : St4 → Stk → Prop) {inst : St4 → Lv42.Protocol.M3Instance}
    {stack : (s : St4) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
    (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
    (d n degBad np : ℕ) : Prop where
  batchSmall : batchV D.shape ≤ 64
  relOf : ∀ s c, B.MainHolds s c → UniKeccakSound.KFlockHolds F D.κ (qf D.shape D.κ c) → rel s c
  mainOfPolys : ∀ s c1 ch fd c2, (∀ Q ∈ P s c1 ch fd c2, Q = 0) → B.MainOK s c1 (expandCh ch)
  degBound : ∀ s c1 ch fd c2, ((P s c1 ch fd c2).map Polynomial.natDegree).sum ≤ d
  diffsEval : ∀ s c1 ch fd c2 t vals, (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) →
    ∀ Q ∈ P s c1 ch fd c2, Q.eval t = 0
  diffsFlock : ∀ s c1 ch fd c2 t vals, (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) →
    UniKeccakSound.FlockEndHoldsK (qf D.shape D.κ c1) ((kFlockRbr3 F hT D.κ).prog.out fd [])
  relCount : ∀ s ch fd t vals, (relsAt D s ch fd t vals).length ≤ n
  zbNe : ∀ fd, zb D fd ≠ 0
  zbDeg : ∀ fd, (zb D fd).natDegree ≤ degBad
  vars : batchV D.shape = 2 * np + 1

/-! ## Where the bridges are proved

At a deployment `D` of a reference shape (`Spec.Pi1.Data.reference`: `κ = 15`, `np = 13`, the batch over `27`
variables; `Data.bench8`: `κ = 11`, `np = 11`, `23`), `F = KeccakFlock.keccakFlockSpec`, `rel = rel4 deployment`; the
assembly is `Pi1.Sound.knowledgeSoundness_of_ids`, closed by `Pi1.Sound.knowledgeSoundness_holds`.

* **The bus model** `busModel D hp hlb hs` (`Pi1.Ids.BusModel`): the heap read off `C1` (`hdOf`, `hdOf_wf`), its
  realizing the Keccak VM's bus where the copies hold (`hdOf_realizes`), the bus bound `busBound` (`3,227,649`,
  `468,993`), the constraint vectors `cvecOf` (at most `ncvOf = 174` entries) and `cvec_ok` (`Pi1.Ids.Cvec`: the
  Keccak VM's constraints, counts and public lines, the lanes' copies `CopiesK`, through the coordinate functionals
  `eval_yP_pointE`).
* **`Bridges4`**: `batchSmall` (`batchSmall_of`), `relOf` (`Pi1.Ids.relOf`), `mainOfPolys` (`Pi1.Ids.mainOfPolys`),
  `degBound` (`degBound`, `degTotal ≤ 2^31`), `diffsEval` (`Pi1.Ids.diffsEval`; the differences degenerate for fewer
  values than the verifier reads, `ValsFit`), `diffsFlock` (`diffsFlock_of`), `relCount` (`relCount`, `relCountOf`:
  `187`, `189`), `zbNe` (`zb_ne_zero`), `zbDeg` (`zb_natDegree_le`), `vars` (`batchV_odd`).
* **`FinalBridges`**: `allCommitted`, `batchSmall`, `slotsShort` (`Pi1.Ids.slotsShort`), `stackFold`, `layoutVars`.
* **`hr`**: `rounds_rec4_of`; the chain's sum over rounds: `Pi1.Sound.hcs_of`.
-/

/-! ## Proved fields -/

theorem length_mine_le (rels : List (Relation E)) (c : Commitment) : (mine rels c).length ≤ rels.length :=
  List.length_filter_le _ _

theorem diffs_len (n : ℕ) (hn : ∀ s ch fd t vals, (relsAt D s ch fd t vals).length ≤ n)
    (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E) :
    ∀ x ∈ diffs D s c1 ch fd c2 t vals, x.length ≤ max n 1 := by
  intro x hx
  unfold diffs at hx
  split_ifs at hx
  · simp only [List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    rw [List.length_map]
    exact (length_mine_le _ _).trans ((hn _ _ _ _ _).trans (le_max_left _ _))
  · simp only [List.mem_singleton] at hx
    subst hx
    exact le_max_right _ _

theorem diffs_count (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E) :
    (diffs D s c1 ch fd c2 t vals).length ≤ 3 := by
  unfold diffs
  split_ifs <;> simp [commitments]

theorem prod_vars (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E) (ρ l : E) :
    (prod D s c1 ch fd c2 t vals ρ l).vars = batchV D.shape := by
  unfold prod
  split_ifs <;> rfl

/-- **The batch's start**: `Σ_u g(u) + target` is the `λ`-combination of the commitments' `ρ`-combinations of their
relations' differences. -/
theorem batch_start (hV : batchV D.shape ≤ 64) (hL : ∀ c, LimbsSmall (layoutOf D.shape c)) (s : St4) (c1 : Stk) (ch : List E) (fd : Done)
    (c2 : Stk) (t : E) (vals : List E) (ρ l : E) :
    (prod D s c1 ch fd c2 t vals ρ l).T [] + target D s c1 ch fd c2 t vals ρ l =
      powComb ((diffs D s c1 ch fd c2 t vals).map fun d ↦ powComb d ρ) l := by
  unfold prod target diffs
  split_ifs with hg
  · have h0 := comm_start weightAtLinear combineEq (relsAt D s ch fd t vals) .c1 ρ (layoutOf D.shape .c1)
      (ringMapAt D.κ fd) (batchV D.shape) (stackFor D c1 c2 .c1) hV (hL _)
    have h1 := comm_start weightAtLinear combineEq (relsAt D s ch fd t vals) .c2 ρ (layoutOf D.shape .c2)
      (ringMapAt D.κ fd) (batchV D.shape) (stackFor D c1 c2 .c2) hV (hL _)
    have h2 := comm_start weightAtLinear combineEq (relsAt D s ch fd t vals) .setup ρ (layoutOf D.shape .setup)
      (ringMapAt D.κ fd) (batchV D.shape) (stackFor D c1 c2 .setup) hV (hL _)
    simp only [ProdSum.T, List.length_nil, Nat.sub_zero, foldAll, List.foldl_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, commitments, List.map_cons,
      List.map_nil, powComb_cons, powComb_nil, mul_zero, add_zero]
    simp only [cm, combAt, commitments, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 ⊢
    rw [← h0, ← h1, ← h2]
    ring
  · simp [ProdSum.T, powComb_cons, powComb_nil]

/-! ## The identity model -/

/-- **π1-rec4's identity model** from the bridges. -/
noncomputable def ids4 {rel : St4 → Stk → Prop} {inst : St4 → Lv42.Protocol.M3Instance}
    {stack : (s : St4) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
    (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
    {d n degBad np : ℕ} (br : Bridges4 D hT rel B P d n degBad np) :
    UniIdsK3 F rel (kFlockRbr3 F hT D.κ) np where
  nV := valuesCount
  qf := qf D.shape D.κ
  MainHolds := B.MainHolds
  rel_of := br.relOf
  MainOK s c ch := B.MainOK s c (expandCh ch)
  errMain := B.errMainSq
  mainSound := B.mainSoundSq
  polys := P
  degSum := d
  deg_le := br.degBound
  main_of_polys := br.mainOfPolys
  zb := zb D
  zb_ne := br.zbNe
  degBad := degBad
  zb_deg := br.zbDeg
  diffs := diffs D
  nRel := max n 1
  diffs_len := diffs_len D n br.relCount
  diffs_count := diffs_count D
  diffs_eval := br.diffsEval
  diffs_flock := br.diffsFlock
  prod := prod D
  prod_vars s c1 ch fd c2 t vals ρ l := by rw [prod_vars]; exact br.vars
  target := target D
  batch_start s c1 ch fd c2 t vals ρ l _ := batch_start D br.batchSmall (limbsSmall_of D.shape br.batchSmall) s c1 ch fd c2 t vals ρ l

end Pi1.Ids

end

/-- info: 'Pi1.Ids.ids4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.ids4
