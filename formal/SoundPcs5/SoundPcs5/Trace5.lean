-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/SoundPcs/SoundPcs/Trace.lean` of this repository (`ClaimsMatch`, `BreaksD`, `trace_dExpA`,
-- `trace_dExp`) to v5z: `W` at `26` variables, the chain `ComposePcs5.chainWith5`, the claims `claimsD5`, F1's
-- decision `Kc5.Accepts5`. The generic lemmas of that file (`stage_undoomed'`, `pin_mem`, `pin_one`,
-- `cands_transfer`, `setupPcs_run`, …) are reused as they are.
import SoundPcs5.Deployed5
import SoundPcs5.Tables5
import SoundPcs.Trace
import ComposePcs5.Trace5

/-!
# The trace of v5z's deployed run

**`trace_dExp5`**: on every table of both oracles, a run of v5z's deployed verifier that accepts while the
adversary-log extractor finds no witness, with none of the three openings doomed at its end and the two roots'
lists separated at their out-of-domain points (`¬ EBn5 26`, `¬ EBn5 28`), asks a bad fresh query of
`ComposePcs5.advBad5P`. Each undoomed opening has a candidate of its root's extracted word satisfying its claim and
the commitment's out-of-domain answer, read back as a candidate of the word the adversary's log commits to; the
wiring opening's candidate is the setup's table; each root's list separated at its point, its candidate is its only
pinned one; the claims then give F1's decision (`ClaimsMatch5`) and `ComposePcs5.trace_core5P` applies.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace SoundPcs5

open Compose ComposePcs ComposePcs5 SoundPcs QuotientRpm LeanVM LeanVM.Protocol
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd WhirBridge
open WhirBridge.Pcs

attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2] [Algebra K E] {P : V5zCore.Kc5.Params K}
  (W : Wire5 P E)

/-! ## The claims, read as F1's -/

/-- **What the claims say of F1's messages**: `W`'s table (`readW`, `26` variables) and `T`'s (`readT`, `28`) read
as F1's two messages, such that whenever the claims exist and the three tables (the index's `q₀`) satisfy them,
F1's verifier decides to accept (`Kc5.Accepts5`) at the chain's challenges and the proof's values. -/
structure ClaimsMatch5 (q₀ : Column 24) where
  readW : Column 26 → Kc5.Msg₁ P
  readT : Column 28 → Kc5.Msg₂ P E
  accepts : ∀ (a : S05) (cl : PcsQuotient.Claims) (qW : Column 26) (qT : Column 28), claimsD5 a = some cl →
    cl.witness.point.length = 26 → cl.wiring.point.length = 24 → cl.copy.point.length = 28 →
    colEval qW cl.witness.point = cl.witness.value → colEval q₀ cl.wiring.point = cl.wiring.value →
    colEval qT cl.copy.point = cl.copy.value →
    Kc5.Accepts5 W.Y3 W.I (W.decode a.π.stmt) (readW qW).1 (readT qT).1 a.ch.α a.ch.s a.π.v.1 a.π.v.2.1
      a.π.v.2.2 a.ch.c0 a.ch.c23 a.ch.r

variable {W} {q₀ : Column 24}

/-- `W`'s code: the extractor's decoder (`26` variables). -/
def ClaimsMatch5.cW (M : ClaimsMatch5 W q₀) : TableCode (Kc5.Msg₁ P) := colCode 26 adm26 M.readW

/-- **The two commitments' pins**: `W` on `26` variables, `T` on `28`. -/
def ClaimsMatch5.KP (M : ClaimsMatch5 W q₀) : Pins5 P E (Column 26) (Column 28) where
  zin x := x.length = 46
  zin_len x hx := by
    have h : x.length = 46 := hx
    omega
  pW := pinCol 26 adm26
  pT := pinCol 28 adm28
  rdW := M.readW
  rdT := M.readT

variable (W)

/-- **Knowledge soundness is broken**: the deployed verifier accepts while no message the extractor reads off the
adversary's Keccak-256 log and the proof (`adversaryExtractor5`, `W`'s Merkle word decoded by `cW`) is a witness
of the statement. -/
def BreaksD5 (cW : TableCode (Kc5.Msg₁ P)) (z : Z3) : Prop :=
  AccD5 z ∧ ∀ g ∈ adversaryExtractor5 cW z.s.tA z.s.π, ¬ P.Sat (W.decode z.s.π.stmt) (Kc5.cells P g.1)

/-! ## Runs against a table -/

/-- The chain's six inputs, on a table. -/
def chainIns5 (T : QuotientRpm.Table) (π : RootProof5 E) : List (List UInt8) :=
  let x₀ := labelOf5 W π.pre
  let x₁ := afterC5 W (T x₀) π.comW
  let x₂ := afterC5 W (T x₁) π.comT
  let x₃ := W.afterValues (T x₂) π.v
  let x₄ := (T x₃).toList
  let x₅ := (T x₄).toList
  [x₀, x₁, x₂, x₃, x₄, x₅]

/-- The chain's challenges, on a table. -/
def chalsOf5 (T : QuotientRpm.Table) (π : RootProof5 E) : Chals5 E :=
  let x₀ := labelOf5 W π.pre
  let x₁ := afterC5 W (T x₀) π.comW
  let x₂ := afterC5 W (T x₁) π.comT
  let x₃ := W.afterValues (T x₂) π.v
  let x₄ := (T x₃).toList
  let x₅ := (T x₄).toList
  ⟨W.chal (T x₁), W.chal (T x₂), W.chal (T x₃), W.chal (T x₄), W.chal (T x₅)⟩

/-- **The adversary and the chain against a table.** -/
theorem DA5_run (A : OracleComp KeccakCalls (RootProof5 E × Rest)) (T : KTable) :
    (tableQueryLog (DA5 W A) T).map Sigma.fst = (tableQueryLog A T).map Sigma.fst ++
        (chainIns5 W (viewT T) (evalWithAnswerFn (QueryImpl.ofFn T) A).1).map Sum.inl ∧
      evalWithAnswerFn (QueryImpl.ofFn T) (DA5 W A) =
        ⟨(evalWithAnswerFn (QueryImpl.ofFn T) A).1, (evalWithAnswerFn (QueryImpl.ofFn T) A).2,
          (tableQueryLog A T).filterMap inlEntry,
          chalsOf5 W (viewT T) (evalWithAnswerFn (QueryImpl.ofFn T) A).1⟩ := by
  obtain ⟨hl, he⟩ := run_logged A T
  have hl' : tableQueryLog (loggedKC A) T = tableQueryLog A T := hl
  have he' : evalWithAnswerFn (QueryImpl.ofFn T) (loggedKC A) =
      (evalWithAnswerFn (QueryImpl.ofFn T) A, (tableQueryLog A T).filterMap inlEntry) := he
  constructor
  · unfold DA5
    rw [tableQueryLog_bind, hl', he']
    simp only [chainWith5, hash256, callKeccak256, bind_assoc, pure_bind,
      tableQueryLog_bind, tableQueryLog_pure, List.map_append, List.append_nil,
      evalWithAnswerFn_liftM_query]
    rfl
  · unfold DA5
    rw [evalWithAnswerFn_bind, he']
    simp only [chainWith5, hash256, callKeccak256, bind_assoc, pure_bind,
      evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_pure]
    rfl

/-- The setup, then the adversary, against a table: the setup's queries first, and the proof carries the
setup's commitment. -/
theorem withSetup5_run (setup : OracleComp KeccakCalls (Bytes32 × E))
    (A₀ : Bytes32 × E → OracleComp KeccakCalls (RootProof5 E × Rest)) (T : KTable) :
    tableQueryLog (withSetup5 setup A₀) T = tableQueryLog setup T ++
        tableQueryLog (A₀ (evalWithAnswerFn (QueryImpl.ofFn T) setup)) T ∧
      (evalWithAnswerFn (QueryImpl.ofFn T) (withSetup5 setup A₀)).1.ir =
        (evalWithAnswerFn (QueryImpl.ofFn T) setup).1 := by
  constructor
  · rw [withSetup5, tableQueryLog_bind, map_eq_bind_pure_comp, tableQueryLog_bind,
      Function.comp_apply, tableQueryLog_pure, List.append_nil]
  · simp only [withSetup5, evalWithAnswerFn_bind, evalWithAnswerFn_map]

theorem adversaryExtractor5_eq (c : TableCode (Kc5.Msg₁ P)) (log : Transcript) (π : RootProof5 E) :
    adversaryExtractor5 c log π = c.commit.cands (histOfTr log) (tableOfTr log) π.rW := rfl

/-! ## The stages, unfolded once -/

theorem e1_eq5 (O : OpenSpec) (A : OracleComp KeccakCalls (RootProof5 E × Rest)) :
    SoundPcs5.e1 W O A = stage (DA5 W A) (fun a => optV (O.V 26) (inW5 a)) := rfl

theorem e2_eq5 (O : OpenSpec) (A : OracleComp KeccakCalls (RootProof5 E × Rest)) :
    SoundPcs5.e2 W O A = stage (SoundPcs5.e1 W O A) (fun x => optV (O.V 24) (gate x.ok (inσ5 x.s))) := rfl

theorem dExp5_eq (O : OpenSpec) (A : OracleComp KeccakCalls (RootProof5 E × Rest)) :
    dExp5 W O A = stage (SoundPcs5.e2 W O A) (fun x => optV (O.V 28) (gate x.ok (inT5 x.s))) := rfl

/-- A root's list not separated at its point at the end of the run is the binding event. -/
theorem sepAt_of_not_EBn5 {n : ℕ} {z : Z3} {L : List (List UInt8)} {T : KTable} {r : Digest}
    (hcache : (fun x => cacheOfTr z.2 (.inl x)) = ansOf L.toFinset (viewT T))
    (hz : ∀ j : Fin n, oodInput n r j ∈ L.toFinset) (hE : ¬ EBn5 n z) :
    SepAt (rootList (n := n) (ansOf L.toFinset (viewT T)) r) (oodPointWith (fun x => T (.inl x)) n r) := by
  by_contra hns
  apply hE
  unfold EBn5 BindBadC
  rw [hcache]
  exact ⟨_, _, oodPointOf_ansOf hz, hns⟩

-- The runs are kept folded in the trace: no unification evaluates them.
attribute [local irreducible] stage DA5 SoundPcs5.e1 SoundPcs5.e2 dExp5 withSetup5 setupPcs loggedKC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
open Classical in
/-- **The trace, for any adversary whose queries begin with the setup's tree** and whose proof carries the
tree's root. -/
theorem trace_dExp5A (O : OpenSpec) (M : ClaimsMatch5 W q₀) (A : OracleComp KeccakCalls (RootProof5 E × Rest))
    (T : KTable) (r0 : Bytes32) (lw0 : List ((d : List UInt8 ⊕ KeccakState) × KeccakCalls d))
    (hsl : ∃ l, tableQueryLog A T = lw0 ++ l)
    (hsir : (evalWithAnswerFn (QueryImpl.ofFn T) A).1.ir = r0)
    (hext : ∀ H : QuotientRpm.Hist, (∀ x, Sum.inl x ∈ lw0.map Sigma.fst → x ∈ H) →
      Set.InjOn (viewT T) ↑H → ∀ v < 2 ^ rootHeight 24 logInvRate,
        Rom.extract (ansOf H (viewT T)) (ofB r0) (rootHeight 24 logInvRate) (2 ^ laneFold) v =
          LeanVM.Protocol.Whir.Complete.stackWord 24 q₀ v)
    (hev : BreaksD5 W M.cW (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A)) ∧
      ¬ EW5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A)) ∧
      ¬ Eσ5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A)) ∧
      ¬ ET5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A)) ∧
      ¬ EBn5 26 (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A)) ∧
      ¬ EBn5 28 (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A))) :
    FreshBad (advBad5P W M.KP A) T ∅ ((tableQueryLog (dExp5 W O A) T).map Sigma.fst) := by
  obtain ⟨lws, hsl⟩ := hsl
  -- The runs, every evaluation named.
  obtain ⟨h0l, h0e⟩ := DA5_run W A T
  generalize hp : evalWithAnswerFn (QueryImpl.ofFn T) A = p at h0l h0e hsir
  generalize ha : evalWithAnswerFn (QueryImpl.ofFn T) (DA5 W A) = a at h0e
  generalize hx1 : evalWithAnswerFn (QueryImpl.ofFn T) (SoundPcs5.e1 W O A) = x1
  generalize hx2 : evalWithAnswerFn (QueryImpl.ofFn T) (SoundPcs5.e2 W O A) = x2
  generalize hz : evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O A) = z at hev
  obtain ⟨f11, f12, f13, f14⟩ := stage_facts' (SoundPcs5.e1 W O A) (DA5 W A) (fun a => optV (O.V 26) (inW5 a))
    (e1_eq5 W O A) T x1 a hx1 ha
  obtain ⟨f21, f22, f23, f24⟩ := stage_facts' (SoundPcs5.e2 W O A) (SoundPcs5.e1 W O A)
    (fun x => optV (O.V 24) (gate x.ok (inσ5 x.s))) (e2_eq5 W O A) T x2 x1 hx2 hx1
  obtain ⟨f31, f32, f33, f34⟩ := stage_facts' (dExp5 W O A) (SoundPcs5.e2 W O A)
    (fun x => optV (O.V 28) (gate x.ok (inT5 x.s))) (dExp5_eq W O A) T z x2 hz hx2
  obtain ⟨hB, hEW, hEσ, hET, hEB26, hEB28⟩ := hev
  -- The protocol up to the openings, in every stage.
  have hs1 : x1.s = a := f12
  have hs2 : x2.s = a := by show Z1.s x2.1.1 = a; rw [f22]; exact hs1
  have hs3 : z.s = a := by show Z2.s z.1.1 = a; rw [f32]; exact hs2
  have haπ : a.π = p.1 := by rw [h0e]
  have hatA : a.tA = (tableQueryLog A T).filterMap inlEntry := by rw [h0e]
  -- Every opening accepted.
  have hacc := hB.1
  unfold AccD5 Z3.ok at hacc
  rw [Bool.and_eq_true, f32] at hacc
  obtain ⟨hok2, hb3⟩ := hacc
  unfold Z2.ok at hok2
  rw [Bool.and_eq_true, f22] at hok2
  obtain ⟨hok1, hb2⟩ := hok2
  have hb1 : x1.1.2 = true := hok1
  -- The openings' inputs.
  obtain ⟨w1, hin1⟩ := optV_true (O.V 26) (inW5 a) T (f13.symm.trans hb1)
  obtain ⟨w2, hg2⟩ := optV_true (O.V 24) (gate x1.ok (inσ5 x1.s)) T (f23.symm.trans hb2)
  obtain ⟨w3, hg3⟩ := optV_true (O.V 28) (gate x2.ok (inT5 x2.s)) T (f33.symm.trans hb3)
  have hin2 : inσ5 a = some w2 := by rw [← hs1]; exact (gate_some hg2).2
  have hin3 : inT5 a = some w3 := by rw [← hs2]; exact (gate_some hg3).2
  obtain ⟨cl, hcl, hm1⟩ := bind_some (o := claimsD5 a) hin1
  obtain ⟨cl2, hcl2, hm2⟩ := bind_some (o := claimsD5 a) hin2
  obtain ⟨cl3, hcl3, hm3⟩ := bind_some (o := claimsD5 a) hin3
  obtain rfl : cl2 = cl := Option.some.inj (hcl2.symm.trans hcl)
  obtain rfl : cl3 = cl2 := Option.some.inj (hcl3.symm.trans hcl)
  obtain ⟨l1, r1, o1, p1, v1⟩ := mkIn_some hm1
  obtain ⟨l2, r2, -, p2, v2⟩ := mkIn_some hm2
  obtain ⟨l3, r3, o3, p3, v3⟩ := mkIn_some hm3
  -- No opening is doomed: each has a candidate.
  have hnd1 : ¬ StageDoom O 26 inW5 x1 := by
    unfold EW5 at hEW; rwa [f32, f22] at hEW
  have hnd2 : ¬ StageDoom O 24 (fun x : Z1 => gate x.ok (inσ5 x.s)) x2 := by
    unfold Eσ5 at hEσ; rwa [f32] at hEσ
  obtain ⟨⟨q1, hq1, hv1, ho1⟩, hask1⟩ := stage_undoomed' O 26 (DA5 W A) inW5 T w1 (SoundPcs5.e1 W O A)
    (e1_eq5 W O A) x1 a hx1 ha hin1 hb1 hnd1
  obtain ⟨⟨q2, hq2, hv2, -⟩, -⟩ := stage_undoomed' O 24 (SoundPcs5.e1 W O A)
    (fun x : Z1 => gate x.ok (inσ5 x.s)) T w2 (SoundPcs5.e2 W O A) (e2_eq5 W O A) x2 x1 hx2 hx1 hg2 hb2 hnd2
  obtain ⟨⟨q3, hq3, hv3, ho3⟩, hask3⟩ := stage_undoomed' O 28 (SoundPcs5.e2 W O A)
    (fun x : Z2 => gate x.ok (inT5 x.s)) T w3 (dExp5 W O A) (dExp5_eq W O A) z x2 hz hx2 hg3 hb3 hET
  -- The logs: the adversary's first, every stage's history inside the run's.
  have m10 := histL_prefix f11
  have m21 := histL_prefix f21
  have m32 := histL_prefix f31
  have hH0 : histL (tableQueryLog (DA5 W A) T) = histL (tableQueryLog A T) ++ chainIns5 W (viewT T) p.1 := by
    unfold histL
    rw [h0l, List.filterMap_append, filterMap_getLeft?_map_inl]
  have hA0 : ∀ y ∈ histL (tableQueryLog A T), y ∈ histL (tableQueryLog (DA5 W A) T) := fun y hy => by
    rw [hH0]; exact List.mem_append_left _ hy
  have hC0 : ∀ y ∈ chainIns5 W (viewT T) p.1, y ∈ histL (tableQueryLog (DA5 W A) T) := fun y hy => by
    rw [hH0]; exact List.mem_append_right _ hy
  have mL1 : ∀ y ∈ histL (tableQueryLog (SoundPcs5.e1 W O A) T), y ∈ histL (tableQueryLog (dExp5 W O A) T) :=
    fun y hy => m32 y (m21 y hy)
  have mL2 : ∀ y ∈ histL (tableQueryLog (SoundPcs5.e2 W O A) T), y ∈ histL (tableQueryLog (dExp5 W O A) T) :=
    fun y hy => m32 y hy
  have mA1 : ∀ y ∈ histL (tableQueryLog A T), y ∈ histL (tableQueryLog (SoundPcs5.e1 W O A) T) :=
    fun y hy => m10 y (hA0 y hy)
  have mA2 : ∀ y ∈ histL (tableQueryLog A T), y ∈ histL (tableQueryLog (SoundPcs5.e2 W O A) T) :=
    fun y hy => m21 y (mA1 y hy)
  have mA3 : ∀ y ∈ histL (tableQueryLog A T), y ∈ histL (tableQueryLog (dExp5 W O A) T) :=
    fun y hy => m32 y (mA2 y hy)
  generalize hLA : histL (tableQueryLog A T) = LA at *
  generalize hL : histL (tableQueryLog (dExp5 W O A) T) = L at *
  -- The run's queries: the adversary's first.
  have hLk : ∃ rest, (tableQueryLog (dExp5 W O A) T).map Sigma.fst =
      (tableQueryLog A T).map Sigma.fst ++ rest := by
    refine ⟨?_, ?_⟩
    swap
    · rw [f31, f21, f11]
      simp only [List.map_append, h0l, List.append_assoc]
      exact rfl
  obtain ⟨restk, hLk⟩ := hLk
  have hLsplit : L = LA ++ restk.filterMap Sum.getLeft? := by
    rw [← hL, ← hLA]
    unfold histL
    rw [hLk, List.filterMap_append]
  -- No bad fresh query, from here on.
  by_contra hnb
  have hk : ¬ FreshBad (kcBad5P W M.KP) T ∅ ((tableQueryLog (dExp5 W O A) T).map Sigma.fst) := fun h =>
    hnb (freshBad_mono (fun _ _ _ h' => Or.inl h') T ∅ _ h)
  have hr : ¬ FreshBad (rootBad5 A) T ∅ ((tableQueryLog (dExp5 W O A) T).map Sigma.fst) := fun h =>
    hnb (freshBad_mono (fun _ _ _ h' => Or.inr h') T ∅ _ h)
  have hl : ¬ FreshBad (listBad5P W M.KP) (viewT T) ∅ L := fun h =>
    hk (freshBad_kc5P W M.KP T ∅ _ (by rw [viewH_empty]; rw [← hL] at h; exact h))
  have hord := refers4_before5P W M.KP hl
  have hinj : Set.InjOn (viewT T) ↑L.toFinset := fun y hy z hz h =>
    injOn_of_not_freshBad5P W M.KP hl y (List.mem_toFinset.mp hy) z (List.mem_toFinset.mp hz) h
  have hAL : ∀ y ∈ LA, y ∈ L := mA3
  have hinjA : Set.InjOn (viewT T) ↑LA.toFinset :=
    hinj.mono fun y hy => List.mem_toFinset.mpr (hAL y (List.mem_toFinset.mp hy))
  -- No fresh answer after the adversary's queries is a root it announced.
  have hroot : ∀ w ∈ L, viewT T w ∈ p.1.roots → w ∈ LA := by
    intro w hw hwr
    by_contra hwA
    have hwk : Sum.inl w ∈ (tableQueryLog (dExp5 W O A) T).map Sigma.fst := by
      rw [← hL] at hw; exact mem_filterMap_getLeft?.mp hw
    have hwA' : Sum.inl w ∉ (tableQueryLog A T).map Sigma.fst := fun h =>
      hwA (by rw [← hLA]; exact mem_filterMap_getLeft?.mpr h)
    have nb := not_bad_before (rootBad5 A) T ∅ _ hr (.inl w) hwk (Finset.notMem_empty _)
    rw [Finset.empty_union] at nb
    refine nb ⟨fun q hq => ?_, by rw [hp]; exact hwr⟩
    rw [hLk]
    exact subset_before_append _ _ hwA' q hq
  -- A history between the adversary's and the run's reads the adversary's words.
  have hstab : ∀ (H : List (List UInt8)), (∀ y ∈ LA, y ∈ H) → (∀ y ∈ H, y ∈ L) →
      ∀ r ∈ p.1.roots, ∀ ht ℓ,
        merkleWord H.toFinset (viewT T) ht ℓ r = merkleWord LA.toFinset (viewT T) ht ℓ r := by
    intro H hAH hHL r hr' ht ℓ
    refine merkleWord_stable (fun y hy => List.mem_toFinset.mpr (hAH y (List.mem_toFinset.mp hy)))
      (fun w hw hwr => List.mem_toFinset.mpr (hroot w (hHL w (List.mem_toFinset.mp hw)) (by rw [hwr]; exact hr')))
      (fun y hy w hw h => ?_) ht ℓ
    have hyA := List.mem_toFinset.mp hy
    have hb := hord w (hHL w (List.mem_toFinset.mp hw)) y (hAL y hyA) (Or.inl h)
    rw [hLsplit, before_append_of_mem LA _ hyA] at hb
    exact List.mem_toFinset.mpr (mem_of_mem_before LA w y hb)
  have toL : ∀ (n : ℕ) (H : List (List UInt8)), (∀ y ∈ LA, y ∈ H) → (∀ y ∈ H, y ∈ L) →
      ∀ r ∈ p.1.roots,
        Candidates n logInvRate (code₀ n logInvRate).thr
            (Rom.extract (ansOf H.toFinset (viewT T)) (ofB r) (rootHeight n logInvRate) (2 ^ laneFold)) =
          Candidates n logInvRate (code₀ n logInvRate).thr
            (Rom.extract (ansOf L.toFinset (viewT T)) (ofB r) (rootHeight n logInvRate) (2 ^ laneFold)) :=
    fun n H h1 h2 r hr' => cands_transfer r
      (hinj.mono fun y hy => List.mem_toFinset.mpr (h2 y (List.mem_toFinset.mp hy))) hinj
      (by rw [hstab H h1 h2 r hr', hstab L hAL (fun y hy => hy) r hr'])
  have toA : ∀ (n : ℕ) (r : Bytes32), r ∈ p.1.roots →
        Candidates n logInvRate (code₀ n logInvRate).thr
            (Rom.extract (ansOf L.toFinset (viewT T)) (ofB r) (rootHeight n logInvRate) (2 ^ laneFold)) =
          Candidates n logInvRate (code₀ n logInvRate).thr
            (Rom.extract (ansOf LA.toFinset (viewT T)) (ofB r) (rootHeight n logInvRate) (2 ^ laneFold)) :=
    fun n r hr' => (toL n LA (fun y hy => hy) hAL r hr').symm
  have rW : p.1.rW ∈ p.1.roots := by simp [RootProof5.roots]
  have rT : p.1.rT ∈ p.1.roots := by simp [RootProof5.roots]
  -- The candidates, read off the run's history.
  rw [r1, haπ, toL 26 _ mA1 mL1 _ rW] at hq1
  rw [r3, haπ, toL 28 _ mA3 (fun y hy => hy) _ rT] at hq3
  -- The wiring opening's candidate is the setup's table.
  have hir : a.π.ir = r0 := by rw [haπ, hsir]
  rw [r2, hir] at hq2
  have hsetup : ∀ x, Sum.inl x ∈ lw0.map Sigma.fst →
        x ∈ (histL (tableQueryLog (SoundPcs5.e2 W O A) T)).toFinset := by
    intro x hx
    refine List.mem_toFinset.mpr (mA2 x ?_)
    rw [← hLA]
    refine mem_filterMap_getLeft?.mpr ?_
    rw [hsl, List.map_append]
    exact List.mem_append_left _ hx
  have hinj2 : Set.InjOn (viewT T) ↑(histL (tableQueryLog (SoundPcs5.e2 W O A) T)).toFinset :=
    hinj.mono fun y hy => List.mem_toFinset.mpr (mL2 y (List.mem_toFinset.mp hy))
  rw [candidates_congr (fun v hv => hext _ hsetup hinj2 v hv)] at hq2
  have hq20 : q2 = q₀ := candidates_honest adm24 (honest_stackWord 24 logInvRate q₀) hq2
  -- The claims, as F1's decision.
  have hacc : Kc5.Accepts5 W.Y3 W.I (W.decode p.1.stmt) (M.readW q1).1 (M.readT q3).1
      (chalsOf5 W (viewT T) p.1).α (chalsOf5 W (viewT T) p.1).s p.1.v.1 p.1.v.2.1 p.1.v.2.2
      (chalsOf5 W (viewT T) p.1).c0 (chalsOf5 W (viewT T) p.1).c23 (chalsOf5 W (viewT T) p.1).r := by
    have h := M.accepts a cl3 q1 q3 hcl l1 l2 l3 (by rw [← p1, ← v1]; exact hv1)
      (by rw [← p2, ← v2, ← hq20]; exact hv2) (by rw [← p3, ← v3]; exact hv3)
    simp only [h0e] at h
    exact h
  -- The witness candidate is one the extractor reads off the adversary's log.
  have hB2 := hB.2
  rw [hs3, hatA, haπ] at hB2
  have hgA : M.readW q1 ∈ adversaryExtractor5 M.cW ((tableQueryLog A T).filterMap inlEntry) p.1 := by
    have htrH : histOfTr ((tableQueryLog A T).filterMap inlEntry) = LA.toFinset := by
      simp only [histOfTr, map_fst_filterMap_inlEntry]
      rw [← hLA]
      rfl
    have htrT : ∀ d ∈ histOfTr ((tableQueryLog A T).filterMap inlEntry),
        tableOfTr ((tableQueryLog A T).filterMap inlEntry) d = viewT T d :=
      tableOfTr_inlEntry T _ fun q hq => tableQueryLog_snd_dep T _ _ hq
    rw [adversaryExtractor5_eq, (M.cW.commit).congr _ _ (viewT T) p.1.rW htrT, htrH]
    exact (mem_cands_colCode adm26 M.readW (H := LA.toFinset) hinjA p.1.rW _).mpr
      ⟨q1, by rw [← toA 26 _ rW]; exact hq1, rfl⟩
  have hsat := hB2 _ hgA
  -- The two roots' lists are separated at their points: the binding.
  have hcache : (fun x => cacheOfTr z.2 (.inl x)) = ansOf L.toFinset (viewT T) := by
    rw [f34, ← hL]
    exact cacheOfTr_eq_ansOf T _ (tableQueryLog_snd_dep T (dExp5 W O A))
  have hzW : ∀ j : Fin 26, oodInput 26 (ofB p.1.rW) j ∈ L.toFinset := fun j =>
    List.mem_toFinset.mpr (mL1 _ (by have := hask1 j; rwa [r1, haπ] at this))
  have hzT : ∀ j : Fin 28, oodInput 28 (ofB p.1.rT) j ∈ L.toFinset := fun j =>
    List.mem_toFinset.mpr (by have := hask3 j; rwa [r3, haπ] at this)
  have hsepW := sepAt_of_not_EBn5 hcache hzW hEB26
  have hsepT := sepAt_of_not_EBn5 hcache hzT hEB28
  -- The candidates, pinned by the answers the chain absorbed, each its root's only one.
  rw [r1, o1, haπ] at ho1
  rw [r3, o3, haπ] at ho3
  have hWm : M.KP.pW.Mem L.toFinset (viewT T) p.1.rW p.1.oW q1 := pin_mem adm26 hinj _ _ q1 hq1 ho1
  have hTm : M.KP.pT.Mem L.toFinset (viewT T) p.1.rT p.1.oT q3 := pin_mem adm28 hinj _ _ q3 hq3 ho3
  have hW1 : M.KP.pW.One L.toFinset (viewT T) p.1.rW p.1.oW := pin_one adm26 hinj _ _ hsepW
  have hT1 : M.KP.pT.One L.toFinset (viewT T) p.1.rT p.1.oT := pin_one adm28 hinj _ _ hsepT
  have hmem : ∀ y ∈ chainIns5 W (viewT T) p.1, y ∈ L := fun y hy => mL1 y (m10 y (hC0 y hy))
  exact hl (trace_core5P W M.KP L (viewT T) p.1 q1 q3 hmem hWm hW1 hTm hT1 hacc hsat)

/-- **The trace of v5z's deployed run**: on every table of both oracles, a run that breaks knowledge soundness
while none of the three openings is doomed at its end and both roots' lists are separated at their out-of-domain
points asks a bad fresh query. -/
theorem trace_dExp5 (O : OpenSpec) (M : ClaimsMatch5 W q₀)
    (A₀ : Bytes32 × E → OracleComp KeccakCalls (RootProof5 E × Rest)) (T : KTable)
    (hev : BreaksD5 W M.cW (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀))) ∧
      ¬ EW5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀))) ∧
      ¬ Eσ5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀))) ∧
      ¬ ET5 O (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀))) ∧
      ¬ EBn5 26 (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀))) ∧
      ¬ EBn5 28 (evalWithAnswerFn (QueryImpl.ofFn T) (dExp5 W O (withSetup5 (setupPcs q₀) A₀)))) :
    FreshBad (advBad5P W M.KP (withSetup5 (setupPcs q₀) A₀)) T ∅
      ((tableQueryLog (dExp5 W O (withSetup5 (setupPcs q₀) A₀)) T).map Sigma.fst) := by
  obtain ⟨hsl, hsir⟩ := withSetup5_run (setupPcs q₀) A₀ T
  obtain ⟨⟨lws, hws⟩, hws_eval⟩ := setupPcs_run q₀ T
  exact trace_dExp5A W O M (withSetup5 (setupPcs q₀) A₀) T
    (evalWithAnswerFn (QueryImpl.ofFn T) (wiringSetup (rootHeight 24 logInvRate)
      (LeanVM.Protocol.Whir.Complete.stackWord 24 q₀)))
    (tableQueryLog (wiringSetup (rootHeight 24 logInvRate) (LeanVM.Protocol.Whir.Complete.stackWord 24 q₀)) T)
    ⟨_, by rw [hsl, hws, List.append_assoc]⟩ (hsir.trans hws_eval)
    (fun H h1 h2 v hv => extract_wiringSetup _ _ _ (LeanVM.Protocol.Whir.Complete.wellShaped_stackWord _ q₀)
      T H h1 h2 v hv) hev

end SoundPcs5
