-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s first hybrid C0 ≈ C1): the cut experiment's commitment and opening as a game of level
-- 0's leaves (`formal/MerkleHide`'s `Setup`, `DataOracle`), replayed call by call as `PlainZkTable.adaptOracle` does
-- (`AdaptGame.lean`, `AdaptRep.lean`: `rstep`, `driveA`, `run_driveA`), started once as `FlagGame.pstep` is, in
-- leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0).
import ZK5End.FlagRun
import ZK5End.AdaptCutRel

/-!
# The cut experiment as a game of level 0's leaves (`CutGame`)

`adaptCut L false` (WHIR's commitment of `L.table D r`, the environment's `mid`, a bad or long claim cut, the honest
opening, `post`) is WP-H's real game (`realExp`) of the table game **`cutTG L good rev D mid post`**:

* **the data oracle** (`cstep`) replays, after the leaf digests, the commitment's **core** (`FlagGame.coreP`: the
  levels and the out-of-domain point; it does not read the table) and answers its output `a` as the commitment
  `pubOf t a`; on the input `(c, claim)` it **cuts** a bad or long claim (`BadOne` on the data, `cutD`; the masks are
  invisible at good points, so the cut reads no mask) and otherwise replays the opening `openT` (mumbai's prover with
  the core's levels, `openC`); its states record the answers (`CPh`), so they do not read the table but through
  the commitment;
* **the revealed leaves** (`crev`): `rev levels (c, claim) o` once the opening has output `o`, none otherwise;
* **the game** (`adaptG`): start the oracle, drive it to the commitment (`qpc n` calls), `mid`, the input, drive it to
  the output (`qpo n` calls), `post` (a cut is the verdict `false`).

**`adaptCut_false_represents`**: `adaptCut L false good D mid post E₀ =ᵈ realExp` of the game from `E₀`, the mask
uniform, for `6 ≤ n ≤ 64` and masks invisible at the good points.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open PcsQuotient E2ECompleteness.Pcs V5zCore
open V5zCore.PlainZkTable (ADQ ADA ASpec rstep driveA adataQ adaptG adaptRef lazyFwd implP implR advance head feed
  qpc qpo nLeaves rowOf sampP TGame)
open V5z.FlagStep (Lv coreP coreM pubOf coreM_eq queryCost_coreP)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutGame

noncomputable section

/-! ## Driving one phase, the stop state reading the answers -/

section Drive

variable {Ω DS I P Out : Type} {N : ℕ}

/-- **Driving the oracle through one phase is running the phase's computation** (`run_driveA` with a stop state
that reads the answers, and any state type), the oracle's states forgotten. -/
theorem run_driveG (D : DataOracle Ω DS (ADQ N I) (ADA P Out) N) (ω : Ω) {β : Type}
    (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out) (run : List KeccakState → DS)
    (stop : List KeccakState → β → DS)
    (hstep : ∀ h y, D.step ω (run h) (.inr (.inl y)) =
      rstep (advance c (h ++ [y])) g (run (h ++ [y])) (stop (h ++ [y]))) :
    ∀ (c' : OracleComp (KeccakState →ₒ KeccakState) β) (k : ℕ), QueryCostAtMost c' (fun _ ↦ 1) k →
      ∀ (h : List KeccakState) (E : PermutationEdges KeccakState), advance c h = c' →
        (fun p ↦ (p.1, p.2.1)) <$> (simulateQ (worldImpl D ω fun _ ↦ [])
            (driveA (N := N) (I := I) k (rstep c' g (run h) (stop h)).1)).run
            (E, (rstep c' g (run h) (stop h)).2) =
          (fun p ↦ (some (g p.1), p.2)) <$> (simulateQ lazyFwd c').run E := by
  intro c'
  induction c' using OracleComp.inductionOn with
  | pure b =>
    intro k _ h E _
    cases k <;> simp [rstep, V5zCore.PlainZkTable.head_pure, driveA]
  | query_bind t κ ih =>
    intro k hk h E hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    have hr : rstep ((liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp (KeccakState →ₒ KeccakState)
        KeccakState) >>= κ) g (run h) (stop h) = (.inl t, run h) := rfl
    rw [hr]
    simp only [driveA, fwd]
    rw [run_query_bind, run_query_bind]
    erw [worldImpl_inl_run]
    rw [bind_map_left, map_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [adataQ]
    rw [run_query_bind]
    have hadv : advance c (h ++ [p.1]) = κ p.1 := by
      rw [V5zCore.PlainZkTable.advance_concat, hc, V5zCore.PlainZkTable.feed_query_bind]
    have hd : (worldImpl D ω (fun _ ↦ []) (Sum.inr (Sum.inr (Sum.inl p.1)))).run (p.2, run h) =
        pure ((D.step ω (run h) (.inr (.inl p.1))).1, (p.2, (D.step ω (run h) (.inr (.inl p.1))).2)) := rfl
    rw [hd, pure_bind, hstep, hadv]
    exact ih p.1 k (hk2 p.1) (h ++ [p.1]) p.2 hadv

/-- **Driving the oracle through one phase**, the stop state a function of the output (`run_driveA` for any state
type). -/
theorem run_driveS (D : DataOracle Ω DS (ADQ N I) (ADA P Out) N) (ω : Ω) {β : Type}
    (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out) (run : List KeccakState → DS)
    (stop : β → DS)
    (hstep : ∀ h y, D.step ω (run h) (.inr (.inl y)) = rstep (advance c (h ++ [y])) g (run (h ++ [y])) stop) :
    ∀ (c' : OracleComp (KeccakState →ₒ KeccakState) β) (k : ℕ), QueryCostAtMost c' (fun _ ↦ 1) k →
      ∀ (h : List KeccakState) (E : PermutationEdges KeccakState), advance c h = c' →
        (simulateQ (worldImpl D ω fun _ ↦ []) (driveA (N := N) (I := I) k (rstep c' g (run h) stop).1)).run
            (E, (rstep c' g (run h) stop).2) =
          (fun p ↦ (some (g p.1), (p.2, stop p.1))) <$> (simulateQ lazyFwd c').run E := by
  intro c'
  induction c' using OracleComp.inductionOn with
  | pure b =>
    intro k _ h E _
    cases k <;> simp [rstep, V5zCore.PlainZkTable.head_pure, driveA]
  | query_bind t κ ih =>
    intro k hk h E hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    have hr : rstep ((liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp (KeccakState →ₒ KeccakState)
        KeccakState) >>= κ) g (run h) stop = (.inl t, run h) := rfl
    rw [hr]
    simp only [driveA, fwd]
    rw [run_query_bind, run_query_bind]
    erw [worldImpl_inl_run]
    rw [bind_map_left, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [adataQ]
    rw [run_query_bind]
    have hadv : advance c (h ++ [p.1]) = κ p.1 := by
      rw [V5zCore.PlainZkTable.advance_concat, hc, V5zCore.PlainZkTable.feed_query_bind]
    have hd : (worldImpl D ω (fun _ ↦ []) (Sum.inr (Sum.inr (Sum.inl p.1)))).run (p.2, run h) =
        pure ((D.step ω (run h) (.inr (.inl p.1))).1, (p.2, (D.step ω (run h) (.inr (.inl p.1))).2)) := rfl
    rw [hd, pure_bind, hstep, hadv]
    exact ih p.1 k (hk2 p.1) (h ++ [p.1]) p.2 hadv

end Drive

variable (L : V5zCore.Layout)

/-! ## The game -/

/-- The opening's input: the commitment and the claim. -/
abbrev CI : Type := Commitment × Claim

/-- The second phase's output: `none` for a cut claim, the opening otherwise. -/
abbrev COut : Type := Option (Option Compile.Proof)

/-- **The phase**: not started; the core's answers so far; its output `a` and the commitment (waiting for the
input); a cut input; the opening's answers so far on the input; its output (the answers recorded). -/
inductive CPh where
  | idle
  | commit (h : List KeccakState)
  | asked (a : Lv) (com : Commitment)
  | cut (a : Lv) (com : Commitment) (i : CI)
  | opening (a : Lv) (com : Commitment) (i : CI) (h : List KeccakState)
  | done (a : Lv) (com : Commitment) (i : CI) (h : List KeccakState) (o : Option Compile.Proof)

/-- The oracle's state: the leaf digests it was started with, and the phase. -/
abbrev CDS : Type := (Fin (nLeaves L) → Digest) × CPh

/-- The oracle's queries. -/
abbrev CDQ : Type := ADQ (nLeaves L) CI

/-- The oracle's answers: the next call's input, the commitment, the second phase's output. -/
abbrev CDA : Type := ADA Commitment COut

/-- The game's oracles. -/
abbrev CSpec := ASpec (nLeaves L) CI Commitment COut

/-- The opening's committed handle from the core's output: its levels and point. -/
def mkW (a : Lv) : SimPre := ⟨#[], a.1, rootOf L.n a.1, a.2⟩

/-- **The opening** of the input `i` on the table `t`, with the core's levels: mumbai's prover over one function. -/
def openT (a : Lv) (i : CI) (t : Table L.n) : OracleComp (KeccakState →ₒ KeccakState) (Option Compile.Proof) :=
  V5z.StepWT.openC L (mkW L a) i.1 i.2 t.toArray

/-- **The cut** at the data `D`: a bad or long claim (`BadOne` of the data's table, the masks invisible at good
points). -/
def cutD (good : List E → Prop) (D : Fin L.dataDim → K) (com : Commitment) (i : CI) : Bool :=
  V5z.StepWT.BadOne L good (L.dataOf D).toArray com i.1 i.2

/-- **The oracle's step** on the table `t`: the core, answered as the commitment `pubOf t a`, started from the idle
state only; on the input, the cut or the opening replayed. A query out of turn is answered `default`, the state
kept. -/
def cstep (good : List E → Prop) (D : Fin L.dataDim → K) (t : Table L.n) : CDS L → CDQ L → CDA × CDS L
  | (_, .idle), .inl dg =>
    rstep (coreP L dg) (fun a ↦ (.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, .commit []) : CDS L)
      fun a ↦ (dg, .asked a (pubOf L t a))
  | (dg, .commit h), .inr (.inl y) =>
    rstep (advance (coreP L dg) (h ++ [y])) (fun a ↦ (.inl (pubOf L t a) : Commitment ⊕ COut))
      ((dg, .commit (h ++ [y])) : CDS L) fun a ↦ (dg, .asked a (pubOf L t a))
  | (dg, .asked a com), .inr (.inr i) =>
    if cutD L good D com i = true then (.inr (.inr none), (dg, .cut a com i))
    else rstep (openT L a i t) (fun o ↦ (.inr (some o) : Commitment ⊕ COut)) ((dg, .opening a com i []) : CDS L)
      fun o ↦ (dg, .done a com i [] o)
  | (dg, .opening a com i h), .inr (.inl y) =>
    rstep (advance (openT L a i t) (h ++ [y])) (fun o ↦ (.inr (some o) : Commitment ⊕ COut))
      ((dg, .opening a com i (h ++ [y])) : CDS L) fun o ↦ (dg, .done a com i (h ++ [y]) o)
  | s, _ => (.inl default, s)

/-- **The leaves revealed**: `rev` at the core's levels, the input and the output, once the opening has output. -/
def crev (rev : V5z.StepWT.RevF L) (s : CDS L) : Finset (Fin (nLeaves L)) :=
  match s.2 with
  | .done a _ i _ o => rev a.1.toArray i o
  | _ => ∅

/-- The start state. -/
def cs₀ : CDS L := (fun _ ↦ default, .idle)

/-- `post` on the second phase's output: a cut is the verdict `false`. -/
def postC {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (st : σ) :
    COut → OracleComp RandomPermutationOracles Bool
  | some o => post st o
  | none => pure false

/-- **The cut game**: start, drive the core (`qpc n` calls), `mid`, the input, drive the opening (`qpo n` calls),
`post`. -/
def cutG {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (dg : Fin (nLeaves L) → Digest) :
    OracleComp (CSpec L) Bool :=
  adaptG (N := nLeaves L) (I := CI) (P := Commitment) (Out := COut) (qpc L.n) (fun _ ↦ qpo L.n) mid (postC post) dg

/-- **The cut experiment's table game** at the data `D` (its claim point and distinguisher dummies). -/
def cutTG (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) : TGame L where
  DS := CDS L
  DQ := CDQ L
  DA := CDA
  decDS := Classical.decEq _
  decDA := Classical.decEq _
  step _ t := cstep L good D t
  revealed _ := crev L rev
  d₀ := cs₀ L
  G _ _ dg := cutG L mid post dg

/-- **The cut game's data oracle** at the data `D`. -/
def cutOracle (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) :
    DataOracle (Fin L.maskDim → K) (CDS L) (CDQ L) CDA (nLeaves L) :=
  ⟨fun ω ↦ cstep L good D (L.table D ω), crev L rev⟩

theorem cutTG_data (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (p : Fin L.dv → E) :
    (cutTG L good rev D mid post).toGame.data D p = cutOracle L good rev D := rfl

/-! ## The game's run in the real world -/

section Run

variable (good : List E → Prop) (D : Fin L.dataDim → K)

theorem cstep_commit (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (h : List KeccakState) (y : KeccakState) :
    cstep L good D t (dg, .commit h) (.inr (.inl y)) =
      rstep (advance (coreP L dg) (h ++ [y])) (fun a ↦ (.inl (pubOf L t a) : Commitment ⊕ COut))
        ((dg, .commit (h ++ [y])) : CDS L) (fun a ↦ (dg, .asked a (pubOf L t a))) := rfl

theorem cstep_opening (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) (y : KeccakState) :
    cstep L good D t (dg, .opening a com i h) (.inr (.inl y)) =
      rstep (advance (openT L a i t) (h ++ [y])) (fun o ↦ (.inr (some o) : Commitment ⊕ COut))
        ((dg, .opening a com i (h ++ [y])) : CDS L) (fun o ↦ (dg, .done a com i (h ++ [y]) o)) := rfl

/-- `π` as an implementation of one function by the model's oracle. -/
def qP : QueryImpl (KeccakState →ₒ KeccakState) (OracleComp RandomPermutationOracles) := fun x ↦ queryPermutation x

theorem simulateQ_qP {α : Type} (Y : OracleComp (KeccakState →ₒ KeccakState) α) :
    simulateQ lazyRandomPermutationOracles (simulateQ qP Y) = simulateQ lazyFwd Y := by
  induction Y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    congr 1
    show simulateQ lazyRandomPermutationOracles (queryPermutation t) = _
    simp only [queryPermutation, simulateQ_spec_query]
    rfl

/-- **The reference run** after the leaf digests: the core against the permutation, `mid` on the commitment, the
cut or the opening, `post`. -/
def cutRef {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) : ProbComp Bool :=
  (simulateQ lazyFwd (coreP L dg)).run E >>= fun p ↦
    (simulateQ lazyRandomPermutationOracles (mid (pubOf L t p.1))).run p.2 >>= fun q ↦
      match q.1 with
      | .inl b => pure b
      | .inr (st, i) =>
        if cutD L good D (pubOf L t p.1) i = true then pure false
        else (simulateQ lazyFwd (openT L p.1 i t)).run q.2 >>= fun u ↦
          (simulateQ lazyRandomPermutationOracles (post st u.1)).run' u.2

/-- **The opening makes at most `qpo n` calls** at an uncut input. -/
theorem queryCost_openT (a : Lv) (a' : Commitment) (i : CI) (t : Table L.n) (hcut : cutD L good D a' i = false) :
    QueryCostAtMost (openT L a i t) (fun _ ↦ 1) (qpo L.n) := by
  have hl : i.2.point.length ≤ L.n := by
    unfold cutD V5z.StepWT.BadOne at hcut
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hcut
    exact hcut.2
  exact V5z.StepWT.queryCost_openC L _ _ _ _ hl

/-- The second phase's continuation reads no data state. -/
theorem fst_run_cont {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (rev : V5z.StepWT.RevF L) (ω : Fin L.maskDim → K) (st : σ) (r : Option (Commitment ⊕ COut))
    (E' : PermutationEdges KeccakState) (ds : CDS L) :
    Prod.fst <$> (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ [])
        (match r with
          | some (.inr o) => liftComp (postC post st o) (CSpec L)
          | _ => pure false)).run (E', ds) =
      match r with
      | some (.inr o) => (simulateQ lazyRandomPermutationOracles (postC post st o)).run' E'
      | _ => pure false := by
  rcases r with _ | c | o
  · simp
  · simp
  · rw [← StateT.run'_eq]
    exact V5zCore.PlainZkTable.run'_liftComp _ ω _ E' ds

/-- **The game's run** from the start state is the reference run. -/
theorem run_cutG (rev : V5z.StepWT.RevF L) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ω : Fin L.maskDim → K)
    (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) :
    (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ []) (cutG L mid post dg)).run' (E, cs₀ L) =
      cutRef L good D mid post (L.table D ω) dg E := by
  set Dc := cutOracle L good rev D
  set t := L.table D ω
  have h1 := run_driveS Dc ω (coreP L dg) (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut))
    (fun h ↦ ((dg, CPh.commit h) : CDS L)) (fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L))
    (fun h y ↦ cstep_commit L good D t dg h y) (coreP L dg) (qpc L.n) (queryCost_coreP L dg) [] E rfl
  unfold cutG adaptG
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  simp only [adataQ]
  rw [simulateQ_spec_query]
  change Prod.fst <$> (pure ((Dc.step ω (cs₀ L) (.inl dg)).1, (E, (Dc.step ω (cs₀ L) (.inl dg)).2)) >>= _) = _
  rw [pure_bind]
  change Prod.fst <$> ((simulateQ (worldImpl Dc ω fun _ ↦ []) (driveA (qpc L.n) (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L)).1 >>= _)).run (E, (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L)).2)) = _
  rw [simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind]
  unfold cutRef
  refine bind_congr fun p ↦ ?_
  simp only
  rw [simulateQ_bind, StateT.run_bind]
  erw [run_liftComp_worldImpl]
  rw [bind_map_left, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    change Prod.fst <$> (pure ((Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i))).1,
      (E₂, (Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i))).2)) >>= _) = _
    rw [pure_bind]
    by_cases hc : cutD L good D (pubOf L t p.1) i = true
    · have hs : Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i)) =
          (.inr (.inr none), (dg, .cut p.1 (pubOf L t p.1) i)) := by
        simp [Dc, cutOracle, cstep, hc]
      rw [hs, if_pos hc]
      simp [driveA, postC]
    · have hs : Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i)) =
          rstep (openT L p.1 i t) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
            ((dg, CPh.opening p.1 (pubOf L t p.1) i []) : CDS L)
            (fun o ↦ ((dg, CPh.done p.1 (pubOf L t p.1) i [] o) : CDS L)) := by
        simp [Dc, cutOracle, cstep, hc]
        rfl
      rw [hs, if_neg hc]
      have h2 := run_driveG Dc ω (openT L p.1 i t) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
        (fun h ↦ ((dg, CPh.opening p.1 (pubOf L t p.1) i h) : CDS L))
        (fun h o ↦ ((dg, CPh.done p.1 (pubOf L t p.1) i h o) : CDS L))
        (fun h y ↦ cstep_opening L good D t dg p.1 (pubOf L t p.1) i h y) (openT L p.1 i t) (qpo L.n)
        (queryCost_openT L good D p.1 (pubOf L t p.1) i t (by simpa using hc)) [] E₂ rfl
      have e : ((simulateQ lazyFwd (openT L p.1 i t)).run E₂ >>= fun u ↦
          (simulateQ lazyRandomPermutationOracles (post st u.1)).run' u.2) =
          ((fun p ↦ (some (Sum.inr (some p.1) : Commitment ⊕ COut), p.2)) <$>
            (simulateQ lazyFwd (openT L p.1 i t)).run E₂) >>= fun r ↦
            (match r.1 with
              | some (.inr o) => (simulateQ lazyRandomPermutationOracles (postC post st o)).run' r.2
              | _ => pure false) := by
        rw [bind_map_left]
        rfl
      rw [e, ← h2, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
      refine bind_congr fun r ↦ ?_
      rcases r with ⟨_ | c | o, E', ds⟩
      · simp
      · simp
      · simp only
        rw [← StateT.run'_eq]
        exact V5zCore.PlainZkTable.run'_liftComp _ ω _ E' ds

/-! ## The model's side -/

/-- **After the leaf digests, in the model**: the core, `mid` on the commitment, the cut or the opening, `post`. -/
def cutPost {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (t : Table L.n)
    (arr : Array Digest) : OracleComp RandomPermutationOracles Bool :=
  coreM L arr >>= fun a ↦ mid (pubOf L t a) >>= fun e ↦
    match e with
    | .inl b => pure b
    | .inr (st, i) =>
      if cutD L good D (pubOf L t a) i = true then pure false else simulateQ qP (openT L a i t) >>= post st

theorem model_eq_cutRef {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (cutPost L good D mid post t (Array.ofFn dg))).run' E =
      cutRef L good D mid post t dg E := by
  unfold cutRef cutPost coreP
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, ← coreM_eq, V5zCore.PlainZkTable.simulateQ_implR, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    split_ifs with hc
    · simp
    · rw [simulateQ_bind, StateT.run_bind, simulateQ_qP, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [StateT.run'_eq]

/-- **The model's run after the mask**: the leaf digests, then `cutPost`. -/
def cutBody {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ω : Fin L.maskDim → K) :
    OracleComp RandomPermutationOracles Bool :=
  leafDigestsWithHash (keccak256With queryPermutation) (L.n - laneFold + logInvRate)
      (stackWordFast L.n logInvRate (L.table D ω).toArray) >>= cutPost L good D mid post (L.table D ω)

/-- **The model's run, mask by mask, is the real game of `cutTG`.** -/
theorem run_cutBody (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (rev : V5z.StepWT.RevF L) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) :
    (simulateQ lazyRandomPermutationOracles (cutBody L good D mid post ω)).run' E₀ =
      realRun ((cutTG L good rev D mid post).toGame.setup D p) ((cutTG L good rev D mid post).toGame.G p A) E₀
        (cutTG L good rev D mid post).toGame.d₀ ω := by
  have hht : 2 ^ (L.n - laneFold + logInvRate) = nLeaves L := by
    unfold nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have hrow := V5zCore.PlainZkTable.stackWordFast_rowOf L (by omega) D ω
  have hlen' : ∀ i, (rowOf L D ω i).length = 64 := V5zCore.PlainZkTable.length_rowOf L D ω
  set M := (List.finRange (nLeaves L)).mapM (fun i ↦ keccakChain.out <$>
    chainHash (DQ := CDQ L) (DA := CDA) keccakChain (rowOf L D ω i))
  have hLD := V5zCore.PlainZkTable.leafDigests_fwd (DQ := CDQ L) (DA := CDA) _ hht
    (stackWordFast L.n logInvRate (L.table D ω).toArray) (rowOf L D ω) (fun i ↦ hrow i) hlen'
  have hlift := V5zCore.PlainZkTable.liftComp_leafDigests (DQ := CDQ L) (DA := CDA)
    (L.n - laneFold + logInvRate) (stackWordFast L.n logInvRate (L.table D ω).toArray)
  -- the leaves leave the data oracle's state alone
  have hM : ∀ q ∈ support ((simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ []) M).run (E₀, cs₀ L)),
      q.2.2 = cs₀ L := by
    intro q hq
    have : (List.toArray q.1, q.2) ∈ support ((simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ [])
        (List.toArray <$> M)).run (E₀, cs₀ L)) := by
      rw [simulateQ_map, StateT.run_map, support_map]
      exact ⟨q, hq, rfl⟩
    rw [← hLD, ← hlift] at this
    erw [run_liftComp_worldImpl] at this
    rw [support_map] at this
    obtain ⟨q', -, hq'⟩ := this
    exact (congrArg (fun z ↦ z.2.2) hq').symm
  rw [← V5zCore.PlainZkTable.run'_liftComp (cutOracle L good rev D) ω _ E₀ (cs₀ L)]
  unfold cutBody
  rw [liftComp_bind, hlift, hLD, bind_map_left]
  rw [V5zCore.PlainZkTable.mapM_bind_congr_len _ (K' := fun ds ↦ liftComp (cutPost L good D mid post (L.table D ω)
      (Array.ofFn fun j : Fin (nLeaves L) ↦ ds.getD j.val default)) _) _ fun ds hds ↦ by
    rw [← List.toArray_ofFn, V5zCore.PlainZkTable.ofFn_getD ds _ (by simpa using hds)]]
  unfold realRun
  rw [show ((cutTG L good rev D mid post).toGame.setup D p).chain = keccakChain from rfl,
    show ((cutTG L good rev D mid post).toGame.setup D p).row ω = rowOf L D ω from rfl,
    V5zCore.PlainZkTable.leaves_bind]
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
    map_bind, map_bind]
  refine bind_congr_of_forall_mem_support _ fun q hq ↦ ?_
  obtain ⟨ds, E', d⟩ := q
  have hd : d = cs₀ L := hM _ hq
  subst hd
  rw [← StateT.run'_eq, ← StateT.run'_eq, V5zCore.PlainZkTable.run'_liftComp, model_eq_cutRef]
  exact (run_cutG L good D rev mid post ω _ E').symm

/-! ## The cut experiment in the real world -/

/-- **The cut reads the data only** at the masked tables, the masks invisible at the good points. -/
theorem badOne_table (hvis : V5z.StepWT.MasksInvisibleAt L good) (r : Fin L.maskDim → K) (com c : Commitment)
    (claim : Claim) : V5z.StepWT.BadOne L good (L.table D r).toArray com c claim = cutD L good D com (c, claim) := by
  classical
  unfold cutD V5z.StepWT.BadOne V5z.StepWT.BadOpen
  by_cases hg : good claim.point
  · have hv : tableEval (L.table D r).toArray claim.point = tableEval (L.dataOf D).toArray claim.point := by
      rw [show L.table D r = L.dataOf D + L.maskOf r from rfl, V5z.Solve.tableEval_add, hvis _ r hg, add_zero]
    simp only [hv]
  · simp [hg]

/-- **The opening over the model's `π`** is mumbai's prover with the core's levels. -/
theorem openT_qP (a : Lv) (i : CI) (t : Table L.n) :
    simulateQ qP (openT L a i t) = proveClaimWith queryPermutation nonceFuel
      ⟨height L.n, stackWordFast L.n logInvRate t.toArray, a.1.toArray⟩ t.toArray i.1 i.2 := by
  have e := V5z.StepWT.proveClaimWith_hom (V5z.StepWT.simHom qP) V5z.StepWT.callS nonceFuel
    ⟨height L.n, stackWordFast L.n logInvRate t.toArray, a.1.toArray⟩ t.toArray i.1 i.2
  unfold openT V5z.StepWT.openC
  refine e.trans ?_
  congr 1

theorem cutBody_eq {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ω : Fin L.maskDim → K) :
    cutBody L good D mid post ω =
      commitmentWith queryPermutation L.n (L.table D ω).toArray >>= fun tc ↦ mid tc.2 >>= fun e ↦
        match e with
        | .inl b => pure b
        | .inr (st, i) => if cutD L good D tc.2 i = true then pure false
          else proveClaimWith queryPermutation nonceFuel tc.1 (L.table D ω).toArray i.1 i.2 >>= post st := by
  unfold cutBody
  simp only [commitmentWith_eqH, commitmentWithH, commitWithH, LeanVM.Prover.buildTreeWithHash, bind_assoc,
    pure_bind]
  refine bind_congr fun arr ↦ ?_
  simp only [cutPost, coreM, bind_assoc, pure_bind, LeanVM.Prover.levelsM_eq_withHash]
  refine bind_congr fun lv ↦ bind_congr fun z ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, i⟩
  · rfl
  · simp only
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [openT_qP]
      rfl

/-- **The real cut experiment** is the mask, then the model's run `cutBody`, from `E₀`. -/
theorem adaptCut_false_eq (hvis : V5z.StepWT.MasksInvisibleAt L good) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState) :
    V5z.StepWT.adaptCut L false good D mid post E₀ =
      sampP L.maskDim >>= fun ω ↦ (simulateQ lazyRandomPermutationOracles (cutBody L good D mid post ω)).run' E₀ := by
  rw [← V5zCore.PlainZkTable.run'_sampleMask_bind, ← V5z.StepWT.run'_progOracle_nil]
  unfold V5z.StepWT.adaptCut V5z.StepWT.preOne
  congr 1
  simp only [V5z.StepWT.oneCommit, Bool.false_eq_true, ite_false, liftSim, simulateQ_bind, bind_assoc, pure_bind]
  rw [show L.sampleMask = sampleWords L.maskDim from rfl]
  refine bind_congr fun r ↦ ?_
  rw [cutBody_eq]
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (commitmentWith queryPermutation L.n (L.table D r).toArray) =
    commitmentWith simPerm L.n (L.table D r).toArray from
      V5z.StepWT.commitmentWith_hom (V5z.StepWT.simHom progOracle) _ _ _]
  refine bind_congr fun ⟨tree, com⟩ ↦ ?_
  simp only [pure_bind, simulateQ_pure]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · rfl
  · simp only [V5z.StepWT.cutCont, V5z.StepWT.flagOf, badOne_table L good D hvis]
    split_ifs
    · rfl
    · simp only [V5z.StepWT.contOne, simOpen, simulateQ_bind]
      rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel tree (L.table D r).toArray c claim) =
        proveClaimWith simPerm nonceFuel tree (L.table D r).toArray c claim from
          V5z.StepWT.proveClaimWith_hom (V5z.StepWT.simHom progOracle) _ _ _ _ _ _]
      rfl

/-- **`represents` for the cut experiment**: `adaptCut L false` from `E₀` is the real game of `cutTG`, the mask
uniform. -/
theorem adaptCut_false_represents (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hvis : V5z.StepWT.MasksInvisibleAt L good)
    (rev : V5z.StepWT.RevF L) [SampleableType (Fin L.maskDim → K)] {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState) :
    V5z.StepWT.adaptCut L false good D mid post E₀ =ᵈ
      realExp ((cutTG L good rev D mid post).toGame.setup D p) ((cutTG L good rev D mid post).toGame.G p A) E₀
        (cutTG L good rev D mid post).toGame.d₀ ($ᵗ _) := by
  rw [adaptCut_false_eq L good D hvis mid post E₀]
  unfold realExp
  simp only [run_cutBody L good D hn6 hn rev mid post p A E₀]
  exact EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun r ↦ EvalDistEq.refl _

end Run

end

end V5z.CutGame

/-- info: 'V5z.CutGame.adaptCut_false_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutGame.adaptCut_false_represents
