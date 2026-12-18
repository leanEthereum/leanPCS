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

end Run

end

end V5z.CutGame
