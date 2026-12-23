-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): the cut game's view for its frozen game's history sets (`CutHist`), the
-- commitment's classes counted as `FlagStep`'s (`card_fiber_block`), the opening's by (V5) (`GoodV`,
-- `PrefixHist.card_class_firstBlock`).
import ZK5End.CutHist
import ZK5End.CutGoodV
import ZK5End.FlagStep

/-!
# The cut game's view (`cutView`)

The classes of the cut game's states (`κc`): nothing before the commitment; its out-of-domain answer at the
commitment and at a cut; the answer and the opening's moves (`clsV`) during and after the opening. The masks that
reach a state of the opening (`reachC`) are those whose moves end as the state's. A state is **good** (`goodC`) if
every unrevealed leaf's first block is `pE = 2^-896`-unpredictable on every reachable class. The **bad steps**
(`badC`): a step from a reachable mask to a state that is not good, or an opening step after which the opened rows
are not shown (`RowsAt` fails).

The commitment's states are always good (`goodC_of_fib`: the class is a fibre of an affine map onto `E`, so the
first block takes each value on at most `|E| / |K|^17` of it). The opening's states are good where `GoodVD` holds
(`goodC_opening`, `goodC_done`).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (rstep advance head nLeaves rowOf TGame pBlock)
open V5z.FlagStep (Lv coreP pubOf pE)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutGame

noncomputable section

variable (L : V5zCore.Layout) (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K)

/-- The class values. -/
abbrev CV : Type := E × List (KeccakState ⊕ Option Compile.Proof)

/-- **The classes of the cut game's states.** -/
def κc (s : CDS L) (ω : Fin L.maskDim → K) : CV :=
  match s.2 with
  | .asked a _ => (tableEval (L.table D ω).toArray a.2, [])
  | .cut a _ _ => (tableEval (L.table D ω).toArray a.2, [])
  | .opening a _ i h => V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω)
  | .done a _ i h _ => V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω)
  | _ => (0, [])

/-- The opening's move of the mask `ω` after the answers `h`. -/
def nxC (a : Lv) (i : CI) (h : List KeccakState) (ω : Fin L.maskDim → K) : KeccakState ⊕ Option Compile.Proof :=
  V5z.StepWT.nxtT L (mkW L a) i.1 i.2 (L.table D ω).toArray h

/-- **The masks that reach a state**: during the opening, those whose next move is a call; after it, those whose
opening output the state's proof. -/
def reachC (s : CDS L) (ω : Fin L.maskDim → K) : Prop :=
  match s.2 with
  | .opening a _ i h => ∃ x, nxC L D a i h ω = .inl x
  | .done a _ i h o => nxC L D a i h ω = .inr o
  | _ => True

variable [SampleableType (Fin L.maskDim → K)]

/-- The uniform mask's weights. -/
abbrev μU (ω : Fin L.maskDim → K) : ℝ≥0∞ := Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω]

/-- **A good state**: every unrevealed leaf's first block `pE`-unpredictable on every reachable class. -/
def goodC (s : CDS L) : Prop :=
  ∀ i ∉ crev L rev s, ∀ ω₀, reachC L D s ω₀ → ∀ x : KeccakState,
    (letI := Classical.decEq CV; letI := Classical.decEq KeccakState
     ∑ ω with κc L D s ω = κc L D s ω₀ ∧ keccakChain.start (rowOf L D ω i) = x, μU L ω) ≤
      pE * (letI := Classical.decEq CV; ∑ ω with κc L D s ω = κc L D s ω₀, μU L ω)

/-- **The opened rows not shown** after an opening step. -/
def rowsBad (s : CDS L) (d : CDQ L) : Prop :=
  match s.2, d with
  | .opening a _ i h, .inr (.inl y) => ¬ V5z.StepWT.RowsAt L rev (mkW L a) i.1 i.2 (h ++ [y])
  | .asked a com, .inr (.inr i) => cutD L good D com i = false ∧ ¬ V5z.StepWT.RowsAt L rev (mkW L a) i.1 i.2 []
  | _, _ => False

/-- **The bad steps**: the opened rows not shown, or a reachable mask's step to a state that is not good. -/
def badC (s : CDS L) (d : CDQ L) : Prop :=
  rowsBad L good rev D s d ∨ ∃ ω, reachC L D s ω ∧ ¬ goodC L rev D (cstep L good D (L.table D ω) s d).2

/-! ## The commitment's states are good -/

/-- **A class that is a fibre of an affine map onto `E`** is good: the masks move every first block freely
(`hsurj`). -/
theorem goodC_of_fib
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (s : CDS L) (f : (Fin L.maskDim → K) → E) (hf : ∀ ω ω' δ, f ω = f ω' → f (ω + δ) = f (ω' + δ))
    (hκ : ∀ ω, κc L D s ω = (f ω, [])) : goodC L rev D s := by
  intro i _ ω₀ _ x
  classical
  have h := V5z.FlagStep.sum_start_le L hsurj D f hf i ω₀ x
  simp only [hκ, Prod.mk.injEq, and_true]
  convert h using 3
  all_goals first | (ext ω; simp) | rfl

theorem tableEval_fib (z : List E) (ω ω' δ : Fin L.maskDim → K)
    (h : tableEval (L.table D ω).toArray z = tableEval (L.table D ω').toArray z) :
    tableEval (L.table D (ω + δ)).toArray z = tableEval (L.table D (ω' + δ)).toArray z := by
  rw [V5zCore.PlainZkTable.table_add_mask, V5zCore.PlainZkTable.table_add_mask, V5z.Solve.tableEval_add,
    V5z.Solve.tableEval_add, h]

variable (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
include hsurj

theorem goodC_idle (dg : Fin (nLeaves L) → Digest) : goodC L rev D (dg, .idle) :=
  goodC_of_fib L rev D hsurj _ (fun _ ↦ 0) (fun _ _ _ _ ↦ rfl) fun _ ↦ rfl

theorem goodC_commit (dg : Fin (nLeaves L) → Digest) (h : List KeccakState) : goodC L rev D (dg, .commit h) :=
  goodC_of_fib L rev D hsurj _ (fun _ ↦ 0) (fun _ _ _ _ ↦ rfl) fun _ ↦ rfl

theorem goodC_asked (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) :
    goodC L rev D (dg, .asked a com) :=
  goodC_of_fib L rev D hsurj _ (fun ω ↦ tableEval (L.table D ω).toArray a.2)
    (fun ω ω' δ h ↦ tableEval_fib L D a.2 ω ω' δ h) fun _ ↦ rfl

theorem goodC_cut (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI) :
    goodC L rev D (dg, .cut a com i) :=
  goodC_of_fib L rev D hsurj _ (fun ω ↦ tableEval (L.table D ω).toArray a.2)
    (fun ω ω' δ h ↦ tableEval_fib L D a.2 ω ω' δ h) fun _ ↦ rfl

omit hsurj

/-! ## The opening's states are good where `GoodVD` holds -/

/-- **A reachable class of the opening** with (V5) coins refining it is `pBlock`-unpredictable, so good. -/
theorem sum_cls_le (a : Lv) (i : CI) (h : List KeccakState) (j : Fin (nLeaves L)) (ω₀ : Fin L.maskDim → K)
    (hg : ∃ (q : Fin L.dv → E) (m nq : ℕ) (cs : OpenCoins L.n m nq), L.BlockFree cs q j.val ∧
      ∀ t t' : Table L.n, view cs (L.point q) t = view cs (L.point q) t' →
        (V5z.StepWT.clsV L (mkW L a) i.1 i.2 h t = V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀) ↔
          V5z.StepWT.clsV L (mkW L a) i.1 i.2 h t' = V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀)))
    (x : KeccakState) :
    (letI := Classical.decEq CV; letI := Classical.decEq KeccakState
     ∑ ω with V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω) =
        V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀) ∧ keccakChain.start (rowOf L D ω j) = x, μU L ω) ≤
      pE * (letI := Classical.decEq CV;
        ∑ ω with V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω) =
          V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀), μU L ω) := by
  classical
  obtain ⟨q, m, nq, cs, hB, hf⟩ := hg
  set c₀ := V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀)
  have h1 := V5zCore.PlainZkTable.sum_class_start_le cs q j hB D
    (fun t ↦ decide (V5z.StepWT.clsV L (mkW L a) i.1 i.2 h t = c₀))
    (fun t t' he ↦ by simp only [decide_eq_decide]; exact hf t t' he) ω₀ x
  have e : ∀ ω, (decide (V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω) = c₀) =
      decide (V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω₀) = c₀)) ↔
        V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω) = c₀ := by
    intro ω
    simp [c₀]
  simp only [e] at h1
  have hp : pBlock ≤ pE := by
    unfold pE
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast Fintype.card_pos)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp zero_le)
  convert h1 using 3
  all_goals first | (ext ω; simp) | rfl

theorem goodC_opening (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI) (h : List KeccakState)
    (hg : V5z.StepWT.GoodVD L rev D (mkW L a) i.1 i.2 h) : goodC L rev D (dg, .opening a com i h) := by
  intro j _ ω₀ hr x
  obtain ⟨x', hx'⟩ := hr
  have hj : j ∉ V5z.StepWT.revAt L rev (mkW L a) i.1 i.2
      (V5z.StepWT.nxtT L (mkW L a) i.1 i.2 (L.table D ω₀).toArray h) := by
    change j ∉ V5z.StepWT.revAt L rev (mkW L a) i.1 i.2 (nxC L D a i h ω₀)
    rw [hx']
    exact Finset.notMem_empty j
  exact sum_cls_le L D a i h j ω₀ (hg ω₀ j hj) x

theorem goodC_done (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI) (h : List KeccakState)
    (o : Option Compile.Proof) (hg : V5z.StepWT.GoodVD L rev D (mkW L a) i.1 i.2 h) :
    goodC L rev D (dg, .done a com i h o) := by
  intro j hj ω₀ hr x
  have hj' : j ∉ V5z.StepWT.revAt L rev (mkW L a) i.1 i.2
      (V5z.StepWT.nxtT L (mkW L a) i.1 i.2 (L.table D ω₀).toArray h) := by
    change j ∉ V5z.StepWT.revAt L rev (mkW L a) i.1 i.2 (nxC L D a i h ω₀)
    change nxC L D a i h ω₀ = .inr o at hr
    rw [hr]
    exact hj
  exact sum_cls_le L D a i h j ω₀ (hg ω₀ j hj') x

/-! ## The step's shape -/

theorem rstep_congr {β R DS : Type} (c c' : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → R) (run : DS)
    (stop : β → DS) (hc : head c = head c') : rstep c g run stop = rstep c' g run stop := by
  unfold rstep
  rw [hc]

/-- An opening step's state, whatever the move. -/
abbrev oStep (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) : CDA × CDS L :=
  rstep (advance (openT L a i t) h) (fun o ↦ (.inr (some o) : Commitment ⊕ COut))
    ((dg, .opening a com i h) : CDS L) fun o ↦ (dg, .done a com i h o)

theorem κc_oStep (ω ω' : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) :
    κc L D (oStep L (L.table D ω) dg a com i h).2 ω' = V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω') := by
  unfold oStep rstep
  split <;> rfl

theorem reach_oStep (ω : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) : reachC L D (oStep L (L.table D ω) dg a com i h).2 ω := by
  unfold oStep rstep
  rcases hh : head (advance (openT L a i (L.table D ω)) h) with x | o
  · exact ⟨x, hh⟩
  · exact hh

/-- The opening's move is the last of its class. -/
theorem nxC_of_cls (a : Lv) (i : CI) (h : List KeccakState) (ω ω' : Fin L.maskDim → K)
    (he : V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω') = V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω)) :
    nxC L D a i h ω' = nxC L D a i h ω := by
  have := congrArg (fun v : CV ↦ v.2.getLast?) he
  simp only [V5z.StepWT.clsV, V5z.StepWT.clsO, V5z.StepWT.getLast?_movesAlong, Option.some.injEq] at this
  exact this

theorem oStep_congr (ω ω' : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) (he : nxC L D a i h ω' = nxC L D a i h ω) :
    oStep L (L.table D ω') dg a com i h = oStep L (L.table D ω) dg a com i h :=
  rstep_congr _ _ _ _ _ he

theorem cstep_start (t : Table L.n) (dg₀ dg : Fin (nLeaves L) → Digest) :
    cstep L good D t (dg₀, .idle) (.inl dg) =
      rstep (coreP L dg) (fun a ↦ (.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, .commit []) : CDS L)
        (fun a ↦ (dg, .asked a (pubOf L t a))) := rfl

theorem cstep_asked (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI) :
    cstep L good D t (dg, .asked a com) (.inr (.inr i)) =
      if cutD L good D com i = true then (.inr (.inr none), (dg, .cut a com i)) else oStep L t dg a com i [] := rfl

theorem cstep_opening' (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (a : Lv) (com : Commitment) (i : CI)
    (h : List KeccakState) (y : KeccakState) :
    cstep L good D t (dg, .opening a com i h) (.inr (.inl y)) = oStep L t dg a com i (h ++ [y]) := rfl

/-! ## The view's fields -/

theorem reach_step (ω : Fin L.maskDim → K) (s : CDS L) (d : CDQ L) (hr : reachC L D s ω) :
    reachC L D (cstep L good D (L.table D ω) s d).2 ω := by
  rcases s with ⟨dg, _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩⟩ <;>
    rcases d with dg' | y | i'
  · rw [cstep_start]
    unfold rstep
    split <;> trivial
  · exact hr
  · exact hr
  · exact hr
  · rw [cstep_commit]
    unfold rstep
    split <;> trivial
  · exact hr
  · exact hr
  · exact hr
  · rw [cstep_asked]
    split_ifs
    · trivial
    · exact reach_oStep L D ω dg a com i' []
  · exact hr
  · exact hr
  · exact hr
  · exact hr
  · rw [cstep_opening']
    exact reach_oStep L D ω dg a com i (h ++ [y])
  · exact hr
  · exact hr
  · exact hr
  · exact hr

theorem reach_κ (s : CDS L) (ω ω' : Fin L.maskDim → K) (he : κc L D s ω' = κc L D s ω) (hr : reachC L D s ω) :
    reachC L D s ω' := by
  rcases s with ⟨dg, _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · change ∃ x, nxC L D a i h ω' = .inl x
    rw [nxC_of_cls L D a i h ω ω' he]
    exact hr
  · change nxC L D a i h ω' = .inr o
    rw [nxC_of_cls L D a i h ω ω' he]
    exact hr

theorem cong (ω ω' : Fin L.maskDim → K) (s : CDS L) (d : CDQ L)
    (he : κc L D (cstep L good D (L.table D ω) s d).2 ω' = κc L D (cstep L good D (L.table D ω) s d).2 ω) :
    κc L D s ω' = κc L D s ω ∧ cstep L good D (L.table D ω') s d = cstep L good D (L.table D ω) s d := by
  rcases s with ⟨dg, _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩⟩ <;>
    rcases d with dg' | y | i'
  rotate_left
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  rotate_left
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  rotate_left
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  rotate_left
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · exact ⟨he, rfl⟩
  · rw [cstep_start] at he
    rw [cstep_start, cstep_start]
    refine ⟨rfl, ?_⟩
    unfold rstep at he ⊢
    rcases hh : head (coreP L dg') with x | a
    · rfl
    · rw [hh] at he
      have he' : tableEval (L.table D ω').toArray a.2 = tableEval (L.table D ω).toArray a.2 :=
        congrArg Prod.fst he
      simp only [pubOf, he']
  · rw [cstep_commit] at he
    rw [cstep_commit, cstep_commit]
    refine ⟨rfl, ?_⟩
    unfold rstep at he ⊢
    rcases hh : head (advance (coreP L dg) (h ++ [y])) with x | a
    · rfl
    · rw [hh] at he
      have he' : tableEval (L.table D ω').toArray a.2 = tableEval (L.table D ω).toArray a.2 :=
        congrArg Prod.fst he
      simp only [pubOf, he']
  · rw [cstep_asked] at he
    rw [cstep_asked, cstep_asked]
    split_ifs at he ⊢ with hc
    · exact ⟨he, rfl⟩
    · rw [κc_oStep, κc_oStep] at he
      refine ⟨congrArg (fun v : CV ↦ (v.1, ([] : List (KeccakState ⊕ Option Compile.Proof)))) he, ?_⟩
      exact oStep_congr L D ω ω' dg a com i' [] (nxC_of_cls L D a i' [] ω ω' he)
  · rw [cstep_opening'] at he
    rw [cstep_opening', cstep_opening']
    rw [κc_oStep, κc_oStep] at he
    refine ⟨?_, oStep_congr L D ω ω' dg a com i (h ++ [y]) (nxC_of_cls L D a i (h ++ [y]) ω ω' he)⟩
    change V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω') = V5z.StepWT.clsV L (mkW L a) i.1 i.2 h (L.table D ω)
    simp only [V5z.StepWT.clsV, V5z.StepWT.clsO, V5z.StepWT.movesAlong_concat, Prod.mk.injEq] at he ⊢
    exact ⟨he.1, (List.append_inj' he.2 (by simp only [List.length_singleton])).1⟩

theorem rows_oStep (hn : L.n ≤ 64) (ω ω' : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (a : Lv)
    (com : Commitment) (i : CI) (h : List KeccakState) (hR : V5z.StepWT.RowsAt L rev (mkW L a) i.1 i.2 h)
    (he : oStep L (L.table D ω') dg a com i h = oStep L (L.table D ω) dg a com i h) :
    ∀ j ∈ crev L rev (oStep L (L.table D ω) dg a com i h).2, rowOf L D ω' j = rowOf L D ω j := by
  intro j hj
  unfold oStep rstep at he hj
  rcases hh : head (advance (openT L a i (L.table D ω)) h) with x | o
  · rw [hh] at hj
    exact absurd hj (Finset.notMem_empty j)
  · rw [hh] at hj he
    rcases hh' : head (advance (openT L a i (L.table D ω')) h) with x' | o'
    · rw [hh'] at he
      exact absurd (congrArg Prod.fst he) (by simp)
    · rw [hh'] at he
      have ho : o' = o := by
        have := congrArg Prod.fst he
        simpa using this
      subst ho
      have hmem : j.val ∈ revList L (rev (mkW L a).levels.toArray (i.1, i.2) o') :=
        List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true hj⟩, rfl⟩
      have := hR o' D D ω ω' hh hh' j.val hmem
      rw [← V5zCore.PlainZkTable.stackWordFast_rowOf L hn D ω j, ← V5zCore.PlainZkTable.stackWordFast_rowOf L hn D ω' j,
        this]

theorem rows (hn : L.n ≤ 64) (ω ω' : Fin L.maskDim → K) (s : CDS L) (d : CDQ L) (hb : ¬ badC L good rev D s d)
    (he : cstep L good D (L.table D ω') s d = cstep L good D (L.table D ω) s d) :
    ∀ j ∈ crev L rev (cstep L good D (L.table D ω) s d).2, j ∉ crev L rev s → rowOf L D ω' j = rowOf L D ω j := by
  have hrb : ¬ rowsBad L good rev D s d := fun h ↦ hb (Or.inl h)
  rcases s with ⟨dg, _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩⟩ <;>
    rcases d with dg' | y | i'
  rotate_left
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  rotate_left
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  rotate_left
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  rotate_left
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · exact fun j hj hj' ↦ absurd hj hj'
  · intro j hj _
    rw [cstep_start] at hj
    unfold rstep at hj
    split at hj <;> exact absurd hj (Finset.notMem_empty j)
  · intro j hj _
    rw [cstep_commit] at hj
    unfold rstep at hj
    split at hj <;> exact absurd hj (Finset.notMem_empty j)
  · intro j hj _
    rw [cstep_asked] at hj he
    rw [cstep_asked] at he
    split_ifs at hj he with hc
    · exact absurd hj (Finset.notMem_empty j)
    · have hR : V5z.StepWT.RowsAt L rev (mkW L a) i'.1 i'.2 [] := by
        by_contra hR
        exact hrb ⟨by simpa using hc, hR⟩
      exact rows_oStep L rev D hn ω ω' dg a com i' [] hR he j hj
  · intro j hj _
    rw [cstep_opening'] at hj he
    rw [cstep_opening'] at he
    have hR : V5z.StepWT.RowsAt L rev (mkW L a) i.1 i.2 (h ++ [y]) := by
      by_contra hR
      exact hrb hR
    exact rows_oStep L rev D hn ω ω' dg a com i (h ++ [y]) hR he j hj

theorem mono (ω : Fin L.maskDim → K) (s : CDS L) (d : CDQ L) :
    crev L rev s ⊆ crev L rev (cstep L good D (L.table D ω) s d).2 := by
  rcases s with ⟨dg, _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩⟩
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · rcases d with dg' | y | i' <;> exact le_rfl

/-- **The cut game's view**, for its frozen game's history sets at `pE`. -/
def cutView (hn : L.n ≤ 64)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (p : Fin L.dv → E) :
    V5z.CutHist.FreezeView (cutTG L good rev D mid post) p D (μU L) pE where
  V := CV
  κ := κc L D
  Reach := reachC L D
  good := goodC L rev D
  bad := badC L good rev D
  good₀ := goodC_idle L rev D hsurj _
  reach₀ := fun _ ↦ True.intro
  revealed₀ := rfl
  good_step := fun ω ds d _ hr hb ↦ by
    by_contra hg
    exact hb (Or.inr ⟨ω, hr, hg⟩)
  reach_step := fun ω ds d hr ↦ reach_step L good D ω ds d hr
  reach_κ := fun ds ω ω' he hr ↦ reach_κ L D ds ω ω' he hr
  cong := fun ω ω' ds d he ↦ cong L good D ω ω' ds d he
  rows := fun ω ω' ds d hb he ↦ rows L good rev D hn ω ω' ds d hb he
  mono := fun ω ds d ↦ mono L good rev D ω ds d
  unpred := fun _ hg ↦ hg

/-- **The cut game's frozen game has WP-H's history sets at `pE = 2^-896`.** -/
theorem histAt_cut (hn : L.n ≤ 64)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (p : Fin L.dv → E) :
    ((cutTG L good rev D mid post).freeze fun _ ↦ badC L good rev D).toGame.HistAt
      ($ᵗ (Fin L.maskDim → K)) pE D p :=
  (cutView L good rev D hn hsurj mid post p).histAt rfl

end

end V5z.CutGame

/-- info: 'V5z.CutGame.histAt_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutGame.histAt_cut
