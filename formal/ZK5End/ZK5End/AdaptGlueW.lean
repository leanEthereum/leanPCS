-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `AdaptiveSimW2` from the single-table statement `AdaptOne` at
-- `W`'s layout. `T`'s programmed leaves are kept private (`PlainZkTable.Emulate`).
import ZK5End.AdaptOne
import ZK5End.StepWTAxioms
import ZK5End.StepReveal
import ZK5End.StepWTCost
import ZK5End.StepWTEnd

/-!
# `StepW`'s single-table statement from `AdaptOne wLayout`

In `W`'s step (`T` simulated first) the run around `W` is: the prefix (`pre₀`, the mask, `pre₁`), `W` committed,
`mid₁`, `T` committed (simulated: a model computation, `tCommitM`), `mid₂`, `W` opened, `post₁`, `T` opened
(simulated: a fake table, the honest prover, then **its opened leaves programmed**, `revOpen`), `post₂`. The part
after `T`'s opening is not a computation of the model: it programs edges. It is replaced by one that keeps `T`'s edges private
(`emulate`), within the emulation's error (`Emulate.close_prog_emulate`, `close_emulate_prog`), charged at the
outcome where `T`'s edges are programmed (`emuErr`).

* **`within_tl`**: programming the edges of an outcome against keeping them private, `Within` the expected
  `emuErr`.
* **`within_bind`**: `Within` mixed over a common prefix.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (CloseF StateIndep)
open V5zCore.PlainZkTable.Emulate (PE emulate NoConf δ close_prog_emulate close_emulate_prog)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### Generic: `Within` mixed, and from closeness -/

/-- **`Within` over a common prefix**, the errors averaged. -/
theorem within_bind {γ : Type} (M : ProbComp γ) {A B : γ → ProbComp Bool} (f : γ → ℝ≥0∞)
    (h : ∀ x ∈ support M, Within (A x) (B x) (f x)) :
    Within (M >>= A) (M >>= B) (∑' x, Pr{let y ← M}[y = x] * f x) := by
  constructor
  · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ support M
    · rw [← mul_add]
      gcongr
      exact (h x hx).1
    · simp [prEvent_eq_zero_of_not_mem_support M hx]
  · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ support M
    · rw [← mul_add]
      gcongr
      exact (h x hx).2
    · simp [prEvent_eq_zero_of_not_mem_support M hx]

theorem within_of_closeF {A B : ProbComp Bool} {ε : ℝ≥0∞} (h₁ : CloseF A B ε) (h₂ : CloseF B A ε) :
    Within A B ε :=
  ⟨h₁.prEvent_le _, h₂.prEvent_le _⟩

theorem within_congr {A A' B B' : ProbComp Bool} {ε : ℝ≥0∞} (h : Within A B ε) (hA : A =ᵈ A') (hB : B =ᵈ B') :
    Within A' B' ε := by
  refine ⟨?_, ?_⟩
  · rw [← hA.prEvent_eq, ← hB.prEvent_eq]
    exact h.1
  · rw [← hA.prEvent_eq, ← hB.prEvent_eq]
    exact h.2

/-! ### Programming against keeping private -/

section Emu

variable {β : Type} (V : β → PE) (tl : β → OracleComp RandomPermutationOracles Bool)

/-- **The programmed continuation**: an outcome's edges programmed in front, then its tail. -/
def progK : Bool ⊕ β → StateT SimState ProbComp Bool
  | .inl b => pure b
  | .inr x => do
    modify fun s : SimState ↦ (s.1, V x ++ s.2)
    liftSim (tl x)

/-- **The private continuation**: the tail with the outcome's edges kept private. -/
def emuK : Bool ⊕ β → StateT SimState ProbComp Bool
  | .inl b => pure b
  | .inr x => liftSim (simulateQ (emulate (V x)) (tl x))

/-- **The emulation's error at an outcome**: `2 Qt δ` if the outcome is `ok` (its tail of at most `Qt` calls), its
edges do not conflict with the state's and all fits below `Lmax`, else `1`. -/
def emuErr (ok : β → Prop) (Qt Lmax : ℕ) : (Bool ⊕ β) × SimState → ℝ≥0∞
  | (.inl _, _) => 0
  | (.inr x, s) => by
    classical
    exact if ok x ∧ NoConf (V x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax then
      2 * Qt * δ (V x) Lmax else 1

variable {V tl}

theorem run'_progK (x : β) (s : SimState) :
    (progK V tl (.inr x)).run' s =
      (fun z ↦ z.1) <$> ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ V5zCore.PlainZkTable.Emulate.progImpl (tl x)).run (s.1, V x ++ s.2)) := by
  rw [Functor.map_map, progImpl_eq]
  simp [progK, liftSim, StateT.run'_eq, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run_bind]
  rfl

theorem run'_emuK (x : β) (s : SimState) :
    (emuK V tl (.inr x)).run' s =
      (fun z ↦ z.1) <$> ((fun z ↦ (z.1, z.2.1)) <$>
        (simulateQ V5zCore.PlainZkTable.Emulate.progImpl (simulateQ (emulate (V x)) (tl x))).run (s.1, s.2)) := by
  rw [Functor.map_map, progImpl_eq]
  simp [emuK, liftSim, StateT.run'_eq]

theorem close_K {ok : β → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQ : ∀ x, ok x → QueryCostAtMost (tl x) permutationCallCost Qt) (z : (Bool ⊕ β) × SimState) :
    CloseF ((progK V tl z.1).run' z.2) ((emuK V tl z.1).run' z.2) (emuErr V ok Qt Lmax z) ∧
      CloseF ((emuK V tl z.1).run' z.2) ((progK V tl z.1).run' z.2) (emuErr V ok Qt Lmax z) := by
  rcases z with ⟨b | x, s⟩
  · exact ⟨(CloseF.refl _).mono bot_le, (CloseF.refl _).mono bot_le⟩
  · simp only [emuErr]
    split_ifs with h
    · obtain ⟨hok, hNC, hlen⟩ := h
      rw [run'_progK, run'_emuK]
      refine ⟨?_, ?_⟩
      · refine (MerkleHide.CloseF.map (close_prog_emulate (V x) s.2 hL (tl x) (hQ x hok) s.1 hNC hlen) _).mono ?_
        calc (Qt : ℝ≥0∞) * δ (V x) Lmax = 1 * Qt * δ (V x) Lmax := by ring
          _ ≤ 2 * Qt * δ (V x) Lmax := by gcongr; norm_num
      · exact MerkleHide.CloseF.map (close_emulate_prog (V x) s.2 hL (tl x) (hQ x hok) s.1 hNC hlen) _
    · exact ⟨CloseF.of_one_le le_rfl, CloseF.of_one_le le_rfl⟩

/-- **Programming the edges of an outcome is within the expected `emuErr` of keeping them private.** -/
theorem within_tl {ok : β → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQ : ∀ x, ok x → QueryCostAtMost (tl x) permutationCallCost Qt) (X : StateT SimState ProbComp (Bool ⊕ β))
    (s : SimState) :
    Within ((X >>= progK V tl).run' s) ((X >>= emuK V tl).run' s)
      (∑' z, Pr{let y ← X.run s}[y = z] * emuErr V ok Qt Lmax z) := by
  have e : ∀ k : Bool ⊕ β → StateT SimState ProbComp Bool,
      (X >>= k).run' s = X.run s >>= fun z ↦ (k z.1).run' z.2 := by
    intro k
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [e, e]
  exact within_of_closeF (CloseF.bind_left _ _ fun z ↦ (close_K hL hQ z).1)
    (CloseF.bind_left _ _ fun z ↦ (close_K hL hQ z).2)

end Emu

/-! ### `W`'s environment: `T` committed and opened around it -/

/-- `T`'s simulated handle's data: its chain answers, levels, out-of-domain point. -/
abbrev TH : Type := Array (Array KeccakState) × List (Array Digest) × List E

/-- `T`'s simulated handle. -/
def thd (h : TH) : Hd5 := .sim tLayout.n h.1 h.2.1 h.2.2

/-- **`T`'s simulated commitment, a model computation**: `simCommit` with the table's own answer. -/
def tCommitM (tt : Array K) : OracleComp RandomPermutationOracles (TH × Commitment) := do
  let ys ← sampleYs (2 ^ height tLayout.n)
  let digests : Array Digest := ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)
  let levels ← levelsM queryPermutation (height tLayout.n) digests
  let root : Digest := (levels.toArray.getD (height tLayout.n) #[]).getD 0 default
  let z ← oodPointWith queryPermutation tLayout.n root
  return ((ys, levels, z), ⟨root, tableEval tt z⟩)

attribute [irreducible] tCommitM

theorem oneCommit_T (tt : Array K) :
    oneCommit tLayout true tt = (fun p : TH × Commitment ↦ (thd p.1, p.2)) <$> liftSim (tCommitM tt) := by
  unfold oneCommit simCommit tCommitM
  simp only [ite_true, liftSim, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  refine bind_congr fun ys ↦ ?_
  rw [show simulateQ progOracle (levelsM queryPermutation (height tLayout.n)
      (ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default))) =
    levelsM simPerm (height tLayout.n) (ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default))
    from levelsM_hom (simHom progOracle) queryPermutation _ _]
  refine bind_congr fun levels ↦ ?_
  rw [show simulateQ progOracle (oodPointWith queryPermutation tLayout.n
      ((levels.toArray.getD (height tLayout.n) #[]).getD 0 default)) =
    oodPointWith simPerm tLayout.n ((levels.toArray.getD (height tLayout.n) #[]).getD 0 default)
    from oodPointWith_hom (simHom progOracle) queryPermutation _ _]
  refine bind_congr fun z ↦ ?_
  simp only [pure_bind]
  rfl

theorem layoutOf_TW : layoutOf tLayout.n = tLayout := by
  simp [layoutOf, V5zCore.wLayout_n, V5zCore.tLayout_n]

/-- **`T`'s programmed edges**: every leaf's chain of the table onto the chain answers. -/
def VT (table : Array K) (ys : Array (Array KeccakState)) : PE :=
  (List.range (2 ^ height tLayout.n)).flatMap fun i ↦
    MerkleHide.KeccakLeaf.keccakChain.edges (stackWordFast tLayout.n logInvRate table i) (ysAt ys i)

/-- `T`'s opening's outcome before its leaves are programmed: its handle's data, the environment's state, the
commitment, the claim, the table, the proof. -/
abbrev TIn (σ₄ : Type) : Type := TH × σ₄ × Commitment × Claim × Array K × Option Compile.Proof

variable {σ₁ σ₂ σ₃ σ₄ : Type}

/-- **The edges `T`'s opening programs**: the chains of the leaves its proof opens (`revOpen` against the committed
levels), in increasing order, of the table onto the chain answers (`simOpen`'s `programOpened`). -/
def vOf (x : TIn σ₄) : PE :=
  (revList tLayout (revOpen tLayout x.1.2.1.toArray (x.2.2.1, x.2.2.2.1) x.2.2.2.2.2)).flatMap fun i ↦
    MerkleHide.KeccakLeaf.keccakChain.edges (stackWordFast tLayout.n logInvRate x.2.2.2.2.1 i) (ysAt x.1.1 i)

/-- **What follows `T`'s leaves**: `post₂` on the proof. -/
def tTail (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (x : TIn σ₄) :
    OracleComp RandomPermutationOracles Bool :=
  post₂ x.2.1 x.2.2.2.2.2

/-- **`W`'s `mid`**: `mid₁`, `T` committed (simulated), `mid₂`. -/
def midE (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) (c : Commitment) : OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim)) := do
  let e₁ ← mid₁ st₁ c
  match e₁ with
  | .inl b => pure (.inl b)
  | .inr (st₂, tt) => do
    let p ← tCommitM tt
    let e₂ ← mid₂ st₂ p.2
    match e₂ with
    | .inl b => pure (.inl b)
    | .inr (st₃, cW, clW) => pure (.inr ((st₃, p.1), cW, clW))

/-- **`W`'s `post`, `T`'s leaves kept private**: `post₁`, `T`'s fake table, its opening, `post₂` under `emulate`. -/
def postE (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (q : σ₃ × TH)
    (o : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool := do
  let e₃ ← post₁ q.1 o
  match e₃ with
  | .inl b => pure b
  | .inr (st₄, cT, clT) => do
    let table ← fakeTable tLayout clT q.2.2.2 cT.ood
    let oT ← proveClaimWith queryPermutation nonceFuel
      ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT
    simulateQ (emulate (vOf (q.2, st₄, cT, clT, table, oT))) (tTail post₂ (q.2, st₄, cT, clT, table, oT))

/-- **`W`'s `post`, run to `T`'s proof** (before its leaves). -/
def postPre (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (q : σ₃ × TH) (o : Option Compile.Proof) : StateT SimState ProbComp (Bool ⊕ TIn σ₄) := do
  let e₃ ← liftSim (post₁ q.1 o)
  match e₃ with
  | .inl b => pure (.inl b)
  | .inr (st₄, cT, clT) => do
    let table ← liftSim (fakeTable tLayout clT q.2.2.2 cT.ood)
    let oT ← liftSim (proveClaimWith queryPermutation nonceFuel
      ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT)
    pure (.inr (q.2, st₄, cT, clT, table, oT))

/-- **`W`'s `post` as the hybrid runs it**: `post₁`, `T` opened by the plain simulator (its opened leaves programmed
after the proof), `post₂`. -/
def postProg (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (q : σ₃ × TH)
    (o : Option Compile.Proof) : StateT SimState ProbComp Bool := do
  let e₃ ← liftSim (post₁ q.1 o)
  match e₃ with
  | .inl b => pure b
  | .inr (st₄, cT, clT) => do
    let oT ← simOpen (thd q.2) cT clT
    liftSim (post₂ st₄ oT)

variable (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
  (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

theorem liftSim_postE (q : σ₃ × TH) (o : Option Compile.Proof) :
    liftSim (postE post₁ post₂ q o) = postPre post₁ q o >>= emuK vOf (tTail post₂) := by
  unfold postE postPre
  simp only [liftSim, simulateQ_bind, bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · simp [emuK]
  · simp only [simulateQ_bind, bind_assoc, pure_bind]
    rfl

theorem postProg_eq (q : σ₃ × TH) (o : Option Compile.Proof) :
    postProg post₁ post₂ q o = postPre post₁ q o >>= progK vOf (tTail post₂) := by
  unfold postProg postPre
  simp only [bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · simp [progK]
  · simp only [bind_assoc, pure_bind, thd, simOpen]
    rw [layoutOf_TW]
    refine bind_congr fun table ↦ ?_
    simp only [liftSim, bind_assoc, pure_bind]
    rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel
        ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT) =
      proveClaimWith simPerm nonceFuel
        ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT
      from proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]
    refine bind_congr fun oT ↦ ?_
    simp only [progK, programOpened, tTail, liftSim]
    rfl

/-! ### `W`'s single-table run, its continuation a parameter -/

/-- **`adaptOneBody` at `W`'s layout after the mask `r`**, its continuation after the opening any program. -/
def bodyR (simX : Bool) {σ γ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ γ)) (r : Fin wLayout.maskDim → K) :
    StateT SimState ProbComp (Bool ⊕ γ) := do
  let p ← oneCommit wLayout simX (wLayout.table D r).toArray
  let e ← liftSim (mid p.2)
  match e with
  | .inl b => pure (.inl b)
  | .inr (st, c, claim) => do
    let o ← simOpen p.1 c claim
    post st o

/-- `bodyR` with the mask drawn. -/
def bodyX (simX : Bool) {σ γ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ γ)) : StateT SimState ProbComp (Bool ⊕ γ) :=
  liftSim (sampleWords wLayout.maskDim) >>= bodyR simX D mid post

/-- The verdict of an outcome that is one. -/
def verdict {S γ : Type} (k : γ → StateT S ProbComp Bool) : Bool ⊕ γ → StateT S ProbComp Bool
  | .inl b => pure b
  | .inr x => k x

theorem bodyR_bind (simX : Bool) {σ γ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ γ)) (k : γ → StateT SimState ProbComp Bool)
    (r : Fin wLayout.maskDim → K) :
    bodyR simX D mid post r >>= verdict k = (do
      let p ← oneCommit wLayout simX (wLayout.table D r).toArray
      let e ← liftSim (mid p.2)
      match e with
      | .inl b => pure b
      | .inr (st, c, claim) => do
        let o ← simOpen p.1 c claim
        post st o >>= verdict k) := by
  unfold bodyR
  simp only [bind_assoc]
  refine bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · simp [verdict]
  · simp only [bind_assoc]

/-- **`adaptOne`'s body is `bodyX` then the private continuation.** -/
theorem adaptOneBody_eqW (simX : Bool) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim))) :
    adaptOneBody wLayout simX D mid (postE post₁ post₂) =
      bodyX simX D mid (postPre post₁) >>= emuK vOf (tTail post₂) := by
  unfold adaptOneBody bodyX
  simp only [bind_assoc]
  refine bind_congr fun r ↦ ?_
  have h : emuK vOf (tTail post₂) = verdict (fun x : TIn σ₄ ↦ emuK vOf (tTail post₂) (.inr x)) := by
    funext z; rcases z with b | x <;> rfl
  rw [h, bodyR_bind]
  refine bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · rfl
  · refine bind_congr fun o ↦ ?_
    rw [liftSim_postE, ← h]

/-! ### The hybrid's body after the prefix is `bodyR`, programmed -/

section Hybrid

variable {σ₀ : Type} (simW : Bool) (pre₀ : OracleComp RandomPermutationOracles σ₀)
  (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
  (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
  (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))

/-- **`W`'s single-table run after the prefix**, `T` programmed: `bodyX` then `progK`. -/
def coreP (st₁ : σ₁) (D : Fin wLayout.dataDim → K) : StateT SimState ProbComp Bool :=
  bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁) >>= progK vOf (tTail post₂)

/-- The same, `T`'s leaves kept private: `adaptOne`'s body. -/
def coreE (st₁ : σ₁) (D : Fin wLayout.dataDim → K) : StateT SimState ProbComp Bool :=
  bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁) >>= emuK vOf (tTail post₂)

theorem coreE_eq (st₁ : σ₁) (D : Fin wLayout.dataDim → K) :
    coreE post₁ post₂ simW mid₁ mid₂ st₁ D = adaptOneBody wLayout simW D (midE mid₁ mid₂ st₁) (postE post₁ post₂) :=
  (adaptOneBody_eqW post₁ post₂ simW (σ := σ₃) D (midE mid₁ mid₂ st₁)).symm

/-- **The hybrid's body after the mask**, `bodyR` then `progK`. -/
theorem hyb_after_mask (st₁ : σ₁) (D : Fin wLayout.dataDim → K) (r : Fin wLayout.maskDim → K) :
    (do
      let pW ← (hybPcs simW true).commit wLayout.n (wLayout.table D r).toArray
      let e₁ ← liftSim (mid₁ st₁ pW.2)
      match e₁ with
      | .inl b => pure b
      | .inr (st₂, tt) => do
        let pT ← (hybPcs simW true).commit tLayout.n tt
        let e₂ ← liftSim (mid₂ st₂ pT.2)
        match e₂ with
        | .inl b => pure b
        | .inr (st₃, cW, clW) => do
          let oW ← simOpen pW.1 cW clW
          let e₃ ← liftSim (post₁ st₃ oW)
          match e₃ with
          | .inl b => pure b
          | .inr (st₄, cT, clT) => do
            let oT ← simOpen pT.1 cT clT
            liftSim (post₂ st₄ oT) : StateT SimState ProbComp Bool) =
      bodyR simW D (midE mid₁ mid₂ st₁) (postPre post₁) r >>= progK vOf (tTail post₂) := by
  have h : progK vOf (tTail post₂) = verdict (fun x : TIn σ₄ ↦ progK vOf (tTail post₂) (.inr x)) := by
    funext z; rcases z with b | x <;> rfl
  rw [h, bodyR_bind, hybPcs_commit_oneW]
  refine bind_congr fun pW ↦ ?_
  simp only [midE, liftSim, simulateQ_bind, bind_assoc]
  refine bind_congr fun e₁ ↦ ?_
  rcases e₁ with b | ⟨st₂, tt⟩
  · simp
  · dsimp only
    rw [hybPcs_commit_oneT, oneCommit_T]
    simp only [simulateQ_bind, bind_assoc, bind_map_left, liftSim]
    refine bind_congr fun pT ↦ ?_
    refine bind_congr fun e₂ ↦ ?_
    rcases e₂ with b | ⟨st₃, cW, clW⟩
    · simp
    · simp only [simulateQ_pure, pure_bind]
      refine bind_congr fun oW ↦ ?_
      rw [← h, ← postProg_eq]
      rfl

/-- **The hybrid's body**: the prefix (`pre₀`, the mask, `pre₁`), then `bodyR` and `progK`. -/
theorem adaptBodyW2_eq :
    adaptBodyW2 simW true pre₀ pre₁ mid₁ mid₂ post₁ post₂ = (do
      let st₀ ← liftSim pre₀
      let r ← liftSim (sampleWords wLayout.maskDim)
      let e ← liftSim (pre₁ st₀)
      verdict (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦
        bodyR simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁) r >>= progK vOf (tTail post₂)) e) := by
  unfold adaptBodyW2
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₁, D⟩
  · rfl
  · exact hyb_after_mask post₁ post₂ simW mid₁ mid₂ st₁ D r

end Hybrid

/-! ### The mask drawn after the prefix -/

/-- **A draw that leaves the state alone commutes with any step**, in distribution. -/
theorem swap_indep {S α β γ : Type} {m : StateT S ProbComp α} {p : ProbComp α} (hm : StateIndep m p)
    (n : StateT S ProbComp β) (k : α → β → StateT S ProbComp γ) (s : S) :
    (do let a ← m; let b ← n; k a b).run s =ᵈ (do let b ← n; let a ← m; k a b).run s := by
  simp only [StateT.run_bind, hm s, bind_map_left]
  refine (OracleComp.EvalDistEq.bind_bind_swap p (n.run s) fun a z ↦ (k a z.1).run z.2).trans ?_
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  rw [hm z.2, bind_map_left]

theorem verdict_indep {S α γ : Type} {m : StateT S ProbComp α} {p : ProbComp α} (hm : StateIndep m p)
    (F : γ → α → StateT S ProbComp Bool) (e : Bool ⊕ γ) (s : S) :
    (do let a ← m; verdict (fun y ↦ F y a) e).run s =ᵈ (verdict (fun y ↦ m >>= F y) e).run s := by
  rcases e with b | y
  · simp only [verdict, StateT.run_bind, hm s, bind_map_left, StateT.run_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  · rfl

/-- **The prefix, then the single-table run** (the mask drawn after `pre₁`), in distribution. -/
theorem prefix_swap {S σ₀ α γ : Type} {m : StateT S ProbComp α} {p : ProbComp α} (hm : StateIndep m p)
    (A : StateT S ProbComp σ₀) (B : σ₀ → StateT S ProbComp (Bool ⊕ γ)) (F : γ → α → StateT S ProbComp Bool)
    (s : S) :
    (do let a ← A; let r ← m; let e ← B a; verdict (fun y ↦ F y r) e).run' s =ᵈ
      (do let a ← A; let e ← B a; verdict (fun y ↦ m >>= F y) e).run' s := by
  simp only [StateT.run'_eq]
  refine EvalDistEq.map_congr _ ?_
  simp only [StateT.run_bind]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  refine (swap_indep hm (B z.1) (fun r e ↦ verdict (fun y ↦ F y r) e) z.2).trans ?_
  simp only [StateT.run_bind]
  exact EvalDistEq.bind_right _ fun w ↦ verdict_indep hm F w.1 w.2

/-- `verdict_indep` for any verdict of the stopped runs. -/
theorem elim_indep {S α γ : Type} {m : StateT S ProbComp α} {p : ProbComp α} (hm : StateIndep m p)
    (f₀ : Bool → StateT S ProbComp Bool) (F : γ → α → StateT S ProbComp Bool) (e : Bool ⊕ γ) (s : S) :
    (do let a ← m; Sum.elim f₀ (fun y ↦ F y a) e).run s =ᵈ (Sum.elim f₀ (fun y ↦ m >>= F y) e).run s := by
  rcases e with b | y
  · simp only [Sum.elim_inl, StateT.run_bind, hm s, bind_map_left]
    exact OracleComp.EvalDistEq.bind_const _ _
  · rfl

/-- `prefix_swap` for any verdict of the stopped runs. -/
theorem prefix_swap_elim {S σ₀ α γ : Type} {m : StateT S ProbComp α} {p : ProbComp α} (hm : StateIndep m p)
    (A : StateT S ProbComp σ₀) (B : σ₀ → StateT S ProbComp (Bool ⊕ γ)) (f₀ : Bool → StateT S ProbComp Bool)
    (F : γ → α → StateT S ProbComp Bool) (s : S) :
    (do let a ← A; let r ← m; let e ← B a; Sum.elim f₀ (fun y ↦ F y r) e).run' s =ᵈ
      (do let a ← A; let e ← B a; Sum.elim f₀ (fun y ↦ m >>= F y) e).run' s := by
  simp only [StateT.run'_eq]
  refine EvalDistEq.map_congr _ ?_
  simp only [StateT.run_bind]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  refine (swap_indep hm (B z.1) (fun r e ↦ Sum.elim f₀ (fun y ↦ F y r) e) z.2).trans ?_
  simp only [StateT.run_bind]
  exact EvalDistEq.bind_right _ fun w ↦ elim_indep hm f₀ F w.1 w.2

theorem mem_support_liftSim {α : Type} {X : OracleComp RandomPermutationOracles α} {s : SimState}
    {z : α × SimState} (hz : z ∈ support ((liftSim X).run s)) : z.1 ∈ support X := by
  refine support_simulateQ_run'_subset progOracle X s ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

/-! ### The edges a run adds -/

/-- `π`'s step adds at most one edge, at any state type (so that the proof never meets `KeccakState`). -/
theorem permWith_len {S : Type} [DecidableEq S] [Fintype S] [SampleableType S] (V E : PermutationEdges S)
    (q : (permutationOracleSpec S).Domain) :
    ∀ z ∈ support ((MerkleHide.permWith V q).run E), z.2.length ≤ E.length + 1 := by
  intro z hz
  rcases q with x | y
  · simp only [MerkleHide.permWith, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Nat.le_succ _
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      simp only [List.length_cons]; omega
  · simp only [MerkleHide.permWith, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Nat.le_succ _
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      simp only [List.length_cons]; omega

theorem progOracle_len (t : RandomPermutationOracles.Domain) (s : SimState) :
    ∀ z ∈ support ((progOracle t).run s), z.2.1.length ≤ s.1.length + permutationCallCost t ∧ z.2.2 = s.2 := by
  intro z hz
  rcases t with n | q
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp [permutationCallCost]
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨?_, rfl⟩
    have := permWith_len s.2 s.1 q p hp
    have hc : permutationCallCost (Sum.inr q) = 1 := by
      rcases q with x | y <;> rfl
    simp only [hc]
    exact this

/-- **A run of at most `Q` calls adds at most `Q` edges** and programs none. -/
theorem liftSim_len {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ), QueryCostAtMost oa permutationCallCost Q → ∀ (s : SimState),
      ∀ z ∈ support ((liftSim oa).run s), z.2.1.length ≤ s.1.length + Q ∧ z.2.2 = s.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s z hz
    simp only [liftSim, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    intro Q hQ s z hz
    rw [Common.isWeightBound_query_bind_iff] at hQ
    simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2⟩ := progOracle_len t s w hw
    obtain ⟨h3, h4⟩ := ih w.1 (Q - permutationCallCost t) (hQ.2 w.1) w.2 z hz
    exact ⟨by omega, h4.trans h2⟩

/-! ### The two worlds of `W`'s step, mixed over the prefix -/

section Assembly

variable {σ₀ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
  (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
  (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
  (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))

/-- **The prefix's run** (`pre₀`, `pre₁`) against the lazily sampled permutation: its outcome and edges. -/
def preRunW : ProbComp ((Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) × Edges) :=
  (simulateQ lazyRandomPermutationOracles (pre₀ >>= pre₁)).run []

theorem run_prefix (G : Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K)) → StateT SimState ProbComp Bool) :
    (do let st₀ ← liftSim pre₀; let e ← liftSim (pre₁ st₀); G e).run' simS₀ =
      preRunW pre₀ pre₁ >>= fun z ↦ (G z.1).run' (z.2, []) := by
  have h : (do let st₀ ← liftSim pre₀; let e ← liftSim (pre₁ st₀); G e) = liftSim (pre₀ >>= pre₁) >>= G := by
    simp only [liftSim, simulateQ_bind, bind_assoc]
  rw [h]
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  show (simulateQ progOracle (pre₀ >>= pre₁)).run ([], []) >>= _ = _
  rw [run_simulateQ_progOracle, bind_map_left]
  rfl

/-- **The hybrid `hyb5 simW true`, `W`'s experiment, is the prefix then `coreP`**, in distribution. -/
theorem adaptExpW2_eqd (simW : Bool) :
    adaptExpW2 simW true pre₀ pre₁ mid₁ mid₂ post₁ post₂ =ᵈ
      preRunW pre₀ pre₁ >>= fun z ↦
        (verdict (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ coreP post₁ post₂ simW mid₁ mid₂ y.1 y.2) z.1).run'
          (z.2, []) := by
  unfold adaptExpW2
  rw [adaptBodyW2_eq]
  refine (prefix_swap (indep_sampleWords _) _ _
    (fun (y : σ₁ × (Fin wLayout.dataDim → K)) r ↦
      bodyR simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁) r >>= progK vOf (tTail post₂)) simS₀).trans ?_
  rw [run_prefix]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  have : (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ liftSim (sampleWords wLayout.maskDim) >>= fun r ↦
      bodyR simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁) r >>= progK vOf (tTail post₂)) =
      fun y ↦ coreP post₁ post₂ simW mid₁ mid₂ y.1 y.2 := by
    funext y
    simp only [coreP, bodyX, bind_assoc]
  rw [this]

/-- **The emulation's expected error** at the prefix's outcome `(st₁, D)` and edges `E₀`, in the world `simW`. -/
def errW (simW : Bool) (ok : TIn σ₄ → Prop) (Qt Lmax : ℕ) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges) :
    ℝ≥0∞ :=
  ∑' z, Pr{let w ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[w = z] *
    emuErr vOf ok Qt Lmax z

/-- **The step's error at a prefix outcome**: the two emulations, `AdaptOne`'s `ε`, its bad opening. -/
def stepErr (good : List E → Prop) (ε : ℕ → ℝ≥0∞) (ok : TIn σ₄ → Prop) (Qt Lmax Qtot : ℕ)
    (z : (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) × Edges) : ℝ≥0∞ :=
  match z.1 with
  | .inl _ => 0
  | .inr y => errW (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) false ok Qt Lmax y z.2 +
      (ε Qtot + Pr{let b ← flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) z.2}[b = true]) +
      errW (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) true ok Qt Lmax y z.2

theorem Within.symm' {A B : ProbComp Bool} {ε : ℝ≥0∞} (h : Within A B ε) : Within B A ε := ⟨h.2, h.1⟩

/-- **`W`'s two worlds (`T` simulated) are within the mixed step error**, from `AdaptOne wLayout`, the
emulation of `T`'s leaves, and the calls of the prefix, `mid` and `post`. -/
theorem within_hybW {good : List E → Prop} {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre)
    {ok : TIn σ₄ → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQt : ∀ x, ok x → QueryCostAtMost (tTail post₂ x) permutationCallCost Qt) {Qp Q₁ Q₂ Qtot : ℕ}
    (hsum : Qp + Q₁ + Q₂ ≤ Qtot) (hpre : QueryCostAtMost (pre₀ >>= pre₁) permutationCallCost Qp)
    (hmid : ∀ st₁ c, QueryCostAtMost (midE mid₁ mid₂ st₁ c) permutationCallCost Q₁)
    (hpost : ∀ q o, QueryCostAtMost (postE post₁ post₂ q o) permutationCallCost Q₂) :
    Within (adaptExpW2 false true pre₀ pre₁ mid₁ mid₂ post₁ post₂) (adaptExpW2 true true pre₀ pre₁ mid₁ mid₂ post₁ post₂)
      (∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] *
        stepErr (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε ok Qt Lmax Qtot z) := by
  refine within_congr ?_ (adaptExpW2_eqd post₁ post₂ pre₀ pre₁ mid₁ mid₂ false).symm
    (adaptExpW2_eqd post₁ post₂ pre₀ pre₁ mid₁ mid₂ true).symm
  refine within_bind _ _ fun z hz ↦ ?_
  rcases z with ⟨b | ⟨st₁, D⟩, E₀⟩
  · simp only [verdict, StateT.run'_eq, StateT.run_pure, map_pure, stepErr]
    exact ⟨le_self_add, le_self_add⟩
  · have hE₀ : E₀.length ≤ Qp := by
      have hz' : ((Sum.inr (st₁, D) : Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))),
          (E₀, ([] : PermutationEdges KeccakState))) ∈ support ((liftSim (pre₀ >>= pre₁)).run ([], [])) := by
        simp only [liftSim]
        rw [run_simulateQ_progOracle, support_map]
        exact ⟨_, hz, rfl⟩
      simpa using (liftSim_len _ Qp hpre ([], []) _ hz').1
    have hP := fun simW ↦ within_tl (V := vOf) (tl := tTail post₂) hL hQt
      (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)) (E₀, [])
    have hAD := hA Qp (σ := σ₃ × TH) E₀ D (midE mid₁ mid₂ st₁) (postE post₁ post₂) Q₁ Q₂ (Qtot - Qp) hE₀
      (by omega) (hmid st₁) hpost
    rw [Nat.sub_add_cancel (by omega)] at hAD
    simp only [verdict, stepErr]
    refine ((hP false).trans ?_).trans (Within.symm' (hP true))
    unfold adaptOne at hAD
    rw [← coreE_eq, ← coreE_eq] at hAD
    exact hAD

end Assembly

/-! ### The bad opening, mixed over the prefix -/

section Flag

variable {σ₀ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
  (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
  (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
  (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))

/-- `midE`, abstract in `T`'s commitment, so that the proof never elaborates the concrete `tCommitM`. -/
theorem midG_short {σ₁' σ₂' σ₃' Θ : Type} (tC : Array K → OracleComp RandomPermutationOracles (Θ × Commitment))
    (mid₁' : σ₁' → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂' × Array K)))
    (mid₂' : σ₂' → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃' × Commitment × Claim)))
    (hS : ∀ s c, ShortClaims wLayout.n (mid₂' s c)) (st₁ : σ₁') (c : Commitment) :
    ShortClaims wLayout.n
      (do
        let e₁ ← mid₁' st₁ c
        match e₁ with
        | .inl b => pure (.inl b)
        | .inr (st₂, tt) => do
          let p ← tC tt
          let e₂ ← mid₂' st₂ p.2
          match e₂ with
          | .inl b => (pure (.inl b) : OracleComp RandomPermutationOracles _)
          | .inr (st₃, cW, clW) => pure (.inr ((st₃, p.1), cW, clW))) := by
  intro q cW clW he
  simp only [mem_support_bind_iff] at he
  obtain ⟨e₁, -, he⟩ := he
  rcases e₁ with b | ⟨st₂, tt⟩
  · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at he
  · simp only [mem_support_bind_iff] at he
    obtain ⟨p, -, e₂, h₂, he⟩ := he
    rcases e₂ with b | ⟨st₃, cW', clW'⟩
    · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at he
    · simp only [support_pure, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq] at he
      rw [he.2.2]
      exact hS st₂ p.2 st₃ cW' clW' h₂

theorem midE_short (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) (st₁ : σ₁) (c : Commitment) :
    ShortClaims wLayout.n (midE mid₁ mid₂ st₁ c) :=
  midG_short tCommitM mid₁ mid₂ hS st₁ c

/-- **A bad opening after the mask**, its badness `bad`. -/
def flagRG {σ : Type} (bad : Array K → Commitment → Commitment → Claim → Bool) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (r : Fin wLayout.maskDim → K) : StateT SimState ProbComp Bool := do
  let p ← oneCommit wLayout false (wLayout.table D r).toArray
  let e ← liftSim (mid p.2)
  match e with
  | .inl _ => pure false
  | .inr (_, c, claim) => pure (bad (wLayout.table D r).toArray p.2 c claim)

theorem flagOne_eqW (good : List E → Prop) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (E₀ : Edges) :
    flagOne wLayout good D mid E₀ =
      (liftSim (sampleWords wLayout.maskDim) >>= flagRG (BadOne wLayout good) D mid).run' (E₀, []) := rfl

/-- Two badnesses equal on short claims give the same bad opening, the claims short. -/
theorem flagRG_congr {σ : Type} {bad bad' : Array K → Commitment → Commitment → Claim → Bool} {n : ℕ}
    (hb : ∀ t com c claim, claim.point.length ≤ n → bad t com c claim = bad' t com c claim)
    (D : Fin wLayout.dataDim → K) (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (hS : ∀ c, ShortClaims n (mid c)) (E₀ : Edges) :
    (liftSim (sampleWords wLayout.maskDim) >>= flagRG bad D mid).run' (E₀, []) =ᵈ
      (liftSim (sampleWords wLayout.maskDim) >>= flagRG bad' D mid).run' (E₀, []) := by
  simp only [StateT.run'_eq]
  refine EvalDistEq.map_congr _ ?_
  simp only [StateT.run_bind, flagRG]
  refine EvalDistEq.bind_right _ fun w ↦ EvalDistEq.bind_right _ fun p ↦ ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun v hv ↦ ?_
  rcases v with ⟨e, s'⟩
  rcases e with b | ⟨q, c, claim⟩
  · exact EvalDistEq.rfl
  · dsimp only
    rw [hb _ _ _ _ (hS p.1.2 q c claim (mem_support_liftSim hv))]

theorem flagExpW2_body (good : List E → Prop) :
    flagExpW2 good false true pre₀ pre₁ mid₁ mid₂ =
      (do
        let st₀ ← liftSim pre₀
        let r ← liftSim (sampleWords wLayout.maskDim)
        let e ← liftSim (pre₁ st₀)
        Sum.elim (fun _ ↦ pure false) (fun y ↦ flagRG (BadOpen good) y.2 (midE mid₁ mid₂ y.1) r) e :
          StateT SimState ProbComp Bool).run'
          simS₀ := by
  unfold flagExpW2
  refine congrArg (fun x : StateT SimState ProbComp Bool ↦ x.run' simS₀) ?_
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₁, D⟩
  · rfl
  · simp only [Sum.elim_inr, flagRG]
    rw [hybPcs_commit_oneW]
    refine bind_congr fun pW ↦ ?_
    simp only [midE, liftSim, simulateQ_bind, bind_assoc]
    refine bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₂, tt⟩
    · simp
    · dsimp only
      rw [hybPcs_commit_oneT, oneCommit_T]
      simp only [simulateQ_bind, bind_assoc, bind_map_left, liftSim]
      refine bind_congr fun pT ↦ bind_congr fun e₂ ↦ ?_
      rcases e₂ with b | ⟨st₃, cW, clW⟩ <;> simp

theorem flag_inr (good : List E → Prop) (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) (st₁ : σ₁)
    (D : Fin wLayout.dataDim → K) (E₀ : Edges) :
    (liftSim (sampleWords wLayout.maskDim) >>= fun r ↦ flagRG (BadOpen good) D (midE mid₁ mid₂ st₁) r).run'
        (E₀, []) =ᵈ flagOne wLayout good D (midE mid₁ mid₂ st₁) E₀ := by
  rw [flagOne_eqW]
  refine flagRG_congr (n := wLayout.n) (fun t com c claim hl ↦ ?_) D _ (midE_short mid₁ mid₂ hS st₁) E₀
  show _ = (BadOpen good t com c claim || decide (wLayout.n < claim.point.length))
  rw [decide_eq_false (Nat.not_lt.2 hl), Bool.or_false]

/-- **`W`'s bad opening in the world `false, true` is the prefix then `flagOne`**, `W`'s claims short. -/
theorem flagExpW2_eqd (good : List E → Prop) (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) :
    flagExpW2 good false true pre₀ pre₁ mid₁ mid₂ =ᵈ
      preRunW pre₀ pre₁ >>= fun z ↦
        Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
          (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) z.2) z.1 := by
  rw [flagExpW2_body]
  refine (prefix_swap_elim (S := SimState) (γ := σ₁ × (Fin wLayout.dataDim → K))
    (indep_sampleWords wLayout.maskDim) (liftSim pre₀) (fun st₀ ↦ liftSim (pre₁ st₀)) (fun _ ↦ pure false)
    (fun y r ↦ flagRG (BadOpen good) y.2 (midE mid₁ mid₂ y.1) r) simS₀).trans ?_
  rw [run_prefix]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  rcases z with ⟨b | ⟨st₁, D⟩, E₀⟩
  · simp only [Sum.elim_inl, StateT.run'_eq, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  · rw [Sum.elim_inr, Sum.elim_inr]
    exact flag_inr mid₁ mid₂ good hS st₁ D E₀

end Flag

/-! ### The calls of `W`'s environment -/

section Cost

theorem queryCost_emulate (V : PE) {α : Type} {X : OracleComp RandomPermutationOracles α} {Q : ℕ} (h : QCR X Q) :
    QCR (simulateQ (emulate V) X) Q := by
  refine isWeightBound_simulateQ (emulate V) permutationCallCost permutationCallCost (fun t ↦ ?_) h
  rcases t with n | (x | y)
  · exact isWeightBound_query permutationCallCost (.inl n)
  · simp only [emulate]
    split
    · exact isWeightBound_pure _ _ _
    · exact isWeightBound_query permutationCallCost _
  · simp only [emulate]
    split
    · exact isWeightBound_pure _ _ _
    · exact isWeightBound_query permutationCallCost _

/-- The fake table's draws are free (stated with the table named: at a closed layout the elaborator reduces the
cost statement). -/
theorem queryCost_fakeTable {L : V5zCore.Layout} {claim : Claim} {z : List E} {o : E}
    {X : OracleComp RandomPermutationOracles (Array K)} (h : fakeTable L claim z o = X) : QCR X 0 := by
  subst h
  unfold fakeTable
  generalize hX : sampleWords L.maskDim = X
  exact (qcr_of_sampleWords_eq hX).bind_le (b := 0) (fun _ ↦ qcr_pure _ _) le_rfl

/-- `T`'s claims short: its opening makes at most `qo` calls. -/
def okT (x : TIn σ₄) : Prop := x.2.2.2.1.point.length ≤ tLayout.n

variable {qo Q₂ Q₃ Q₄ Q₅ : ℕ}
  (hqc : ∀ tt, QCR (tCommitM tt) qo)
  (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
    QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)

theorem queryCost_tTail (h₅ : ∀ s o, QCR (post₂ s o) Q₅) (x : TIn σ₄) (_hx : okT x) :
    QCR (tTail post₂ x) Q₅ :=
  h₅ _ _

include hqc in
theorem queryCost_midE (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (h₂ : ∀ s c, QCR (mid₁ s c) Q₂) (h₃ : ∀ s c, QCR (mid₂ s c) Q₃) (st₁ : σ₁) (c : Commitment) :
    QCR (midE mid₁ mid₂ st₁ c) (Q₂ + (qo + Q₃)) := by
  unfold midE
  generalize tCommitM = T at hqc ⊢
  refine (h₂ st₁ c).bind_le (b := qo + Q₃) (fun e ↦ ?_) le_rfl
  rcases e with b | ⟨st₂, tt⟩
  · exact qcr_pure _ _
  · refine (hqc tt).bind_le (b := Q₃) (fun p ↦ (h₃ st₂ p.2).bind_le (b := 0) (fun e₂ ↦ ?_) le_rfl) le_rfl
    rcases e₂ with b | ⟨st₃, cW, clW⟩
    · exact qcr_pure _ _
    · exact qcr_pure _ _

include hqo in
theorem queryCost_postE (h₄ : ∀ s o, QCR (post₁ s o) Q₄) (h₅ : ∀ s o, QCR (post₂ s o) Q₅)
    (hs : ∀ s o, ShortClaims tLayout.n (post₁ s o)) (q : σ₃ × TH) (o : Option Compile.Proof) :
    QCR (postE post₁ post₂ q o) (Q₄ + (qo + Q₅)) := by
  have hT := queryCost_tTail (σ₄ := σ₄) post₂ h₅
  unfold postE
  generalize tTail post₂ = T at hT ⊢
  generalize (vOf : TIn σ₄ → PE) = V
  refine queryCost_bind_of_support (h₄ q.1 o) fun e he ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · exact qcr_pure _ _
  · have hl : clT.point.length ≤ tLayout.n := hs q.1 o st₄ cT clT he
    dsimp only
    generalize hF : fakeTable tLayout clT q.2.2.2 cT.ood = F
    refine (queryCost_fakeTable hF).bind_le (b := qo + Q₅) (fun table ↦ ?_) (le_of_eq (Nat.zero_add _))
    exact (hqo _ _ _ _ hl).bind_le (fun oT ↦ queryCost_emulate _ (hT _ hl)) le_rfl

end Cost

/-! ### `AdaptiveSimW2` from `AdaptOne wLayout` -/

section Final

/-- **The emulation of `T`'s leaves costs at most `η Q`** (`errW`, at every prefix outcome of at most `Qp` edges),
for every environment of at most `Q` calls with short claims: the hypothesis the NoConf and length bounds
discharge. -/
def EmuBoundW (qo Lmax : ℕ) (η : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      errW (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) simW (okT (σ₄ := σ₄)) Q₅ Lmax y E₀ ≤ η Q

/-- **`AdaptiveSimW2` from `AdaptOne wLayout`** (at every `Qpre`), `T`'s commitment and its opening of a claim of
at most `tLayout.n` coordinates making at most `qo` calls each, and the emulation's bound: within
`ε Q + 2 η Q` plus `W`'s bad opening. -/
theorem adaptiveSimW2_of_adaptOne {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {qo Lmax : ℕ} {η : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hqc : ∀ tt, QCR (tCommitM tt) qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (hL : Lmax < Fintype.card KeccakState) (hE : EmuBoundW qo Lmax η) :
    AdaptiveSimW2 good true qo fun Q ↦ ε Q + 2 * η Q := by
  intro σ₀ σ₁ σ₂ σ₃ σ₄ pre₀ pre₁ mid₁ mid₂ post₁ post₂ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q hsum h₀ h₁ h₂ h₃ h₄ h₅ hs₂ hs₄
  have hpre : QCR (pre₀ >>= pre₁) (Q₀ + Q₁) := QCR.bind_le h₀ h₁ le_rfl
  have hm : ∀ st₁ c, QCR (midE mid₁ mid₂ st₁ c) (Q₂ + (qo + Q₃)) := queryCost_midE hqc mid₁ mid₂ h₂ h₃
  have hp : ∀ q o, QCR (postE post₁ post₂ q o) (Q₄ + (qo + Q₅)) := queryCost_postE post₁ post₂ hqo h₄ h₅ hs₄
  have ht : ∀ x : TIn σ₄, okT x → QCR (tTail post₂ x) Q₅ := queryCost_tTail post₂ h₅
  have hW := within_hybW post₁ post₂ pre₀ pre₁ mid₁ mid₂ hA hL ht
    (Qp := Q₀ + Q₁) (Q₁ := Q₂ + (qo + Q₃)) (Q₂ := Q₄ + (qo + Q₅)) (Qtot := Q) (by omega) hpre hm hp
  refine Within.mono hW ?_
  set c : ℝ≥0∞ := ε Q + 2 * η Q
  set fl : (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) × Edges → ℝ≥0∞ := fun z ↦
    Pr{let b ← (Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
      (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) z.2) z.1)}[b = true]
  have hpt : ∀ z ∈ support (preRunW pre₀ pre₁),
      stepErr (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε okT Q₅ Lmax Q z ≤ c + fl z := by
    rintro ⟨b | ⟨st₁, D⟩, E₀⟩ hz
    · exact zero_le
    · have hE₀ : E₀.length ≤ Q₀ + Q₁ := by
        simpa using length_run_lazy (pre₀ >>= pre₁) hpre [] _ hz
      have ef := hE mid₁ mid₂ post₁ (Q₀ + Q₁) Q₂ Q₃ Q₄ Q₅ Q (by omega) h₂ h₃ h₄ hs₂ hs₄ false (st₁, D) E₀ hE₀
      have et := hE mid₁ mid₂ post₁ (Q₀ + Q₁) Q₂ Q₃ Q₄ Q₅ Q (by omega) h₂ h₃ h₄ hs₂ hs₄ true (st₁, D) E₀ hE₀
      show _ + (ε Q + _) + _ ≤ c + Pr{let b ← (Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
        (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) E₀)
          (Sum.inr (st₁, D)))}[b = true]
      rw [Sum.elim_inr]
      calc _ ≤ η Q + (ε Q + Pr{let b ← flagOne wLayout good D (midE mid₁ mid₂ st₁) E₀}[b = true]) + η Q :=
            add_le_add (add_le_add ef le_rfl) et
        _ = c + Pr{let b ← flagOne wLayout good D (midE mid₁ mid₂ st₁) E₀}[b = true] := by
            simp only [c]; ring
  calc ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] *
        stepErr (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε okT Q₅ Lmax Q z
      ≤ ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] * (c + fl z) := by
        refine ENNReal.tsum_le_tsum fun z ↦ ?_
        by_cases hz : z ∈ support (preRunW pre₀ pre₁)
        · gcongr
          exact hpt z hz
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    _ = c + ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] * fl z := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    _ = c + Pr{let b ← flagExpW2 good false true pre₀ pre₁ mid₁ mid₂}[b = true] := by
        rw [(flagExpW2_eqd pre₀ pre₁ mid₁ mid₂ good hs₂).prEvent_eq, prEvent_bind_eq_tsum]

end Final

/-! ### `T`'s calls, explicitly -/

section TCost

open LeanVM.Protocol.Compile.Rom (implH implF)
open V5zCore.PlainZkTable (implR qpo blk)

theorem qcr_mapM_zero {α β : Type} (f : α → OracleComp RandomPermutationOracles β) (hf : ∀ a, QCR (f a) 0) :
    ∀ l : List α, QCR (l.mapM f) 0
  | [] => by rw [List.mapM_nil]; exact qcr_pure _ _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind_le (fun _ ↦ (qcr_mapM_zero f hf l).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl) le_rfl

theorem queryCost_coinState : QCR coinState 0 := by
  unfold coinState
  exact (qcr_mapM_zero _ (fun _ ↦ queryCost_coinWord) _).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl

theorem queryCost_sampleYs (N : ℕ) : QCR (sampleYs N) 0 := by
  unfold sampleYs
  exact (qcr_mapM_zero _ (fun _ ↦ qcr_mapM_zero _ (fun _ ↦ queryCost_coinState) _) _).bind_le
    (fun _ ↦ qcr_pure _ 0) le_rfl

theorem queryCost_levelsM (k : ℕ) (level : Array Digest) : QCR (levelsM queryPermutation k level) (2 ^ k) := by
  rw [LeanVM.Prover.levelsM_eq_withHash, show keccak256With queryPermutation = implH implR from rfl,
    ← LeanVM.Protocol.Compile.simulateQ_levelsM]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.qc_levels k level)

theorem queryCost_oodPointWith (n : ℕ) (root : Digest) : QCR (oodPointWith queryPermutation n root) n := by
  rw [E2ECompleteness.Pcs.oodPointWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    ← E2ECompleteness.Pcs.simulateQ_oodPointWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.qc_oodPointWithH n root)

/-- **`T`'s simulated commitment makes at most `2^23 + 28` calls**: its tree's nodes and its out-of-domain
point (the chain answers are coins). -/
theorem queryCost_tCommitM (tt : Array K) : QCR (tCommitM tt) (2 ^ height tLayout.n + tLayout.n) := by
  unfold tCommitM
  generalize height tLayout.n = h
  generalize tLayout.n = n
  refine (queryCost_sampleYs _).bind_le (b := 2 ^ h + n) (fun ys ↦ ?_) (le_of_eq (Nat.zero_add _))
  exact (queryCost_levelsM h _).bind_le (fun _ ↦ (queryCost_oodPointWith n _).bind_le
    (fun _ ↦ qcr_pure _ 0) le_rfl) le_rfl

/-- **An opening of a claim of at most `tLayout.n` coordinates makes at most `qpo tLayout.n` calls.** -/
theorem queryCost_proveClaimWithT (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim)
    (hv : cl.point.length ≤ tLayout.n) :
    QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) (qpo tLayout.n) := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.cost_proveClaimWithH nonceFuel tree t c cl tLayout.n (blk tLayout.n) hv
      (by unfold blk; rw [V5zCore.tLayout_n]; norm_num))

theorem tCommit_le_comCost : 2 ^ height tLayout.n + tLayout.n ≤ E2ECompleteness.Pcs.Cost.comCost tLayout.n := by
  simp only [height, E2ECompleteness.Pcs.Cost.comCost, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]
  norm_num

/-- **`AdaptiveSimW2` from `AdaptOne wLayout`**, `T`'s operations counted `qoT` each. -/
theorem adaptiveSimW2_of_adaptOne_qoT {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {Lmax : ℕ} {η : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hL : Lmax < Fintype.card KeccakState)
    (hE : EmuBoundW qoT Lmax η) : AdaptiveSimW2 good true qoT fun Q ↦ ε Q + 2 * η Q :=
  adaptiveSimW2_of_adaptOne hA
    (fun tt ↦ (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _)))
    (fun tree t c cl hv ↦ (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)) hL hE

end TCost

/-! ### The emulation's bound from the bad outcomes' probability -/

section EmuBad

open V5zCore.PlainZkTable.Emulate (cInv)

/-- **A bad outcome for the emulation**: a tail whose claim is long, or whose edges conflict with the state's, or
that does not fit below `Lmax`. -/
def EmuBad {β : Type} (V : β → PE) (ok : β → Prop) (Qt Lmax : ℕ) : (Bool ⊕ β) × SimState → Prop
  | (.inl _, _) => False
  | (.inr x, s) => ¬ (ok x ∧ NoConf (V x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax)

theorem emuErr_le {β : Type} (V : β → PE) (ok : β → Prop) (Qt Lmax n : ℕ) (hV : ∀ x, (V x).length ≤ n)
    (z : (Bool ⊕ β) × SimState) :
    emuErr V ok Qt Lmax z ≤ 2 * Qt * (n * cInv KeccakState Lmax) +
      (by classical exact if EmuBad V ok Qt Lmax z then 1 else 0) := by
  classical
  rcases z with ⟨b | x, s⟩
  · exact zero_le
  · by_cases h : ok x ∧ NoConf (V x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax
    · have e1 : emuErr V ok Qt Lmax (.inr x, s) = 2 * Qt * δ (V x) Lmax := by
        simp only [emuErr]; exact if_pos h
      have e2 : (if EmuBad V ok Qt Lmax (.inr x, s) then (1 : ℝ≥0∞) else 0) = 0 :=
        if_neg (by simp only [EmuBad]; exact not_not.2 h)
      rw [e1, e2, add_zero]
      show 2 * (Qt : ℝ≥0∞) * ((V x).length * cInv KeccakState Lmax) ≤ _
      gcongr
      exact_mod_cast hV x
    · have e1 : emuErr V ok Qt Lmax (.inr x, s) = 1 := by
        simp only [emuErr]; exact if_neg h
      have e2 : (if EmuBad V ok Qt Lmax (.inr x, s) then (1 : ℝ≥0∞) else 0) = 1 :=
        if_pos (by simp only [EmuBad]; exact h)
      rw [e1, e2]
      exact le_add_self

/-- **The emulation's expected error** is at most `2 Qt n / (|state| − Lmax)` plus the probability of a bad
outcome (`n` edges a tail). -/
theorem tsum_emuErr_le {β : Type} (V : β → PE) (ok : β → Prop) (Qt Lmax n : ℕ) (hV : ∀ x, (V x).length ≤ n)
    (X : ProbComp ((Bool ⊕ β) × SimState)) :
    ∑' z, Pr{let y ← X}[y = z] * emuErr V ok Qt Lmax z ≤
      2 * Qt * (n * cInv KeccakState Lmax) + Pr{let z ← X}[EmuBad V ok Qt Lmax z] := by
  classical
  calc ∑' z, Pr{let y ← X}[y = z] * emuErr V ok Qt Lmax z
      ≤ ∑' z, Pr{let y ← X}[y = z] * (2 * Qt * (n * cInv KeccakState Lmax) +
          if EmuBad V ok Qt Lmax z then 1 else 0) :=
        ENNReal.tsum_le_tsum fun z ↦ by gcongr; exact emuErr_le V ok Qt Lmax n hV z
    _ = 2 * Qt * (n * cInv KeccakState Lmax) + Pr{let z ← X}[EmuBad V ok Qt Lmax z] := by
        simp only [mul_add, mul_ite, mul_one, mul_zero]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
          prEvent_eq_tsum_ite X]

theorem length_edges (r : List K) (y : Fin 4 → KeccakState) :
    (MerkleHide.KeccakLeaf.keccakChain.edges r y).length = 4 := by
  simp [MerkleHide.Chain.edges]

/-- **A set's leaves are at most all of them.** -/
theorem length_revList (L : V5zCore.Layout) (R : Finset (Fin (V5zCore.PlainZkTable.nLeaves L))) :
    (revList L R).length ≤ V5zCore.PlainZkTable.nLeaves L := by
  unfold revList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (le_of_eq (List.length_finRange))

/-- **The chains of a list of leaves**: four edges a leaf. -/
theorem length_flatMap_edges (R : List ℕ) (f : ℕ → List K) (g : ℕ → Fin 4 → KeccakState) :
    (R.flatMap fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (f i) (g i)).length = 4 * R.length := by
  rw [List.length_flatMap]
  simp only [length_edges, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem nLeaves_T : V5zCore.PlainZkTable.nLeaves tLayout = 2 ^ height tLayout.n := by
  norm_num [V5zCore.PlainZkTable.nLeaves, height, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]

theorem nLeaves_W : V5zCore.PlainZkTable.nLeaves wLayout = 2 ^ height wLayout.n := by
  norm_num [V5zCore.PlainZkTable.nLeaves, height, V5zCore.wLayout_n, PcsQuotient.laneFold, logInvRate]

theorem length_vOf {σ₄ : Type} (x : TIn σ₄) : (vOf x).length ≤ 4 * 2 ^ height tLayout.n := by
  unfold vOf
  rw [length_flatMap_edges, ← nLeaves_T]
  exact Nat.mul_le_mul_left 4 (length_revList _ _)

/-- **The conflicts' bound**: in either world, for every environment of at most `Q` calls with short claims, the
probability of a bad outcome for the emulation of `T`'s leaves (`EmuBad`) is at most `κ Q`. -/
def ConfBoundW (qo Lmax : ℕ) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[
        EmuBad (vOf (σ₄ := σ₄)) okT Q₅ Lmax z] ≤ κ Q

/-- **The emulation's bound from the conflicts'**: `η Q = 2 Q · 4 · 2^23 / (2^1600 − Lmax) + κ Q`. -/
theorem emuBoundW_of_conf {qo Lmax : ℕ} {κ : ℕ → ℝ≥0∞} (hC : ConfBoundW qo Lmax κ) :
    EmuBoundW qo Lmax fun Q ↦ 2 * Q * ((4 * 2 ^ height tLayout.n : ℕ) * cInv KeccakState Lmax) + κ Q := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  unfold errW
  refine (tsum_emuErr_le (vOf (σ₄ := σ₄)) okT Q₅ Lmax (4 * 2 ^ height tLayout.n) length_vOf _).trans ?_
  refine add_le_add ?_ (hC mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀)
  have hq : ((Q₅ : ℕ) : ℝ≥0∞) ≤ Q := by exact_mod_cast (by omega : Q₅ ≤ Q)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le

/-- **`AdaptiveSimW2` from `AdaptOne wLayout` and the conflicts' bound**, `T`'s operations counted `qoT` each:
within `ε Q + 2 (2 Q · 4 · 2^23 / (2^1600 − Lmax) + κ Q)` plus `W`'s bad opening. -/
theorem adaptiveSimW2_of_conf {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {Lmax : ℕ} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hL : Lmax < Fintype.card KeccakState)
    (hC : ConfBoundW qoT Lmax κ) :
    AdaptiveSimW2 good true qoT fun Q ↦
      ε Q + 2 * (2 * Q * ((4 * 2 ^ height tLayout.n : ℕ) * V5zCore.PlainZkTable.Emulate.cInv KeccakState Lmax) +
        κ Q) :=
  adaptiveSimW2_of_adaptOne_qoT hA hL (emuBoundW_of_conf hC)

end EmuBad

/-! ### The run's edges and programmed edges, and the claims, on its support -/

theorem levelsM_simPerm (k : ℕ) (level : Array Digest) :
    levelsM simPerm k level = liftSim (levelsM queryPermutation k level) :=
  (levelsM_hom (simHom progOracle) queryPermutation k level).symm

theorem oodPointWith_simPerm (n : ℕ) (root : Digest) :
    oodPointWith simPerm n root = liftSim (oodPointWith queryPermutation n root) :=
  (oodPointWith_hom (simHom progOracle) queryPermutation n root).symm

theorem proveClaimWith_simPerm (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith simPerm nonceFuel tree table c claim =
      liftSim (proveClaimWith queryPermutation nonceFuel tree table c claim) :=
  (proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _).symm

section Inv

variable {S α β : Type}

/-- **An invariant of a run**: from any state, at most `k` new edges, at most `m` new programmed edges, and its
outcome satisfies `P`. -/
def Inv (k m : ℕ) (P : α → Prop) (X : StateT SimState ProbComp α) : Prop :=
  ∀ s z, z ∈ support (X.run s) → z.2.1.length ≤ s.1.length + k ∧ z.2.2.length ≤ s.2.length + m ∧ P z.1

theorem Inv.mono {k m k' m' : ℕ} {P P' : α → Prop} {X : StateT SimState ProbComp α} (h : Inv k m P X)
    (hk : k ≤ k') (hm : m ≤ m') (hP : ∀ a, P a → P' a) : Inv k' m' P' X := fun s z hz ↦ by
  obtain ⟨h1, h2, h3⟩ := h s z hz
  exact ⟨by omega, by omega, hP _ h3⟩

theorem inv_pure (a : α) : Inv 0 0 (· = a) (pure a : StateT SimState ProbComp α) := fun s z hz ↦ by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp

theorem Inv.bind {k m k' m' : ℕ} {P : α → Prop} {P' : β → Prop} {X : StateT SimState ProbComp α}
    {f : α → StateT SimState ProbComp β} (hX : Inv k m P X) (hf : ∀ a, P a → Inv k' m' P' (f a)) :
    Inv (k + k') (m + m') P' (X >>= f) := fun s z hz ↦ by
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨h1, h2, h3⟩ := hX s w hw
  obtain ⟨h4, h5, h6⟩ := hf w.1 h3 w.2 z hz
  exact ⟨by omega, by omega, h6⟩

theorem inv_liftSim {X : OracleComp RandomPermutationOracles α} {Q : ℕ} (hX : QCR X Q) :
    Inv Q 0 (· ∈ support X) (liftSim X) := fun s z hz ↦ by
  obtain ⟨h1, h2⟩ := liftSim_len X Q hX s z hz
  exact ⟨h1, by rw [h2]; omega, mem_support_liftSim hz⟩

theorem inv_programOpened (word) (ys : Array (Array KeccakState)) (R : List ℕ) :
    Inv 0 (4 * R.length) (fun _ ↦ True) (programOpened word ys R) := fun s z hz ↦ by
  simp only [programOpened, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run_mk,
    support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine ⟨le_self_add, ?_, trivial⟩
  simp only [List.length_append, length_flatMap_edges]
  omega

/-- `W`'s handles: real, or simulated at `W`'s size. -/
def WHd : Hd5 → Prop
  | .real _ _ => True
  | .sim μ _ _ _ => μ = wLayout.n

theorem inv_oneCommitW (simW : Bool) (t : Array K) :
    Inv (E2ECompleteness.Pcs.Cost.comCost wLayout.n) 0 (fun p ↦ WHd p.1) (oneCommit wLayout simW t) := by
  cases simW
  · simp only [oneCommit, Bool.false_eq_true, ite_false]
    rw [show commitmentWith simPerm wLayout.n t = liftSim (commitmentWith queryPermutation wLayout.n t) from
      (commitmentWith_hom (simHom progOracle) queryPermutation _ _).symm]
    refine ((inv_liftSim (queryCost_commitmentWith _ t)).bind (k' := 0) (m' := 0) fun a _ ↦
      (inv_pure _).mono le_rfl le_rfl ?_).mono (by omega) le_rfl (fun _ h ↦ h)
    rintro _ rfl
    trivial
  · simp only [oneCommit, ite_true, simCommit, levelsM_simPerm, oodPointWith_simPerm, pure_bind]
    have hc : 2 ^ height wLayout.n + wLayout.n ≤ E2ECompleteness.Pcs.Cost.comCost wLayout.n := by
      simp only [height, E2ECompleteness.Pcs.Cost.comCost, V5zCore.wLayout_n, PcsQuotient.laneFold, logInvRate]
      norm_num
    generalize height wLayout.n = h at hc ⊢
    generalize hY : sampleYs (2 ^ h) = Y
    have hYc : QCR Y 0 := hY ▸ queryCost_sampleYs _
    have hl := queryCost_levelsM h
    have ho := queryCost_oodPointWith wLayout.n
    generalize levelsM queryPermutation h = LV at hl ⊢
    generalize oodPointWith queryPermutation wLayout.n = OD at ho ⊢
    generalize 2 ^ h = N at hc hl ⊢
    refine (Inv.bind (k := 0) (m := 0) (k' := N + (wLayout.n + 0)) (m' := 0 + (0 + 0))
      (P' := fun p : Hd5 × Commitment ↦ WHd p.1) (inv_liftSim hYc) fun ys _ ↦
      Inv.bind (k := N) (m := 0) (k' := wLayout.n + 0) (m' := 0 + 0)
        (P' := fun p : Hd5 × Commitment ↦ WHd p.1) (inv_liftSim (hl _)) fun levels _ ↦
        Inv.bind (k := wLayout.n) (m := 0) (k' := 0) (m' := 0)
          (P' := fun p : Hd5 × Commitment ↦ WHd p.1) (inv_liftSim (ho _)) fun z _ ↦
          (inv_pure _).mono le_rfl le_rfl fun a ha ↦ by subst ha; rfl).mono (by omega) le_rfl (fun _ h ↦ h)

theorem layoutOf_WW : layoutOf wLayout.n = wLayout := by
  simp [layoutOf]

theorem inv_simOpenW {h : Hd5} (hh : WHd h) (c : Commitment) {claim : Claim}
    (hl : claim.point.length ≤ wLayout.n) :
    Inv (V5zCore.PlainZkTable.qpo wLayout.n) (4 * 2 ^ height wLayout.n) (fun _ ↦ True) (simOpen h c claim) := by
  rcases h with ⟨tree, table⟩ | ⟨μ, ys, levels, z⟩
  · simp only [simOpen, proveClaimWith_simPerm]
    exact (inv_liftSim (queryCost_proveClaimWithW tree table c claim hl)).mono le_rfl (Nat.zero_le _)
      (fun _ _ ↦ trivial)
  · simp only [WHd] at hh
    subst hh
    simp only [simOpen, proveClaimWith_simPerm]
    rw [layoutOf_WW]
    have hR : ∀ R : Finset (Fin (V5zCore.PlainZkTable.nLeaves wLayout)),
        4 * (revList wLayout R).length ≤ 4 * 2 ^ height wLayout.n := fun R ↦
      Nat.mul_le_mul_left 4 ((length_revList wLayout R).trans (le_of_eq nLeaves_W))
    generalize hF : fakeTable wLayout claim z c.ood = F
    generalize 4 * 2 ^ height wLayout.n = N at hR ⊢
    generalize stackWordFast wLayout.n logInvRate = sw
    generalize height wLayout.n = ht
    have hc := queryCost_fakeTable hF
    have hp := fun table ↦ queryCost_proveClaimWithW ⟨ht, sw table, levels.toArray⟩ table c claim hl
    generalize V5zCore.PlainZkTable.qpo wLayout.n = qp at hp ⊢
    generalize proveClaimWith queryPermutation nonceFuel = P at hp ⊢
    refine (Inv.bind (k := 0) (m := 0) (k' := qp) (m' := N) (inv_liftSim hc) fun table _ ↦
      (Inv.bind (k := qp) (m := 0) (k' := 0) (m' := N) (inv_liftSim (hp table)) fun o _ ↦
        (Inv.bind (k := 0) (m := N) (k' := 0) (m' := 0) ((inv_programOpened _ ys _).mono le_rfl (hR _)
          (fun _ h ↦ h)) fun _ _ ↦ (inv_pure _).mono le_rfl le_rfl (fun _ _ ↦ trivial)).mono (by omega)
          (by omega) (fun _ h ↦ h)).mono (by omega) (by omega) (fun _ h ↦ h)).mono (by omega) (by omega)
        (fun _ h ↦ h)

/-- The outcome's `T` claim is short. -/
def OkOut {σ₄ : Type} (e : Bool ⊕ TIn σ₄) : Prop := ∀ x, e = .inr x → okT x

theorem inv_postPre {qo Q₄ : ℕ} (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (h₄ : ∀ s o, QCR (post₁ s o) Q₄) (hs₄ : ∀ s o, ShortClaims tLayout.n (post₁ s o))
    (q : σ₃ × TH) (o : Option Compile.Proof) : Inv (Q₄ + qo) 0 OkOut (postPre post₁ q o) := by
  unfold postPre
  refine (Inv.bind (k := Q₄) (m := 0) (k' := qo) (m' := 0) (P' := OkOut) (inv_liftSim (h₄ q.1 o))
    fun e he ↦ ?_).mono le_rfl le_rfl (fun _ h ↦ h)
  rcases e with b | ⟨st₄, cT, clT⟩
  · exact (inv_pure _).mono (Nat.zero_le _) le_rfl fun a ha x hx ↦ by subst ha; cases hx
  · have hl : clT.point.length ≤ tLayout.n := hs₄ q.1 o st₄ cT clT he
    dsimp only
    generalize hF : fakeTable tLayout clT q.2.2.2 cT.ood = F
    refine (Inv.bind (k := 0) (m := 0) (k' := qo) (m' := 0) (P' := OkOut) (inv_liftSim (queryCost_fakeTable hF))
      fun table _ ↦ (Inv.bind (k := qo) (m := 0) (k' := 0) (m' := 0) (P' := OkOut)
        (inv_liftSim (hqo _ table cT clT hl)) fun oT _ ↦ (inv_pure _).mono le_rfl le_rfl ?_).mono le_rfl le_rfl
          (fun _ h ↦ h)).mono (by omega) le_rfl (fun _ h ↦ h)
    intro a ha x hx
    subst ha
    cases hx
    exact hl

/-- **The run to `T`'s proof**, on its support: at most `comCost 26 + Q₂ + qo + Q₃ + qpo 26 + Q₄ + qo` new
edges, at most `4 · 2^21` programmed edges (`W`'s opened leaves, if simulated), and `T`'s claim short. -/
theorem inv_bodyX {qo Q₂ Q₃ Q₄ : ℕ} (hqc : ∀ tt, QCR (tCommitM tt) qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (h₂ : ∀ s c, QCR (mid₁ s c) Q₂) (h₃ : ∀ s c, QCR (mid₂ s c) Q₃) (h₄ : ∀ s o, QCR (post₁ s o) Q₄)
    (hs₂ : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) (hs₄ : ∀ s o, ShortClaims tLayout.n (post₁ s o))
    (simW : Bool) (st₁ : σ₁) (D : Fin wLayout.dataDim → K) :
    Inv (E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qo + Q₃)) +
        (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qo))) (4 * 2 ^ height wLayout.n) OkOut
      (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)) := by
  have hm := queryCost_midE hqc mid₁ mid₂ h₂ h₃ st₁
  have hsh := midE_short mid₁ mid₂ hs₂ st₁
  unfold bodyX bodyR
  generalize hM : sampleWords wLayout.maskDim = M
  have hMc : QCR M 0 := qcr_of_sampleWords_eq hM
  have hoc := inv_oneCommitW simW
  have hso := fun (h : Hd5) (hh : WHd h) (c : Commitment) (claim : Claim) (hl : claim.point.length ≤ wLayout.n) ↦
    inv_simOpenW hh c hl
  generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = cc at hoc ⊢
  generalize V5zCore.PlainZkTable.qpo wLayout.n = qp at hso ⊢
  generalize 4 * 2 ^ height wLayout.n = MM at hso ⊢
  refine (Inv.bind (k := 0) (m := 0) (k' := cc + (Q₂ + (qo + Q₃)) + (qp + (Q₄ + qo))) (m' := MM) (P' := OkOut)
    (inv_liftSim hMc) fun r _ ↦ ?_).mono (by omega) (by omega) (fun _ h ↦ h)
  generalize (wLayout.table D r).toArray = T
  refine (Inv.bind (k := cc) (m := 0) (k' := (Q₂ + (qo + Q₃)) + (qp + (Q₄ + qo))) (m' := MM) (P' := OkOut)
    (hoc T) fun p hp ↦ ?_).mono (by omega) (by omega) (fun _ h ↦ h)
  refine (Inv.bind (k := Q₂ + (qo + Q₃)) (m := 0) (k' := qp + (Q₄ + qo)) (m' := MM) (P' := OkOut)
    (inv_liftSim (hm p.2)) fun e he ↦ ?_).mono (by omega) (by omega) (fun _ h ↦ h)
  rcases e with b | ⟨q, c, claim⟩
  · exact (inv_pure _).mono (Nat.zero_le _) (Nat.zero_le _) fun a ha x hx ↦ by subst ha; cases hx
  · dsimp only
    exact (Inv.bind (k := qp) (m := MM) (k' := Q₄ + qo) (m' := 0) (P' := OkOut)
      (hso p.1 hp c claim (hsh p.2 q c claim he)) fun o _ ↦ inv_postPre post₁ hqo h₄ hs₄ q o).mono
      (by omega) (by omega) (fun _ h ↦ h)

end Inv

/-! ### The conflicts' bound from the edges' conflicts alone -/

section NoConfW

open V5zCore.PlainZkTable.Emulate (cInv)

/-- **A conflict of `T`'s leaves**: at `T`'s programming, an edge of `T`'s leaves and an edge of the run's or of the
programmed ones share an input or an output and differ. -/
def ConfT {σ₄ : Type} (z : (Bool ⊕ TIn σ₄) × SimState) : Prop := ∃ x, z.1 = .inr x ∧ ¬ NoConf (vOf x) z.2.2 z.2.1

/-- **The edges' conflicts' bound**: in either world, for every environment of at most `Q` calls with short claims,
`T`'s leaves conflict with probability at most `κ Q`. The one probabilistic statement left (the chain answers'
collisions and the leaves' first blocks, `PlainZkTable.sum_class_start_le`). -/
def NoConfBoundW (qo : ℕ) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[ConfT (σ₄ := σ₄) z] ≤ κ Q

/-- The calls and edges besides the environment's: `W`'s commitment and opening, `T`'s and `W`'s leaves. -/
def cW : ℕ := E2ECompleteness.Pcs.Cost.comCost wLayout.n + V5zCore.PlainZkTable.qpo wLayout.n +
  4 * 2 ^ height tLayout.n + 4 * 2 ^ height wLayout.n

set_option linter.constructorNameAsVariable false in
theorem confBoundW_of_noConf {qo Lmax : ℕ} {κ : ℕ → ℝ≥0∞} (hqc : ∀ tt, QCR (tCommitM tt) qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (hN : NoConfBoundW qo κ) :
    ConfBoundW qo Lmax fun Q ↦ (if Q + cW ≤ Lmax then 0 else 1) + κ Q := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  have hI := inv_bodyX post₁ hqc hqo mid₁ mid₂ h₂ h₃ h₄ hs₂ hs₄ simW y.1 y.2
  unfold Inv at hI
  have hI2 := hI (E₀, [])
  have hC := hN mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  beta_reduce
  unfold cW
  generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = cc at hI2 ⊢
  generalize V5zCore.PlainZkTable.qpo wLayout.n = qp at hI2 ⊢
  generalize 4 * 2 ^ height wLayout.n = MW at hI2 ⊢
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, []) = X at hI2 hC ⊢
  split_ifs with hQ
  · rw [zero_add]
    refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hb ↦ ?_) hC
    obtain ⟨hl1, hl2, hok⟩ := hI2 z hz
    rcases z with ⟨b | x, s'⟩
    · exact hb.elim
    · refine ⟨x, rfl, fun hNC ↦ hb ⟨hok x rfl, hNC, ?_⟩⟩
      have hv := length_vOf x
      simp only [List.length_nil, zero_add] at hl1 hl2
      generalize 4 * 2 ^ height tLayout.n = MT at hQ hv ⊢
      omega
  · exact le_add_right (prEvent_le_one _)

/-- **`W`'s step's error** from `AdaptOne`'s `ε` and the leaves' conflicts' `κ`, at `Lmax = 2^1599`: the two
emulations `2 (2 Q · 4 · 2^23 / (2^1600 − 2^1599) + [Q + cW > 2^1599] + κ Q)`. -/
def epsW (ε κ : ℕ → ℝ≥0∞) (Q : ℕ) : ℝ≥0∞ :=
  ε Q + 2 * (2 * Q * ((4 * 2 ^ height tLayout.n : ℕ) * cInv KeccakState (2 ^ 1599)) +
    ((if Q + cW ≤ 2 ^ 1599 then 0 else 1) + κ Q))

/-- **`AdaptiveSimW2` from `AdaptOne wLayout` and the edges' conflicts' bound**, `T`'s operations counted `qoT`
each: within `epsW ε κ Q` plus `W`'s bad opening. -/
theorem adaptiveSimW2_of_noConf {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hN : NoConfBoundW qoT κ) :
    AdaptiveSimW2 good true qoT (epsW ε κ) :=
  adaptiveSimW2_of_conf hA (by rw [MerkleHide.KeccakLeaf.card_keccakState]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    (confBoundW_of_noConf (fun tt ↦ (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _)))
      (fun tree t c cl hv ↦ (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)) hN)

/-- **`StepW` from `AdaptOne wLayout` and the leaves' conflicts' bound** (`stepW_goodW`). -/
theorem stepW_of_noConf (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre) (hN : NoConfBoundW qoT κ) :
    StepW fun Q ↦ epsW ε κ (4 * Q + QrWT) + δT :=
  stepW_goodW hW (adaptiveSimW2_of_noConf hA hN)

end NoConfW

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.adaptiveSimW2_of_adaptOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.adaptiveSimW2_of_adaptOne

/-- info: 'V5z.StepWT.GlueW.adaptiveSimW2_of_conf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.adaptiveSimW2_of_conf

/-- info: 'V5z.StepWT.GlueW.adaptiveSimW2_of_noConf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.adaptiveSimW2_of_noConf

/-- info: 'V5z.StepWT.GlueW.stepW_of_noConf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_of_noConf
