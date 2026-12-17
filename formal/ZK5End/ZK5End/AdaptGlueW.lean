-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `AdaptiveSimW2` from the single-table statement `AdaptOne` at
-- `W`'s layout. `T`'s programmed leaves are kept private (`PlainZkTable.Emulate`).
import ZK5End.AdaptOne
import ZK5End.StepWTAxioms

/-!
# `StepW`'s single-table statement from `AdaptOne wLayout`

In `W`'s step (`T` simulated first) the run around `W` is: the prefix (`pre₀`, the mask, `pre₁`), `W` committed,
`mid₁`, `T` committed (simulated: a model computation, `tCommitM`), `mid₂`, `W` opened, `post₁`, `T` opened
(simulated: a fake table, **its leaves programmed**, then the honest prover), `post₂`. The part after `W`'s opening
is not a computation of the model: it programs edges. It is replaced by one that keeps `T`'s edges private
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
    (h : ∀ x, Within (A x) (B x) (f x)) :
    Within (M >>= A) (M >>= B) (∑' x, Pr{let y ← M}[y = x] * f x) := by
  constructor
  · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x ↦ ?_
    rw [← mul_add]
    gcongr
    exact (h x).1
  · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x ↦ ?_
    rw [← mul_add]
    gcongr
    exact (h x).2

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

theorem layoutOf_T : layoutOf tLayout.n = tLayout := by
  simp [layoutOf, V5zCore.wLayout_n, V5zCore.tLayout_n]

/-- **`T`'s programmed edges**: every leaf's chain of the table onto the chain answers. -/
def VT (table : Array K) (ys : Array (Array KeccakState)) : PE :=
  (List.range (2 ^ height tLayout.n)).flatMap fun i ↦
    MerkleHide.KeccakLeaf.keccakChain.edges (stackWordFast tLayout.n logInvRate table i) (ysAt ys i)

/-- `T`'s opening's inputs: its handle's data, the environment's state, the commitment, the claim, the table. -/
abbrev TIn (σ₄ : Type) : Type := TH × σ₄ × Commitment × Claim × Array K

variable {σ₁ σ₂ σ₃ σ₄ : Type}

/-- The edges `T`'s opening programs. -/
def vOf (x : TIn σ₄) : PE := VT x.2.2.2.2 x.1.1

/-- **`T`'s opening after its leaves**: the honest prover on the table with the committed levels, then
`post₂`. -/
def tTail (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (x : TIn σ₄) :
    OracleComp RandomPermutationOracles Bool :=
  proveClaimWith queryPermutation nonceFuel
      ⟨height tLayout.n, stackWordFast tLayout.n logInvRate x.2.2.2.2, x.1.2.1.toArray⟩ x.2.2.2.2 x.2.2.1
      x.2.2.2.1 >>= post₂ x.2.1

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

/-- **`W`'s `post`, `T`'s leaves kept private**: `post₁`, `T`'s fake table, its opening under `emulate`, `post₂`. -/
def postE (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (q : σ₃ × TH)
    (o : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool := do
  let e₃ ← post₁ q.1 o
  match e₃ with
  | .inl b => pure b
  | .inr (st₄, cT, clT) => do
    let table ← fakeTable tLayout clT q.2.2.2 cT.ood
    simulateQ (emulate (vOf (q.2, st₄, cT, clT, table))) (tTail post₂ (q.2, st₄, cT, clT, table))

/-- **`W`'s `post`, run to `T`'s fake table**. -/
def postPre (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (q : σ₃ × TH) (o : Option Compile.Proof) : StateT SimState ProbComp (Bool ⊕ TIn σ₄) := do
  let e₃ ← liftSim (post₁ q.1 o)
  match e₃ with
  | .inl b => pure (.inl b)
  | .inr (st₄, cT, clT) => do
    let table ← liftSim (fakeTable tLayout clT q.2.2.2 cT.ood)
    pure (.inr (q.2, st₄, cT, clT, table))

/-- **`W`'s `post` as the hybrid runs it**: `post₁`, `T` opened by the plain simulator (its leaves programmed),
`post₂`. -/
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
  · simp only [bind_assoc, pure_bind, progK, thd, simOpen, layoutOf_T]
    refine bind_congr fun table ↦ ?_
    simp only [programLeaves, tTail, liftSim, simulateQ_bind]
    rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel
        ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT) =
      proveClaimWith simPerm nonceFuel
        ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT
      from proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]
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
theorem adaptOneBody_eq (simX : Bool) {σ : Type} (D : Fin wLayout.dataDim → K)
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
  (adaptOneBody_eq post₁ post₂ simW (σ := σ₃) D (midE mid₁ mid₂ st₁)).symm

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

end

end V5z.StepWT.GlueW
