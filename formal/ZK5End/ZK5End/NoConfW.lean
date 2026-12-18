-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `NoConfBoundW` discharged, the last hypothesis of `W`'s step
-- reduction (`AdaptGlueW.lean`). The uniform-word counting follows `MaskUniform.lean`'s `prEvent_affine`.
import ZK5End.AdaptGlueW
import ZK5End.AdaptCutYs
import ZK5End.MaskUniform
import ZK5End.StepRevealMass
import ZK5End.ValuesClose
import Coupling.Indist
import PlainZkTable.PrefixWhir
import PlainZkTable.RepresentRun

/-!
# `T`'s leaves conflict with the run's edges with negligible probability

`NoConfBoundW` asks: in `W`'s single-table run (`bodyX`, which ends with `T`'s proof), `T`'s programmed edges
`vOf x` (the Keccak-256 chains of the leaves `T`'s proof opens, `revOpen`, of `T`'s fake table onto `T`'s simulated
chain answers `ys`) share an input or an output with an edge of the run or with `W`'s programmed edges (`ConfT`)
with probability at most `κ Q`. Every edge of a leaf's chain is an input and an output whose **capacity** (lanes
`17 … 24`, which absorbing a block leaves alone, `cap_absorbIn`) is a chain answer's, except the first input, which
is the leaf's first block (`keccakChain.start`). So a conflict is (`conf_cases`):

* **a chain answer's capacity on an edge's input or output** (`CapBad i k`): leaf `i`'s answer `k` has the capacity of
  one of the edges' inputs or outputs. The capacities are never revealed (only `ys_{i,3}`'s first four lanes, the
  digests, are; `T`'s prover and `revOpen` read the levels only), so they are **deferred**: XORing a fresh uniform
  `H` into one answer's capacity (`modYs`, `shiftH`) leaves the chain answers' law (`modYs_ysDist`) and their
  digests (`digestsOf_modYs`), hence the commitment's run (`tCommit_deq`), and the whole run moves `ys` alone
  (`bodyX_map`): `run_shift`. Averaged over `H` the capacity is uniform given the run: `2 · |edges| · 2^-512`
  (`capBad_le`).
* **an opened leaf's first block on an edge's input** (`StartBad`): **a hypothesis** (`StartBoundW ρ`). `simOpen`
  runs `T`'s prover on the fake table before programming the opened leaves, so the edges depend on the table (the
  earlier argument, the fake table drawn last, no longer applies). What it needs: the environment's edges, drawn
  before the table, are met by a leaf's first block with mass `|E| · 2^-1088` each (`prEvent_start_le`, kept), and
  `T`'s prover's calls do not hit an opened leaf's first input (a Schwartz–Zippel bound over the folding challenges).

**`noConfBoundW_of_start : StartBoundW ρ → Monotone ρ → NoConfBoundW qoT (κW ρ)`**,
`κW ρ Q = ρ (Q + cW) + (Q + cW) · 8 · 2^23 · 2^-512` (`κW_le`: `≤ ρ (Q + cW) + (Q + 2^48) · 2^-486`), and
**`stepW_closed`**: `StepW` from `C5.WiringCheck5`, `AdaptOne wLayout` and `StartBoundW ρ`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep coinsOf cwDist c64 prEvent_cwDist evalDistEq_of_const prEvent_mapM_const)
open V5zCore.PlainZkTable.Emulate (PE NoConf)
open MerkleHide.KeccakLeaf (keccakChain absorbIn firstState firstState_injective)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### Generic: equal in distribution from every state, a union over a list -/

/-- Two stateful computations equal in distribution from every state. -/
def DEq {α : Type} (A B : StateT SimState ProbComp α) : Prop := ∀ s, A.run s =ᵈ B.run s

theorem DEq.refl' {α : Type} (A : StateT SimState ProbComp α) : DEq A A := fun _ ↦ EvalDistEq.rfl

theorem DEq.bind {α β : Type} {A B : StateT SimState ProbComp α} {f g : α → StateT SimState ProbComp β}
    (h : DEq A B) (hfg : ∀ a, DEq (f a) (g a)) : DEq (A >>= f) (B >>= g) := fun s ↦ by
  rw [StateT.run_bind, StateT.run_bind]
  exact (h s).bind fun w ↦ hfg w.1 w.2

theorem liftSim_bind' {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) : liftSim (X >>= f) = liftSim X >>= fun a ↦ liftSim (f a) := by
  simp only [liftSim, simulateQ_bind]

theorem liftSim_map' {α β : Type} (X : OracleComp RandomPermutationOracles α) (f : α → β) :
    liftSim (f <$> X) = f <$> liftSim X := by
  simp only [liftSim, simulateQ_map]

/-- **A union over a list**: at most its length times a bound of each event. -/
theorem prEvent_exists_mem_list_le {α ι : Type} (mx : ProbComp α) (l : List ι) (p : ι → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ e ∈ l, Pr{let x ← mx}[p e x] ≤ ε) : Pr{let x ← mx}[∃ e ∈ l, p e x] ≤ l.length * ε := by
  classical
  calc Pr{let x ← mx}[∃ e ∈ l, p e x] = Pr{let x ← mx}[∃ e ∈ l.toFinset, p e x] := by
        simp only [List.mem_toFinset]
    _ ≤ ∑ e ∈ l.toFinset, Pr{let x ← mx}[p e x] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _e ∈ l.toFinset, ε := Finset.sum_le_sum fun e he ↦ h e (List.mem_toFinset.1 he)
    _ = l.toFinset.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ l.length * ε := by gcongr; exact_mod_cast List.toFinset_card_le l

/-! ### The capacity, and a shift of it -/

/-- **The capacity of a state**: its last eight lanes, which absorbing a block leaves alone. -/
def cap (s : KeccakState) : Fin 8 → UInt64 := fun j ↦ s[17 + j.val]'(by omega)

theorem cap_absorbIn (s : KeccakState) (b : List UInt8) : cap (absorbIn s b) = cap s := by
  funext j
  simp only [cap]
  rw [MerkleHide.KeccakLeaf.absorbIn_getElem _ _ _ (by omega), if_neg (by omega)]

/-- **The capacity moved by `H`**: lane `17 + j` XORed with `H`'s word `j`. -/
def shiftH (H : List UInt64) (s : KeccakState) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ if 17 ≤ i.val then s[i] ^^^ H.getD (i.val - 17) 0 else s[i]

theorem getElem_shiftH (H : List UInt64) (s : KeccakState) (i : ℕ) (hi : i < 25) :
    (shiftH H s)[i] = if 17 ≤ i then s[i] ^^^ H.getD (i - 17) 0 else s[i] := by
  simp [shiftH]

theorem shiftH_shiftH (H : List UInt64) (s : KeccakState) : shiftH H (shiftH H s) = s := by
  ext i hi
  rw [getElem_shiftH _ _ _ hi, getElem_shiftH _ _ _ hi]
  split_ifs <;> simp [UInt64.xor_assoc]

theorem out_shiftH (H : List UInt64) (s : KeccakState) : keccakChain.out (shiftH H s) = keccakChain.out s := by
  ext i hi
  rw [MerkleHide.KeccakLeaf.out_getElem _ _ hi, MerkleHide.KeccakLeaf.out_getElem _ _ hi,
    getElem_shiftH _ _ _ (by omega), if_neg (by omega)]

theorem cap_shiftH (H : List UInt64) (s : KeccakState) (j : Fin 8) :
    cap (shiftH H s) j = s[17 + j.val]'(by omega) ^^^ H.getD j.val 0 := by
  simp only [cap]
  rw [getElem_shiftH _ _ _ (by omega), if_pos (by omega)]
  simp

/-! ### The uniform state, invariant under the shift -/

/-- A uniform state from the model's coins. -/
def csD : ProbComp KeccakState := simulateQ coinsOf coinState

theorem csD_eq : csD = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
    ((List.range 25).mapM fun _ ↦ cwDist) := by
  simp only [csD, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

theorem mem_support_mapM_of {δ β : Type} (X : ProbComp β) :
    ∀ (l : List δ) (bs : List β), bs ∈ support (l.mapM fun _ ↦ X) → ∀ b ∈ bs, b ∈ support X
  | [], bs, h => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
    simp [h]
  | d :: l, bs, h => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact mem_support_mapM_of X l as has b hb

/-- **Every state has mass `c64^25`.** -/
theorem prEvent_csD (s : KeccakState) : Pr{let x ← csD}[x = s] = c64 ^ 25 := by
  rw [csD_eq, prEvent_map]
  have h : Pr{let w ← (List.range 25).mapM fun _ ↦ cwDist}[
      (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState) = s] =
      Pr{let w ← (List.range 25).mapM fun _ ↦ cwDist}[w = s.toList] := by
    refine prEvent_congr_of_support _ _ _ fun w hw ↦ ?_
    have hl : w.length = 25 := by
      simpa using V5z.MaskUniform.length_of_mem_support_mapM cwDist (List.range 25) w hw
    constructor
    · intro h
      subst h
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    · intro h
      subst h
      ext i hi
      simp [List.getD_eq_getElem?_getD, hi]
  rw [h, prEvent_mapM_const cwDist _ _ (by simp)]
  simp [prEvent_cwDist]
  ring

/-- **The shift keeps the uniform state uniform.** -/
theorem shiftH_csD (H : List UInt64) : shiftH H <$> csD =ᵈ csD := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  intro s
  rw [prEvent_map, prEvent_csD]
  have e : ∀ x, shiftH H x = s ↔ x = shiftH H s := fun x ↦
    ⟨fun h ↦ by rw [← h, shiftH_shiftH], fun h ↦ by rw [h, shiftH_shiftH]⟩
  simp only [e]
  exact prEvent_csD _

/-- The shifts' law: eight uniform words. -/
def hD : ProbComp (List UInt64) := (List.range 8).mapM fun _ ↦ cwDist

/-- **A shifted capacity takes a given value with mass at most `c64^8`.** -/
theorem prEvent_cap_shiftH (s : KeccakState) (c : Fin 8 → UInt64) :
    Pr{let H ← hD}[cap (shiftH H s) = c] ≤ c64 ^ 8 := by
  set t : List UInt64 := List.ofFn fun j : Fin 8 ↦ s[17 + j.val]'(by omega) ^^^ c j
  calc Pr{let H ← hD}[cap (shiftH H s) = c] ≤ Pr{let H ← hD}[H = t] := by
        refine prEvent_mono_of_support _ _ _ fun H hH h ↦ ?_
        have hl : H.length = 8 := by
          simpa using V5z.MaskUniform.length_of_mem_support_mapM cwDist (List.range 8) H hH
        apply List.ext_getElem (by simp [hl, t])
        intro j h1 h2
        have hj := congrFun h ⟨j, by omega⟩
        rw [cap_shiftH] at hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hj
        simp only [t, List.getElem_ofFn]
        rw [← hj, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
    _ = c64 ^ 8 := by
        rw [hD, prEvent_mapM_const cwDist _ _ (by simp [t])]
        simp [prEvent_cwDist, t]
        ring

/-! ### One chain answer moved, the chain answers' law kept -/

/-- Lists of lists as `sampleYs`'s arrays. -/
def ofLists (ls : List (List KeccakState)) : Array (Array KeccakState) := (ls.map List.toArray).toArray

/-- **One answer moved** (answer `k₀` of leaf `i₀`), on lists. -/
def modL (i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (ls : List (List KeccakState)) : List (List KeccakState) :=
  ls.modify i₀ fun l ↦ l.modify k₀ g

/-- **One answer moved** (answer `k₀` of leaf `i₀`), the others kept, on `N` leaves of four answers. -/
def modYs (N i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (ys : Array (Array KeccakState)) :
    Array (Array KeccakState) :=
  ofLists (List.ofFn fun i : Fin N ↦ List.ofFn fun k : Fin 4 ↦
    if i.val = i₀ ∧ k.val = k₀ then g (ysAt ys i k) else ysAt ys i k)

theorem ysAt_ofLists (ls : List (List KeccakState)) (i : ℕ) (k : Fin 4) :
    ysAt (ofLists ls) i k = ((ls[i]?.getD [])[k.val]?).getD default := by
  unfold ysAt ofLists
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases ls[i]? <;> simp

theorem ysAt_modYs (N i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (ys : Array (Array KeccakState)) {i : ℕ}
    (hi : i < N) (k : Fin 4) :
    ysAt (modYs N i₀ k₀ g ys) i k = if i = i₀ ∧ k.val = k₀ then g (ysAt ys i k) else ysAt ys i k := by
  rw [modYs, ysAt_ofLists]
  simp [List.getElem?_ofFn, hi]
  fin_cases k <;> simp

theorem modYs_ofLists (N i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (ls : List (List KeccakState))
    (hl : ls.length = N) (h4 : ∀ l ∈ ls, l.length = 4) :
    modYs N i₀ k₀ g (ofLists ls) = ofLists (modL i₀ k₀ g ls) := by
  unfold modYs
  congr 1
  apply List.ext_getElem (by simp [modL, hl])
  intro i h1 h2
  have hi : i < ls.length := by simpa [modL] using h2
  have hl4 : ls[i].length = 4 := h4 _ (List.getElem_mem hi)
  rw [List.getElem_ofFn]
  simp only [modL, List.getElem_modify]
  apply List.ext_getElem (by split_ifs <;> simp [hl4])
  intro k hk1 hk2
  have hk : k < 4 := by simpa using hk1
  rw [List.getElem_ofFn, ysAt_ofLists]
  simp only [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem (show k < ls[i].length by
    omega)]
  by_cases hi₀ : i₀ = i
  · subst hi₀
    simp only [true_and, if_true, List.getElem_modify]
    by_cases hk₀ : k₀ = k
    · subst hk₀; simp
    · simp [hk₀, Ne.symm hk₀]
  · simp [hi₀, Ne.symm hi₀]

/-- **Moving one draw of a list of independent draws by a law-preserving map keeps the law.** -/
theorem mapM_modify {δ β : Type} (F : ProbComp β) (g : β → β) (hg : g <$> F =ᵈ F) :
    ∀ (l : List δ) (i : ℕ), (fun bs ↦ bs.modify i g) <$> l.mapM (fun _ ↦ F) =ᵈ l.mapM (fun _ ↦ F)
  | [], i => by simp
  | d :: l, 0 => by
    simp only [List.mapM_cons, map_bind, map_pure, List.modify_zero_cons]
    rw [show (F >>= fun b ↦ l.mapM (fun _ ↦ F) >>= fun bs ↦ pure (g b :: bs)) =
      (g <$> F) >>= fun b ↦ l.mapM (fun _ ↦ F) >>= fun bs ↦ pure (b :: bs) by rw [bind_map_left]]
    exact hg.bind_left _
  | d :: l, i + 1 => by
    simp only [List.mapM_cons, map_bind, map_pure, List.modify_succ_cons]
    refine EvalDistEq.bind_right _ fun b ↦ ?_
    rw [bind_pure_comp, bind_pure_comp]
    rw [show (fun bs ↦ b :: bs.modify i g) <$> l.mapM (fun _ ↦ F) =
      (fun bs ↦ b :: bs) <$> ((fun bs ↦ bs.modify i g) <$> l.mapM (fun _ ↦ F)) by rw [Functor.map_map]]
    exact (mapM_modify F g hg l i).map _

/-- The chain answers' draws as lists. -/
def ysL (N : ℕ) : ProbComp (List (List KeccakState)) := (List.range N).mapM fun _ ↦ (List.range 4).mapM fun _ ↦ csD

theorem ysDist_eq (N : ℕ) : ysDist N = ofLists <$> ysL N := by
  simp only [ysDist, sampleYs, ysL, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

theorem shape_of_mem_ysL {N : ℕ} {ls : List (List KeccakState)} (h : ls ∈ support (ysL N)) :
    ls.length = N ∧ ∀ l ∈ ls, l.length = 4 := by
  refine ⟨by simpa using V5z.MaskUniform.length_of_mem_support_mapM _ (List.range N) ls h, fun l hl ↦ ?_⟩
  simpa using V5z.MaskUniform.length_of_mem_support_mapM csD (List.range 4) l
    (mem_support_mapM_of _ (List.range N) ls h l hl)

/-- **Moving one chain answer by a law-preserving map keeps the chain answers' law.** -/
theorem modYs_ysDist (N i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (hg : g <$> csD =ᵈ csD) :
    modYs N i₀ k₀ g <$> ysDist N =ᵈ ysDist N := by
  rw [ysDist_eq, Functor.map_map]
  have h1 : (modYs N i₀ k₀ g ∘ ofLists) <$> ysL N =ᵈ (ofLists ∘ modL i₀ k₀ g) <$> ysL N := by
    simp only [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_congr_of_support _ fun ls hls ↦ ?_
    obtain ⟨hl, h4⟩ := shape_of_mem_ysL hls
    simp only [Function.comp_apply, modYs_ofLists N i₀ k₀ g ls hl h4]
    exact EvalDistEq.rfl
  refine h1.trans ?_
  rw [show (ofLists ∘ modL i₀ k₀ g) <$> ysL N = ofLists <$> (modL i₀ k₀ g <$> ysL N) by rw [Functor.map_map]; rfl]
  exact EvalDistEq.map_congr _ (mapM_modify _ _ (mapM_modify csD g hg _ k₀) _ i₀)

theorem digestsOf_ofLists (ls : List (List KeccakState)) :
    digestsOf (ofLists ls) = (ls.map fun l ↦ keccakChain.out (l.toArray.getD 3 default)).toArray := by
  simp [digestsOf, ofLists, List.map_toArray]

/-- **The digests are kept** when the moving map keeps the digest. -/
theorem digestsOf_modYs (N i₀ k₀ : ℕ) (g : KeccakState → KeccakState) (hg : ∀ y, keccakChain.out (g y) =
    keccakChain.out y) {ys : Array (Array KeccakState)} (hys : ys ∈ support (ysDist N)) :
    digestsOf (modYs N i₀ k₀ g ys) = digestsOf ys := by
  rw [ysDist_eq, support_map] at hys
  obtain ⟨ls, hls, rfl⟩ := hys
  obtain ⟨hl, h4⟩ := shape_of_mem_ysL hls
  rw [modYs_ofLists N i₀ k₀ g ls hl h4, digestsOf_ofLists, digestsOf_ofLists]
  congr 1
  apply List.ext_getElem (by simp [modL])
  intro i h1 h2
  simp only [List.getElem_map, modL, List.getElem_modify]
  split_ifs
  · simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_modify]
    cases (ls[i]'(by simpa [modL] using h1))[3]? <;> split_ifs <;> simp [hg]
  · rfl

/-! ### `T`'s commitment, its chain answers moved -/

/-- `tCommitM` at any size. -/
def tCommitG (N ht μ : ℕ) (tt : Array K) : OracleComp RandomPermutationOracles (TH × Commitment) := do
  let ys ← sampleYs N
  let digests : Array Digest := ys.map fun y ↦ keccakChain.out (y.getD 3 default)
  let levels ← levelsM queryPermutation ht digests
  let root : Digest := (levels.toArray.getD ht #[]).getD 0 default
  let z ← oodPointWith queryPermutation μ root
  return ((ys, levels, z), ⟨root, tableEval tt z⟩)

theorem tCommitM_eq (tt : Array K) :
    tCommitM tt = tCommitG (2 ^ height tLayout.n) (height tLayout.n) tLayout.n tt := by
  unfold tCommitM
  rfl

/-- `T`'s handle's chain answers moved. -/
def thMap (φ : Array (Array KeccakState) → Array (Array KeccakState)) (h : TH) : TH := (φ h.1, h.2)

/-- **The commitment with its chain answers moved by a law- and digest-preserving map**, in distribution. -/
theorem tCommit_deq (N ht μ : ℕ) (φ : Array (Array KeccakState) → Array (Array KeccakState))
    (hφ : φ <$> ysDist N =ᵈ ysDist N) (hdg : ∀ ys ∈ support (ysDist N), digestsOf (φ ys) = digestsOf ys)
    (tt : Array K) :
    DEq (liftSim (Prod.map (thMap φ) id <$> tCommitG N ht μ tt)) (liftSim (tCommitG N ht μ tt)) := by
  intro s
  set Rest : Array Digest → Array (Array KeccakState) → OracleComp RandomPermutationOracles (TH × Commitment) :=
    fun d ys ↦ do
      let levels ← levelsM queryPermutation ht d
      let root : Digest := (levels.toArray.getD ht #[]).getD 0 default
      let z ← oodPointWith queryPermutation μ root
      return ((ys, levels, z), ⟨root, tableEval tt z⟩) with hRest
  have h1 : tCommitG N ht μ tt = sampleYs N >>= fun ys ↦ Rest (digestsOf ys) ys := rfl
  have h2 : Prod.map (thMap φ) id <$> tCommitG N ht μ tt = sampleYs N >>= fun ys ↦ Rest (digestsOf ys) (φ ys) := by
    rw [h1, map_bind]
    refine bind_congr fun ys ↦ ?_
    simp only [hRest, map_bind, map_pure]
    rfl
  rw [h2, h1, liftSim_bind', liftSim_bind', StateT.run_bind, StateT.run_bind, indep_sampleYs N s,
    bind_map_left, bind_map_left]
  dsimp only
  set G : Array (Array KeccakState) → ProbComp ((TH × Commitment) × SimState) :=
    fun y ↦ (liftSim (Rest (digestsOf y) y)).run s with hG
  refine (EvalDistEq.bind_congr_of_support (g := fun ys ↦ G (φ ys)) _ fun ys hys ↦ ?_).trans ?_
  · rw [hG]
    dsimp only
    rw [hdg ys hys]
  · have h3 := hφ.bind_left G
    rw [bind_map_left] at h3
    exact h3

/-! ### `W`'s run, `T`'s chain answers moved -/

variable {σ₁ σ₂ σ₃ σ₄ : Type}

/-- **`midE` with `T`'s commitment a parameter.** -/
def midG (tc : Array K → OracleComp RandomPermutationOracles (TH × Commitment))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) (c : Commitment) : OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim)) := do
  let e₁ ← mid₁ st₁ c
  match e₁ with
  | .inl b => pure (.inl b)
  | .inr (st₂, tt) => do
    let p ← tc tt
    let e₂ ← mid₂ st₂ p.2
    match e₂ with
    | .inl b => pure (.inl b)
    | .inr (st₃, cW, clW) => pure (.inr ((st₃, p.1), cW, clW))

theorem midE_eq_midG (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) : midE mid₁ mid₂ st₁ = midG tCommitM mid₁ mid₂ st₁ := rfl

/-- `mid`'s outcome, `T`'s chain answers moved. -/
def midMap (φ : Array (Array KeccakState) → Array (Array KeccakState)) :
    Bool ⊕ ((σ₃ × TH) × Commitment × Claim) → Bool ⊕ ((σ₃ × TH) × Commitment × Claim) :=
  Sum.map id fun y ↦ ((y.1.1, thMap φ y.1.2), y.2)

/-- The run's outcome, `T`'s chain answers moved. -/
def outMap (φ : Array (Array KeccakState) → Array (Array KeccakState)) : Bool ⊕ TIn σ₄ → Bool ⊕ TIn σ₄ :=
  Sum.map id fun x ↦ (thMap φ x.1, x.2)

theorem midG_map (φ : Array (Array KeccakState) → Array (Array KeccakState))
    (tc : Array K → OracleComp RandomPermutationOracles (TH × Commitment))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) (c : Commitment) :
    midG (fun tt ↦ Prod.map (thMap φ) id <$> tc tt) mid₁ mid₂ st₁ c = midMap φ <$> midG tc mid₁ mid₂ st₁ c := by
  unfold midG
  simp only [map_bind]
  refine bind_congr fun e₁ ↦ ?_
  rcases e₁ with b | ⟨st₂, tt⟩
  · simp [midMap]
  · simp only [bind_map_left, map_bind]
    refine bind_congr fun p ↦ bind_congr fun e₂ ↦ ?_
    rcases e₂ with b | ⟨st₃, cW, clW⟩
    · simp [midMap]
    · simp [midMap]

variable (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))

theorem postPre_thMap (φ : Array (Array KeccakState) → Array (Array KeccakState)) (q : σ₃ × TH)
    (o : Option Compile.Proof) : postPre post₁ (q.1, thMap φ q.2) o = outMap φ <$> postPre post₁ q o := by
  unfold postPre
  simp only [map_bind]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · simp [outMap]
  · simp only [map_bind, map_pure, liftSim_map']
    rfl

/-- **The run moves `T`'s chain answers alone**: with `T`'s commitment's answers moved, the run is the run with its
outcome's moved. -/
theorem bodyX_map (simX : Bool) (D : Fin wLayout.dataDim → K) (φ : Array (Array KeccakState) → Array (Array KeccakState))
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim))) :
    bodyX simX D (fun c ↦ midMap φ <$> mid c) (postPre post₁) =
      outMap (σ₄ := σ₄) φ <$> bodyX simX D mid (postPre post₁) := by
  unfold bodyX bodyR
  simp only [map_bind]
  refine bind_congr fun r ↦ bind_congr fun p ↦ ?_
  rw [liftSim_map', bind_map_left]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · simp [midMap, outMap]
  · simp only [midMap, Sum.map_inr, id]
    rw [map_bind]
    refine bind_congr fun o ↦ ?_
    exact postPre_thMap post₁ φ st o

/-- **The run is a congruence** for `mid` equal in distribution from every state. -/
theorem bodyX_deq (simX : Bool) {σ γ : Type} (D : Fin wLayout.dataDim → K)
    (mid mid' : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ γ))
    (h : ∀ c, DEq (liftSim (mid c)) (liftSim (mid' c))) : DEq (bodyX simX D mid post) (bodyX simX D mid' post) := by
  unfold bodyX bodyR
  exact DEq.bind (DEq.refl' _) fun r ↦ DEq.bind (DEq.refl' _) fun p ↦ DEq.bind (h p.2) fun e ↦ DEq.refl' _

theorem midG_deq (tc tc' : Array K → OracleComp RandomPermutationOracles (TH × Commitment))
    (h : ∀ tt, DEq (liftSim (tc tt)) (liftSim (tc' tt)))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) (c : Commitment) :
    DEq (liftSim (midG tc mid₁ mid₂ st₁ c)) (liftSim (midG tc' mid₁ mid₂ st₁ c)) := by
  unfold midG
  rw [liftSim_bind', liftSim_bind']
  refine DEq.bind (DEq.refl' _) fun e₁ ↦ ?_
  rcases e₁ with b | ⟨st₂, tt⟩
  · exact DEq.refl' _
  · dsimp only
    rw [liftSim_bind', liftSim_bind']
    exact DEq.bind (h tt) fun _ ↦ DEq.refl' _

/-- **Moving `T`'s chain answers by a law- and digest-preserving map does not change any event's probability.** -/
theorem run_shift (N : ℕ) (hN : 2 ^ height tLayout.n = N) (φ : Array (Array KeccakState) → Array (Array KeccakState))
    (hφ : φ <$> ysDist N =ᵈ ysDist N) (hdg : ∀ ys ∈ support (ysDist N), digestsOf (φ ys) = digestsOf ys)
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (simW : Bool) (st₁ : σ₁) (D : Fin wLayout.dataDim → K) (s : SimState)
    (P : (Bool ⊕ TIn σ₄) × SimState → Prop) :
    Pr{let z ← (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s}[P z] =
      Pr{let z ← (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s}[P (Prod.map (outMap φ) id z)] := by
  have hc : ∀ tt, DEq (liftSim (Prod.map (thMap φ) id <$> tCommitM tt)) (liftSim (tCommitM tt)) := fun tt ↦ by
    rw [tCommitM_eq, hN]
    exact tCommit_deq N _ _ φ hφ hdg tt
  have hm := midG_deq _ _ hc mid₁ mid₂ st₁
  have hb := bodyX_deq simW D _ _ (postPre post₁) hm
  rw [funext (midG_map φ tCommitM mid₁ mid₂ st₁), bodyX_map post₁ simW D φ] at hb
  rw [← prEvent_map ((bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s) (Prod.map (outMap φ) id) P]
  have e : Prod.map (outMap φ) id <$> (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s =
      (outMap (σ₄ := σ₄) φ <$> bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s := by
    rw [StateT.run_map]
    rfl
  rw [e, midE_eq_midG]
  exact ((hb s).prEvent_eq P).symm

/-! ### A conflict of `T`'s leaves: a capacity or a first block -/

/-- **Leaf `i`'s chain answer `k` has the capacity of an edge's input or output.** -/
def CapBad (i : ℕ) (k : Fin 4) (z : (Bool ⊕ TIn σ₄) × SimState) : Prop :=
  ∃ x, z.1 = .inr x ∧ ∃ e ∈ z.2.1 ++ z.2.2, cap (ysAt x.1.1 i k) = cap e.1 ∨ cap (ysAt x.1.1 i k) = cap e.2

/-- **An opened leaf's first input** (its first block) **is an edge's input**: a leaf `T`'s proof opens
(`revOpen` against the committed levels). -/
def StartBad (z : (Bool ⊕ TIn σ₄) × SimState) : Prop :=
  ∃ x, z.1 = .inr x ∧
    ∃ i ∈ revList tLayout (revOpen tLayout x.1.2.1.toArray (x.2.2.1, x.2.2.2.1) x.2.2.2.2.2),
    ∃ e ∈ z.2.1 ++ z.2.2, keccakChain.start (stackWordFast tLayout.n logInvRate x.2.2.2.2.1 i) = e.1

/-- A listed leaf is a leaf. -/
theorem lt_of_mem_revList {L : V5zCore.Layout} {R : Finset (Fin (V5zCore.PlainZkTable.nLeaves L))} {i : ℕ}
    (h : i ∈ revList L R) : i < V5zCore.PlainZkTable.nLeaves L := by
  unfold revList at h
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  exact j.isLt

/-- At most `L` edges, the run's and the programmed ones. -/
def Good (L : ℕ) (z : (Bool ⊕ TIn σ₄) × SimState) : Prop := (z.2.1 ++ z.2.2).length ≤ L

/-- **A conflict of `T`'s leaves is a first block on an input or a chain answer's capacity on an edge.** -/
theorem conf_cases (z : (Bool ⊕ TIn σ₄) × SimState) (h : ConfT z) :
    StartBad z ∨ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k z := by
  obtain ⟨x, hx, hnc⟩ := h
  simp only [NoConf] at hnc
  push_neg at hnc
  obtain ⟨e, he, e', he', hor, -⟩ := hnc
  simp only [vOf, List.mem_flatMap] at he
  obtain ⟨i, hiR, he⟩ := he
  have hi : i < 2 ^ height tLayout.n := nLeaves_T ▸ lt_of_mem_revList hiR
  simp only [MerkleHide.Chain.edges, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at he
  obtain ⟨k, rfl⟩ := he
  rcases hor with h1 | h2
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · left
      exact ⟨x, hx, i, hiR, e', he', by simpa [MerkleHide.Chain.inp] using h1⟩
    · right
      refine ⟨i, Finset.mem_range.2 hi, k'.castSucc, x, hx, e', he', Or.inl ?_⟩
      simp only [MerkleHide.Chain.inp, Fin.cases_succ] at h1
      rw [← h1]
      exact (cap_absorbIn _ _).symm
  · right
    exact ⟨i, Finset.mem_range.2 hi, k, x, hx, e', he', Or.inr (congrArg cap h2)⟩

/-! ### The capacities, deferred -/

/-- **A chain answer's capacity on an edge**: at most `2 · L · c64^8` with at most `L` edges. -/
theorem capBad_le (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (simW : Bool) (st₁ : σ₁) (D : Fin wLayout.dataDim → K) (s : SimState) (N : ℕ) (hN : 2 ^ height tLayout.n = N)
    {i₀ : ℕ} (hi₀ : i₀ < N) (k₀ : Fin 4) (Lb : ℕ) :
    Pr{let z ← (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s}[CapBad i₀ k₀ z ∧ Good Lb z] ≤
      Lb * (2 * c64 ^ 8) := by
  generalize hR : (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s = R
  have hsh : ∀ H, Pr{let z ← R}[CapBad i₀ k₀ z ∧ Good Lb z] =
      Pr{let z ← R}[CapBad i₀ k₀ (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z) ∧
        Good Lb (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z)] := fun H ↦ by
    rw [← hR]
    exact run_shift post₁ N hN (modYs N i₀ k₀.val (shiftH H)) (modYs_ysDist N i₀ k₀.val (shiftH H) (shiftH_csD H))
      (fun ys hys ↦ digestsOf_modYs N i₀ k₀.val (shiftH H) (out_shiftH H) hys) mid₁ mid₂ simW st₁ D s
      (fun z ↦ CapBad i₀ k₀ z ∧ Good Lb z)
  have hsum : Pr{let z ← R}[CapBad i₀ k₀ z ∧ Good Lb z] =
      ∑' H, Pr{let y ← hD}[y = H] * Pr{let z ← R}[
        CapBad i₀ k₀ (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z) ∧
        Good Lb (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z)] := by
    simp_rw [← hsh]
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  have hjoint : (∑' H, Pr{let y ← hD}[y = H] * Pr{let z ← R}[
        CapBad i₀ k₀ (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z) ∧
        Good Lb (Prod.map (outMap (modYs N i₀ k₀.val (shiftH H))) id z)]) =
      Pr{let p ← hD >>= fun H ↦ R >>= fun z ↦ pure (H, z)}[
        CapBad i₀ k₀ (Prod.map (outMap (modYs N i₀ k₀.val (shiftH p.1))) id p.2) ∧
        Good Lb (Prod.map (outMap (modYs N i₀ k₀.val (shiftH p.1))) id p.2)] := by
    rw [prEvent_bind_eq_tsum]
    refine tsum_congr fun H ↦ ?_
    rw [bind_pure_comp, prEvent_map]
  rw [hsum, hjoint, (OracleComp.EvalDistEq.bind_bind_swap hD R fun H z ↦ pure (H, z)).prEvent_eq]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z _ ↦ ?_
  rw [bind_pure_comp, prEvent_map]
  rcases z with ⟨e, s'⟩
  rcases e with b | x
  · refine le_trans (prEvent_mono _ _ (fun _ ↦ False) fun H h ↦ ?_) (by simp)
    obtain ⟨⟨x, hx, -⟩, -⟩ := h
    simp [outMap] at hx
  · by_cases hG : (s'.1 ++ s'.2).length ≤ Lb
    · calc _ ≤ Pr{let H ← hD}[∃ e ∈ s'.1 ++ s'.2, cap (shiftH H (ysAt x.1.1 i₀ k₀)) = cap e.1 ∨
              cap (shiftH H (ysAt x.1.1 i₀ k₀)) = cap e.2] := by
            refine prEvent_mono _ _ _ fun H h ↦ ?_
            obtain ⟨⟨x', hx', e', he', h⟩, -⟩ := h
            simp only [Prod.map, outMap, Sum.map_inr, id, Sum.inr.injEq] at hx'
            subst hx'
            simp only [thMap, ysAt_modYs _ _ _ _ _ hi₀, and_self, if_true] at h
            exact ⟨e', he', h⟩
        _ ≤ (s'.1 ++ s'.2).length * (2 * c64 ^ 8) := by
            refine prEvent_exists_mem_list_le _ _ _ fun e _ ↦ (prEvent_or_le _ _ _).trans ?_
            rw [two_mul]
            exact add_le_add (prEvent_cap_shiftH _ _) (prEvent_cap_shiftH _ _)
        _ ≤ Lb * (2 * c64 ^ 8) := by gcongr
    · exact le_trans (prEvent_mono _ _ (fun _ ↦ False) fun H h ↦ hG h.2) (by simp)

/-! ### The first blocks: generic lemmas (for `StartBoundW`) -/

/-- **The run's last step** taken out of `bodyX`. -/
theorem bodyX_bindK (simX : Bool) {σ γ γ' : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ γ))
    (k : Bool ⊕ γ → StateT SimState ProbComp (Bool ⊕ γ')) (hk : ∀ b, k (.inl b) = pure (.inl b)) :
    bodyX simX D mid (fun st o ↦ post st o >>= k) = bodyX simX D mid post >>= k := by
  unfold bodyX bodyR
  simp only [bind_assoc]
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · simp [hk]
  · simp only [bind_assoc]

/-- **The fake table's draw**: the mask words, uniform, the state kept. -/
theorem run_fakeTable (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) (s : SimState) :
    (liftSim (fakeTable L claim z o)).run s =
      (fun r ↦ ((L.table (fakeData L claim.point claim.value)
        (fixMask L (fakeData L claim.point claim.value) z o r)).toArray, s)) <$> wordsDist L.maskDim := by
  unfold fakeTable
  rw [liftSim_bind', StateT.run_bind, indep_sampleWords L.maskDim s, bind_map_left]
  simp only [liftSim, simulateQ_pure, StateT.run_pure, wordsDist, map_eq_bind_pure_comp]
  rfl

/-- **A surjective additive map of the mask words is uniform on `K^m`.** -/
theorem prEvent_hom {n m : ℕ} (f : (Fin n → K) →+ (Fin m → K)) (hf : Function.Surjective f) (c a : Fin m → K) :
    Pr{let x ← wordsDist n}[c + f x = a] = c64 ^ m := by
  classical
  have hmass : ∀ b, Pr{let x ← wordsDist n}[c + f x = b] =
      c64 ^ n * ((Finset.univ.filter fun x ↦ c + f x = b).card : ℝ≥0∞) := by
    intro b
    rw [prEvent_eq_tsum_ite, tsum_fintype]
    simp only [V5z.MaskUniform.prEvent_wordsDist]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ b, (Finset.univ.filter fun x ↦ c + f x = b).card =
      (Finset.univ.filter fun x ↦ c + f x = c).card := by
    intro b
    obtain ⟨t, ht⟩ := hf (b - c)
    refine Finset.card_equiv (Equiv.addRight (-t)) fun x ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, map_add, map_neg, ht]
    constructor <;> intro h <;> linear_combination h
  have h := evalDistEq_of_const ((fun x ↦ c + f x) <$> wordsDist n) (wordsDist m)
    (c64 ^ n * ((Finset.univ.filter fun x ↦ c + f x = c).card : ℝ≥0∞)) (c64 ^ m)
    (fun y ↦ by rw [prEvent_map, hmass, hcard]) (V5z.MaskUniform.prEvent_wordsDist m)
  rw [← prEvent_map (wordsDist n) (fun x ↦ c + f x) (· = a)]
  rw [(evalDistEq_iff_forall_prEvent_eq_output).1 h a, V5z.MaskUniform.prEvent_wordsDist]

/-- **A leaf's first input is the state of its first block.** -/
theorem start_table (L : V5zCore.Layout) (hL : L.n ≤ 64) (D : Fin L.dataDim → K) (m : Fin L.maskDim → K) {i : ℕ}
    (hi : i < V5zCore.PlainZkTable.nLeaves L) :
    keccakChain.start (stackWordFast L.n logInvRate (L.table D m).toArray i) =
      firstState (firstBlock (L.table D m) i) := by
  rw [V5zCore.PlainZkTable.stackWordFast_rowOf L hL D m ⟨i, hi⟩,
    MerkleHide.KeccakLeaf.start_eq_firstState _ (by rw [V5zCore.PlainZkTable.length_rowOf]; norm_num)]
  congr 1

/-- **A leaf's first input from a fake table's mask** takes a given value with mass at most `|E| · c64^17`: the
mask is uniform up to the answer's value, and the leaf's first block is onto `K^17` from it (`BlockFree`). -/
theorem prEvent_start_le (L : V5zCore.Layout) (hL : L.n ≤ 64) (D : Fin L.dataDim → K) (z : List E) (o : E) {i : ℕ}
    (hi : i < V5zCore.PlainZkTable.nLeaves L)
    (hfree : ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i) (x : KeccakState) :
    Pr{let r ← wordsDist L.maskDim}[keccakChain.start
      (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i) = x] ≤
      Fintype.card E * c64 ^ 17 := by
  simp only [start_table L hL D _ hi]
  set Lf : (Fin L.maskDim → K) →+ (Fin 17 → K) :=
    AddMonoidHom.mk' (fun r ↦ firstBlock (L.maskOf r) i) (fun a b ↦ by
      simp only [map_add, V5zCore.Layout.firstBlock_add]) with hLf
  have hsurj : Function.Surjective Lf := by
    obtain ⟨q, m, nq, c, hB⟩ := hfree
    intro τ
    obtain ⟨r, -, hr⟩ := hB τ
    exact ⟨r, hr⟩
  have hone : ∀ ρ : Fin L.maskDim → K,
      Pr{let r ← wordsDist L.maskDim}[firstState (firstBlock (L.table D (r + ρ)) i) = x] ≤ c64 ^ 17 := by
    intro ρ
    by_cases hx : ∃ β, firstState β = x
    · obtain ⟨β, rfl⟩ := hx
      have e : ∀ r, firstBlock (L.table D (r + ρ)) i = firstBlock (L.table D ρ) i + Lf r := by
        intro r
        rw [hLf, AddMonoidHom.mk'_apply, ← V5zCore.Layout.firstBlock_add]
        congr 1
        simp only [V5zCore.Layout.table, map_add]
        abel
      simp only [firstState_injective.eq_iff, e]
      exact (prEvent_hom Lf hsurj _ β).le
    · exact le_trans (prEvent_mono _ _ (fun _ ↦ False) fun r h ↦ hx ⟨_, h⟩) (by simp)
  calc Pr{let r ← wordsDist L.maskDim}[firstState (firstBlock (L.table D (fixMask L D z o r)) i) = x]
      ≤ Pr{let r ← wordsDist L.maskDim}[∃ a : E,
          firstState (firstBlock (L.table D (r + maskShift L z a)) i) = x] :=
        prEvent_mono _ _ _ fun r h ↦ ⟨_, h⟩
    _ ≤ ∑ a : E, Pr{let r ← wordsDist L.maskDim}[
          firstState (firstBlock (L.table D (r + maskShift L z a)) i) = x] := prEvent_exists_le _ _
    _ ≤ ∑ _a : E, c64 ^ 17 := Finset.sum_le_sum fun a _ ↦ hone _
    _ = Fintype.card E * c64 ^ 17 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The opened leaves' first blocks on the edges' inputs**, a hypothesis: in either world, from any state, with
at most `Lb` edges (the run's and the programmed ones), an opened leaf's first input is an edge's input with
probability at most `ρ Lb`. The edges are the environment's (drawn before `T`'s fake table: `prEvent_start_le`
bounds each by `|E| · 2^-1088` a leaf) and `T`'s prover's (functions of the table: the prover's queries must not
hit an opened leaf's first input, a Schwartz–Zippel bound over the folding challenges). -/
def StartBoundW (ρ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (simW : Bool) (st₁ : σ₁) (D : Fin wLayout.dataDim → K) (s : SimState) (Lb : ℕ),
    Pr{let z ← (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s}[StartBad z ∧ Good Lb z] ≤ ρ Lb

/-! ### The bound -/

end

/-- **The leaves' conflicts' bound**: the opened leaves' first blocks (`ρ` at `Q + cW` edges, `StartBoundW`), and
at most `Q + cW` edges (the environment's calls and `W`'s and `T`'s operations and programmed leaves), each met by
one of the `4 · 2^23` chain answers' capacities, input or output, with mass `2 · c64^8` (`2^-511`). -/
noncomputable def κW (ρ : ℕ → ℝ≥0∞) (Q : ℕ) : ℝ≥0∞ :=
  ρ (Q + cW) + ((Q + cW : ℕ) : ℝ≥0∞) * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8)))

set_option linter.constructorNameAsVariable false in
/-- **`NoConfBoundW` from the opened leaves' first blocks' bound**: `T`'s leaves conflict with the run's edges or
`W`'s programmed leaves with probability at most `κW ρ Q`, in either world. -/
theorem noConfBoundW_of_start {ρ : ℕ → ℝ≥0∞} (hS : StartBoundW ρ) (hρ : Monotone ρ) :
    NoConfBoundW qoT (κW ρ) := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  have hqc : ∀ tt, QCR (tCommitM tt) qoT := fun tt ↦
    (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _))
  have hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qoT := fun tree t c cl hv ↦
    (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)
  have hI := inv_bodyX post₁ hqc hqo mid₁ mid₂ h₂ h₃ h₄ hs₂ hs₄ simW y.1 y.2
  unfold Inv at hI
  have hI2 := hI (E₀, [])
  set Lb := Qp + (E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
    (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT))) + 4 * 2 ^ height wLayout.n with hLb
  have hcap : ∀ i ∈ Finset.range (2 ^ height tLayout.n), ∀ k : Fin 4,
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[CapBad i k z ∧ Good Lb z] ≤
        Lb * (2 * c64 ^ 8) := fun i hi k ↦
    capBad_le post₁ mid₁ mid₂ simW y.1 y.2 (E₀, []) _ rfl (Finset.mem_range.1 hi) k Lb
  have hstart := hS mid₁ mid₂ post₁ simW y.1 y.2 (E₀, []) Lb
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, []) = R at hI2 hcap hstart ⊢
  have hGood : ∀ z ∈ support R, Good Lb z := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hI2 z hz
    simp only [List.length_nil, zero_add] at h1 h2
    simp only [Good, List.length_append]
    rw [hLb]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
      (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT)) = A at h1 ⊢
    generalize 4 * 2 ^ height wLayout.n = B at h2 ⊢
    omega
  have hLbQ : Lb ≤ Q + cW := by
    rw [hLb, cW]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = a at *
    generalize V5zCore.PlainZkTable.qpo wLayout.n = b at *
    generalize 4 * 2 ^ height wLayout.n = c at *
    generalize 4 * 2 ^ height tLayout.n = d at *
    generalize qoT = e at *
    omega
  calc Pr{let z ← R}[ConfT z]
      ≤ Pr{let z ← R}[(StartBad z ∧ Good Lb z) ∨
          ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k z ∧ Good Lb z] :=
        prEvent_mono_of_support _ _ _ fun z hz h ↦ by
          rcases conf_cases z h with h | ⟨i, hi, k, hk⟩
          · exact Or.inl ⟨h, hGood z hz⟩
          · exact Or.inr ⟨i, hi, k, hk, hGood z hz⟩
    _ ≤ Pr{let z ← R}[StartBad z ∧ Good Lb z] +
          Pr{let z ← R}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k z ∧ Good Lb z] :=
        prEvent_or_le _ _ _
    _ ≤ ρ Lb + ∑ _i ∈ Finset.range (2 ^ height tLayout.n), ∑ _k : Fin 4, (Lb : ℝ≥0∞) * (2 * c64 ^ 8) := by
        refine add_le_add hstart ((prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦
          (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hcap i hi k)))
    _ = ρ Lb + (Lb : ℝ≥0∞) * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8))) := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
    _ ≤ κW ρ Q := by
        unfold κW
        gcongr
        exact hρ hLbQ

/-- **`cW < 2^48`.** -/
theorem cW_lt : cW < 2 ^ 48 := by
  simp only [cW, E2ECompleteness.Pcs.Cost.comCost, V5zCore.PlainZkTable.qpo, V5zCore.PlainZkTable.blk,
    E2ECompleteness.Pcs.Cost.whirQ, E2ECompleteness.Pcs.Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, V5zCore.tLayout_n, V5zCore.wLayout_n, height,
    PcsQuotient.laneFold, logInvRate]
  norm_num

/-- **`κW ρ Q ≤ ρ (Q + cW) + (Q + 2^48) · 2^-486`**: `2^23 · 8 · 2^-512 = 2^-486` a call. -/
theorem κW_le (ρ : ℕ → ℝ≥0∞) (Q : ℕ) : κW ρ Q ≤ ρ (Q + cW) + ((Q : ℝ≥0∞) + 2 ^ 48) * (2 : ℝ≥0∞)⁻¹ ^ 486 := by
  have hc : c64 = (2 : ℝ≥0∞)⁻¹ ^ 64 := by rw [PcsQuotient.EndToEnd.c64_eq, ENNReal.inv_pow]
  have hN : ((2 ^ height tLayout.n : ℕ) : ℝ≥0∞) = 2 ^ 23 := by
    simp only [height, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]
    norm_num
  have hW : ((Q + cW : ℕ) : ℝ≥0∞) ≤ (Q : ℝ≥0∞) + 2 ^ 48 := by
    push_cast
    gcongr
    exact_mod_cast cW_lt.le
  have e2 : (2 : ℝ≥0∞) ^ 23 * (4 * (2 * ((2 : ℝ≥0∞)⁻¹ ^ 64) ^ 8)) = (2 : ℝ≥0∞)⁻¹ ^ 486 := by
    rw [← pow_mul, show (2 : ℝ≥0∞) ^ 23 * (4 * (2 * (2 : ℝ≥0∞)⁻¹ ^ (64 * 8))) =
      2 ^ 26 * (2 : ℝ≥0∞)⁻¹ ^ (486 + 26) by ring_nf]
    exact E2ECompleteness.two_pow_mul_inv_pow _ _
  unfold κW
  rw [hc, hN, e2]
  gcongr

/-- **`StepW` from `C5.WiringCheck5`, `AdaptOne wLayout` and the opened leaves' first blocks' bound**: the leaves'
conflicts bounded by `κW ρ`. -/
theorem stepW_closed (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre)
    {ρ : ℕ → ℝ≥0∞} (hS : StartBoundW ρ) (hρ : Monotone ρ) :
    StepW fun Q ↦ epsW ε (κW ρ) (4 * Q + QrWT) + δT :=
  stepW_of_noConf hW hA (noConfBoundW_of_start hS hρ)

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.run_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.run_shift

/-- info: 'V5z.StepWT.GlueW.noConfBoundW_of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.noConfBoundW_of_start

/-- info: 'V5z.StepWT.GlueW.κW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.κW_le

/-- info: 'V5z.StepWT.GlueW.stepW_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_closed
