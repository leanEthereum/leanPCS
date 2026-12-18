-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs, Lemma C): triples for the simulator's free program run in the simulator's world with
-- the ghost (`trueG`), and the triples of its operations: `π` alone (a bad-event budget, `Common.prEvent_run_bad_le`),
-- the chain answers, the fake table, a coin, a programming.
import ZK5End.MultiFree
import ZK5End.NoConfStart
import PlainZkTable.CoinsAltInv

/-!
# Triples for the simulated proof, and its operations'

`HT P X Q ε`: from every state satisfying `P`, the run of the free program `X` in `trueG` ends in an output and a
state outside `Q` with probability at most `ε`. Binds add the errors (`HT.bind`, the continuation on `X`'s support).

**The good states** `Ok ref Wt B`: the ghost's reference `ref`, no inverse call since the mark, the flag down, at most
`B` edges, and no watched state `w ∈ Wt` an output of `ref` or of the state's own edges.

* **`ht_fwd`**: a program of forward calls only (`simulateQ embF Y`), at most `C` of them, keeps `Ok` with
  `B + C` edges but with probability `C · 2 |Wt| / |S|`: a fresh forward answer avoids the edges' outputs and lands on
  a watched state with mass at most `2 |Wt| / |S|`.
* **`ht_ys`**: the chain answers `ys` of `N` leaves are watched from their draw on: none an output of `ref` or of the
  edges, none with the capacity of an input of `ref` (`CapGood`), but with probability `N · 4 · ((|ref| + B) / |S| +
  |ref| 2^-512)`.
* **`ht_table`**: a fake table of a layout of at most `64` variables whose masks move a leaf's first block freely: no
  leaf's first input is an input of `ref` (`StartGood`), but with probability `N |ref| |E| c64^17`.
* **`ht_coinE`**: a coin changes nothing.
* **`ht_prog`**: programming the opened edges of a word on watched chain answers whose capacities and first inputs are
  good keeps the flag down.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH simHom)
open MerkleHide.KeccakLeaf (keccakChain absorbIn)
open PcsQuotient.EndToEnd (StateIndep coinsOf uState nInv c64)
open V5z.StepWT.GlueW (prEvent_exists_mem_list_le cap csD prEvent_csD ysL ysDist_eq shape_of_mem_ysL ysAt_ofLists ofLists)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace Flag

/-- The simulator's state with the ghost. -/
abbrev GS : Type := SimState × Ghost

/-! ### Triples -/

/-- **A bound outside a bad event** of the prefix (leanerVM's `Common.prEvent_bind_le_of_good`). -/
theorem prEvent_bind_le_of_good' {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (B : α → Prop) (P : β → Prop) (a : ℝ≥0∞)
    (h : ∀ x ∈ support mx, ¬B x → Pr{let y ← f x}[P y] ≤ a) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let x ← mx}[B x] + a := by
  classical
  rw [prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← f x}[P y]
      ≤ ∑' x, (Pr{let z ← mx}[z = x] * (if B x then 1 else 0) + Pr{let z ← mx}[z = x] * a) :=
        ENNReal.tsum_le_tsum fun x ↦ by
          by_cases hx : x ∈ support mx
          · rw [← mul_add]
            gcongr
            by_cases hb : B x
            · simp only [hb, ite_true]
              exact (prEvent_le_one _).trans le_self_add
            · simp only [hb, ite_false, zero_add]
              exact h x hx hb
          · simp [prEvent_eq_zero_of_not_mem_support mx hx]
    _ = (∑' x, Pr{let z ← mx}[z = x] * (if B x then 1 else 0)) + (∑' x, Pr{let z ← mx}[z = x]) * a := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ Pr{let x ← mx}[B x] + a := by
        refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left' (tsum_prEvent_le_one mx))
        rw [prEvent_eq_tsum_ite]
        refine tsum_congr fun x ↦ ?_
        by_cases hb : B x <;> simp [hb]

/-- **A triple**: from every state satisfying `P`, the run of `X` in `trueG` ends outside `Q` with probability at most
`ε`. -/
def HT {α : Type} (P : GS → Prop) (X : OracleComp FSpec α) (Q : α → GS → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ s, P s → Pr{let z ← (simulateQ trueG X).run s}[¬ Q z.1 z.2] ≤ ε

theorem HT.bind {α β : Type} {P : GS → Prop} {X : OracleComp FSpec α} {f : α → OracleComp FSpec β}
    {Q : α → GS → Prop} {R : β → GS → Prop} {ε₁ ε₂ : ℝ≥0∞} (hX : HT P X Q ε₁)
    (hf : ∀ a ∈ support X, HT (Q a) (f a) R ε₂) : HT P (X >>= f) R (ε₁ + ε₂) := by
  intro s hs
  rw [simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_of_good' _ _ (fun z ↦ ¬ Q z.1 z.2) _ ε₂ fun z hz hq ↦ ?_).trans
    (add_le_add (hX s hs) le_rfl)
  have hz' : z.1 ∈ support X := support_simulateQ_run'_subset trueG X s (by
    rw [StateT.run'_eq, support_map]
    exact ⟨z, hz, rfl⟩)
  exact hf z.1 hz' z.2 (not_not.1 hq)

theorem HT.pure' {α : Type} {P : GS → Prop} (a : α) {Q : α → GS → Prop} (h : ∀ s, P s → Q a s) (ε : ℝ≥0∞) :
    HT P (pure a) Q ε := by
  classical
  intro s hs
  simp only [simulateQ_pure, StateT.run_pure]
  rw [prEvent_pure]
  simp [h s hs]

theorem HT.mono {α : Type} {P P' : GS → Prop} {X : OracleComp FSpec α} {Q Q' : α → GS → Prop} {ε ε' : ℝ≥0∞}
    (h : HT P X Q ε) (hP : ∀ s, P' s → P s) (hQ : ∀ a s, Q a s → Q' a s) (hε : ε ≤ ε') : HT P' X Q' ε' :=
  fun s hs ↦ (prEvent_mono _ _ _ fun z hz hq ↦ hz (hQ _ _ hq)).trans ((h s (hP s hs)).trans hε)

/-- A triple from a state-independent draw. -/
theorem ht_indep {α : Type} (X : OracleComp FSpec α) (p : ProbComp α) (hX : StateIndep (simulateQ trueG X) p)
    (P : GS → Prop) (Q : α → GS → Prop) (ε : ℝ≥0∞) (h : ∀ s, P s → Pr{let a ← p}[¬ Q a s] ≤ ε) : HT P X Q ε := by
  intro s hs
  rw [hX s, prEvent_map]
  exact h s hs

/-! ### Costs along a bind -/

section Cost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type} {w : ι → ℕ}

theorem cost_left : ∀ {X : OracleComp spec α} {f : α → OracleComp spec β} {C : ℕ},
    QueryCostAtMost (X >>= f) w C → QueryCostAtMost X w C := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro f C _; trivial
  | query_bind t k ih =>
    intro f C h
    rw [bind_assoc, isWeightBound_query_bind_iff] at h
    rw [isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

theorem cost_right : ∀ {X : OracleComp spec α} {f : α → OracleComp spec β} {C : ℕ},
    QueryCostAtMost (X >>= f) w C → ∀ a ∈ support X, QueryCostAtMost (f a) w C := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro f C h b hb
    rw [support_pure, Set.mem_singleton_iff] at hb
    subst hb
    simpa using h
  | query_bind t k ih =>
    intro f C h b hb
    rw [bind_assoc, isWeightBound_query_bind_iff] at h
    rw [mem_support_bind_iff] at hb
    obtain ⟨u, -, hu⟩ := hb
    exact (ih u (h.2 u) b hu).mono (Nat.sub_le _ _)

end Cost

/-! ### Forward calls only -/

/-- Forward calls of `π` only. -/
abbrev FwdSpec : OracleSpec KeccakState := KeccakState →ₒ KeccakState

/-- A forward call. -/
def fq (x : KeccakState) : OracleComp FwdSpec KeccakState := liftM (FwdSpec.query x)

/-- Forward calls as the free spec's. -/
def embF : QueryImpl FwdSpec (OracleComp FSpec) := fun x ↦ freeOps.F x

/-- Forward calls in the world with the ghost. -/
def fwdG : QueryImpl FwdSpec (StateT GS ProbComp) := fun x ↦ trueG (.inl (.inr (.forward x)))

theorem embF_fq : (fun x ↦ (simHom embF).app (fq x)) = freeOps.F := by
  funext x
  simp [simHom, fq, embF]

theorem trueG_embF {α : Type} (Y : OracleComp FwdSpec α) : simulateQ trueG (simulateQ embF Y) = simulateQ fwdG Y := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext x
  simp [QueryImpl.apply_compose, embF, fwdG, freeOps, rpoLift]

theorem cost_embF {α : Type} : ∀ (Y : OracleComp FwdSpec α) (C : ℕ),
    QueryCostAtMost (simulateQ embF Y) costPiF C → QueryCostAtMost Y (fun _ ↦ 1) C := by
  intro Y
  induction Y using OracleComp.inductionOn with
  | pure a => intro C _; trivial
  | query_bind t k ih =>
    intro C h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at h
    rw [show embF t = liftM (FSpec.query (.inl (.inr (.forward t)))) from rfl, isWeightBound_query_bind_iff] at h
    rw [isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

theorem fwdG_run (x : KeccakState) (τ : GS) :
    (fwdG x).run τ = (fun p ↦ (p.1, ((p.2, τ.1.2), τ.2))) <$> (MerkleHide.permWith τ.1.2 (.forward x)).run τ.1.1 :=
  rfl

/-- **The good states**: the reference `ref`, no inverse call, the flag down, at most `B` edges, no watched state an
output of `ref` or of the edges. -/
def Ok (ref : PE) (Wt : List KeccakState) (B : ℕ) (σ : GS) : Prop :=
  σ.2.ref = ref ∧ σ.2.invNew = [] ∧ σ.2.flag = false ∧ (σ.1.1 ++ σ.1.2).length ≤ B ∧
    ∀ w ∈ Wt, w ∉ (ref ++ σ.1.1).map Prod.snd

/-- The forward calls' error: `C` fresh answers, each on a watched state with mass at most `2 W / |S|`. -/
def εF (W C : ℕ) : ℝ≥0∞ := C * (2 * (W * nInv))

theorem prEvent_uState_mem (l : List KeccakState) :
    Pr{let y ← uState}[y ∈ l] ≤ l.length * nInv := by
  have h := prEvent_exists_mem_list_le uState l (fun e y ↦ y = e) (ε := nInv)
    fun e _ ↦ (PcsQuotient.EndToEnd.prEvent_uState e).le
  refine le_trans (prEvent_mono _ _ _ fun y hy ↦ ⟨y, hy, rfl⟩) h

theorem ht_fwd {α : Type} (Y : OracleComp FwdSpec α) (C : ℕ) (hY : QueryCostAtMost (simulateQ embF Y) costPiF C)
    (ref : PE) (Wt : List KeccakState) (B : ℕ) (hB : 2 * (B + C) ≤ Fintype.card KeccakState) :
    HT (Ok ref Wt B) (simulateQ embF Y) (fun _ ↦ Ok ref Wt (B + C)) (εF Wt.length C) := by
  classical
  intro σ hσ
  rw [trueG_embF]
  have hY' := cost_embF Y C hY
  let bad : GS → Prop := fun τ ↦ ∃ w ∈ Wt, w ∈ (ref ++ τ.1.1).map Prod.snd
  let inv : GS → Prop := fun τ ↦ τ.1.2 = σ.1.2 ∧ τ.2 = σ.2
  let size : GS → ℕ := fun τ ↦ (τ.1.1 ++ τ.1.2).length
  have hI : ∀ t τ, inv τ → ∀ z ∈ support ((fwdG t).run τ), inv z.2 ∧ size z.2 ≤ size τ + 1 := by
    intro t τ hτ z hz
    rw [fwdG_run] at hz
    rw [support_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨hτ, ?_⟩
    simp only [size, List.length_append]
    cases hl : forwardLookup (τ.1.1 ++ τ.1.2) t with
    | some y =>
      rw [V5zCore.PlainZkTable.Emulate.permWith_fwd_some hl, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp
    | none =>
      rw [V5zCore.PlainZkTable.Emulate.permWith_fwd_none hl, support_map] at hp
      obtain ⟨y, -, rfl⟩ := hp
      simp
      omega
  have hstep : ∀ t τ, inv τ → ¬ bad τ → size τ + (fun _ ↦ 1) t ≤ B + C →
      Pr{let z ← (fwdG t).run τ}[bad z.2] ≤ ((fun _ ↦ 1) t : ℕ) * (2 * (Wt.length * nInv)) := by
    intro t τ _ hb hs
    simp only [Nat.cast_one, one_mul]
    rw [fwdG_run, prEvent_map]
    cases hl : forwardLookup (τ.1.1 ++ τ.1.2) t with
    | some y =>
      rw [V5zCore.PlainZkTable.Emulate.permWith_fwd_some hl, prEvent_pure]
      simp only [hb, ite_false]
      exact zero_le
    | none =>
      rw [V5zCore.PlainZkTable.Emulate.permWith_fwd_none hl, prEvent_map]
      have hl2 : 2 * ((τ.1.1 ++ τ.1.2).map Prod.snd).length ≤ Fintype.card KeccakState := by
        simp only [size] at hs
        rw [List.length_map]
        omega
      refine le_trans (prEvent_mono _ _ (fun y ↦ y ∈ Wt) fun y hy ↦ ?_)
        ((V5zCore.PlainZkTable.CoinsAlt.prEvent_uniformAvoiding_le_two _ hl2 _).trans
          (by gcongr; exact prEvent_uState_mem Wt))
      obtain ⟨w, hw, hw'⟩ := hy
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hw'
      rcases hw' with hw' | rfl | hw'
      · exact absurd ⟨w, hw, by simp [hw']⟩ hb
      · exact hw
      · exact absurd ⟨w, hw, by simp [hw']⟩ hb
  have hb0 : ¬ bad σ := fun ⟨w, hw, hw'⟩ ↦ hσ.2.2.2.2 w hw hw'
  have hbud := prEvent_run_bad_le fwdG bad inv (fun _ ↦ 1) size (B + C) (2 * (Wt.length * nInv))
    (fun t τ h z hz ↦ (hI t τ h z hz).1) (fun t τ h z hz ↦ (hI t τ h z hz).2) hstep Y C hY' σ ⟨rfl, rfl⟩
    (by have := hσ.2.2.2.1; simp only [size]; omega)
  rw [if_neg hb0, zero_add] at hbud
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hn ↦ ?_) hbud
  have hi := inv_of_mem_support_run fwdG inv (fun t τ h z hz ↦ (hI t τ h z hz).1) Y (s := σ) ⟨rfl, rfl⟩ z hz
  have hs := size_le_of_mem_support_run fwdG inv (fun _ ↦ 1) size (fun t τ h z hz ↦ (hI t τ h z hz).1)
    (fun t τ h z hz ↦ (hI t τ h z hz).2) Y C hY' (s₀ := σ) ⟨rfl, rfl⟩ z hz
  by_contra hnb
  apply hn
  obtain ⟨h1, h2, h3, h4, -⟩ := hσ
  refine ⟨hi.2 ▸ h1, hi.2 ▸ h2, hi.2 ▸ h3, ?_, fun w hw hw' ↦ hnb ⟨w, hw, hw'⟩⟩
  simp only [size] at hs
  omega


/-! ### Coin-only draws -/

/-- The model's oracles in the world with the ghost. -/
def cImpl : QueryImpl RandomPermutationOracles (StateT GS ProbComp) := trueG ∘ₛ rpoLift

theorem cImpl_coin (n : ℕ) : StateIndep (cImpl (.inl n)) (liftM (unifSpec.query n)) := fun s ↦ by
  simp [cImpl, QueryImpl.apply_compose, rpoLift, trueG]

theorem trueG_rpoLift {α : Type} (X : OracleComp RandomPermutationOracles α) :
    simulateQ trueG (simulateQ rpoLift X) = simulateQ cImpl X := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

theorem indep_coinState' : StateIndep (simulateQ cImpl coinState) (simulateQ coinsOf coinState) := by
  simp only [coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ PcsQuotient.EndToEnd.indep_coinWord cImpl cImpl_coin) _).bind'
    fun _ ↦ StateIndep.pure' _

theorem indep_ys (N : ℕ) : StateIndep (simulateQ trueG (freeOps.ys N)) (V5z.StepWT.ysDist N) := by
  show StateIndep (simulateQ trueG (simulateQ rpoLift (sampleYs N))) _
  rw [trueG_rpoLift]
  have h := indep_coinState'
  simp only [V5z.StepWT.ysDist, sampleYs, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure] at h ⊢
  exact (StateIndep.mapM' _ _ (fun _ ↦ StateIndep.mapM' _ _ (fun _ ↦ h) _) _).bind' fun _ ↦ StateIndep.pure' _

theorem indep_sampleWords' (n : ℕ) :
    StateIndep (simulateQ cImpl (sampleWords n)) (simulateQ coinsOf (sampleWords n)) := by
  simp only [sampleWords, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ PcsQuotient.EndToEnd.indep_coinWord cImpl cImpl_coin) _).bind'
    fun _ ↦ StateIndep.pure' _

/-- The fake table's law. -/
def tableDist (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) : ProbComp (Array K) :=
  (fun r ↦ (L.table (fakeData L claim.point claim.value)
    (fixMask L (fakeData L claim.point claim.value) z o r)).toArray) <$> V5z.wordsDist L.maskDim

theorem indep_table (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) :
    StateIndep (simulateQ trueG (freeOps.table L claim z o)) (tableDist L claim z o) := by
  show StateIndep (simulateQ trueG (simulateQ rpoLift (fakeTable L claim z o))) _
  rw [trueG_rpoLift, tableDist, map_eq_bind_pure_comp]
  unfold fakeTable
  rw [simulateQ_bind]
  exact (indep_sampleWords' _).bind' fun _ ↦ by simpa using StateIndep.pure' _

theorem indep_coin : StateIndep (simulateQ trueG freeOps.coin) PcsQuotient.EndToEnd.eDist := by
  show StateIndep (simulateQ trueG (simulateQ rpoLift coinE)) _
  rw [trueG_rpoLift]
  exact PcsQuotient.EndToEnd.indep_coinE cImpl cImpl_coin

/-- **A coin changes nothing.** -/
theorem ht_coin (P : GS → Prop) : HT P freeOps.coin (fun _ ↦ P) 0 :=
  ht_indep _ _ indep_coin _ _ _ fun s hs ↦ by simp [hs]

/-! ### The chain answers -/

/-- **The watched chain answers** of `N` leaves. -/
def watch (N : ℕ) (ys : Array (Array KeccakState)) : List KeccakState :=
  (List.range N).flatMap fun i ↦ List.ofFn (ysAt ys i)

/-- **No chain answer has the capacity of an input of `ref`.** -/
def CapGood (ref : PE) (N : ℕ) (ys : Array (Array KeccakState)) : Prop :=
  ∀ i < N, ∀ k : Fin 4, ∀ x ∈ ref, cap x.1 ≠ cap (ysAt ys i k)

/-- The chain answers' error. -/
def εY (N Lr B : ℕ) : ℝ≥0∞ := N * (4 * ((Lr + B) * nInv + Lr * ((2 : ℝ≥0∞) ^ 512)⁻¹))

theorem prEvent_mapM_exists_le {δ β : Type} (X : ProbComp β) (P : β → Prop) (ε : ℝ≥0∞)
    (h : Pr{let b ← X}[P b] ≤ ε) : ∀ l : List δ, Pr{let bs ← l.mapM fun _ ↦ X}[∃ b ∈ bs, P b] ≤ l.length * ε
  | [] => by simp
  | d :: l => by
    rw [List.mapM_cons]
    refine (prEvent_bind_le_of_good' _ _ P _ (l.length * ε) fun a _ ha ↦ ?_).trans ?_
    · have e : (do let as ← l.mapM fun _ ↦ X; pure (a :: as)) = (a :: ·) <$> l.mapM fun _ ↦ X := by
        simp [map_eq_bind_pure_comp]
      rw [e, prEvent_map]
      refine le_trans (prEvent_mono _ _ _ fun as h ↦ ?_) (prEvent_mapM_exists_le X P ε h l)
      simp only [List.mem_cons, exists_eq_or_imp] at h
      rcases h with h | h
      · exact absurd h ha
      · exact h
    · rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add le_rfl h

theorem capEq_of_cap {a b : KeccakState} (h : cap a = cap b) : V5zCore.PlainZkTable.CoinsAlt.CapEq 17 a b := by
  intro j hj
  have := congrFun h ⟨j.val - 17, by omega⟩
  simp only [cap] at this
  have e : 17 + (j.val - 17) = j.val := by omega
  convert this using 2 <;> simp [e]

theorem csD_eqd : csD =ᵈ uState :=
  PcsQuotient.EndToEnd.evalDistEq_of_const _ _ _ _ prEvent_csD PcsQuotient.EndToEnd.prEvent_uState

theorem badY_le (ref E : PE) :
    Pr{let y ← csD}[y ∈ (ref ++ E).map Prod.snd ∨ ∃ x ∈ ref, V5zCore.PlainZkTable.CoinsAlt.CapEq 17 y x.1] ≤
      (ref ++ E).length * nInv + ref.length * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  rw [csD_eqd.prEvent_eq]
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · simpa using prEvent_uState_mem ((ref ++ E).map Prod.snd)
  · exact prEvent_exists_mem_list_le uState ref (fun x y ↦ V5zCore.PlainZkTable.CoinsAlt.CapEq 17 y x.1)
      fun x _ ↦ (V5zCore.PlainZkTable.CoinsAlt.prEvent_capEq17 x.1).le

/-- **The chain answers' draw**: watched from now on, their capacities good. -/
theorem ht_ys (N : ℕ) (ref : PE) (Wt : List KeccakState) (B : ℕ) :
    HT (Ok ref Wt B) (freeOps.ys N) (fun ys σ ↦ Ok ref (Wt ++ watch N ys) B σ ∧ CapGood ref N ys)
      (εY N ref.length B) := by
  classical
  refine ht_indep _ _ (indep_ys N) _ _ _ fun s hs ↦ ?_
  let BadY : KeccakState → Prop := fun y ↦ y ∈ (ref ++ s.1.1).map Prod.snd ∨
    ∃ x ∈ ref, V5zCore.PlainZkTable.CoinsAlt.CapEq 17 y x.1
  rw [ysDist_eq, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ (fun ls ↦ ∃ l ∈ ls, ∃ y ∈ l, BadY y) fun ls hls hn ↦ ?_) ?_
  · obtain ⟨hlen, h4⟩ := shape_of_mem_ysL hls
    by_contra hno
    push Not at hno
    apply hn
    have key : ∀ i < N, ∀ k : Fin 4, ¬ BadY (ysAt (ofLists ls) i k) := by
      intro i hi k
      have hi' : i < ls.length := hlen ▸ hi
      have hk : k.val < ls[i].length := by rw [h4 _ (List.getElem_mem hi')]; exact k.isLt
      rw [ysAt_ofLists, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem?_eq_getElem hk,
        Option.getD_some]
      exact hno _ (List.getElem_mem hi') _ (List.getElem_mem hk)
    refine ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun w hw ↦ ?_⟩, fun i hi k x hx hc ↦ ?_⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact hs.2.2.2.2 w hw
      · simp only [watch, List.mem_flatMap, List.mem_range, List.mem_ofFn] at hw
        obtain ⟨i, hi, k, rfl⟩ := hw
        exact fun h ↦ key i hi k (Or.inl h)
    · exact key i hi k (Or.inr ⟨x, hx, capEq_of_cap hc.symm⟩)
  · unfold ysL
    refine (prEvent_mapM_exists_le _ _ (4 * ((ref.length + B) * nInv + ref.length * ((2 : ℝ≥0∞) ^ 512)⁻¹))
      ?_ _).trans ?_
    · refine (prEvent_mapM_exists_le csD BadY ((ref.length + B) * nInv + ref.length * ((2 : ℝ≥0∞) ^ 512)⁻¹) ?_
        (List.range 4)).trans ?_
      · refine (badY_le ref s.1.1).trans ?_
        gcongr
        have := hs.2.2.2.1
        simp only [List.length_append] at this ⊢
        exact_mod_cast (show ref.length + s.1.1.length ≤ ref.length + B by omega)
      · simp
    · simp [εY]

/-! ### The fake table -/

/-- **No leaf's first input is an input of `ref`.** -/
def StartGood (ref : PE) (N μ : ℕ) (table : Array K) : Prop :=
  ∀ i < N, ∀ x ∈ ref, keccakChain.start (stackWordFast μ logInvRate table i) ≠ x.1

/-- The fake table's error. -/
def εT (N Lr : ℕ) : ℝ≥0∞ := N * (Lr * (Fintype.card E * c64 ^ 17))

/-- **The fake table's draw**: its leaves' first inputs good. -/
theorem ht_table (L : V5zCore.Layout) (hL : L.n ≤ 64)
    (hfree : ∀ i : Fin (V5zCore.PlainZkTable.nLeaves L),
      ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i.val)
    (claim : Claim) (z : List E) (o : E) (ref : PE) (P : GS → Prop) :
    HT P (freeOps.table L claim z o) (fun t σ ↦ P σ ∧ StartGood ref (V5zCore.PlainZkTable.nLeaves L) L.n t)
      (εT (V5zCore.PlainZkTable.nLeaves L) ref.length) := by
  classical
  refine ht_indep _ _ (indep_table L claim z o) _ _ _ fun s hs ↦ ?_
  rw [tableDist, prEvent_map]
  set D := fakeData L claim.point claim.value
  refine le_trans (prEvent_mono _ _ (fun r ↦ ∃ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), ∃ e ∈ ref,
      keccakChain.start (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i) = e.1)
      fun r hr ↦ ?_) ?_
  · by_contra hno
    apply hr
    exact ⟨hs, fun i hi x hx he ↦ hno ⟨i, Finset.mem_range.2 hi, x, hx, he⟩⟩
  · calc _ ≤ ∑ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), Pr{let r ← V5z.wordsDist L.maskDim}[∃ e ∈ ref,
            keccakChain.start (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i) = e.1] :=
          prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), (ref.length : ℝ≥0∞) * (Fintype.card E * c64 ^ 17) :=
          Finset.sum_le_sum fun i hi ↦ prEvent_exists_mem_list_le _ _ _ fun e _ ↦
            V5z.StepWT.GlueW.prEvent_start_le L hL D z o (Finset.mem_range.1 hi)
              (hfree ⟨i, Finset.mem_range.1 hi⟩) e.1
      _ = εT (V5zCore.PlainZkTable.nLeaves L) ref.length := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, εT]

/-! ### The programming -/

theorem mem_openedEdges {word : Word} {ys : Array (Array KeccakState)} {R : List ℕ} {e : KeccakState × KeccakState}
    (he : e ∈ openedEdges word ys R) : ∃ i ∈ R, ∃ k : Fin 4, e.2 = ysAt ys i k ∧
      (e.1 = keccakChain.start (word i) ∨ ∃ k' : Fin 4, cap e.1 = cap (ysAt ys i k')) := by
  simp only [openedEdges, List.mem_flatMap, MerkleHide.Chain.edges, List.mem_map, List.mem_reverse,
    List.mem_finRange, true_and] at he
  obtain ⟨i, hi, k, rfl⟩ := he
  refine ⟨i, hi, k, rfl, ?_⟩
  revert k
  refine Fin.cases ?_ fun k ↦ ?_
  · left
    rfl
  · right
    refine ⟨k.castSucc, ?_⟩
    show cap (absorbIn _ _) = _
    rw [V5z.StepWT.GlueW.cap_absorbIn]

theorem length_openedEdges (word : Word) (ys : Array (Array KeccakState)) :
    ∀ R : List ℕ, (openedEdges word ys R).length = 4 * R.length
  | [] => by simp [openedEdges]
  | i :: R => by
    have := length_openedEdges word ys R
    simp only [openedEdges, List.flatMap_cons, List.length_append, MerkleHide.Chain.edges, List.length_map,
      List.length_reverse, List.length_finRange, List.length_cons] at this ⊢
    omega

/-- **Programming good opened edges keeps the flag down.** -/
theorem ht_prog (ref : PE) (Wt : List KeccakState) (B N : ℕ) (word : Word) (ys : Array (Array KeccakState))
    (R : List ℕ) (hR : ∀ i ∈ R, i < N) (hcap : CapGood ref N ys)
    (hstart : ∀ i < N, ∀ x ∈ ref, keccakChain.start (word i) ≠ x.1) (hW : ∀ i < N, ∀ k, ysAt ys i k ∈ Wt) :
    HT (Ok ref Wt B) (freeOps.prog (openedEdges word ys R)) (fun _ ↦ Ok ref Wt (B + 4 * R.length)) 0 := by
  classical
  intro s hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hbad : ¬ badProg (openedEdges word ys R) s.2.ref s.2.invNew s.1.1 := by
    rintro ⟨e, he, hc⟩
    obtain ⟨i, hi, k, he2, he1⟩ := mem_openedEdges he
    have hiN := hR i hi
    rw [h1, h2, List.append_nil] at hc
    rcases hc with hc | hc
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hc
      rcases he1 with he1 | ⟨k', hk'⟩
      · exact hstart i hiN x hx (hxe.trans he1).symm
      · exact hcap i hiN k' x hx (by rw [hxe]; exact hk')
    · exact h5 _ (hW i hiN k) (he2 ▸ hc)
  have hrun : (simulateQ trueG (freeOps.prog (openedEdges word ys R))).run s =
      pure ((), ((s.1.1, openedEdges word ys R ++ s.1.2), ⟨s.2.ref, s.2.invNew, s.2.flag ||
        decide (badProg (openedEdges word ys R) s.2.ref s.2.invNew s.1.1)⟩)) := by
    show (simulateQ trueG (liftM (FSpec.query (.inr (.inl (openedEdges word ys R)))))).run s = _
    rw [simulateQ_query]
    rfl
  have hok : Ok ref Wt (B + 4 * R.length) ((s.1.1, openedEdges word ys R ++ s.1.2), ⟨s.2.ref, s.2.invNew, s.2.flag ||
      decide (badProg (openedEdges word ys R) s.2.ref s.2.invNew s.1.1)⟩) := by
    refine ⟨h1, h2, by simp [h3, hbad], ?_, h5⟩
    simp only [List.length_append, length_openedEdges] at h4 ⊢
    omega
  rw [hrun, prEvent_pure, if_neg (not_not.2 hok)]

end Flag

end

end V5z.Multi

/-- info: 'V5z.Multi.Flag.ht_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_fwd

/-- info: 'V5z.Multi.Flag.ht_ys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_ys

/-- info: 'V5z.Multi.Flag.ht_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_table

/-- info: 'V5z.Multi.Flag.ht_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_prog
