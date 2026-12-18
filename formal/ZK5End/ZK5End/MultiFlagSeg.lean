-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs, Lemma C): the simulator's commitment and opening as triples, in a budget.
import ZK5End.MultiFlagHT

/-!
# The simulator's commitment and opening, as triples

The errors are counted in a budget (`bud`): `a` runs of forward calls (`εF`), `b` chain-answer draws (`εY`), `d` fake
tables (`εT`). **`ht_simCommit`**: a simulated commitment watches its chain answers, their capacities good
(`bud … 2 1 0`). **`ht_simOpen`**: a simulated opening of a watched commitment keeps the flag down (`bud … 1 0 1`).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH simHom)
open MerkleHide.KeccakLeaf (keccakChain absorbIn)
open PcsQuotient.EndToEnd (StateIndep coinsOf uState nInv c64)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace Flag

/-! ### The operations of forward calls as programs of `FwdSpec` -/

section Emb

open V5z.StepWT

theorem commitmentWith_embF (μ : ℕ) (t : Array K) :
    commitmentWith freeOps.F μ t = simulateQ embF (commitmentWith fq μ t) := by
  rw [← embF_fq]
  exact (commitmentWith_hom (simHom embF) fq μ t).symm

theorem levelsM_embF (k : ℕ) (l : Array Digest) : levelsM freeOps.F k l = simulateQ embF (levelsM fq k l) := by
  rw [← embF_fq]
  exact (levelsM_hom (simHom embF) fq k l).symm

theorem oodPointWith_embF (k : ℕ) (r : Digest) : oodPointWith freeOps.F k r = simulateQ embF (oodPointWith fq k r) := by
  rw [← embF_fq]
  exact (oodPointWith_hom (simHom embF) fq k r).symm

theorem startWith_embF (lbl : List UInt8) : Chain.startWith freeOps.F lbl = simulateQ embF (Chain.startWith fq lbl) := by
  rw [← embF_fq]
  exact (startWith_hom (simHom embF) fq lbl).symm

theorem squeezeWith_embF (ch : Chain) : ch.squeezeWith freeOps.F = simulateQ embF (ch.squeezeWith fq) := by
  rw [← embF_fq]
  exact (squeezeWith_hom (simHom embF) fq ch).symm

theorem reduceWith5_embF (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    reduceWith5 freeOps.F logRows index stmt p = simulateQ embF (reduceWith5 fq logRows index stmt p) := by
  rw [← embF_fq]
  exact (reduceWith5_hom (simHom embF) fq logRows index stmt p).symm

theorem proveClaimWith_embF (fuel : ℕ) (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment)
    (claim : Claim) : proveClaimWith freeOps.F fuel tree table c claim =
      simulateQ embF (proveClaimWith fq fuel tree table c claim) := by
  rw [← embF_fq]
  exact (proveClaimWith_hom (simHom embF) fq fuel tree table c claim).symm

end Emb

/-! ### Budgets -/

/-- **A budget** of `a` runs of forward calls, `b` chain-answer draws and `d` fake tables: `Lr` edges in `ref`, at most
`M` edges, at most `Wm` watched states, at most `Nm` leaves, at most `C` calls in a run. -/
def bud (Lr M Wm Nm C a b d : ℕ) : ℝ≥0∞ := a * εF Wm C + b * εY Nm Lr M + d * εT Nm Lr

theorem bud_add (Lr M Wm Nm C : ℕ) {a₁ b₁ d₁ a₂ b₂ d₂ a b d : ℕ} (ha : a₁ + a₂ ≤ a) (hb : b₁ + b₂ ≤ b)
    (hd : d₁ + d₂ ≤ d) : bud Lr M Wm Nm C a₁ b₁ d₁ + bud Lr M Wm Nm C a₂ b₂ d₂ ≤ bud Lr M Wm Nm C a b d := by
  unfold bud
  calc _ = ((a₁ + a₂ : ℕ) : ℝ≥0∞) * εF Wm C + ((b₁ + b₂ : ℕ) : ℝ≥0∞) * εY Nm Lr M +
        ((d₁ + d₂ : ℕ) : ℝ≥0∞) * εT Nm Lr := by push_cast; ring
    _ ≤ _ := by gcongr

section Seg

variable {Lr M Wm Nm C : ℕ}

theorem HT.seqB {α β : Type} {P : GS → Prop} {X : OracleComp FSpec α} {f : α → OracleComp FSpec β}
    {Q : α → GS → Prop} {R : β → GS → Prop} (a₁ b₁ d₁ a₂ b₂ d₂ : ℕ) {a b d : ℕ}
    (hC : QueryCostAtMost (X >>= f) costPiF C)
    (hX : QueryCostAtMost X costPiF C → HT P X Q (bud Lr M Wm Nm C a₁ b₁ d₁))
    (hf : ∀ x ∈ support X, QueryCostAtMost (f x) costPiF C → HT (Q x) (f x) R (bud Lr M Wm Nm C a₂ b₂ d₂))
    (ha : a₁ + a₂ ≤ a) (hb : b₁ + b₂ ≤ b) (hd : d₁ + d₂ ≤ d) : HT P (X >>= f) R (bud Lr M Wm Nm C a b d) :=
  (HT.bind (hX (cost_left hC)) fun x hx ↦ hf x hx (cost_right hC x hx)).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    (bud_add Lr M Wm Nm C ha hb hd)

theorem HT.pre_ex {α γ : Type} {P : γ → GS → Prop} {X : OracleComp FSpec α} {Q : α → GS → Prop} {ε : ℝ≥0∞}
    (h : ∀ g, HT (P g) X Q ε) : HT (fun σ ↦ ∃ g, P g σ) X Q ε := fun s ⟨x, hx⟩ ↦ h x s hx

theorem HT.pre_prop {α : Type} {φ : Prop} {P : GS → Prop} {X : OracleComp FSpec α} {Q : α → GS → Prop}
    {ε : ℝ≥0∞} (h : φ → HT P X Q ε) : HT (fun σ ↦ φ ∧ P σ) X Q ε := fun s hs ↦ h hs.1 s hs.2

theorem HT.pre_prop' {α : Type} {φ : Prop} {P : GS → Prop} {X : OracleComp FSpec α} {Q : α → GS → Prop}
    {ε : ℝ≥0∞} (h : φ → HT P X Q ε) : HT (fun σ ↦ P σ ∧ φ) X Q ε := fun s hs ↦ h hs.2 s hs.1

theorem bud_zero : (0 : ℝ≥0∞) ≤ bud Lr M Wm Nm C 0 0 0 := zero_le

theorem Ok.mono {ref : PE} {Wt Wt' : List KeccakState} {B B' : ℕ} {σ : GS} (h : Ok ref Wt B σ)
    (hW : ∀ w ∈ Wt', w ∈ Wt) (hB : B ≤ B') : Ok ref Wt' B' σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hB, fun w hw ↦ h.2.2.2.2 w (hW w hw)⟩

/-- **A run of forward calls**, in the budget. -/
theorem ht_fwdB {α : Type} (Y : OracleComp FwdSpec α) (hY : QueryCostAtMost (simulateQ embF Y) costPiF C)
    (ref : PE) (Wt : List KeccakState) (B : ℕ) (hW : Wt.length ≤ Wm) (hB : B + C ≤ M)
    (hM : 2 * M ≤ Fintype.card KeccakState) :
    HT (Ok ref Wt B) (simulateQ embF Y) (fun _ ↦ Ok ref Wt (B + C)) (bud Lr M Wm Nm C 1 0 0) :=
  (ht_fwd Y C hY ref Wt B (by omega)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) (by
    unfold bud εF
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    gcongr)

theorem length_watch (ys : Array (Array KeccakState)) : ∀ N : ℕ, (watch N ys).length = 4 * N
  | 0 => rfl
  | N + 1 => by
    have := length_watch ys N
    simp only [watch] at this ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, this]
    simp
    omega

theorem mem_watch {N : ℕ} {ys : Array (Array KeccakState)} {i : ℕ} (hi : i < N) (k : Fin 4) :
    ysAt ys i k ∈ watch N ys := by
  simp only [watch, List.mem_flatMap, List.mem_range, List.mem_ofFn]
  exact ⟨i, hi, k, rfl⟩

/-- **A simulated commitment** of `2^μ` words: its chain answers watched and their capacities good. -/
theorem ht_simCommit (μ : ℕ) (hC : QueryCostAtMost (simCommitG freeOps μ) costPiF C) (ref : PE)
    (Wt : List KeccakState) (B : ℕ) (hr : ref.length ≤ Lr) (hN : 2 ^ height μ ≤ Nm)
    (hW : Wt.length + 4 * 2 ^ height μ ≤ Wm) (hB : B + C + C ≤ M) (hM : 2 * M ≤ Fintype.card KeccakState) :
    HT (Ok ref Wt B) (simCommitG freeOps μ) (fun hc σ ↦ ∃ ys levels z, hc.1 = .sim μ ys levels z ∧
      CapGood ref (2 ^ height μ) ys ∧ Ok ref (Wt ++ watch (2 ^ height μ) ys) (B + C + C) σ)
      (bud Lr M Wm Nm C 2 1 0) := by
  unfold simCommitG at hC ⊢
  refine HT.seqB 0 1 0 2 0 0 hC (fun _ ↦ (ht_ys _ ref Wt B).mono (fun _ h ↦ h) (fun _ _ h ↦ h) ?_)
    (fun ys _ hC ↦ ?_) le_rfl le_rfl le_rfl
  · unfold bud εY
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add]
    gcongr
    all_goals first | exact_mod_cast hN | exact_mod_cast hr | exact_mod_cast (show B ≤ M by omega)
  refine HT.pre_prop' fun hcap ↦ ?_
  have hW' : (Wt ++ watch (2 ^ height μ) ys).length ≤ Wm := by
    rw [List.length_append, length_watch]
    exact hW
  dsimp only at hC ⊢
  rw [levelsM_embF] at hC ⊢
  refine HT.seqB 1 0 0 1 0 0 hC (fun h ↦ ht_fwdB _ h ref _ B hW' (by omega) hM) (fun levels _ hC ↦ ?_)
    le_rfl le_rfl le_rfl
  rw [oodPointWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 0 0 0 hC (fun h ↦ ht_fwdB _ h ref _ (B + C) hW' (by omega) hM) (fun z _ hC ↦ ?_)
    le_rfl le_rfl le_rfl
  refine HT.seqB 0 0 0 0 0 0 hC (fun _ ↦ (ht_coin _).mono (fun _ h ↦ h) (fun _ _ h ↦ h) bud_zero)
    (fun a _ _ ↦ HT.pure' _ (fun s hs ↦ ⟨ys, levels, z, rfl, hcap, hs⟩) _) le_rfl le_rfl le_rfl

/-- **A simulated opening** of a watched simulated commitment: the programming keeps the flag down. -/
theorem ht_simOpen (μ : ℕ) (ys : Array (Array KeccakState)) (levels : List (Array Digest)) (z : List E)
    (c : Commitment) (claim : Claim) (hC : QueryCostAtMost (simOpenG freeOps (.sim μ ys levels z) c claim) costPiF C)
    (hμ : (layoutOf μ).n = μ) (hL : (layoutOf μ).n ≤ 64)
    (hNl : V5zCore.PlainZkTable.nLeaves (layoutOf μ) = 2 ^ height μ)
    (hfree : ∀ i : Fin (V5zCore.PlainZkTable.nLeaves (layoutOf μ)),
      ∃ (q : Fin (layoutOf μ).dv → E) (m nq : ℕ) (c : OpenCoins (layoutOf μ).n m nq), (layoutOf μ).BlockFree c q i.val)
    (ref : PE) (Wt : List KeccakState) (B : ℕ) (hr : ref.length ≤ Lr) (hN : 2 ^ height μ ≤ Nm)
    (hcap : CapGood ref (2 ^ height μ) ys) (hWt : ∀ w ∈ watch (2 ^ height μ) ys, w ∈ Wt)
    (hW : Wt.length ≤ Wm) (hB : B + C ≤ M) (hM : 2 * M ≤ Fintype.card KeccakState) :
    HT (Ok ref Wt B) (simOpenG freeOps (.sim μ ys levels z) c claim)
      (fun _ ↦ Ok ref Wt (B + C + 4 * 2 ^ height μ)) (bud Lr M Wm Nm C 1 0 1) := by
  unfold simOpenG at hC ⊢
  refine HT.seqB 0 0 1 1 0 0 hC (fun _ ↦ (ht_table _ hL hfree claim z c.ood ref (Ok ref Wt B)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) ?_) (fun table _ hC ↦ ?_) le_rfl le_rfl le_rfl
  · unfold bud εT
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add, hNl]
    gcongr
  refine HT.pre_prop' fun hstart ↦ ?_
  dsimp only at hC ⊢
  rw [proveClaimWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 0 0 0 hC (fun h ↦ ht_fwdB _ h ref Wt B hW hB hM) (fun r _ hC ↦ ?_) le_rfl le_rfl le_rfl
  refine HT.seqB 0 0 0 0 0 0 hC (fun _ ↦ (ht_prog ref Wt (B + C) (2 ^ height μ) _ ys _
    (fun i hi ↦ hNl ▸ V5z.StepWT.GlueW.lt_of_mem_revList hi) hcap
    (fun i hi x hx ↦ by rw [← hμ]; exact hstart i (hNl ▸ hi) x hx)
    (fun i hi k ↦ hWt _ (mem_watch hi k))).mono (fun _ h ↦ h) (fun _ _ h ↦ h.mono (fun _ h ↦ h) ?_) bud_zero)
    (fun _ _ _ ↦ HT.pure' _ (fun _ h ↦ h) _) le_rfl le_rfl le_rfl
  have hlen : (revList (layoutOf μ) (revOpen (layoutOf μ) levels.toArray (c, claim) r)).length ≤ 2 ^ height μ := by
    unfold revList
    rw [List.length_map, ← hNl]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  omega


end Seg

end Flag

end

end V5z.Multi

/-- info: 'V5z.Multi.Flag.ht_simCommit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_simCommit

/-- info: 'V5z.Multi.Flag.ht_simOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_simOpen
