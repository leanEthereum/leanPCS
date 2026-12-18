-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`, `ZK5End.NoConfStart`): `T`'s opening before its leaves split into the fake table,
-- the opening's table-free prefix and its tracked rest (`ZK5End.ProverTracked`); a leaf's first block on a set of
-- lanes (`NoConfW.prEvent_start_le` with `k` of the `17` lanes fixed).
import ZK5End.NoConfStart
import ZK5End.ProverTracked

/-!
# `ProverStartT`: the run's shape and the leaves' fixed lanes

* **`tOpenRun_split`** (A3): `tOpenRun th cT clT` is the fake table, then the opening's prefix (`prefixP simPerm`:
  the claim's sponge, the root's halves, the out-of-domain point, `λ`; it reads no table), then the rest as a tracked
  program (`interpWith simPerm (restF simPerm …)`, `ZK5End.ProverTracked`'s `runF` after `λ`). The root of `T`'s tree
  is the committed levels' (`rootT`), no function of the table.
* **`prEvent_block_lanes_le`** (C): a leaf's first block takes given values on `k` of its `17` words with mass at
  most `|E| · c64^k` over the fake table's mask (uniform on the answer's fibre): the first block is onto `K^17` from
  the mask (`BlockFree`), so any `k` of its words are onto `K^k`, and the fibre costs a factor `|E|`.
  **`prEvent_start_lanes_le`**: the same for `k` lanes of the leaf's first input `start (row i)` (lane `j < 17` is
  word `j`'s, `firstState_get`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64)
open PcsQuotient.EndToEnd.FProg (interpWith)
open MerkleHide.KeccakLeaf (keccakChain firstState firstState_injective)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### (A3) The run's shape -/

/-- **`T`'s tree on a table**, with the committed levels. -/
def treeT (th : TH) (table : Array K) : Tree :=
  ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, th.2.1.toArray⟩

/-- **The committed root**: the tree's root reads the levels only. -/
def rootT (th : TH) : Digest := (th.2.1.toArray.getD (height tLayout.n) #[]).getD 0 default

theorem treeT_root (th : TH) (table : Array K) : (treeT th table).root = rootT th := rfl

/-- **`T`'s opening before its leaves, split** (A3): the fake table, the opening's table-free prefix up to `λ`, then
the rest with every permutation call tracked. -/
theorem tOpenRun_split (th : TH) (cT : Commitment) (clT : Claim) :
    tOpenRun th cT clT =
      (liftSim (fakeTable tLayout clT th.2.2 cT.ood) >>= fun table ↦
        V5z.Tracked.prefixP simPerm (rootT th) cT clT >>= fun pre ↦
        interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre) >>= fun oT ↦
        pure (table, oT)) := by
  unfold tOpenRun
  refine bind_congr fun table ↦ ?_
  rw [← proveClaimWith_simPerm, V5z.Tracked.proveClaimWith_split_lam, bind_assoc]
  rfl

/-- **The fake table's draw leaves the state alone.** -/
theorem indep_fakeTable (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) :
    PcsQuotient.EndToEnd.StateIndep (liftSim (fakeTable L claim z o))
      ((fun r ↦ (L.table (fakeData L claim.point claim.value)
        (fixMask L (fakeData L claim.point claim.value) z o r)).toArray) <$> wordsDist L.maskDim) := fun s ↦ by
  rw [run_fakeTable, Functor.map_map]

/-- **The table drawn after the prefix** (A3, in distribution): the prefix reads no table, so the fake table may be
drawn after it, just before the tracked rest. -/
theorem tOpenRun_swap (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) :
    (tOpenRun th cT clT).run s =ᵈ
      (V5z.Tracked.prefixP simPerm (rootT th) cT clT >>= fun pre ↦
        liftSim (fakeTable tLayout clT th.2.2 cT.ood) >>= fun table ↦
        interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre) >>= fun oT ↦
        pure (table, oT)).run s := by
  rw [tOpenRun_split]
  exact swap_indep (indep_fakeTable tLayout clT th.2.2 cT.ood) _
    (fun table pre ↦ interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre) >>=
      fun oT ↦ pure (table, oT)) s

/-! ### (C) A leaf's first block on `k` lanes -/

/-- **The restriction to `k` of the `17` words**, onto when the positions are distinct. -/
def restrictHom {k : ℕ} (ι : Fin k → Fin 17) : (Fin 17 → K) →+ (Fin k → K) :=
  AddMonoidHom.mk' (fun b j ↦ b (ι j)) fun _ _ ↦ rfl

theorem restrictHom_surjective {k : ℕ} {ι : Fin k → Fin 17} (hι : Function.Injective ι) :
    Function.Surjective (restrictHom ι) := fun w ↦
  ⟨Function.extend ι w 0, funext fun j ↦ hι.extend_apply w 0 j⟩

/-- **`k` words of a leaf's first block from the fake table's mask** take given values with mass at most
`|E| · c64^k`. -/
theorem prEvent_block_lanes_le (L : V5zCore.Layout) (D : Fin L.dataDim → K) (z : List E) (o : E) {i : ℕ}
    (hfree : ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i)
    {k : ℕ} (ι : Fin k → Fin 17) (hι : Function.Injective ι) (w : Fin k → K) :
    Pr{let r ← wordsDist L.maskDim}[∀ j, firstBlock (L.table D (fixMask L D z o r)) i (ι j) = w j] ≤
      Fintype.card E * c64 ^ k := by
  set Lf : (Fin L.maskDim → K) →+ (Fin 17 → K) :=
    AddMonoidHom.mk' (fun r ↦ firstBlock (L.maskOf r) i) (fun a b ↦ by
      simp only [map_add, V5zCore.Layout.firstBlock_add]) with hLf
  have hsurj : Function.Surjective Lf := by
    obtain ⟨q, m, nq, c, hB⟩ := hfree
    intro τ
    obtain ⟨r, -, hr⟩ := hB τ
    exact ⟨r, hr⟩
  have hsurj' : Function.Surjective ((restrictHom ι).comp Lf) :=
    (restrictHom_surjective hι).comp hsurj
  have hone : ∀ ρ : Fin L.maskDim → K,
      Pr{let r ← wordsDist L.maskDim}[∀ j, firstBlock (L.table D (r + ρ)) i (ι j) = w j] ≤ c64 ^ k := by
    intro ρ
    have e : ∀ r, (fun j ↦ firstBlock (L.table D (r + ρ)) i (ι j)) =
        (fun j ↦ firstBlock (L.table D ρ) i (ι j)) + ((restrictHom ι).comp Lf) r := by
      intro r
      have e0 : firstBlock (L.table D (r + ρ)) i = firstBlock (L.table D ρ) i + Lf r := by
        rw [hLf, AddMonoidHom.mk'_apply, ← V5zCore.Layout.firstBlock_add]
        congr 1
        simp only [V5zCore.Layout.table, map_add]
        abel
      funext j
      simp only [e0, Pi.add_apply, AddMonoidHom.comp_apply, restrictHom, AddMonoidHom.mk'_apply]
    have hiff : ∀ r, (∀ j, firstBlock (L.table D (r + ρ)) i (ι j) = w j) ↔
        (fun j ↦ firstBlock (L.table D ρ) i (ι j)) + ((restrictHom ι).comp Lf) r = w := by
      intro r
      rw [← e r, funext_iff]
    simp only [hiff]
    exact (prEvent_hom _ hsurj' _ w).le
  calc Pr{let r ← wordsDist L.maskDim}[∀ j, firstBlock (L.table D (fixMask L D z o r)) i (ι j) = w j]
      ≤ Pr{let r ← wordsDist L.maskDim}[∃ a : E,
          ∀ j, firstBlock (L.table D (r + maskShift L z a)) i (ι j) = w j] :=
        prEvent_mono _ _ _ fun r h ↦ ⟨_, h⟩
    _ ≤ ∑ a : E, Pr{let r ← wordsDist L.maskDim}[
          ∀ j, firstBlock (L.table D (r + maskShift L z a)) i (ι j) = w j] := prEvent_exists_le _ _
    _ ≤ ∑ _a : E, c64 ^ k := Finset.sum_le_sum fun a _ ↦ hone _
    _ = Fintype.card E * c64 ^ k := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Lane `j < 17` of a first block's state is word `j`'s lane. -/
theorem firstState_get (b : Fin 17 → K) (j : Fin 17) :
    (firstState b)[j.val]'(by have := j.isLt; omega) = (b j).lane := by
  simp [firstState, j.isLt]

/-- **`k` lanes of a leaf's first input from the fake table's mask** take given values with mass at most
`|E| · c64^k`. -/
theorem prEvent_start_lanes_le (L : V5zCore.Layout) (hL : L.n ≤ 64) (D : Fin L.dataDim → K) (z : List E) (o : E)
    {i : ℕ} (hi : i < V5zCore.PlainZkTable.nLeaves L)
    (hfree : ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i)
    {k : ℕ} (ι : Fin k → Fin 17) (hι : Function.Injective ι) (v : Fin k → UInt64) :
    Pr{let r ← wordsDist L.maskDim}[∀ j, (keccakChain.start
      (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i))[(ι j).val]'(by
          have := (ι j).isLt; omega) = v j] ≤ Fintype.card E * c64 ^ k := by
  simp only [start_table L hL D _ hi, firstState_get]
  by_cases hv : ∃ w : Fin k → K, ∀ j, (w j).lane = v j
  · obtain ⟨w, hw⟩ := hv
    refine le_trans (prEvent_mono _ _ (fun r ↦ ∀ j, firstBlock (L.table D (fixMask L D z o r)) i (ι j) = w j)
      fun r h j ↦ MerkleHide.KeccakLeaf.lane_injective ((h j).trans (hw j).symm)) ?_
    exact prEvent_block_lanes_le L D z o hfree ι hι w
  · refine le_trans (prEvent_mono _ _ (fun _ ↦ False) fun r h ↦ hv ⟨_, h⟩) ?_
    simp

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.tOpenRun_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.tOpenRun_split

/-- info: 'V5z.StepWT.GlueW.tOpenRun_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.tOpenRun_swap

/-- info: 'V5z.StepWT.GlueW.prEvent_start_lanes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.prEvent_start_lanes_le
