-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, an output with a proof shows the opened leaves).
import PlainZkTable.FlagProver
import WhirView.PrefixReach

/-!
# An output with a proof shows the leaves at the query positions (`ProverFacts.reveal`)

On the feed of `F`'s answers (which is the run's answers `ys` when the run ends there with an output), every table's
run has `t₀`'s path; with a proof, the run opened the table first at `openQ` of that path, `q0 n` positions
(`runFrom_reach0`), and its openings begin with the table's there. Two tables with the same output have the same
openings, hence the same leaves at the coins' query positions (`pf_reveal`). With `pf_full` and `pf_qfree`:
**`proverFacts`**, the honest prover's facts at every admissible size, and at the deployed ones (`proverFacts_W`,
`proverFacts_T`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open WhirView PcsQuotient
open LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

noncomputable section

variable (L : Layout)

/-- The run's first part. -/
abbrev qA (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) : Array (Array Digest) × List E × FS :=
  pre0 L (Array.ofFn dg) (W, [])

/-- The commitment of a table on the feed. -/
abbrev comT (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) : Commitment :=
  comA L t (qA L dg W).1 (qA L dg W).2.1

/-- The second part. -/
abbrev uA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    List E × Sponge × FS :=
  pre1 (qA L dg W).2.2 (comT L t dg W) (claimA L p t)

/-- The opening's program and script. -/
abbrev progA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    Prog Unit :=
  verifyStackedOpening (claimA L p t).point.length logInvRate
    (pcsStackClaims (uA L p t dg W).1 (comT L t dg W) (claimA L p t))

abbrev scrA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    Option (Script Unit) :=
  some (pcsOpeningScript (claimA L p t).point.length t.toArray (uA L p t dg W).1 (comT L t dg W) (claimA L p t))

/-- The opening's run on the feed. -/
abbrev rfA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :=
  (runFrom fpop nonceFuel (progA L p t dg W) (scrA L p t dg W) (uA L p t dg W).2.1 [treeA L t (qA L dg W).1]).run
    (uA L p t dg W).2.2

theorem runA_proof (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (runA L p t dg W).1.1.2 = (rfA L p t dg W).1.map fun v ↦
      ⟨(digestScalars (comT L t dg W).root).1 :: (digestScalars (comT L t dg W).root).2 :: v.1, v.2⟩ := by
  unfold runA
  rw [postA_run']
  dsimp only
  rw [runFromTH_run_feed]

theorem runA_trace (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (runA L p t dg W).1.2.2.2 = traceF nonceFuel (progA L p t dg W) (scrA L p t dg W) (uA L p t dg W).2.1
      [treeA L t (qA L dg W).1] (uA L p t dg W).2.2 := by
  unfold runA
  rw [postA_run']
  dsimp only
  rw [runFromTH_run_feed]

/-- **An output with a proof opened the table first** at the path's `openQ`, `q0 n` positions. -/
theorem runA_openings (hadm : Whir.Admissible L.n logInvRate) (p : Fin L.dv → E) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) (pr : Compile.Proof)
    (hpr : (runA L p t dg W).1.1.2 = some pr) :
    (openQ (runA L p t dg W).1.2.2.2).length = q0 L.n ∧
      ∃ rest, pr.openings = (openQ (runA L p t dg W).1.2.2.2).map (treeA L t (qA L dg W).1).opening ++ rest := by
  rw [runA_proof] at hpr
  obtain ⟨⟨str, ops⟩, h1, h2⟩ := option_map_some hpr
  have hn : (claimA L p t).point.length = L.n := List.length_ofFn
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have hR : Reach0 (q0 L.n) (progA L p t dg W) := by
    unfold progA
    rw [hn]
    exact reach0_verifyStackedOpening L.n _ hadm h64
  obtain ⟨hl, rest, hops⟩ := runFrom_reach0 nonceFuel (q0 L.n) _ _ _ _ _ (treeA L t (qA L dg W).1) hR rfl str ops h1
  rw [runA_trace]
  refine ⟨hl, rest, ?_⟩
  rw [← h2]
  exact hops

theorem runA_logLength (p : Fin L.dv → E) (t t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (runA L p t dg W).2.2.length = (runA L p t₀ dg W).2.2.length := by
  obtain ⟨-, -, h⟩ := postA_shape L p t t₀ (Array.ofFn dg) (W, []) (W, []) rfl
  dsimp only at h
  simp only [List.length_nil, Nat.add_zero] at h
  exact h

theorem log_W (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    (runA L p t₀ dg (Wf L p F t₀ dg)).2.2.length = (Wf L p F t₀ dg).length := by
  rw [run_W]
  simp [Wf]

/-- **A run ending after the answers `ys`**, `F` answering its calls along `ys`: the feed of `F`'s answers is `ys`. -/
theorem Wf_eq_calls (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (o : OpenOut) (hC : Calls L p F t₀ dg ys)
    (ho : hd L p t₀ dg ys = .inr o) : Wf L p F t₀ dg = ys := by
  obtain ⟨hle, hys⟩ := ys_prefix L p F t₀ dg ys hC
  by_cases hlt : ys.length < (Wf L p F t₀ dg).length
  · have h := hd_run_lt L p t₀ dg (Wf L p F t₀ dg) ys.length hle (by rw [log_W]; exact hlt)
    rw [← hys, ho] at h
    cases h
  · rw [hys, List.take_of_length_le (by omega)]

/-- **An output with a proof shows the leaves at the query positions.** -/
theorem pf_reveal (hadm : Whir.Admissible L.n logInvRate) (p : Fin L.dv → E) :
    ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ o, hd L p t₀ dg ys = .inr o → o.2.isSome →
      ∀ t₁ t₂, hd L p t₁ dg ys = hd L p t₂ dg ys →
      ∀ j, leaf t₁ ((idCoins L (q0 L.n) p F t₀ dg).Q j) = leaf t₂ ((idCoins L (q0 L.n) p F t₀ dg).Q j) := by
  intro F t₀ dg ys hC o ho hso t₁ t₂ h12 j
  have hW := Wf_eq_calls L p F t₀ dg ys o hC ho
  have hc := coins_W L (q0 L.n) p F t₀ dg
  rw [hW] at hc
  rw [hc]
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have hl₀ : (runA L p t₀ dg ys).2.2.length = ys.length := by
    have := log_W L p F t₀ dg
    rwa [hW] at this
  have hout : ∀ t, hd L p t dg ys = .inr (runA L p t dg ys).1.1 := fun t ↦ by
    have := hd_run_ge L p t dg ys ys.length le_rfl (by rw [runA_logLength L p t t₀, hl₀])
    rwa [List.take_length] at this
  have ho₀ : (runA L p t₀ dg ys).1.1 = o := Sum.inr.inj ((hout t₀).symm.trans ho)
  have h12' : (runA L p t₁ dg ys).1.1 = (runA L p t₂ dg ys).1.1 :=
    Sum.inr.inj ((hout t₁).symm.trans (h12.trans (hout t₂)))
  -- the path and the proof
  have hsh : ∀ t, (runA L p t dg ys).1.1.2.isNone = (runA L p t₀ dg ys).1.1.2.isNone ∧
      (runA L p t dg ys).1.2.2.2 = (runA L p t₀ dg ys).1.2.2.2 := fun t ↦ by
    obtain ⟨⟨h1, -, -, h3⟩, -⟩ := postA_shape L p t t₀ (Array.ofFn dg) (ys, []) (ys, []) rfl
    exact ⟨h1, h3⟩
  obtain ⟨pr, hpr⟩ : ∃ pr, (runA L p t₁ dg ys).1.1.2 = some pr := by
    have h1 := (hsh t₁).1
    rw [ho₀] at h1
    cases hX : (runA L p t₁ dg ys).1.1.2 with
    | none =>
      rw [hX] at h1
      cases h : o.2 <;> simp_all
    | some pr => exact ⟨pr, rfl⟩
  have hpr₂ : (runA L p t₂ dg ys).1.1.2 = some pr := by rw [← h12', hpr]
  obtain ⟨hq₁, rest₁, hops₁⟩ := runA_openings L hadm p t₁ dg ys pr hpr
  obtain ⟨-, rest₂, hops₂⟩ := runA_openings L hadm p t₂ dg ys pr hpr₂
  rw [(hsh t₁).2] at hq₁ hops₁
  rw [(hsh t₂).2] at hops₂
  set τ₀ := (runA L p t₀ dg ys).1.2.2.2
  have hmap : (openQ τ₀).map (treeA L t₁ (qA L dg ys).1).opening =
      (openQ τ₀).map (treeA L t₂ (qA L dg ys).1).opening :=
    (List.append_inj (hops₁.symm.trans hops₂) (by simp)).1
  have hj : j.val < (openQ τ₀).length := by rw [hq₁]; exact j.isLt
  have hop := congrArg (fun l ↦ l[j.val]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hop
  have hrow := congrArg Opening.leaf hop
  simp only [Tree.opening, treeA] at hrow
  rw [stackWordFast_table h64, stackWordFast_table h64] at hrow
  have he : L.n - laneFold + logInvRate = L.n - 5 := by
    have := hadm.1; simp only [Whir.minLogStack] at this; simp only [laneFold, logInvRate]; omega
  rw [he] at hrow
  funext i
  simp only [leaf, pathCoins, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hrow]

/-- **The honest prover's facts** at every admissible size. -/
theorem proverFacts (hadm : Whir.Admissible L.n logInvRate) (p : Fin L.dv → E) : ProverFacts L p (q0 L.n) :=
  proverFacts_of_reveal L hadm p (pf_reveal L hadm p)

end

/-- info: 'V5zCore.PlainZkTable.proverFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proverFacts

end V5zCore.PlainZkTable
