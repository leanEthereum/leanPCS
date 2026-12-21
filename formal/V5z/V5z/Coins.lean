-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: completeness's and zero knowledge's two samplers of v5z's coins have one law, and both end theorems
-- stated for one sampler and one prover run.
import Completeness5
import ZK5End

/-!
# One sampler for completeness and zero knowledge

Completeness (`PcsQuotient5.sampleCoins5`, `formal/Completeness5`) and zero knowledge (`V5z.sampleCoins5`,
`formal/ZK5End`) draw the prover's coins (`V5zCore.Coins5`: the padding rows' `X, Y, C`, `W`'s and `T`'s mask
coordinates) by two programs: the first draws `3 padRows + |W's masks| + |T's masks|` words and reads padding row
`k`'s `X, Y, C` at words `3k, 3k + 1, 3k + 2`; the second draws every `X`, then every `Y`, then every `C`, then the
masks. Here:

* **both are uniform** (`prEvent_split`, `prEvent_prodWords`): at every sizes `P, A, B` each gives every outcome the
  mass `2^-64 (3P + A + B)`; the first because reading the words is a bijection `UInt64^(3P+A+B) ≃ K^…`
  (`splitInv`), the second as a product of independent uniform draws. Stated at generic sizes, then instantiated
  (the deployed sizes are closed terms of about `2^26` words, never evaluated);
* **so they are equal in law** (`coins_eqd`), and so are the runs that draw them against the lazily sampled
  permutation, whatever comes before and after (`sampler_swap`);
* **one prover run** (`realProof5`: `V5z.sampleCoins5`, then the deployed prover over plain WHIR on `circuit5`):
  zero knowledge's real experiment is it followed by the distinguisher (`realExperiment5_eq`), and the completeness
  experiment with the same run, after the setup, followed by the verifier (`completenessExperimentShared`), is
  completeness's in law (`completenessExperiment5_eqd`), so it rejects with probability at most `2^-143`
  (`completeness_shared`).
-/

set_option linter.concreteInstances false

namespace V5z.Coins

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (coinsOf cwDist c64 prEvent_cwDist StateIndep indep_coinWord lazy_coin)
open scoped ENNReal

set_option linter.unusedSimpArgs false

noncomputable section

-- The coins' number is a closed term of about `2^26`: never evaluate `List.range coinWords5`.
attribute [local irreducible] PcsQuotient5.coinWords5

/-! ## The coins at generic sizes -/

/-- The coins' three groups at sizes `P, A, B`: the padding rows' triples, `W`'s and `T`'s mask coordinates. -/
abbrev Tri (P A B : ℕ) : Type := (Fin P → K × K × K) × (Fin A → K) × (Fin B → K)

/-- Component `r` of a triple (`0, 1`, else `2`). -/
def tri3 (x : K × K × K) (r : ℕ) : K := if r = 0 then x.1 else if r = 1 then x.2.1 else x.2.2

/-- **Completeness's reading of raw words** (`coins5Of` at generic sizes): row `k`'s triple at words
`3k, 3k + 1, 3k + 2`, then the two mask groups. -/
def splitWords (P A B : ℕ) (ws : List UInt64) : Tri P A B :=
  (fun k ↦ (K.ofLane (ws.getD (3 * k.val) 0), K.ofLane (ws.getD (3 * k.val + 1) 0),
      K.ofLane (ws.getD (3 * k.val + 2) 0)),
    fun i ↦ K.ofLane (ws.getD (3 * P + i.val) 0), fun i ↦ K.ofLane (ws.getD (3 * P + A + i.val) 0))

/-- The words of coins: the inverse of `splitWords` on `3P + A + B` words. -/
def splitInv (P A B : ℕ) (t : Tri P A B) : Fin (3 * P + A + B) → UInt64 := fun j ↦
  if h : j.val < 3 * P then (tri3 (t.1 ⟨j.val / 3, by omega⟩) (j.val % 3)).lane
  else if h' : j.val < 3 * P + A then (t.2.1 ⟨j.val - 3 * P, by omega⟩).lane
  else (t.2.2 ⟨j.val - 3 * P - A, by omega⟩).lane

theorem getD_ofFn {n : ℕ} (f : Fin n → UInt64) (j : ℕ) :
    (List.ofFn f).getD j 0 = if h : j < n then f ⟨j, h⟩ else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with h <;> simp [h]

theorem getD_ofFn_eq {n : ℕ} (f : Fin n → UInt64) (j : Fin n) (i : ℕ) (h : i = j.val) :
    (List.ofFn f).getD i 0 = f j := by
  subst h
  rw [getD_ofFn]
  simp only [j.isLt, ↓reduceDIte]

theorem tri3_zero (x : K × K × K) : tri3 x 0 = x.1 := rfl
theorem tri3_one (x : K × K × K) : tri3 x 1 = x.2.1 := rfl
theorem tri3_two (x : K × K × K) : tri3 x 2 = x.2.2 := rfl

theorem splitInv_pad (P A B : ℕ) (t : Tri P A B) (k : Fin P) (r : ℕ) (hr : r < 3) (h : 3 * k.val + r < 3 * P + A + B) :
    splitInv P A B t ⟨3 * k.val + r, h⟩ = (tri3 (t.1 k) r).lane := by
  have h1 : 3 * k.val + r < 3 * P := by omega
  have e : (⟨(3 * k.val + r) / 3, by omega⟩ : Fin P) = k := Fin.ext (by simp only [Fin.val_mk]; omega)
  simp only [splitInv, h1, ↓reduceDIte, e, show (3 * k.val + r) % 3 = r by omega]

theorem splitInv_W (P A B : ℕ) (t : Tri P A B) (i : Fin A) (h : 3 * P + i.val < 3 * P + A + B) :
    splitInv P A B t ⟨3 * P + i.val, h⟩ = (t.2.1 i).lane := by
  have h1 : ¬ 3 * P + i.val < 3 * P := by omega
  have h2 : 3 * P + i.val < 3 * P + A := by omega
  have e : (⟨3 * P + i.val - 3 * P, by omega⟩ : Fin A) = i := Fin.ext (by simp only [Fin.val_mk]; omega)
  simp only [splitInv, h1, h2, ↓reduceDIte, e]

theorem splitInv_T (P A B : ℕ) (t : Tri P A B) (i : Fin B) (h : 3 * P + A + i.val < 3 * P + A + B) :
    splitInv P A B t ⟨3 * P + A + i.val, h⟩ = (t.2.2 i).lane := by
  have h1 : ¬ 3 * P + A + i.val < 3 * P := by omega
  have h2 : ¬ 3 * P + A + i.val < 3 * P + A := by omega
  have e : (⟨3 * P + A + i.val - 3 * P - A, by omega⟩ : Fin B) = i := Fin.ext (by simp only [Fin.val_mk]; omega)
  simp only [splitInv, h1, h2, ↓reduceDIte, e]

theorem split_splitInv (P A B : ℕ) (t : Tri P A B) : splitWords P A B (List.ofFn (splitInv P A B t)) = t := by
  obtain ⟨p, mW, mT⟩ := t
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k
    have h0 : 3 * k.val + 0 < 3 * P + A + B := by omega
    have h1 : 3 * k.val + 1 < 3 * P + A + B := by omega
    have h2 : 3 * k.val + 2 < 3 * P + A + B := by omega
    show (K.ofLane _, K.ofLane _, K.ofLane _) = p k
    rw [getD_ofFn_eq _ ⟨3 * k.val + 0, h0⟩ (3 * k.val) rfl, getD_ofFn_eq _ ⟨3 * k.val + 1, h1⟩ _ rfl,
      getD_ofFn_eq _ ⟨3 * k.val + 2, h2⟩ _ rfl, splitInv_pad _ _ _ _ k 0 (by omega) h0,
      splitInv_pad _ _ _ _ k 1 (by omega) h1, splitInv_pad _ _ _ _ k 2 (by omega) h2]
    rfl
  · funext i
    have h0 : 3 * P + i.val < 3 * P + A + B := by omega
    show K.ofLane _ = mW i
    rw [getD_ofFn_eq _ ⟨3 * P + i.val, h0⟩ _ rfl, splitInv_W _ _ _ _ i h0]
    rfl
  · funext i
    have h0 : 3 * P + A + i.val < 3 * P + A + B := by omega
    show K.ofLane _ = mT i
    rw [getD_ofFn_eq _ ⟨3 * P + A + i.val, h0⟩ _ rfl, splitInv_T _ _ _ _ i h0]
    rfl

theorem splitInv_split (P A B : ℕ) (f : Fin (3 * P + A + B) → UInt64) :
    splitInv P A B (splitWords P A B (List.ofFn f)) = f := by
  funext j
  by_cases h1 : j.val < 3 * P
  · have hr : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
    simp only [splitInv, h1, ↓reduceDIte, splitWords, Fin.val_mk]
    rcases hr with hr | hr | hr
    · rw [hr, tri3_zero]
      exact getD_ofFn_eq f j _ (by omega)
    · rw [hr, tri3_one]
      exact getD_ofFn_eq f j _ (by omega)
    · rw [hr, tri3_two]
      exact getD_ofFn_eq f j _ (by omega)
  · by_cases h2 : j.val < 3 * P + A
    · simp only [splitInv, h1, h2, ↓reduceDIte, splitWords, Fin.val_mk]
      exact getD_ofFn_eq f j _ (by omega)
    · simp only [splitInv, h1, h2, ↓reduceDIte, splitWords, Fin.val_mk]
      exact getD_ofFn_eq f j _ (by omega)

/-- **Completeness's reading of uniform words is uniform**: every coins have the mass `c64^(3P + A + B)`. -/
theorem prEvent_split (P A B : ℕ) (t : Tri P A B) :
    Pr{let z ← splitWords P A B <$> (List.range (3 * P + A + B)).mapM fun _ ↦ cwDist}[z = t] =
      c64 ^ (3 * P + A + B) := by
  classical
  rw [prEvent_map, V5z.MaskUniform.prEvent_mapM_card _ c64 prEvent_cwDist]
  have h1 : (Finset.univ.filter fun f : Fin (3 * P + A + B) → UInt64 ↦ splitWords P A B (List.ofFn f) = t) =
      {splitInv P A B t} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rw [← h, splitInv_split]
    · intro h
      rw [h, split_splitInv]
  rw [h1, Finset.card_singleton, Nat.cast_one, mul_one]

/-! ## Zero knowledge's draw at generic sizes -/

/-- The five groups, drawn one after the other. -/
def prodWords (P A B : ℕ) : ProbComp ((Fin P → K) × (Fin P → K) × (Fin P → K) × (Fin A → K) × (Fin B → K)) := do
  let x ← V5z.wordsDist P
  let y ← V5z.wordsDist P
  let c ← V5z.wordsDist P
  let mW ← V5z.wordsDist A
  let mT ← V5z.wordsDist B
  return (x, y, c, mW, mT)

/-- **Zero knowledge's draw** at generic sizes (`V5z.sampleCoins5`'s law): `X`, `Y`, `C`, then the masks. -/
def triZK (P A B : ℕ) : ProbComp (Tri P A B) :=
  (fun z ↦ ((fun k ↦ (z.1 k, z.2.1 k, z.2.2.1 k)), z.2.2.2.1, z.2.2.2.2)) <$> prodWords P A B

/-- Two independent draws. -/
theorem prEvent_pair {α β : Type} (X : ProbComp α) (Y : ProbComp β) (a₀ : α) (b₀ : β) :
    Pr{let z ← (X >>= fun a ↦ (fun b ↦ (a, b)) <$> Y)}[z = (a₀, b₀)] =
      Pr{let a ← X}[a = a₀] * Pr{let b ← Y}[b = b₀] := by
  classical
  rw [prEvent_bind_eq_tsum, tsum_eq_single a₀]
  · rw [prEvent_map]
    simp only [Prod.mk.injEq, true_and]
  · intro a ha
    rw [prEvent_map]
    have : Pr{let b ← Y}[(a, b) = (a₀, b₀)] = 0 :=
      (prEvent_eq_zero_iff _ _).2 fun b _ h ↦ ha (Prod.mk.inj h).1
    rw [this, mul_zero]

theorem prodWords_eq (P A B : ℕ) : prodWords P A B =
    V5z.wordsDist P >>= fun x ↦ (fun r ↦ (x, r)) <$> (V5z.wordsDist P >>= fun y ↦ (fun r ↦ (y, r)) <$>
      (V5z.wordsDist P >>= fun c ↦ (fun r ↦ (c, r)) <$>
        (V5z.wordsDist A >>= fun mW ↦ (fun mT ↦ (mW, mT)) <$> V5z.wordsDist B))) := by
  simp only [prodWords, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

theorem prEvent_prodWords (P A B : ℕ) (z : (Fin P → K) × (Fin P → K) × (Fin P → K) × (Fin A → K) × (Fin B → K)) :
    Pr{let y ← prodWords P A B}[y = z] = c64 ^ (3 * P + A + B) := by
  obtain ⟨x, y, c, mW, mT⟩ := z
  rw [prodWords_eq, prEvent_pair, prEvent_pair, prEvent_pair, prEvent_pair]
  simp only [V5z.MaskUniform.prEvent_wordsDist]
  ring

/-- `triZK`'s map is injective. -/
theorem prEvent_triZK (P A B : ℕ) (t : Tri P A B) :
    Pr{let y ← triZK P A B}[y = t] = c64 ^ (3 * P + A + B) := by
  classical
  rw [triZK, prEvent_map]
  have h : ∀ z : (Fin P → K) × (Fin P → K) × (Fin P → K) × (Fin A → K) × (Fin B → K),
      ((fun k ↦ (z.1 k, z.2.1 k, z.2.2.1 k)), z.2.2.2.1, z.2.2.2.2) = t ↔
        z = (fun k ↦ (t.1 k).1, fun k ↦ (t.1 k).2.1, fun k ↦ (t.1 k).2.2, t.2.1, t.2.2) := by
    intro z
    obtain ⟨x, y, c, mW, mT⟩ := z
    obtain ⟨p, tW, tT⟩ := t
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl, rfl⟩
      subst hp
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  simp only [h]
  exact prEvent_prodWords P A B _

/-- **The two draws are equal in law** at every sizes. -/
theorem split_eqd (P A B : ℕ) :
    splitWords P A B <$> (List.range (3 * P + A + B)).mapM (fun _ ↦ cwDist) =ᵈ triZK P A B := by
  refine evalDistEq_iff_forall_prEvent_eq_output.2 fun t ↦ ?_
  rw [prEvent_split, prEvent_triZK]

/-! ## The deployed sizes -/

/-- `Tri` to `Coins5`. -/
def mkCoins (t : Tri padRows wLayout.maskDim tLayout.maskDim) : Coins5 := ⟨t.1, t.2.1, t.2.2⟩

theorem coins5Of_eq (ws : List UInt64) :
    coins5Of ws = mkCoins (splitWords padRows wLayout.maskDim tLayout.maskDim ws) := rfl

/-- Completeness's coins, run on `ProbComp`'s coins. -/
theorem coinsDistC_eq : simulateQ coinsOf PcsQuotient5.sampleCoins5 =
    mkCoins <$> (splitWords padRows wLayout.maskDim tLayout.maskDim <$>
      (List.range (3 * padRows + wLayout.maskDim + tLayout.maskDim)).mapM fun _ ↦ cwDist) := by
  rw [PcsQuotient5.sampleCoins5, simulateQ_map, rawCoins5, simulateQ_list_mapM, Functor.map_map]
  unfold coinWords5
  rfl

/-- Zero knowledge's coins, run on `ProbComp`'s coins. -/
theorem coinsDist5_eq' : V5z.coinsDist5 = mkCoins <$> triZK padRows wLayout.maskDim tLayout.maskDim := by
  rw [V5z.coinsDist5_eq, triZK, prodWords, Functor.map_map]
  simp only [V5z.padDist, map_bind, bind_assoc, pure_bind, map_pure]
  rfl

/-- **Completeness's and zero knowledge's coins are equal in law.** -/
theorem coins_eqd : simulateQ coinsOf PcsQuotient5.sampleCoins5 =ᵈ V5z.coinsDist5 := by
  rw [coinsDistC_eq, coinsDist5_eq']
  exact EvalDistEq.map (split_eqd _ _ _) _

/-! ## Against the lazily sampled permutation -/

theorem indep_lazy_coinWord :
    StateIndep (simulateQ lazyRandomPermutationOracles coinWord) (simulateQ coinsOf coinWord) :=
  indep_coinWord _ lazy_coin

theorem indep_lazy_sampleCoinsC : StateIndep (simulateQ lazyRandomPermutationOracles PcsQuotient5.sampleCoins5)
    (simulateQ coinsOf PcsQuotient5.sampleCoins5) := by
  simp only [PcsQuotient5.sampleCoins5, rawCoins5, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_list_mapM,
    Function.comp_def, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ indep_lazy_coinWord) _).bind' fun _ ↦ StateIndep.pure' _

theorem indep_lazy_sampleWords (n : ℕ) :
    StateIndep (simulateQ lazyRandomPermutationOracles (V5z.sampleWords n)) (simulateQ coinsOf (V5z.sampleWords n)) := by
  simp only [V5z.sampleWords, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ indep_lazy_coinWord) _).bind' fun _ ↦ StateIndep.pure' _

theorem indep_lazy_sampleCoinsZ :
    StateIndep (simulateQ lazyRandomPermutationOracles V5z.sampleCoins5) V5z.coinsDist5 := by
  simp only [V5z.coinsDist5, V5z.sampleCoins5, simulateQ_bind, simulateQ_pure]
  exact (indep_lazy_sampleWords _).bind' fun _ ↦ (indep_lazy_sampleWords _).bind' fun _ ↦
    (indep_lazy_sampleWords _).bind' fun _ ↦ (indep_lazy_sampleWords _).bind' fun _ ↦
      (indep_lazy_sampleWords _).bind' fun _ ↦ StateIndep.pure' _

/-- A run with a coin-only draw in the middle: the draw's law, the rest against the lazy permutation. -/
theorem run_mid {α β γ : Type} {S : OracleComp RandomPermutationOracles γ} {D : ProbComp γ}
    (h : StateIndep (simulateQ lazyRandomPermutationOracles S) D)
    (pre : OracleComp RandomPermutationOracles α) (k : α → γ → OracleComp RandomPermutationOracles β) :
    runWithRandomPermutation (pre >>= fun a ↦ S >>= k a) =
      (simulateQ lazyRandomPermutationOracles pre).run [] >>= fun p ↦ D >>= fun c ↦
        (simulateQ lazyRandomPermutationOracles (k p.1 c)).run' p.2 := by
  simp only [runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, h _,
    bind_map_left]

/-- **The two samplers are interchangeable in any run** against the lazily sampled permutation, in law. -/
theorem sampler_swap {α β : Type} (pre : OracleComp RandomPermutationOracles α)
    (k : α → Coins5 → OracleComp RandomPermutationOracles β) :
    runWithRandomPermutation (pre >>= fun a ↦ PcsQuotient5.sampleCoins5 >>= k a) =ᵈ
      runWithRandomPermutation (pre >>= fun a ↦ V5z.sampleCoins5 >>= k a) := by
  rw [run_mid indep_lazy_sampleCoinsC, run_mid indep_lazy_sampleCoinsZ]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun _ ↦ EvalDistEq.bind coins_eqd fun _ ↦ EvalDistEq.refl _

/-- `sampler_swap` with nothing before the coins. -/
theorem sampler_swap₀ {β : Type} (k : Coins5 → OracleComp RandomPermutationOracles β) :
    runWithRandomPermutation (PcsQuotient5.sampleCoins5 >>= k) =ᵈ runWithRandomPermutation (V5z.sampleCoins5 >>= k) := by
  have h := sampler_swap (pure ()) fun _ ↦ k
  simpa only [pure_bind] using h

/-! ## One prover run for both theorems -/

/-- **The deployed prover's run**: zero knowledge's coins (`V5z.sampleCoins5`), then the v5z prover over plain WHIR
(`realPcs`, mumbai's prover on the masked layouts) on the deployed half circuit, `2^25` nonces a proof of work. -/
def realProof5 (stmt : Statement) (w : Secret) : OracleComp RandomPermutationOracles (Option Proof5) := do
  let coins ← V5z.sampleCoins5
  proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel circuit5 stmt (cells5 w)
    (RunCoins.ofCoins5 coins)

/-- **Zero knowledge's real experiment is that run, then the distinguisher.** -/
theorem realExperiment5_eq (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    realExperiment5 stmt w D = runWithRandomPermutation (realProof5 stmt w >>= D) := by
  simp only [realExperiment5, pcsExperiment5, realProof5, bind_assoc]

/-- **The completeness experiment on the same run**: the setup (the deployed index's commitment), then
`realProof5`, then the verifier's verdict; no proof is a failure. -/
def completenessExperimentShared (stmt : Statement) (w : Secret) : ProbComp Bool :=
  runWithRandomPermutation do
    let index ← setupIndex5
    match ← realProof5 stmt w with
    | none => return false
    | some proof => verifierC5 queryPermutation index stmt proof

/-- **Completeness's experiment and the shared one are equal in law**: the same setup, prover and verifier, the
coins drawn by the two samplers (`sampler_swap`). -/
theorem completenessExperiment5_eqd (stmt : Statement) (w : Secret) :
    completenessExperiment5 stmt w =ᵈ completenessExperimentShared stmt w := by
  have e0 : completenessExperiment5 stmt w = runWithRandomPermutation (setupIndex5 >>= fun idx ↦
      PcsQuotient5.sampleCoins5 >>= fun coins ↦ body5 stmt w idx coins) := by
    simp only [completenessExperiment5, setupIndex5, body5, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_apply, pure_bind]
    rfl
  have e1 : completenessExperimentShared stmt w = runWithRandomPermutation (setupIndex5 >>= fun idx ↦
      V5z.sampleCoins5 >>= fun coins ↦ body5 stmt w idx coins) := by
    simp only [completenessExperimentShared, realProof5, body5, bind_assoc]
    rfl
  rw [e0, e1]
  exact sampler_swap _ _

/-- **v5z's completeness on the shared run**: for every statement and witness of the relation, the setup, the
deployed prover's run `realProof5` (zero knowledge's sampler and prover) and the verifier reject with probability at
most `2^-143`, given the evaluated `WiringCheck5`. -/
theorem completeness_shared (hW : C5.WiringCheck5) (stmt : Statement) (w : Secret) (hrel : Relation stmt w) :
    Pr{let v ← completenessExperimentShared stmt w}[v = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 143 := by
  rw [← (completenessExperiment5_eqd stmt w).prEvent_eq fun v ↦ v = false]
  exact completeness5_end hW stmt w hrel

end

end V5z.Coins

/-- info: 'V5z.Coins.coins_eqd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.Coins.coins_eqd

/-- info: 'V5z.Coins.completeness_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.Coins.completeness_shared
