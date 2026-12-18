-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `SimBridge` (`SimCoins.lean`) at `W` and `T`, with no error.
-- The opening is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `proveClaimWith`'s `runFrom` against
-- `verifyStackedOpening`); the path's unfolding follows `PlainZkTable`'s `trace_parts` (`CoinsAltRunUnfold.lean`).
import ZK5End.SimCoins
import PlainZkTable.CoinsAltSplit

/-!
# The bridge: the coins read off the edges are the coins the opening computes

`simCoinsExp` drives the opening (`openC`, mumbai's prover over the simulator's `π`) and reads its coins off the
final edges (`simCoins`: the path `openTrace` over `edgeF`); `simCoinsM` computes them by the opening's own calls
(`coinTail` over `simPerm`). They have the same law:

* **A prefix of a computation** (`Pfx c₁ c₂`: `c₁ = g <$> pre`, `c₂ = pre >>= rest`, in any monad): `coinTail` is a
  prefix of `proveClaimWith` (`pfx_coinTail`), segment by segment against the verifier program (`pfx_reads`,
  `pfx_lane`, `pfx_samples`, `pfx_queries`), given level 0's shape (`LadderShape`).
* **The path over a function** is `coinTail`'s (`simCoins_eq`, after `trace_parts`).
* **The edges answer the run's calls** (`run_consistent`): the lazily sampled permutation keeps every forward answer
  it gave (`simPerm_facts`), so a computation's value is its value over any function agreeing with the final edges.
* **`simBridge_of`**: `SimBridge L nq good 0` where good points have `L.n` coordinates and level 0 has its shape;
  **`simBridge_W`**, **`simBridge_T`**: at `goodW`, `goodT`, every `nq`, `εB = 0`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView
open V5zCore.PlainZkTable.Coins (readM readsM sampleM laneRoundsM samplesM queriesM readsV)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Prefixes of a computation -/

section Pfx

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **`c₁` is read off a prefix of `c₂`**: `c₂` runs `pre` then `rest`, `c₁` is a function of `pre`'s value. -/
def Pfx {α β : Type} (c₁ : m α) (c₂ : m β) : Prop :=
  ∃ (γ : Type) (pre : m γ) (g : γ → α) (rest : γ → m β), c₁ = g <$> pre ∧ c₂ = pre >>= rest

theorem pfx_pure {α β : Type} (a : α) (c : m β) : Pfx (pure a) c :=
  ⟨Unit, pure (), fun _ ↦ a, fun _ ↦ c, by simp, by simp⟩

theorem Pfx.map {α β δ : Type} {c₁ : m α} {c₂ : m β} (h : Pfx c₁ c₂) (f : α → δ) : Pfx (f <$> c₁) c₂ := by
  obtain ⟨γ, pre, g, rest, h1, h2⟩ := h
  exact ⟨γ, pre, f ∘ g, rest, by rw [h1, Functor.map_map]; rfl, h2⟩

theorem Pfx.bind_right {α β δ : Type} {c₁ : m α} {c₂ : m β} (h : Pfx c₁ c₂) (k : β → m δ) :
    Pfx c₁ (c₂ >>= k) := by
  obtain ⟨γ, pre, g, rest, h1, h2⟩ := h
  exact ⟨γ, pre, g, fun x ↦ rest x >>= k, h1, by rw [h2, bind_assoc]⟩

theorem pfx_bind {α β δ : Type} (x : m α) {f : α → m β} {f' : α → m δ} (h : ∀ a, Pfx (f a) (f' a)) :
    Pfx (x >>= f) (x >>= f') := by
  choose γ pre g rest h1 h2 using h
  refine ⟨Σ a, γ a, x >>= fun a ↦ (fun d ↦ (⟨a, d⟩ : Σ a, γ a)) <$> pre a, fun p ↦ g p.1 p.2,
    fun p ↦ rest p.1 p.2, ?_, ?_⟩
  · rw [map_bind]
    refine bind_congr fun a ↦ ?_
    rw [h1 a, Functor.map_map]
  · rw [bind_assoc]
    refine bind_congr fun a ↦ ?_
    rw [h2 a, bind_map_left]

end Pfx

/-! ### The opening's segments as prefixes of the run -/

section Segments

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState) (fuel : ℕ)

theorem readsM_succ_bind {δ : Type} (k : ℕ) (sp : Sponge) (S : Option (Script Unit))
    (X : Sponge × Option (Script Unit) → m δ) :
    readsM F (k + 1) sp S >>= X =
      absorb F sp (Script.msgOf S) dsObserve >>= fun sp' ↦ readsM F k sp' (Script.afterSend S) >>= X := by
  simp only [readsM, readM, bind_assoc, pure_bind]

theorem pfx_reads {γ δ : Type} (cs : List Tree) : ∀ (k : ℕ) (K : List E → Prog γ) (S : Option (Script Unit))
    (sp : Sponge) (X : Sponge × Option (Script Unit) → m δ),
    (∀ r, Pfx (X r) (runFrom F fuel (K (readsV k S)) r.2 r.1 cs)) →
    Pfx (readsM F k sp S >>= X) (runFrom F fuel ((Prog.readScalars k).bind K) S sp cs)
  | 0, K, S, sp, X, h => by
    rw [show readsM F 0 sp S = pure (sp, S) from rfl, pure_bind]
    exact h (sp, S)
  | k + 1, K, S, sp, X, h => by
    have e : (Prog.readScalars (k + 1)).bind K =
        Prog.read fun x ↦ (Prog.readScalars k).bind fun xs ↦ K (x :: xs) := by
      simp only [Prog.readScalars, Prog.readScalar, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq, Prog.ret_bind]
      rfl
    rw [e, readsM_succ_bind]
    exact pfx_bind _ fun sp' ↦ (pfx_reads cs k (fun xs ↦ K (Script.msgOf S :: xs)) _ sp' X h).bind_right _

theorem round_eq {γ : Type} (t : E) (K : List E → Prog γ) :
    (sumcheckRoundPoly 3 t none).bind K =
      (Prog.readScalars 2).bind fun l ↦ K (l.headD 0 :: (t + sumE (l.drop 1)) :: l.drop 1) := by
  simp only [sumcheckRoundPoly, Prog.readScalars, Prog.readScalar, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq,
    Prog.ret_bind]
  rfl

theorem laneRoundsM_succ_bind {δ : Type} (j : ℕ) (sp : Sponge) (S : Option (Script Unit))
    (X : List E × Sponge × Option (Script Unit) → m δ) :
    laneRoundsM F (j + 1) sp S >>= X =
      squeeze F sp >>= fun r ↦ readsM F 2 r.2 (Script.afterSample r.1 S) >>= fun q ↦
        laneRoundsM F j q.1 q.2 >>= fun u ↦ X (r.1 :: u.1, u.2.1, u.2.2) := by
  simp only [laneRoundsM, sampleM, bind_assoc, pure_bind]

theorem pfx_lane {γ δ : Type} (cs : List Tree) : ∀ (j : ℕ) (sT : WhirStateT) (lf : List E)
    (K : WhirStateT × List E → Prog γ) (S : Option (Script Unit)) (sp : Sponge)
    (X : List E × Sponge × Option (Script Unit) → m δ),
    (∀ r (sT' : WhirStateT) (lf' : List E), sT'.folds.length = sT.folds.length + j →
      Pfx (X r) (runFrom F fuel (K (sT', lf')) r.2.2 r.2.1 cs)) →
    Pfx (laneRoundsM F j sp S >>= X) (runFrom F fuel ((foldRoundsT j sT lf).bind K) S sp cs)
  | 0, sT, lf, K, S, sp, X, h => by
    rw [show laneRoundsM F 0 sp S = pure ([], sp, S) from rfl, pure_bind]
    exact h ([], sp, S) sT lf rfl
  | j + 1, sT, lf, K, S, sp, X, h => by
    have e : (foldRoundsT (j + 1) sT lf).bind K = Prog.sample fun c ↦
        (sumcheckRoundPoly 3 (polyEval sT.quad c) none).bind fun quad ↦
          (foldRoundsT j { sT with target := polyEval sT.quad c, quad := quad, folds := sT.folds ++ [c] }
            (lf ++ [c])).bind K := by
      simp only [foldRoundsT, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc]
      rfl
    rw [e, laneRoundsM_succ_bind]
    refine pfx_bind _ fun r ↦ ?_
    beta_reduce
    rw [round_eq]
    refine pfx_reads F fuel cs 2 _ _ _ _ fun q ↦ ?_
    exact pfx_lane cs j _ _ K q.2 q.1 _ fun u sT' lf' hl ↦
      h (r.1 :: u.1, u.2.1, u.2.2) sT' lf' (by simp only [List.length_append, List.length_singleton] at hl; omega)

theorem read_round_eq {γ : Type} (g : E → List E → Prog γ) :
    Prog.readScalar.bind (fun v ↦ (sumcheckRoundPoly 3 v none).bind (g v)) =
      (Prog.readScalars 3).bind fun l ↦
        g (l.headD 0) ((l.drop 1).headD 0 :: (l.headD 0 + sumE (l.drop 2)) :: l.drop 2) := by
  simp only [sumcheckRoundPoly, Prog.readScalars, Prog.readScalar, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq,
    Prog.ret_bind]
  rfl

theorem samplesM_succ_bind {δ : Type} (k : ℕ) (sp : Sponge) (S : Option (Script Unit))
    (X : Sponge × Option (Script Unit) → m δ) :
    samplesM F (k + 1) sp S >>= X =
      squeeze F sp >>= fun r ↦ samplesM F k r.2 (Script.afterSample r.1 S) >>= X := by
  simp only [samplesM, sampleM, bind_assoc, pure_bind]

theorem pfx_samples {γ δ : Type} (cs : List Tree) : ∀ (k : ℕ) (K : List E → Prog γ) (S : Option (Script Unit))
    (sp : Sponge) (X : Sponge × Option (Script Unit) → m δ),
    (∀ r (vs : List E), Pfx (X r) (runFrom F fuel (K vs) r.2 r.1 cs)) →
    Pfx (samplesM F k sp S >>= X) (runFrom F fuel ((Prog.sampleChallenges k).bind K) S sp cs)
  | 0, K, S, sp, X, h => by
    rw [show samplesM F 0 sp S = pure (sp, S) from rfl, pure_bind]
    exact h (sp, S) []
  | k + 1, K, S, sp, X, h => by
    have e : (Prog.sampleChallenges (k + 1)).bind K =
        Prog.sample fun x ↦ (Prog.sampleChallenges k).bind fun xs ↦ K (x :: xs) := by
      simp only [Prog.sampleChallenges, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq,
        Prog.ret_bind]
      rfl
    rw [e, samplesM_succ_bind]
    exact pfx_bind _ fun r ↦ pfx_samples cs k (fun xs ↦ K (r.1 :: xs)) _ r.2 X fun q vs ↦ h q (r.1 :: vs)

theorem pfx_queries {γ : Type} (cs : List Tree) (depth : ℕ) : ∀ (fq rem : ℕ) (K : List ℕ → Prog γ)
    (S : Option (Script Unit)) (sp : Sponge),
    Pfx (queriesM F depth fq rem sp) (runFrom F fuel ((sampleQueriesAux depth fq rem).bind K) S sp cs)
  | 0, rem, K, S, sp => pfx_pure _ _
  | fq + 1, rem, K, S, sp => by
    by_cases h0 : rem = 0
    · subst h0
      exact pfx_pure _ _
    · have e : (sampleQueriesAux depth (fq + 1) rem).bind K = Prog.sample fun c ↦
          (sampleQueriesAux depth fq (rem - min (192 / depth) rem)).bind fun rest ↦
            K ((List.range (min (192 / depth) rem)).map (fun i ↦ (eToNat c >>> (i * depth)) % 2 ^ depth) ++
              rest) := by
        simp only [sampleQueriesAux, h0, ite_false, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc,
          Prog.pure_eq, Prog.ret_bind]
        rfl
      have e' : queriesM F depth (fq + 1) rem sp = squeeze F sp >>= fun r ↦
          (fun rest ↦ (List.range (min (192 / depth) rem)).map (fun i ↦ (eToNat r.1 >>> (i * depth)) % 2 ^ depth) ++
            rest) <$> queriesM F depth fq (rem - min (192 / depth) rem) r.2 := by
        simp only [queriesM, h0, ite_false, map_eq_bind_pure_comp]
        rfl
      rw [e, e']
      exact pfx_bind _ fun r ↦ (pfx_queries cs depth fq _ _ _ _).map _

end Segments

/-! ### The opening's path up to its query positions -/

section Open

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

theorem pfx_open (n : ℕ) (hlad : PlainZkTable.Coins.LadderShape n) (h6 : 6 ≤ n) (t : Array K) (c : Commitment)
    (claim : Claim) (hn : claim.point.length = n) (zo : List E) (sp : Sponge) (cs : List Tree) :
    Pfx (squeeze F sp >>= fun r ↦
        (fun u ↦ (⟨r.1, u.1, u.2⟩ : V5zCore.PlainZkTable.Coins.CoinTail)) <$> tailAfter F t c claim (zo, r.1, r.2))
      (runFrom F nonceFuel (verifyStackedOpening n logInvRate (pcsStackClaims zo c claim))
        (some (pcsOpeningScript n t zo c claim)) sp cs) := by
  obtain ⟨q, next, rest, hc, hh⟩ := hlad
  have hq : q = q0 n := by unfold q0; rw [hc]
  subst hq
  simp only [verifyStackedOpening, verifyWhir_eq_target, verifyWhirT, hc, Verifier.liftOption,
    Prog.sampleChallenge, Prog.bind_eq, Prog.pure_eq, Prog.ret_bind, whirLevelsT]
  refine pfx_bind _ fun r ↦ Pfx.map ?_ _
  unfold tailAfter
  simp only [hn, Prog.ret_bind]
  rw [round_eq]
  refine pfx_reads F nonceFuel cs 2 _ _ _ _ fun q ↦ ?_
  beta_reduce
  refine pfx_lane F nonceFuel cs 6 _ _ _ _ _ _ fun u sT' lf' hl ↦ ?_
  simp only [List.length_nil, Nat.zero_add] at hl
  simp only [hl, levelShape, hh]
  refine pfx_bind _ fun tr ↦ pfx_bind _ fun sp0 ↦ pfx_bind _ fun sp1 ↦ Pfx.bind_right ?_ _
  refine pfx_samples F nonceFuel _ (n - 6) _ _ _ _ fun v vs ↦ ?_
  rw [read_round_eq]
  refine pfx_reads F nonceFuel _ 3 _ _ _ _ fun w ↦ ?_
  refine pfx_bind _ fun o ↦ ?_
  rcases o with _ | nonce
  · exact pfx_pure _ _
  · refine pfx_bind _ fun r2 ↦ Pfx.bind_right ?_ _
    rw [bind_pure_comp, show n - 6 + 1 = n - 5 by omega]
    exact (pfx_queries F nonceFuel _ (n - 5) (q0 n) (q0 n) _ _ _).map _

theorem coinTail_eq (t : Array K) (root : Digest) (c : Commitment) (claim : Claim) :
    coinTail F t root c claim =
      pcsSpongeWith F c claim >>= fun sp ↦ absorb F sp (digestScalars root).1 dsObserve >>= fun sp ↦
        absorb F sp (digestScalars root).2 dsObserve >>= fun sp ↦
          oodPointWith F claim.point.length c.root >>= fun zo ↦ squeeze F sp >>= fun r ↦
            (fun u ↦ (⟨r.1, u.1, u.2⟩ : V5zCore.PlainZkTable.Coins.CoinTail)) <$> tailAfter F t c claim (zo, r.1, r.2) := by
  unfold coinTail lamPre
  simp only [bind_assoc]
  refine bind_congr fun sp ↦ bind_congr fun sp ↦ bind_congr fun sp ↦ bind_congr fun zo ↦ bind_congr fun x ↦ ?_
  rcases x with ⟨lam, sp'⟩
  simp only [pure_bind]

/-- **`coinTail` is a prefix of the opening** (`proveClaimWith`, the root the tree's), given level 0's shape. -/
theorem pfx_coinTail (tree : Tree) (t : Array K) (c : Commitment) (claim : Claim)
    (hlad : PlainZkTable.Coins.LadderShape claim.point.length) (h6 : 6 ≤ claim.point.length) :
    Pfx (coinTail F t tree.root c claim) (proveClaimWith F nonceFuel tree t c claim) := by
  rw [coinTail_eq]
  unfold proveClaimWith
  refine pfx_bind _ fun sp ↦ pfx_bind _ fun sp ↦ pfx_bind _ fun sp ↦ pfx_bind _ fun zo ↦ ?_
  exact (pfx_open F _ hlad h6 t c claim rfl zo sp [tree]).bind_right _

end Open

/-! ### The path over a function is `coinTail`'s -/

section Path

variable (F : KeccakState → KeccakState)

/-- **`coinTail` in `Id`**, segment by segment (a definitional unfolding, `nonceFuel` generalized). -/
theorem coinTail_split (t : Array K) (root : Digest) (c : Commitment) (claim : Claim) :
    coinTail (m := Id) F t root c claim =
      let n := claim.point.length
      let S := some (pcsOpeningScript n t (oodPoint F n c) c claim)
      let sp := openSponge F root c claim
      let r1 := sampleM (m := Id) F sp S
      let r2 := readsM (m := Id) F 2 r1.2.1 r1.2.2
      let r3 := laneRoundsM (m := Id) F 6 r2.1 r2.2
      let tree₁ := buildTreeM (m := Id) F (n - 6) (Script.wordOf r3.2.2)
      let sp₄ := Compile.absorb (m := Id) F (Compile.absorb (m := Id) F r3.2.1 (digestScalars tree₁.root).1
        dsObserve) (digestScalars tree₁.root).2 dsObserve
      let r5 := samplesM (m := Id) F (n - 6) sp₄ (Script.afterCommit r3.2.2)
      let r6 := readsM (m := Id) F 3 r5.1 r5.2
      (fun u ↦ (⟨r1.1, u.1, u.2⟩ : V5zCore.PlainZkTable.Coins.CoinTail)) <$>
        (match findNonceM (m := Id) F Whir.queryGrindingBits r6.1 nonceFuel with
        | none => (r3.1, none)
        | some nonce => (r3.1,
            some (queriesM (m := Id) F (n - 5) (q0 n) (q0 n) (powStepM (m := Id) F r6.1 nonce).2)) :
          Id (List E × Option (List ℕ))) := by
  generalize hN : nonceFuel = N
  unfold coinTail lamPre tailAfter
  simp only [bind, pure, hN]
  rfl

variable (L : V5zCore.Layout)

/-- **The coins of the path over `F` are `coinTail`'s over `F`**, at a claim of `L.n` coordinates, given level 0's
shape. -/
theorem simCoins_eq (nq : ℕ) (hlad : PlainZkTable.Coins.LadderShape L.n) (h6 : 6 ≤ L.n) (w : SimPre)
    (c : Commitment) (claim : Claim) (t : Array K) (hn : claim.point.length = L.n) :
    simCoins L nq F w c claim t =
      V5zCore.PlainZkTable.Coins.mkCoins L.n nq w.z
        (coinTail (m := Id) F t (⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ : Tree).root
          c claim) := by
  obtain ⟨q, next, rest, hc, hh⟩ := hlad
  obtain ⟨h1, h2, h3⟩ := PlainZkTable.Coins.trace_parts F nonceFuel L.n q next rest hc hh h6
    ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim hn
  have hq : q = q0 L.n := by unfold q0; rw [hc]
  subst hq
  simp only [openScript, hn] at h1 h2 h3
  unfold simCoins
  rw [coinTail_split]
  simp only [hn]
  unfold pathCoins V5zCore.PlainZkTable.Coins.mkCoins
  split
  · rename_i heq
    congr 1
    · funext i
      rw [h2 i i.isLt]
      rfl
    · funext j
      apply Fin.ext
      simp only
      rw [h3]
      split
      · rfl
      · rename_i nonce heq₂
        exact absurd (heq.symm.trans heq₂) (by simp)
  · rename_i nonce heq
    congr 1
    · funext i
      rw [h2 i i.isLt]
      rfl
    · funext j
      apply Fin.ext
      simp only
      rw [h3]
      split
      · rename_i heq₂
        exact absurd (heq.symm.trans heq₂) (by simp)
      · rename_i nonce₂ heq₂
        have := Option.some.inj (heq.symm.trans heq₂)
        subst this
        rfl

end Path

/-! ### The coins' computation is parametric in its monad -/

section Hom

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

theorem readsM_succ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    readsM F (k + 1) sp S = absorb F sp (Script.msgOf S) dsObserve >>= fun sp' ↦ readsM F k sp' (Script.afterSend S) := by
  have := readsM_succ_bind F k sp S pure
  simp only [bind_pure] at this
  exact this

theorem samplesM_succ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    samplesM F (k + 1) sp S = squeeze F sp >>= fun r ↦ samplesM F k r.2 (Script.afterSample r.1 S) := by
  have := samplesM_succ_bind F k sp S pure
  simp only [bind_pure] at this
  exact this

theorem laneRoundsM_succ (j : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    laneRoundsM F (j + 1) sp S = squeeze F sp >>= fun r ↦ readsM F 2 r.2 (Script.afterSample r.1 S) >>= fun q ↦
      laneRoundsM F j q.1 q.2 >>= fun u ↦ pure (r.1 :: u.1, u.2.1, u.2.2) := by
  have := laneRoundsM_succ_bind F j sp S pure
  simp only [bind_pure] at this
  exact this

theorem queriesM_succ (depth fq rem : ℕ) (sp : Sponge) (h0 : rem ≠ 0) :
    queriesM F depth (fq + 1) rem sp = squeeze F sp >>= fun r ↦
      (fun rest ↦ (List.range (min (192 / depth) rem)).map (fun i ↦ (eToNat r.1 >>> (i * depth)) % 2 ^ depth) ++
        rest) <$> queriesM F depth fq (rem - min (192 / depth) rem) r.2 := by
  simp only [queriesM, h0, ite_false, map_eq_bind_pure_comp]
  rfl

omit [LawfulMonad m] in
theorem tailAfter_eq (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    tailAfter F t c claim q =
      readsM F 2 q.2.2 (Script.afterSample q.2.1 (some (pcsOpeningScript claim.point.length t q.1 c claim)))
        >>= fun a ↦ laneRoundsM F 6 a.1 a.2 >>= fun b ↦
        buildTreeM F (claim.point.length - 6) (Script.wordOf b.2.2) >>= fun tr ↦
        absorb F b.2.1 (digestScalars tr.root).1 dsObserve >>= fun sp ↦
        absorb F sp (digestScalars tr.root).2 dsObserve >>= fun sp ↦
        samplesM F (claim.point.length - 6) sp (Script.afterCommit b.2.2) >>= fun d ↦
        readsM F 3 d.1 d.2 >>= fun e ↦
        findNonceM F Whir.queryGrindingBits e.1 nonceFuel >>= fun o ↦
        match o with
        | none => pure (b.1, none)
        | some nonce => powStepM F e.1 nonce >>= fun r ↦
            queriesM F (claim.point.length - 5) (q0 claim.point.length) (q0 claim.point.length) r.2 >>= fun qs ↦
              pure (b.1, some qs) := rfl

variable {n : Type → Type} [Monad n] [LawfulMonad n] (φ : MH m n)

theorem readsM_hom : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ.app (readsM F k sp S) = readsM (fun x ↦ φ.app (F x)) k sp S
  | 0, sp, S => φ.app_pure _
  | k + 1, sp, S => by
    rw [readsM_succ, readsM_succ, φ.app_bind, absorb_hom]
    exact bind_congr fun sp' ↦ readsM_hom k sp' _

theorem samplesM_hom : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ.app (samplesM F k sp S) = samplesM (fun x ↦ φ.app (F x)) k sp S
  | 0, sp, S => φ.app_pure _
  | k + 1, sp, S => by
    rw [samplesM_succ, samplesM_succ, φ.app_bind, squeeze_hom]
    exact bind_congr fun r ↦ samplesM_hom k _ _

theorem laneRoundsM_hom : ∀ (j : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ.app (laneRoundsM F j sp S) = laneRoundsM (fun x ↦ φ.app (F x)) j sp S
  | 0, sp, S => φ.app_pure _
  | j + 1, sp, S => by
    rw [laneRoundsM_succ, laneRoundsM_succ]
    simp only [φ.app_bind, φ.app_pure, squeeze_hom, readsM_hom, laneRoundsM_hom j]

theorem queriesM_hom (depth : ℕ) : ∀ (fq rem : ℕ) (sp : Sponge),
    φ.app (queriesM F depth fq rem sp) = queriesM (fun x ↦ φ.app (F x)) depth fq rem sp
  | 0, rem, sp => φ.app_pure _
  | fq + 1, rem, sp => by
    by_cases h0 : rem = 0
    · subst h0
      exact φ.app_pure _
    · rw [queriesM_succ F depth fq rem sp h0, queriesM_succ _ depth fq rem sp h0, φ.app_bind, squeeze_hom]
      refine bind_congr fun r ↦ ?_
      rw [app_map, queriesM_hom depth fq]

theorem tailAfter_hom (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    φ.app (tailAfter F t c claim q) = tailAfter (fun x ↦ φ.app (F x)) t c claim q := by
  rw [tailAfter_eq, tailAfter_eq]
  simp only [φ.app_bind, readsM_hom, laneRoundsM_hom, buildTreeM_hom, absorb_hom, samplesM_hom, findNonceM_hom]
  refine bind_congr fun a ↦ bind_congr fun b ↦ bind_congr fun tr ↦ bind_congr fun sp ↦ bind_congr fun sp ↦
    bind_congr fun d ↦ bind_congr fun e ↦ bind_congr fun o ↦ ?_
  rcases o with _ | nonce
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, powStepM_hom, queriesM_hom]

theorem coinTail_hom (t : Array K) (root : Digest) (c : Commitment) (claim : Claim) :
    φ.app (coinTail F t root c claim) = coinTail (fun x ↦ φ.app (F x)) t root c claim := by
  rw [coinTail_eq, coinTail_eq]
  simp only [φ.app_bind, app_map, pcsSpongeWith_hom, absorb_hom, oodPointWith_hom, squeeze_hom, tailAfter_hom]

end Hom

/-! ### The edges answer the run's calls -/

section Edges

/-- `π` answered by a function, in `Id`. -/
def idImplF (F : KeccakState → KeccakState) : QueryImpl (KeccakState →ₒ KeccakState) Id := fun x ↦ F x

/-- **`F` answers the state's recorded forward calls** as recorded. -/
def Agrees (F : KeccakState → KeccakState) (s : SimState) : Prop :=
  ∀ x y, forwardLookup (s.1 ++ s.2) x = some y → F x = y

/-- **The forward answers of `s` are kept in `s'`.** -/
def KeepFwd (s s' : SimState) : Prop :=
  ∀ x y, forwardLookup (s.1 ++ s.2) x = some y → forwardLookup (s'.1 ++ s'.2) x = some y

theorem agrees_edgeF (s : SimState) : Agrees (PlainZkTable.edgeF (s.1 ++ s.2)) s := fun x y h ↦ by
  simp [PlainZkTable.edgeF, h]

theorem simPerm_run (x : KeccakState) (s : SimState) :
    (simPerm x).run s = (fun p ↦ (p.1, (p.2, s.2))) <$> (MerkleHide.permWith s.2 (.forward x)).run s.1 := by
  rw [simPerm, queryPermutation, simulateQ_spec_query]
  rfl

/-- **A call of the simulator's `π`**: its answer is recorded, the recorded forward answers kept. -/
theorem simPerm_facts (x : KeccakState) (s : SimState) : ∀ z ∈ support ((simPerm x).run s),
    forwardLookup (z.2.1 ++ z.2.2) x = some z.1 ∧ KeepFwd s z.2 := by
  intro z hz
  rw [simPerm_run, support_map] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  rcases hl : forwardLookup (s.1 ++ s.2) x with _ | y
  · simp only [MerkleHide.permWith, StateT.run_mk, hl, support_map] at hv
    obtain ⟨y', -, rfl⟩ := hv
    refine ⟨by simp [forwardLookup], fun x0 y0 h0 ↦ ?_⟩
    have hx : x ≠ x0 := fun h ↦ by subst h; rw [hl] at h0; exact absurd h0 (by simp)
    simp only [List.cons_append, forwardLookup, hx, ite_false]
    exact h0
  · simp only [MerkleHide.permWith, StateT.run_mk, hl, support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨hl, fun _ _ h ↦ h⟩

/-- **A run over the simulator's `π`** keeps the recorded forward answers, and its value is the computation's
value over any function agreeing with its final edges. -/
theorem run_consistent {α : Type} (d : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ (s : SimState), ∀ z ∈ support ((simulateQ simImpl d).run s),
      (∀ F, Agrees F z.2 → simulateQ (idImplF F) d = z.1) ∧ KeepFwd s z.2 := by
  induction d using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ ↦ rfl, fun _ _ h ↦ h⟩
  | query_bind x κ ih =>
    intro s z hz
    rw [simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hw' : w ∈ support ((simPerm x).run s) := by
      rw [← simulateQ_callS x]
      exact hw
    obtain ⟨hw1, hw2⟩ := simPerm_facts x s w hw'
    obtain ⟨h1, h2⟩ := ih w.1 w.2 z hz
    refine ⟨fun F hF ↦ ?_, fun a b h ↦ h2 a b (hw2 a b h)⟩
    have hx : F x = w.1 := hF x w.1 (h2 _ _ hw1)
    rw [simulateQ_bind]
    show simulateQ (idImplF F) (κ (F x)) = z.1
    rw [hx]
    exact h1 F hF

end Edges

/-! ### Laws -/

section Laws

variable {α β : Type}

theorem prEvent_bind_congr_supp (X : ProbComp α) (f f' : α → ProbComp β)
    (h : ∀ x ∈ support X, ∀ b, Pr{let y ← f x}[y = b] = Pr{let y ← f' x}[y = b]) (b : β) :
    Pr{let y ← X >>= f}[y = b] = Pr{let y ← X >>= f'}[y = b] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ support X
  · rw [h x hx b]
  · rw [prEvent_eq_zero_of_not_mem_support X hx, zero_mul, zero_mul]

theorem prEvent_bind_const (X : ProbComp α) (f : α → ProbComp β) (c : β) (h : ∀ x ∈ support X, f x = pure c)
    (b : β) : Pr{let y ← X >>= f}[y = b] = Pr{let y ← (pure c : ProbComp β)}[y = b] := by
  rw [prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let y ← X}[y = x] * Pr{let y ← f x}[y = b]
      = ∑' x, Pr{let y ← X}[y = x] * Pr{let y ← (pure c : ProbComp β)}[y = b] := by
        refine tsum_congr fun x ↦ ?_
        by_cases hx : x ∈ support X
        · rw [h x hx]
        · rw [prEvent_eq_zero_of_not_mem_support X hx, zero_mul, zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem prEvent_map_congr {γ : Type} (X Y : ProbComp α) (f : α → γ)
    (h : ∀ a, Pr{let y ← X}[y = a] = Pr{let y ← Y}[y = a]) (b : γ) :
    Pr{let y ← f <$> X}[y = b] = Pr{let y ← f <$> Y}[y = b] := by
  rw [map_eq_bind_pure_comp _ f X, map_eq_bind_pure_comp _ f Y, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun a ↦ by rw [h a]

theorem run'_map' {σ : Type} (X : StateT σ ProbComp α) (f : α → β) (s : σ) :
    (f <$> X).run' s = f <$> X.run' s := by
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

end Laws

/-! ### One opening: the coins read off the edges and the coins computed -/

section One

open V5zCore.PlainZkTable (head advance feed head_pure head_query_bind feed_query_bind advance_concat)

/-- **Driving the moves of a computation is running it** (`run_drv`, any continuation's type). -/
theorem run_drv' {Out β : Type} (c₀ : OracleComp (KeccakState →ₒ KeccakState) Out)
    (g : Option Out → StateT SimState ProbComp β) :
    ∀ (c : OracleComp (KeccakState →ₒ KeccakState) Out) (k : ℕ), QueryCostAtMost c (fun _ ↦ 1) k →
      ∀ h : List KeccakState, advance c₀ h = c →
        (drv (fun h ↦ head (advance c₀ h)) k h >>= fun p ↦ g p.1) = simulateQ simImpl c >>= fun o ↦ g (some o) := by
  intro c
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro k _ h hc
    cases k with
    | zero => simp [drv_zero, hc, head_pure]
    | succ k =>
      rw [drv_succ_out _ k h a (by rw [hc, head_pure]), hc, head_pure]
      simp
  | query_bind t κ ih =>
    intro k hk h hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    rw [drv_succ_call _ k h t (by rw [hc]; exact head_query_bind t κ), bind_assoc, simulateQ_bind,
      bind_assoc]
    have e : simulateQ simImpl (liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp _ KeccakState) =
        simPerm t := simulateQ_callS t
    rw [e]
    refine bind_congr fun y ↦ ?_
    exact ih y k (hk2 y) (h ++ [y]) (by rw [advance_concat, hc, feed_query_bind])

variable (L : V5zCore.Layout)

theorem simCommitPre_root (μ : ℕ) (s : SimState) : ∀ q ∈ support ((simCommitPre μ).run s),
    q.1.root = (q.1.levels.toArray.getD (height μ) #[]).getD 0 default := by
  intro q hq
  simp only [simCommitPre, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hq
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
  rfl

/-- **The coins read off the edges after the opening have the law of the coins it computes**, at a claim of `L.n`
coordinates on the committed levels' root. -/
theorem coinsRun_eq (nq : ℕ) (hlad : PlainZkTable.Coins.LadderShape L.n) (h6 : 6 ≤ L.n) (w : SimPre)
    (c : Commitment) (claim : Claim) (t : Array K) (hn : claim.point.length = L.n)
    (hroot : w.root = (⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ : Tree).root)
    (s : SimState) (a : OpenCoins L.n 1 nq) :
    Pr{let y ← (coinsRun L nq (PlainZkTable.qpo L.n) w c claim t).run' s}[y = a] =
      Pr{let y ← (PlainZkTable.Coins.mkCoins L.n nq w.z <$> coinTail simPerm t w.root c claim).run' s}[y = a] := by
  set tree : Tree := ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ with htree
  obtain ⟨γ, pre, g, rest, h1, h2⟩ := pfx_coinTail callS tree t c claim (by rw [hn]; exact hlad) (by omega)
  have eD : coinsRun L nq (PlainZkTable.qpo L.n) w c claim t =
      simulateQ simImpl (openC L w c claim t) >>= fun _ ↦ get >>= fun s ↦
        pure (simCoins L nq (PlainZkTable.edgeF (s.1 ++ s.2)) w c claim t) := by
    unfold coinsRun
    rw [show nxtT L w c claim t = fun h ↦ head (advance (openC L w c claim t) h) from rfl]
    exact run_drv' (openC L w c claim t) (fun _ ↦ get >>= fun s ↦
      pure (simCoins L nq (PlainZkTable.edgeF (s.1 ++ s.2)) w c claim t)) _ _
      (queryCost_openC L w c claim t hn.le) [] rfl
  have hO : openC L w c claim t = pre >>= rest := h2
  have hC : ∀ F, simCoins L nq F w c claim t =
      PlainZkTable.Coins.mkCoins L.n nq w.z (g (simulateQ (idImplF F) pre)) := by
    intro F
    rw [simCoins_eq F L nq hlad h6 w c claim t hn]
    congr 1
    have e := coinTail_hom callS (simHom (idImplF F)) t tree.root c claim
    have hF : (fun x ↦ (simHom (idImplF F)).app (callS x)) = F := by
      funext x
      simp [simHom, callS, idImplF]
    rw [hF] at e
    rw [← e, h1]
    show simulateQ (idImplF F) (g <$> pre) = _
    rw [simulateQ_map]
    rfl
  have hM : coinTail simPerm t w.root c claim = g <$> simulateQ simImpl pre := by
    have e := coinTail_hom callS (simHom simImpl) t tree.root c claim
    have hF : (fun x ↦ (simHom simImpl).app (callS x)) = simPerm := funext simulateQ_callS
    rw [hF] at e
    rw [hroot, ← e, h1]
    exact simulateQ_map _ _ _
  rw [eD, hM, hO, simulateQ_bind, bind_assoc, Functor.map_map, map_eq_bind_pure_comp _ _ (simulateQ simImpl pre), run'_bind_eq,
    run'_bind_eq]
  refine prEvent_bind_congr_supp _ _ _ (fun p hp b ↦ ?_) a
  rw [run'_bind_eq]
  refine (prEvent_bind_const _ _ (PlainZkTable.Coins.mkCoins L.n nq w.z (g p.1)) (fun q hq ↦ ?_) b).trans ?_
  · have hv := (run_consistent pre s p hp).1
    have hk := (run_consistent (rest p.1) p.2 q hq).2
    have hag : Agrees (PlainZkTable.edgeF (q.2.1 ++ q.2.2)) p.2 :=
      fun x y hx ↦ agrees_edgeF q.2 x y (hk x y hx)
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure]
    rw [hC, hv _ hag]
  · simp only [Function.comp_apply, StateT.run'_eq, StateT.run_pure, map_pure]

end One

/-! ### The bridge -/

section Bridge

variable (L : V5zCore.Layout)

/-- **The two continuations have one law** after a simulated commitment `w` (its root the levels'), at good points
of `L.n` coordinates. -/
theorem cont_eq (nq : ℕ) (good : List E → Prop) (hgood : ∀ pt, good pt → pt.length = L.n)
    (hlad : PlainZkTable.Coins.LadderShape L.n) (h6 : 6 ≤ L.n) (fake : Bool) {σ : Type} (D : Fin L.dataDim → K)
    (w : SimPre) (hw : w.root = (w.levels.toArray.getD (height L.n) #[]).getD 0 default)
    (r : Fin L.maskDim → K) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState)
    (b : Option (List E × OpenCoins L.n 1 nq)) :
    Pr{let y ← (coinsCont L fake good D nq (PlainZkTable.qpo L.n) (preOut L w r o e)).run' s}[y = b] =
      Pr{let y ← (coinsContM L fake good D nq (preOut L w r o e)).run' s}[y = b] := by
  unfold coinsCont coinsContM
  split_ifs with hf
  · rfl
  · rcases e with b' | ⟨st, c, claim⟩
    · rfl
    · obtain ⟨-, hg, -⟩ := flagOf_false L good D r _ _ st c claim hf
      have hn := hgood _ hg
      simp only [preOut]
      rw [run'_map', run'_map']
      refine (prEvent_map_congr _ (PlainZkTable.Coins.mkCoins L.n nq w.z <$>
        (coinTail simPerm (hybTable L fake D r w.z c.ood claim) w.root c claim).run' s)
        (fun co ↦ some (claim.point, co)) (fun a ↦ ?_) b).trans ?_
      · refine (coinsRun_eq L nq hlad h6 ⟨w.ys, w.levels, w.root, w.z⟩ c claim _ hn hw s a).trans ?_
        rw [run'_map']
      · exact congrArg (fun X : ProbComp (Option (List E × OpenCoins L.n 1 nq)) ↦ Pr{let y ← X}[y = b])
          (Functor.map_map _ _ _)

/-- **`SimBridge` with no error**, where the good points have `L.n` coordinates and level 0 has its shape. -/
theorem simBridge_of (nq : ℕ) (good : List E → Prop) (hgood : ∀ pt, good pt → pt.length = L.n)
    (hlad : PlainZkTable.Coins.LadderShape L.n) (h6 : 6 ≤ L.n) : SimBridge L nq good (fun _ _ ↦ 0) := by
  intro fake D σ mid Q Qpre E₀ _ _
  have key : ∀ b, Pr{let y ← simCoinsExp L fake good D mid nq E₀}[y = b] =
      Pr{let y ← simCoinsM L fake good D mid nq E₀}[y = b] := by
    intro b
    unfold simCoinsExp simCoinsM
    rw [preOne_true_eq]
    simp only [bind_assoc, pure_bind]
    rw [run'_bind_eq, run'_bind_eq]
    refine prEvent_bind_congr_supp _ _ _ (fun p _ b ↦ ?_) b
    rw [run'_bind_eq, run'_bind_eq]
    refine prEvent_bind_congr_supp _ _ _ (fun q hq b ↦ ?_) b
    rw [run'_bind_eq, run'_bind_eq]
    refine prEvent_bind_congr_supp _ _ _ (fun e _ b ↦ ?_) b
    exact cont_eq L nq good hgood hlad h6 fake D q.1 (simCommitPre_root L.n p.2 q hq) p.1 _ e.1 e.2 b
  intro h _
  exact le_trans (le_of_eq (tsum_congr fun a ↦ by rw [key a])) le_self_add

/-- **`SimBridge` at `W`**: no error, every `nq`. -/
theorem simBridge_W (nq : ℕ) : SimBridge wLayout nq goodW (fun _ _ ↦ 0) :=
  simBridge_of wLayout nq goodW (fun _ ⟨_, _, hp⟩ ↦ by rw [hp, List.length_ofFn])
    (by rw [V5zCore.wLayout_n]; exact PlainZkTable.Coins.ladderShape_26) (by rw [V5zCore.wLayout_n]; norm_num)

/-- **`SimBridge` at `T`**: no error, every `nq`. -/
theorem simBridge_T (nq : ℕ) : SimBridge tLayout nq goodT (fun _ _ ↦ 0) :=
  simBridge_of tLayout nq goodT (fun _ ⟨_, _, hp⟩ ↦ by rw [hp, List.length_ofFn])
    (by rw [V5zCore.tLayout_n]; exact PlainZkTable.Coins.ladderShape_28) (by rw [V5zCore.tLayout_n]; norm_num)

end Bridge

end

end V5z.StepWT

/-- info: 'V5z.StepWT.pfx_coinTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.pfx_coinTail

/-- info: 'V5z.StepWT.simBridge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simBridge_of

/-- info: 'V5z.StepWT.simBridge_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simBridge_W

/-- info: 'V5z.StepWT.simBridge_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simBridge_T
