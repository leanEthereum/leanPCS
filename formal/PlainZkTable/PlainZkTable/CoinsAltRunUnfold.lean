-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsUnfold`). The verifier program and the path
-- are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`,
-- `LeanVM/Protocol/Verifier/WhirTarget.lean`) and WP-G's (`formal/WhirView`: `traceRun`, `openTrace`, `pathCoins`).
import PlainZkTable.CoinsAltRunIdent

/-!
# The path's coins are `coinPrefix`'s (`CoinsUnfold`)

The path of one opening (`openTrace`, the verifier program run against the script over `F`) is read segment by
segment against `coinPrefix`'s pieces, for any script: reads (`tr_reads`, `readsM`), one sample (`sampleM`), the lane
rounds (`tr_lane`, `laneRoundsM`: their challenges are the path's), samples (`tr_samples`, `samplesM`), the query
positions (`tr_queries`, `queriesM`). Level 0 of WHIR's ladder (`6` lane rounds, rate `1/2`, a next level whose
commitment has `n − 6` levels) makes the path `λ`, the lane challenges, …, and its first opening of the table at
`coinPrefix`'s positions (`openTrace_coins`). **`coinsUnfold`**: `CoinsUnfold L nq` given the ladder's shape
(`LadderShape`), which holds at `n = 26` and `n = 28` (`ladderShape_26`, `ladderShape_28`).
-/

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView

set_option autoImplicit false

noncomputable section

variable (F : KeccakState → KeccakState) (fuel : ℕ) (cs : List Tree)

/-! ## Segments of a path -/

/-- The scalars `k` reads give the program (the script's messages). -/
def readsV : ℕ → Option (Script Unit) → List E
  | 0, _ => []
  | k + 1, S => Script.msgOf S :: readsV k (Script.afterSend S)

theorem tr_reads {γ : Type} : ∀ (k : ℕ) (K : List E → Prog γ) (sp : Sponge) (S : Option (Script Unit)),
    traceRun F fuel ((Prog.readScalars k).bind K) S sp cs =
      traceRun F fuel (K (readsV k S)) (readsM (m := Id) F k sp S).2 (readsM (m := Id) F k sp S).1 cs
  | 0, K, sp, S => rfl
  | k + 1, K, sp, S => by
    have e : (Prog.readScalars (k + 1)).bind K =
        Prog.read fun x ↦ (Prog.readScalars k).bind fun xs ↦ K (x :: xs) := by
      simp only [Prog.readScalars, Prog.readScalar, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq, Prog.ret_bind]
      rfl
    rw [e]
    exact tr_reads k (fun xs ↦ K (Script.msgOf S :: xs)) _ _

/-- The round polynomial `sumcheckRoundPoly 3 claim none` gives the program. -/
def roundV (claim : E) (S : Option (Script Unit)) : List E :=
  (readsV 2 S).headD 0 :: (claim + sumE ((readsV 2 S).drop 1)) :: (readsV 2 S).drop 1

theorem tr_round {γ : Type} (claim : E) (K : List E → Prog γ) (sp : Sponge) (S : Option (Script Unit)) :
    traceRun F fuel ((sumcheckRoundPoly 3 claim none).bind K) S sp cs =
      traceRun F fuel (K (roundV claim S)) (readsM (m := Id) F 2 sp S).2 (readsM (m := Id) F 2 sp S).1 cs := by
  unfold roundV
  rw [← tr_reads F fuel cs 2 (fun l ↦ K ((l.headD 0) :: (claim + sumE (l.drop 1)) :: l.drop 1)) sp S]
  simp only [sumcheckRoundPoly, Prog.readScalars, Prog.readScalar, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq,
    Prog.ret_bind]
  rfl

/-- The challenges `k` samples draw. -/
def samplesV : ℕ → Sponge → List E
  | 0, _ => []
  | k + 1, sp => (squeeze (m := Id) F sp).1 :: samplesV k (squeeze (m := Id) F sp).2

theorem tr_samples {γ : Type} : ∀ (k : ℕ) (K : List E → Prog γ) (sp : Sponge) (S : Option (Script Unit)),
    traceRun F fuel ((Prog.sampleChallenges k).bind K) S sp cs =
      (samplesV F k sp).map TEv.chal ++
        traceRun F fuel (K (samplesV F k sp)) (samplesM (m := Id) F k sp S).2 (samplesM (m := Id) F k sp S).1 cs
  | 0, K, sp, S => rfl
  | k + 1, K, sp, S => by
    have e : (Prog.sampleChallenges (k + 1)).bind K =
        Prog.sample fun x ↦ (Prog.sampleChallenges k).bind fun xs ↦ K (x :: xs) := by
      simp only [Prog.sampleChallenges, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq,
        Prog.ret_bind]
      rfl
    rw [e]
    show TEv.chal _ :: _ = _
    rw [tr_samples k (fun xs ↦ K ((squeeze (m := Id) F sp).1 :: xs))]
    rfl

/-- The lane rounds' result the program continues with. -/
def laneV : ℕ → WhirStateT → List E → Sponge → Option (Script Unit) → WhirStateT × List E
  | 0, sT, lf, _, _ => (sT, lf)
  | j + 1, sT, lf, sp, S =>
    let c := (squeeze (m := Id) F sp).1
    let sp₁ := (squeeze (m := Id) F sp).2
    let S₁ := Script.afterSample c S
    let sT' : WhirStateT := ⟨polyEval sT.quad c, roundV (polyEval sT.quad c) S₁, sT.folds ++ [c], sT.glued⟩
    laneV j sT' (lf ++ [c]) (readsM (m := Id) F 2 sp₁ S₁).1 (readsM (m := Id) F 2 sp₁ S₁).2

theorem laneV_folds : ∀ (j : ℕ) (sT : WhirStateT) (lf : List E) (sp : Sponge) (S : Option (Script Unit)),
    (laneV F j sT lf sp S).1.folds.length = sT.folds.length + j
  | 0, _, _, _, _ => rfl
  | j + 1, sT, lf, sp, S => by
    rw [laneV, laneV_folds j]
    simp only [List.length_append, List.length_singleton]
    omega

theorem tr_lane {γ : Type} : ∀ (j : ℕ) (sT : WhirStateT) (lf : List E) (K : WhirStateT × List E → Prog γ)
    (sp : Sponge) (S : Option (Script Unit)),
    traceRun F fuel ((foldRoundsT j sT lf).bind K) S sp cs =
      (laneRoundsM (m := Id) F j sp S).1.map TEv.chal ++
        traceRun F fuel (K (laneV F j sT lf sp S)) (laneRoundsM (m := Id) F j sp S).2.2
          (laneRoundsM (m := Id) F j sp S).2.1 cs
  | 0, sT, lf, K, sp, S => rfl
  | j + 1, sT, lf, K, sp, S => by
    have e : (foldRoundsT (j + 1) sT lf).bind K = Prog.sample fun c ↦
        (sumcheckRoundPoly 3 (polyEval sT.quad c) none).bind fun quad ↦
          (foldRoundsT j { sT with target := polyEval sT.quad c, quad := quad, folds := sT.folds ++ [c] }
            (lf ++ [c])).bind K := by
      simp only [foldRoundsT, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc]
      rfl
    rw [e]
    show TEv.chal _ :: traceRun F fuel ((sumcheckRoundPoly 3 _ none).bind _) _ _ cs = _
    rw [tr_round, tr_lane j]
    rfl

/-- The sponge, script and challenges after the query positions. -/
def queriesR (depth : ℕ) : ℕ → ℕ → Sponge → Option (Script Unit) → Sponge × Option (Script Unit) × List E
  | 0, _, sp, S => (sp, S, [])
  | fq + 1, rem, sp, S =>
    if rem = 0 then (sp, S, [])
    else
      let r := queriesR depth fq (rem - min (192 / depth) rem) (squeeze (m := Id) F sp).2
        (Script.afterSample (squeeze (m := Id) F sp).1 S)
      (r.1, r.2.1, (squeeze (m := Id) F sp).1 :: r.2.2)

theorem tr_queries {γ : Type} (depth : ℕ) : ∀ (fq rem : ℕ) (K : List ℕ → Prog γ) (sp : Sponge)
    (S : Option (Script Unit)),
    traceRun F fuel ((sampleQueriesAux depth fq rem).bind K) S sp cs =
      (queriesR F depth fq rem sp S).2.2.map TEv.chal ++
        traceRun F fuel (K (queriesM (m := Id) F depth fq rem sp)) (queriesR F depth fq rem sp S).2.1
          (queriesR F depth fq rem sp S).1 cs
  | 0, rem, K, sp, S => rfl
  | fq + 1, rem, K, sp, S => by
    by_cases h0 : rem = 0
    · subst h0
      rfl
    · have e : (sampleQueriesAux depth (fq + 1) rem).bind K = Prog.sample fun c ↦
          (sampleQueriesAux depth fq (rem - min (192 / depth) rem)).bind fun rest ↦
            K ((List.range (min (192 / depth) rem)).map (fun i ↦ (eToNat c >>> (i * depth)) % 2 ^ depth) ++ rest) := by
        simp only [sampleQueriesAux, h0, ite_false, Prog.sampleChallenge, Prog.bind_eq, Prog.bind_assoc,
          Prog.pure_eq, Prog.ret_bind]
        rfl
      rw [e]
      show TEv.chal _ :: traceRun F fuel _ _ _ cs = _
      rw [tr_queries depth fq]
      simp only [queriesR, queriesM, h0, ite_false]
      rfl

theorem length_laneRoundsM : ∀ (j : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    (laneRoundsM (m := Id) F j sp S).1.length = j
  | 0, _, _ => rfl
  | j + 1, sp, S => by
    show (_ :: _).length = _
    rw [List.length_cons, length_laneRoundsM j]

/-! ## Level 0 of the path -/

/-- **Level 0 of WHIR's ladder** at `n` variables: `6` lane rounds at rate `1/2`, then a level whose commitment has
`n − 6` levels. -/
def LadderShape (n : ℕ) : Prop :=
  ∃ (q : ℕ) (next : Whir.Level) (rest : List Whir.Level),
    Whir.ladder n logInvRate = some (⟨6, 1, q⟩ :: next :: rest) ∧ n - 6 - next.fold + next.logInvRate = n - 6

theorem tr_sample_bind {γ : Type} (f : E → Prog γ) (S : Option (Script Unit)) (sp : Sponge) :
    traceRun F fuel ((Prog.sample Prog.ret).bind f) S sp cs =
      TEv.chal (squeeze (m := Id) F sp).1 ::
        traceRun F fuel (f (squeeze (m := Id) F sp).1) (Script.afterSample (squeeze (m := Id) F sp).1 S)
          (squeeze (m := Id) F sp).2 cs := rfl

theorem tr_commit_bind {γ : Type} (h w : ℕ) (f : Unit → Prog γ) (S : Option (Script Unit)) (sp : Sponge) :
    traceRun F fuel ((Prog.readCommitment h w).bind f) S sp cs =
      traceRun F fuel (f ()) (Script.afterCommit S)
        (Compile.absorb (m := Id) F (Compile.absorb (m := Id) F sp
          (digestScalars (buildTreeM (m := Id) F h (Script.wordOf S)).root).1 dsObserve)
          (digestScalars (buildTreeM (m := Id) F h (Script.wordOf S)).root).2 dsObserve)
        (cs ++ [Id.run (buildTreeM (m := Id) F h (Script.wordOf S))]) := rfl

theorem tr_query_bind {γ : Type} (i : ℕ) (ps : List ℕ) (f : List (List K) → Prog γ) (S : Option (Script Unit))
    (sp : Sponge) :
    traceRun F fuel ((Prog.queryOpenings i ps).bind f) S sp cs =
      match cs[i]? with
      | none => []
      | some t => TEv.qry i ps :: traceRun F fuel (f (rowsAt t ps)) (Script.afterQuery (rowsAt t ps) S) sp cs := by
  cases h : cs[i]? <;> simp [traceRun, Prog.queryOpenings, Prog.bind, h]

theorem tr_read_bind {γ : Type} (f : E → Prog γ) (S : Option (Script Unit)) (sp : Sponge) :
    traceRun F fuel (Prog.readScalar.bind f) S sp cs =
      traceRun F fuel (f (Script.msgOf S)) (Script.afterSend S)
        (Compile.absorb (m := Id) F sp (Script.msgOf S) dsObserve) cs := rfl

theorem tr_read_round {γ : Type} (f : E → List E → Prog γ) (S : Option (Script Unit)) (sp : Sponge) :
    traceRun F fuel (Prog.readScalar.bind fun v ↦ (sumcheckRoundPoly 3 v none).bind (f v)) S sp cs =
      traceRun F fuel (f (Script.msgOf S) (roundV (Script.msgOf S) (Script.afterSend S)))
        (readsM (m := Id) F 3 sp S).2
        (readsM (m := Id) F 3 sp S).1 cs := by
  rw [tr_read_bind, tr_round]
  rfl

theorem tr_grind_bind {γ : Type} (b : ℕ) (f : Unit → Prog γ) (S : Option (Script Unit)) (sp : Sponge) :
    traceRun F fuel ((Prog.grindProofOfWork b).bind f) S sp cs =
      match findNonceM (m := Id) F b sp fuel with
      | none => []
      | some n => traceRun F fuel (f ()) (Script.afterGrind S) (powStepM (m := Id) F sp n).2 cs := rfl

theorem chals_map_chal (l : List E) : chals (l.map TEv.chal) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem queriesAt_map_chal' (i : ℕ) (l : List E) : queriesAt i (l.map TEv.chal) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem queriesAt_map_chal (i : ℕ) (l : List E) (τ : List TEv) : queriesAt i (l.map TEv.chal ++ τ) = queriesAt i τ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The path's coins**, level 0: `λ`, the lane challenges, and the first opening of the table. -/
theorem trace_parts (n : ℕ) (q : ℕ) (next : Whir.Level) (rest : List Whir.Level)
    (hc : Whir.ladder n logInvRate = some (⟨6, 1, q⟩ :: next :: rest))
    (hh : n - 6 - next.fold + next.logInvRate = n - 6) (h6 : 6 ≤ n) (tree : Tree) (a : Array K) (c : Commitment)
    (claim : Claim) (hn : claim.point.length = n) :
    let S := some (openScript F a c claim)
    let sp := openSponge F tree.root c claim
    let r1 := sampleM (m := Id) F sp S
    let r2 := readsM (m := Id) F 2 r1.2.1 r1.2.2
    let r3 := laneRoundsM (m := Id) F 6 r2.1 r2.2
    let tree₁ := buildTreeM (m := Id) F (n - 6) (Script.wordOf r3.2.2)
    let sp₄ := Compile.absorb (m := Id) F (Compile.absorb (m := Id) F r3.2.1 (digestScalars tree₁.root).1 dsObserve)
      (digestScalars tree₁.root).2 dsObserve
    let r5 := samplesM (m := Id) F (n - 6) sp₄ (Script.afterCommit r3.2.2)
    let r6 := readsM (m := Id) F 3 r5.1 r5.2
    let τ := openTrace F fuel tree a c claim
    openLam τ = r1.1 ∧ (∀ i < 6, (openAlpha τ).getD i 0 = r3.1.getD i 0) ∧
      openQ τ = match findNonceM (m := Id) F Whir.queryGrindingBits r6.1 fuel with
        | none => []
        | some nonce => queriesM (m := Id) F (n - 5) q q (powStepM (m := Id) F r6.1 nonce).2 := by
  intro S sp r1 r2 r3 tree₁ sp₄ r5 r6 τ
  have hτ : τ = traceRun F fuel (openProgram F c claim) S sp [tree] := rfl
  rw [hτ]
  unfold openProgram
  rw [hn]
  simp only [verifyStackedOpening, verifyWhir_eq_target, verifyWhirT, hc, Verifier.liftOption,
    Prog.sampleChallenge, Prog.bind_eq, Prog.pure_eq, Prog.ret_bind, whirLevelsT]
  rw [tr_sample_bind, tr_round, tr_lane]
  simp only [laneV_folds, List.length_nil, Nat.zero_add, levelShape, hh, tr_commit_bind, tr_samples, tr_read_round,
    tr_grind_bind, sampleQueries, tr_queries, tr_sample_bind, tr_query_bind, List.singleton_append,
    List.getElem?_cons_zero, show n - 6 + 1 = n - 5 by omega]
  refine ⟨?_, ?_, ?_⟩
  · simp only [openLam, chals_chal, List.headD_cons]
    rfl
  · intro i hi
    simp only [openAlpha, chals_chal, List.drop_succ_cons, List.drop_zero, chals_append, chals_map_chal]
    rw [List.getD_append _ _ _ _ (by rw [length_laneRoundsM]; exact hi)]
    rfl
  · simp only [openQ, queriesAt_chal, queriesAt_append, queriesAt_map_chal', List.nil_append]
    split
    · rename_i heq
      have heq' : findNonceM (m := Id) F Whir.queryGrindingBits r6.1 fuel = none := heq
      rw [heq']
      rfl
    · rename_i nonce heq
      have heq' : findNonceM (m := Id) F Whir.queryGrindingBits r6.1 fuel = some nonce := heq
      rw [heq']
      simp only [queriesAt_append, queriesAt_map_chal', List.nil_append, queriesAt_chal, queriesAt_qry, ite_true,
        List.headD_cons]
      rfl

/-- `coinPrefix` up to its proof of work: the out-of-domain point, `λ`, the lane challenges, the sponge. -/
def coinPre (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) : List E × E × List E × Sponge :=
  let tree : Tree := ⟨n - 6 + 1, stackWordFast n 1 t, (levelsM (m := Id) F (n - 6 + 1) dg).toArray⟩
  let zo := oodPointWith (m := Id) F n tree.root
  let com : Commitment := ⟨tree.root, tableEval t zo⟩
  let claim : Claim := ⟨point, tableEval t point⟩
  let sp := Compile.absorb (m := Id) F (Compile.absorb (m := Id) F (pcsSpongeWith (m := Id) F com claim)
    (digestScalars tree.root).1 dsObserve) (digestScalars tree.root).2 dsObserve
  let S : Option (Script Unit) := some (pcsOpeningScript n t zo com claim)
  let r1 := sampleM (m := Id) F sp S
  let r2 := readsM (m := Id) F 2 r1.2.1 r1.2.2
  let r3 := laneRoundsM (m := Id) F 6 r2.1 r2.2
  let tree₁ := buildTreeM (m := Id) F (n - 6) (Script.wordOf r3.2.2)
  let sp₄ := Compile.absorb (m := Id) F (Compile.absorb (m := Id) F r3.2.1 (digestScalars tree₁.root).1 dsObserve)
    (digestScalars tree₁.root).2 dsObserve
  let r5 := samplesM (m := Id) F (n - 6) sp₄ (Script.afterCommit r3.2.2)
  let r6 := readsM (m := Id) F 3 r5.1 r5.2
  (zo, r1.1, r3.1, r6.1)

/-- `coinPrefix` from its proof of work on, at a nonce budget. -/
def coinTail (n N : ℕ) (pre : List E × E × List E × Sponge) : List E × CoinTail :=
  match findNonceM (m := Id) F Whir.queryGrindingBits pre.2.2.2 N with
  | none => (pre.1, ⟨pre.2.1, pre.2.2.1, none⟩)
  | some nonce => (pre.1, ⟨pre.2.1, pre.2.2.1,
      some (queriesM (m := Id) F (n - 5) (q0 n) (q0 n) (powStepM (m := Id) F pre.2.2.2 nonce).2)⟩)

/-- **`coinPrefix` in `Id` is its prefix then its tail** (a definitional unfolding; stated, as the kernel's check of
its `Id` unfolding recurses too deeply). -/
def CoinPrefixSplit : Prop :=
  ∀ (F : KeccakState → KeccakState) (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest),
    coinPrefix (m := Id) F n t point dg = coinTail F n nonceFuel (coinPre F n t point dg)

/-- **`CoinsUnfold`**, given level 0's shape. -/
theorem coinsUnfold (L : Layout) (nq : ℕ) (h6 : 6 ≤ L.n) (hlad : LadderShape L.n) (hsplit : CoinPrefixSplit) :
    CoinsUnfold L nq := by
  intro p F t dg
  obtain ⟨q, next, rest, hc, hh⟩ := hlad
  have hn : (List.ofFn (L.point p)).length = L.n := List.length_ofFn
  obtain ⟨h1, h2, h3⟩ := trace_parts F nonceFuel L.n q next rest hc hh h6 (hybTree F L.n t (Array.ofFn dg)) t.toArray
    ⟨(hybTree F L.n t (Array.ofFn dg)).root, tableEval t.toArray (oodPoint F L.n ⟨(hybTree F L.n t (Array.ofFn dg)).root, 0⟩)⟩
    ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩ hn
  have hq : q = q0 L.n := by unfold q0; rw [hc]
  subst hq
  simp only [openScript, hn] at h1 h2 h3
  show pathCoins L.n nq _ (openTrace F nonceFuel _ t.toArray _ _) = _
  rw [hsplit]
  unfold pathCoins mkCoins coinTail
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


theorem ladder_26 : Whir.ladder 26 logInvRate =
    some [⟨6, 1, 224⟩, ⟨4, 4, 56⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩] := by decide

theorem ladder_28 : Whir.ladder 28 logInvRate =
    some [⟨6, 1, 225⟩, ⟨4, 4, 56⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩, ⟨4, 16, 14⟩] := by decide

theorem ladderShape_26 : LadderShape 26 := ⟨224, ⟨4, 4, 56⟩, _, ladder_26, by decide⟩

theorem ladderShape_28 : LadderShape 28 := ⟨225, ⟨4, 4, 56⟩, _, ladder_28, by decide⟩

end

end V5zCore.PlainZkTable.Coins

/-- info: 'V5zCore.PlainZkTable.Coins.coinsUnfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.coinsUnfold

/-- info: 'V5zCore.PlainZkTable.Coins.ladderShape_26' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.ladderShape_26
