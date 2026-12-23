-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`). The computation is
-- `CoinsDefs.lean`'s `coinsM` (leanerVM `mumbai`'s WHIR prover, 6175f1a0, MIT OR Apache-2.0).
import PlainZkTable.CoinsDefs
import Zk5FS.OpeningAltRun
import PlainZkTable.CoinsAltBridge

/-!
# The coins' computation with tracked queries (`coinsC`)

`Coins.coinsM F L nq p t` (the leaf digests, then the opening up to its query positions) written as a program with
tracked queries (`Zk5FS.OpeningAlt.CProg`): the out-of-domain point's calls, `λ`, the six lane challenges and the
query squeezes are **coin** queries; every other sponge call (the claim's Keccak-256, the seed, level 1's
out-of-domain samples, the proof-of-work trials) a tracked non-coin query; the Merkle trees black-box steps.

* **`interpR_coinsC`**: run for real (the lazily sampled permutation), it is `coinsM edgePerm`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-! ## From programs with tracked queries -/

/-- A program with tracked queries as one whose queries are all non-coins. -/
def ofF : FProg A α → CProg A α
  | .ret a => .ret a
  | .step m k => .step m fun b ↦ ofF (k b)
  | .q x k => .qn x fun y ↦ ofF (k y)
  | .r k => .step rDraw fun e ↦ ofF (k e)

theorem interpR_ofF : ∀ P : FProg A α, interpR (ofF P).erase = interpR P
  | .ret _ => rfl
  | .step m k => by simp only [ofF, erase, FProg.interpWith, interpR_ofF (k _)]
  | .q x k => by simp only [ofF, erase, FProg.interpWith, interpR_ofF (k _)]
  | .r k => by simp only [ofF, erase, FProg.interpWith, interpR_ofF (k _)]

theorem badB_ofF : ∀ (P : FProg A α) (s : Edges × A), badB (ofF P).erase s = badB P s
  | .ret _, _ => rfl
  | .step m k, s => by simp only [ofF, erase, badB, badB_ofF (k _)]
  | .q x k, s => by simp only [ofF, erase, badB, badB_ofF (k _)]
  | .r k, s => by simp only [ofF, erase, badB, badB_ofF (k _)]

theorem ofF_bind (P : FProg A α) (f : α → FProg A β) : ofF (P.bind f) = (ofF P).bind fun a ↦ ofF (f a) := by
  induction P with
  | ret a => rfl
  | step m k ih => simp only [FProg.bind, ofF, CProg.bind, ih]
  | q x k ih => simp only [FProg.bind, ofF, CProg.bind, ih]
  | r k ih => simp only [FProg.bind, ofF, CProg.bind, ih]

/-! ## The pieces -/

/-- `k` reads: the script's scalars absorbed. -/
def readsC : ℕ → Sponge → Option (Script Unit) → CProg A (Sponge × Option (Script Unit))
  | 0, sp, S => .ret (sp, S)
  | k + 1, sp, S => absorbC sp (Script.msgOf S) dsObserve fun sp' ↦ readsC k sp' (Script.afterSend S)

/-- A sample: a squeeze (a coin or not), given to the script. -/
def sampleC (c : Bool) (sp : Sponge) (S : Option (Script Unit)) :
    CProg A (E × Sponge × Option (Script Unit)) :=
  qAt c (duplexInput sp) fun st ↦ .ret (challengeOf st, ⟨st, []⟩, Script.afterSample (challengeOf st) S)

/-- The lane rounds: a coin sample and two reads, `k` times. -/
def laneRoundsC : ℕ → Sponge → Option (Script Unit) → CProg A (List E × Sponge × Option (Script Unit))
  | 0, sp, S => .ret ([], sp, S)
  | k + 1, sp, S =>
    (sampleC true sp S).bind fun r ↦
      (readsC 2 r.2.1 r.2.2).bind fun r' ↦
        (laneRoundsC k r'.1 r'.2).bind fun r'' ↦ .ret (r.1 :: r''.1, r''.2.1, r''.2.2)

/-- `k` non-coin samples. -/
def samplesC : ℕ → Sponge → Option (Script Unit) → CProg A (Sponge × Option (Script Unit))
  | 0, sp, S => .ret (sp, S)
  | k + 1, sp, S => (sampleC false sp S).bind fun r ↦ samplesC k r.2.1 r.2.2

/-- The query positions: coin squeezes. -/
def queriesC (depth : ℕ) : ℕ → ℕ → Sponge → CProg A (List ℕ)
  | 0, _, _ => .ret []
  | fuel + 1, remaining, sp =>
    if remaining = 0 then .ret []
    else .qc (duplexInput sp) fun st ↦
      let bits := eToNat (challengeOf st)
      let k := min (192 / depth) remaining
      let chunk := (List.range k).map fun i ↦ (bits >>> (i * depth)) % 2 ^ depth
      (queriesC depth fuel (remaining - k) ⟨st, []⟩).bind fun rest ↦ .ret (chunk ++ rest)

/-- The out-of-domain point: one coin query a coordinate. -/
def oodC (n : ℕ) (root : Digest) : List ℕ → CProg A (List E)
  | [] => .ret []
  | j :: l => .qc (oodX n root j) fun y ↦
      (oodC n root l).bind fun cs ↦ .ret (elementOf ((digestBytes (digestOf y)).drop 8) :: cs)

theorem cbind_assoc {γ : Type} (P : CProg A α) (f : α → CProg A β) (g : β → CProg A γ) :
    (P.bind f).bind g = P.bind fun a ↦ (f a).bind g := by
  induction P with
  | ret a => rfl
  | step m k ih => simp only [CProg.bind, ih]
  | qc x k ih => simp only [CProg.bind, ih]
  | qn x k ih => simp only [CProg.bind, ih]

/-! ## The computation -/

/-- **The tail**: level 1's out-of-domain samples, three reads, the proof of work, the query positions. -/
def tailC (n : ℕ) (sp : Sponge) (S : Option (Script Unit)) (zo : List E) (lam : E) (α : List E) :
    CProg A (List E × Coins.CoinTail) :=
  (samplesC (n - 6) sp S).bind fun r4 ↦
  (readsC 3 r4.1 r4.2).bind fun r5 ↦
  if r5.1.pending.length ≠ rateScalars then
    searchC Whir.queryGrindingBits r5.1 (.ret (zo, ⟨lam, α, none⟩)) (fun _ y ↦
      (queriesC (n - 5) (q0 n) (q0 n) ⟨y, []⟩).bind fun qs ↦ .ret (zo, ⟨lam, α, some qs⟩)) 0 nonceFuel
  else .step (do
    match ← findNonceM edgePerm Whir.queryGrindingBits r5.1 nonceFuel with
    | none => return (zo, (⟨lam, α, none⟩ : Coins.CoinTail))
    | some nonce => do
      let r ← powStepM edgePerm r5.1 nonce
      let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) r.2
      return (zo, ⟨lam, α, some qs⟩)) .ret

/-- The input of a Merkle tree's top call: its two children's digests. -/
def topIn (lv : Array Digest) : KeccakState :=
  blockIn zeroSt (padBlock (digestBytes (lv.getD 0 default) ++ digestBytes (lv.getD 1 default)))

/-- **The opening up to its query positions, with tracked queries** (`Coins.coinPrefix`): both Merkle trees' top
calls are tracked (non-coin) queries, the rest of the trees black-box steps. -/
def coinPrefixC (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) : CProg A (List E × Coins.CoinTail) :=
  .step (Coins.lowM edgePerm (n - 6) dg) fun r0 ↦
  .qn (topIn r0.2) fun yT ↦
  let tree : Tree := ⟨n - 6 + 1, stackWordFast n 1 t,
    (r0.1 ++ [r0.2, #[PcsQuotient.EndToEnd.digestOf yT]]).toArray⟩
  (oodC n tree.root (List.range n)).bind fun zo ↦
  (ofF (Zk5FS.spongeF ⟨tree.root, tableEval t zo⟩ ⟨point, tableEval t point⟩)).bind fun sp ↦
  absorbC sp (digestScalars tree.root).1 dsObserve fun sp ↦
  absorbC sp (digestScalars tree.root).2 dsObserve fun sp ↦
  (sampleC true sp (some (pcsOpeningScript n t zo ⟨tree.root, tableEval t zo⟩ ⟨point, tableEval t point⟩))).bind
    fun r1 ↦
  (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦
  (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦
  .step (leafDigestsM edgePerm (n - 7 + 1) (Script.wordOf r3.2.2)) fun leaves₁ ↦
  .step (Coins.lowM edgePerm (n - 7) leaves₁) fun r₁ ↦
  .qn (topIn r₁.2) fun y₁ ↦
  let tree₁ : Tree := ⟨n - 7 + 1, Script.wordOf r3.2.2,
    (r₁.1 ++ [r₁.2, #[PcsQuotient.EndToEnd.digestOf y₁]]).toArray⟩
  absorbC r3.2.1 (digestScalars tree₁.root).1 dsObserve fun sp ↦
  absorbC sp (digestScalars tree₁.root).2 dsObserve fun sp ↦
  tailC n sp (Script.afterCommit r3.2.2) zo r1.1 r3.1

/-- **The coins' computation with tracked queries** (`Coins.coinsM`). -/
def coinsC (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) : CProg A (OpenCoins L.n 1 nq) :=
  .step (Coins.leafDigs edgePerm L.n t) fun dg ↦
    (coinPrefixC L.n t.toArray (List.ofFn (L.point p)) dg).map fun r ↦ Coins.mkCoins L.n nq r.1 r.2

/-! ## Run for real -/

theorem interpR_bind (P : CProg A α) (f : α → CProg A β) :
    interpR (P.bind f).erase = interpR P.erase >>= fun a ↦ interpR (f a).erase := by
  rw [erase_bind]
  exact interpWith_bind _ _ _

theorem interpR_ret (a : α) : interpR (CProg.ret (A := A) a).erase = pure a := rfl

theorem interpR_step {γ : Type} (m : StateT (Edges × A) ProbComp γ) (k : γ → CProg A α) :
    interpR (CProg.step m k).erase = m >>= fun b ↦ interpR (k b).erase := rfl

theorem interpR_qn (x : KeccakState) (k : KeccakState → CProg A α) :
    interpR (CProg.qn x k).erase = edgePerm x >>= fun y ↦ interpR (k y).erase := rfl

theorem interpR_readsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpR (readsC (A := A) k sp S).erase = Coins.readsM edgePerm k sp S
  | 0, _, _ => rfl
  | k + 1, sp, S => by
    simp only [readsC, Coins.readsM, Coins.readM, interpR_absorbC, interpR_readsC k, LawfulMonad.bind_assoc,
      LawfulMonad.pure_bind]

theorem interpR_sampleC (c : Bool) (sp : Sponge) (S : Option (Script Unit)) :
    interpR (sampleC (A := A) c sp S).erase = Coins.sampleM edgePerm sp S := by
  simp only [sampleC, erase_qAt, Coins.sampleM, Compile.squeeze, Compile.duplex]
  show (edgePerm (duplexInput sp) >>= fun st ↦ pure _) = _
  simp

theorem interpR_laneRoundsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpR (laneRoundsC (A := A) k sp S).erase = Coins.laneRoundsM edgePerm k sp S
  | 0, _, _ => rfl
  | k + 1, sp, S => by
    simp only [laneRoundsC, Coins.laneRoundsM, interpR_bind, interpR_sampleC, interpR_readsC, interpR_laneRoundsC k,
      interpR_ret]

theorem interpR_samplesC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpR (samplesC (A := A) k sp S).erase = Coins.samplesM edgePerm k sp S
  | 0, _, _ => rfl
  | k + 1, sp, S => by
    simp only [samplesC, Coins.samplesM, interpR_bind, interpR_sampleC, interpR_samplesC k]

theorem interpR_queriesC (depth : ℕ) : ∀ (fuel rem : ℕ) (sp : Sponge),
    interpR (queriesC (A := A) depth fuel rem sp).erase = Coins.queriesM edgePerm depth fuel rem sp
  | 0, _, _ => rfl
  | fuel + 1, rem, sp => by
    simp only [queriesC, Coins.queriesM]
    split_ifs
    · rfl
    · show (edgePerm (duplexInput sp) >>= fun st ↦ interpR ((queriesC depth fuel _ _).bind _).erase) = _
      simp only [interpR_bind, interpR_queriesC depth fuel, interpR_ret, Compile.squeeze, Compile.duplex,
        LawfulMonad.bind_assoc, LawfulMonad.pure_bind]

theorem erase_oodC_bind (n : ℕ) (r : Digest) (K : List E → CProg A β) : ∀ l : List ℕ,
    ((oodC n r l).bind K).erase = (listF l fun j ↦ (keccakF (oodInput n r j)).bind fun d ↦
      .ret (elementOf ((digestBytes d).drop 8))).bind fun cs ↦ (K cs).erase
  | [] => by simp [oodC, CProg.bind, listF, FProg.bind]
  | j :: l => by
    rw [listF_ood_cons]
    simp only [oodC, CProg.bind, erase]
    congr 1
    funext y
    rw [cbind_assoc, erase_oodC_bind n r _ l]
    simp [CProg.bind]

theorem cbind_ret (P : CProg A α) : P.bind CProg.ret = P := by
  induction P with
  | ret a => rfl
  | step m k ih => simp only [CProg.bind, ih]
  | qc x k ih => simp only [CProg.bind, ih]
  | qn x k ih => simp only [CProg.bind, ih]

theorem interpR_oodC (n : ℕ) (r : Digest) :
    interpR (oodC (A := A) n r (List.range n)).erase = oodPointWith edgePerm n r := by
  have h := erase_oodC_bind (A := A) n r CProg.ret (List.range n)
  rw [cbind_ret] at h
  rw [h, ← interpR_oodF]
  simp only [oodF, erase, Zk5FS.FProg.bind_ret']

theorem interpR_searchC_coins (sp : Sponge) (h : sp.pending.length ≠ rateScalars) (kn : StateT (Edges × A) ProbComp β)
    (Kn : CProg A β) (hkn : interpR Kn.erase = kn)
    (Ks : E → KeccakState → CProg A β) (ks : E → Sponge → StateT (Edges × A) ProbComp β)
    (hks : ∀ nn y, interpR (Ks nn y).erase = ks nn ⟨y, []⟩) (c : ℕ) (s : Edges × A) :
    (interpR (searchC Whir.queryGrindingBits sp Kn Ks 0 c).erase).run s =
      (findNonceM edgePerm Whir.queryGrindingBits sp c >>= fun o ↦ match o with
        | none => kn
        | some nn => powStepM edgePerm sp nn >>= fun r ↦ ks nn r.2).run s := by
  rw [erase_searchC, interpR_searchF' _ sp h]
  simp only [findNonceM, show Whir.queryGrindingBits ≠ 0 by decide, ite_false]
  simp only [StateT.run_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with ⟨_ | nn, s'⟩
  · simp [hkn]
  · simp only [powStepM_eq' _ sp h, StateT.run_bind, bind_map_left]
    refine bind_congr fun r ↦ ?_
    rw [hks]

/-- The proof of work and the query positions, run for real. -/
theorem interpR_tail (n : ℕ) (sp : Sponge) (zo : List E) (lam : E) (α : List E) :
    interpR (if sp.pending.length ≠ rateScalars then
      searchC Whir.queryGrindingBits sp (CProg.ret (A := A) (zo, (⟨lam, α, none⟩ : Coins.CoinTail))) (fun _ y ↦
        (queriesC (n - 5) (q0 n) (q0 n) ⟨y, []⟩).bind fun qs ↦ .ret (zo, ⟨lam, α, some qs⟩)) 0 nonceFuel
    else .step (do
      match ← findNonceM edgePerm Whir.queryGrindingBits sp nonceFuel with
      | none => return (zo, (⟨lam, α, none⟩ : Coins.CoinTail))
      | some nonce => do
        let r ← powStepM edgePerm sp nonce
        let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) r.2
        return (zo, ⟨lam, α, some qs⟩)) .ret).erase =
    (do
      match ← findNonceM edgePerm Whir.queryGrindingBits sp nonceFuel with
      | none => return (zo, (⟨lam, α, none⟩ : Coins.CoinTail))
      | some nonce => do
        let r ← powStepM edgePerm sp nonce
        let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) r.2
        return (zo, ⟨lam, α, some qs⟩)) := by
  split_ifs with h
  · refine StateT.ext fun s ↦ ?_
    rw [interpR_searchC_coins sp h _ _ rfl _ (fun nn sp' ↦ do
        let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) sp'
        return (zo, ⟨lam, α, some qs⟩)) (fun nn y ↦ by rw [interpR_bind, interpR_queriesC]; rfl)]
    rfl
  · show (_ >>= fun b ↦ pure b) = _
    rw [bind_pure]

/-- **`coinPrefixC` run for real is `coinPrefix` over the lazily sampled permutation.** -/
theorem keccak_top (F : KeccakState → StateT (Edges × A) ProbComp KeccakState) (lv : Array Digest) :
    KeccakHash.keccak256With F (digestBytes (lv.getD 0 default) ++ digestBytes (lv.getD 1 default)) =
      PcsQuotient.EndToEnd.digestOf <$> F (topIn lv) :=
  Coins.keccak256With_short F _ (by simp [digestBytes_len])

theorem interpR_coinPrefixC (n : ℕ) (hn : 7 ≤ n) (t : Array K) (point : List E) (dg : Array Digest) :
    interpR (coinPrefixC (A := A) n t point dg).erase = Coins.coinPrefix edgePerm n t point dg := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  unfold coinPrefixC tailC Coins.coinPrefix
  rw [show j + 7 - 6 = j + 1 by omega, show j + 7 - 7 = j by omega, Coins.levelsM_split]
  simp only [Coins.buildTreeM_split, keccak_top, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  simp only [interpR_step, interpR_qn, interpR_bind, interpR_oodC, interpR_absorbC, interpR_sampleC, interpR_readsC,
    interpR_laneRoundsC, interpR_samplesC, CoinsAlt.interpR_ofF, Zk5FS.interpR_spongeF]
  repeat refine bind_congr fun _ ↦ ?_
  exact (interpR_tail _ _ _ _ _).trans rfl

/-- **`coinsC` run for real is `coinsM` over the lazily sampled permutation.** -/
theorem interpR_coinsC (L : Layout) (hn : 7 ≤ L.n) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) :
    interpR (coinsC (A := A) L nq p t).erase = Coins.coinsM edgePerm L nq p t := by
  unfold coinsC Coins.coinsM
  simp only [interpR_step, CProg.map, interpR_bind, interpR_coinPrefixC _ hn, interpR_ret]

end

end V5zCore.PlainZkTable.CoinsAlt
