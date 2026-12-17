-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). The tracked-query programs are
-- `formal/EndToEnd/ZK/PcsFresh.lean`'s (`FProg`, `interpR`, `interpI`), `oodF` is `PcsPhaseF.lean`'s.
import PlainZkTable.CoinsCompose
import ZK.PcsPhaseF

/-!
# The coins' computation with tracked queries, and the bad draws

* **`coinsF L nq p t`**: `coinsM` over the model's permutation, with the calls the coins are read from tracked
  (`FProg.q`): the out-of-domain point's `n` calls, `λ`'s and the six lane challenges' squeezes, each proof-of-work
  trial's squeeze, the query positions' squeezes. Everything else (the leaf digests, level 0's tree, the claim's
  sponge and seed, the reads, level 1's commitment and out-of-domain samples, the repeated proof-of-work step) is a
  black-box step over the same permutation.
* **`realFlag Lmax P s`**: the real run of a program with a flag: every tracked query's input was new to the edges,
  among at most `Lmax` edges.
* **The bad draws** (`GEdge`, `Gall`): a new answer `y` is bad if its capacity (lanes `17 … 24`) is zero or is the
  capacity of an earlier edge's input or answer, if its digest makes an out-of-domain input or a seed input equal to
  a leaf's first block, or if its digest is the claim's head of an earlier answer's digest (or the reverse). `Gall E`:
  no edge of `E` has a bad answer given the edges before it.
-/

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common PcsQuotient.EndToEnd
open Finset
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ## The program -/

section Prog

open FProg

variable {A : Type}

/-- A sample, its squeeze tracked. -/
def sampleF (sp : Sponge) (S : Option (Script Unit)) : FProg A (E × Sponge × Option (Script Unit)) :=
  .q (duplexInput sp) fun st ↦ .ret (challengeOf st, ⟨st, []⟩, Script.afterSample (challengeOf st) S)

/-- The lane rounds, each sample tracked, the reads black-box steps. -/
def laneRoundsF : ℕ → Sponge → Option (Script Unit) → FProg A (List E × Sponge × Option (Script Unit))
  | 0, sp, S => .ret ([], sp, S)
  | k + 1, sp, S =>
    (sampleF sp S).bind fun r ↦
    .step (readsM edgePerm 2 r.2.1 r.2.2) fun r' ↦
    (laneRoundsF k r'.1 r'.2).bind fun r'' ↦ .ret (r.1 :: r''.1, r''.2)

/-- The nonce search, each trial's squeeze tracked (its absorption a black-box step). -/
def searchF (bits : ℕ) (sp : Sponge) : ℕ → ℕ → FProg A (Option E)
  | _, 0 => .ret none
  | n, count + 1 =>
    .step (Compile.absorb edgePerm sp (Prover.nonceOf n) dsPowNonce) fun sp' ↦
    .q (duplexInput sp') fun st ↦
    if powOk bits (Prover.nonceOf n) (challengeOf st) then .ret (some (Prover.nonceOf n)) else searchF bits sp (n + 1) count

/-- The proof-of-work search (`findNonceM`), at a positive number of bits. -/
def findNonceF (bits : ℕ) (sp : Sponge) (fuel : ℕ) : FProg A (Option E) :=
  if bits = 0 then .ret (some (Prover.nonceOf 0)) else searchF bits sp 0 fuel

/-- The query positions, each squeeze tracked. -/
def queriesF (depth : ℕ) : ℕ → ℕ → Sponge → FProg A (List ℕ)
  | 0, _, _ => .ret []
  | fuel + 1, remaining, sp =>
    if remaining = 0 then .ret []
    else
      .q (duplexInput sp) fun st ↦
      let bits := eToNat (challengeOf st)
      let k := min (192 / depth) remaining
      let chunk := (List.range k).map fun i ↦ (bits >>> (i * depth)) % 2 ^ depth
      (queriesF depth fuel (remaining - k) ⟨st, []⟩).bind fun rest ↦ .ret (chunk ++ rest)

/-- **`coinPrefix` with the coins' calls tracked.** -/
def coinPrefixF (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) : FProg A (List E × CoinTail) :=
  .step (levelsM edgePerm (n - 6 + 1) dg) fun levels ↦
  let tree : Tree := ⟨n - 6 + 1, stackWordFast n 1 t, levels.toArray⟩
  (oodF n tree.root).bind fun zo ↦
  let com : Commitment := ⟨tree.root, tableEval t zo⟩
  let claim : Claim := ⟨point, tableEval t point⟩
  .step (do
    let sp ← pcsSpongeWith edgePerm com claim
    let sp ← absorb edgePerm sp (digestScalars tree.root).1 dsObserve
    absorb edgePerm sp (digestScalars tree.root).2 dsObserve) fun sp ↦
  let S : Option (Script Unit) := some (pcsOpeningScript n t zo com claim)
  (sampleF sp S).bind fun r ↦
  .step (readsM edgePerm 2 r.2.1 r.2.2) fun r₂ ↦
  (laneRoundsF 6 r₂.1 r₂.2).bind fun r₃ ↦
  .step (do
    let tree₁ ← buildTreeM edgePerm (n - 6) (Script.wordOf r₃.2.2)
    let sp ← absorb edgePerm r₃.2.1 (digestScalars tree₁.root).1 dsObserve
    let sp ← absorb edgePerm sp (digestScalars tree₁.root).2 dsObserve
    let (sp, S) ← samplesM edgePerm (n - 6) sp (Script.afterCommit r₃.2.2)
    let (sp, _) ← readsM edgePerm 3 sp S
    return sp) fun sp ↦
  (findNonceF Whir.queryGrindingBits sp nonceFuel).bind fun nonce? ↦
  match nonce? with
  | none => .ret (zo, ⟨r.1, r₃.1, none⟩)
  | some nonce =>
    .step (powStepM edgePerm sp nonce) fun r₄ ↦
    (queriesF (n - 5) (q0 n) (q0 n) r₄.2).bind fun qs ↦ .ret (zo, ⟨r.1, r₃.1, some qs⟩)

/-- **`coinsM` with the coins' calls tracked**: the leaf digests a black-box step, then `coinPrefixF`. -/
def coinsF (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) : FProg A (OpenCoins L.n 1 nq) :=
  .step (leafDigs edgePerm L.n t) fun dg ↦
  (coinPrefixF L.n t.toArray (List.ofFn (L.point p)) dg).bind fun r ↦ .ret (mkCoins L.n nq r.1 r.2)

end Prog

/-! ## The real run with a freshness flag -/

/-- **The real run with a flag**: tracked queries answered by the lazily sampled permutation; the flag says that
every tracked query's input was new to the edges, which numbered at most `Lmax`. -/
def realFlag {A α : Type} (Lmax : ℕ) : FProg A α → (Edges × A) → ProbComp (α × (Edges × A) × Bool)
  | .ret a, s => pure (a, s, true)
  | .step m k, s => (m.run s) >>= fun p ↦ realFlag Lmax (k p.1) p.2
  | .q x k, s => ((edgePerm x).run s) >>= fun p ↦ (realFlag Lmax (k p.1) p.2) >>= fun r ↦
      pure (r.1, r.2.1, r.2.2 && decide ((forwardLookup s.1 x).isNone = true ∧ s.1.length ≤ Lmax))
  | .r k, s => ((rDraw (A := A)).run s) >>= fun p ↦ realFlag Lmax (k p.1) p.2

/-! ## The bad draws -/

/-- The capacity lanes of a state shared by Keccak-256 blocks and the duplex: lanes `17 … 24`. -/
def cap (x : KeccakState) : Fin 8 → UInt64 := fun i ↦ Keccak.lane x (17 + i.val)

/-- The first permutation input of Keccak-256 of the leaf `i` of the table `t` (its first `136` bytes). -/
def leafBlock {n : ℕ} (t : Table n) (i : ℕ) : KeccakState :=
  blockIn (Vector.replicate 25 0) (((rowsOf t i).flatMap kBytes).take rate)

/-- The permutation input of the out-of-domain point's coordinate `j` of a root (`oodInput` in one padded block). -/
def oodBlock (n : ℕ) (root : Digest) (j : ℕ) : KeccakState :=
  blockIn (Vector.replicate 25 0) (padBlock (oodInput n root j))

/-- **The claim's head**: the first four lanes of a claim's bytes on `n` variables at the root `r`
(`VERSION ‖ n ‖ r`, the first `32` bytes). -/
def claimHead (n : ℕ) (r : Digest) : Digest :=
  let h := [pcsVersion.toUInt8, n.toUInt8] ++ digestBytes r
  #v[leLane h 0, leLane h 1, leLane h 2, leLane h 3]

/-- **A bad answer** `y` to the input `x` after the edges `E` (`n` variables, table `t`). -/
def GEdge {n : ℕ} (t : Table n) (E : Edges) (_x y : KeccakState) : Prop :=
  cap y ≠ 0 ∧ (∀ e ∈ E, cap e.2 ≠ cap y ∧ cap e.1 ≠ cap y) ∧
    (∀ i < 2 ^ (n - 6 + 1), ∀ j < n, oodBlock n (EndToEnd.digestOf y) j ≠ leafBlock t i) ∧
    (∀ i < 2 ^ (n - 6 + 1), seedInput (EndToEnd.digestOf y) zeroDigest ≠ leafBlock t i) ∧
    EndToEnd.digestOf y ≠ claimHead n (EndToEnd.digestOf y) ∧
    (∀ e ∈ E, EndToEnd.digestOf y ≠ claimHead n (EndToEnd.digestOf e.2) ∧ EndToEnd.digestOf e.2 ≠ claimHead n (EndToEnd.digestOf y))

/-- **No bad answer** among the edges, each judged against the edges before it. -/
def Gall {n : ℕ} (t : Table n) : Edges → Prop
  | [] => True
  | (x, y) :: E => GEdge t E x y ∧ Gall t E

/-! ## The core's parts -/

/-- **The real run is the program's**: `coinsM` over the model, run lazily, is `coinsF` run for real. -/
def CoinsReal (L : Layout) (nq : ℕ) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n) (B : OpenCoins L.n 1 nq → Prop),
    Pr{let c ← runWithRandomPermutation (coinsM queryPermutation L nq p t)}[B c] =
      Pr{let c ← (interpR (coinsF (A := Unit) L nq p t)).run' ([], ())}[B c]

/-- **Domination by the ideal run** (WP-O's real-to-ideal step at fresh inputs): the flagged real run, on the
flag, is within the factor `ρ` of the ideal run. -/
def CoinsDom (L : Layout) (nq Lmax : ℕ) (ρ : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n) (B : OpenCoins L.n 1 nq → Prop),
    Pr{let r ← realFlag Lmax (coinsF (A := Unit) L nq p t) ([], ())}[B r.1 ∧ r.2.2 = true] ≤
      ρ * Pr{let c ← (interpI (coinsF (A := Unit) L nq p t)).run' ([], ())}[B c]

open scoped Classical in
/-- **The ideal run's coins are uniform** but when the proof of work fails (`pPow`). -/
def CoinsIdeal (L : Layout) (nq : ℕ) (pPow : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n) (B : OpenCoins L.n 1 nq → Prop),
    Pr{let c ← (interpI (coinsF (A := Unit) L nq p t)).run' ([], ())}[B c] ≤
      ((univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq) + pPow

/-- **Fresh inputs off the bad draws**: a real run with no bad answer has the flag. -/
def CoinsFresh (L : Layout) (nq Lmax : ℕ) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n), ∀ r ∈ support (realFlag Lmax (coinsF (A := Unit) L nq p t) ([], ())),
    Gall t r.2.1.1 → r.2.2 = true

/-- **The bad draws are rare** in the real run. -/
def CoinsDraws (L : Layout) (nq : ℕ) (εG : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n),
    Pr{let r ← (interpR (coinsF (A := Unit) L nq p t)).run ([], ())}[¬ Gall t r.2.1] ≤ εG

end

end V5zCore.PlainZkTable.Coins
