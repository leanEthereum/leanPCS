-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`): leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) WHIR prover run
-- (`Statement/Prover/Run.lean`'s `runFrom`, its sponge `absorb`/`squeeze`/`findNonceM`/`powStepM` and Merkle trees
-- `buildTreeM`) with every permutation call a tracked query (`EndToEnd/ZK/PcsFresh.lean`'s `FProg`).
import ZK.PcsPhaseF
import PlainZkTable.CoinsDefs

/-!
# The WHIR prover's run with tracked queries

`EndToEnd/ZK/PcsFresh.lean`'s `FProg` makes each permutation call of a program a tracked query (`.q x k`), so that
its run over the lazily sampled permutation can be compared with the ideal run, every tracked answer an independent
uniform state (`badB`, `close`). Here the WHIR prover's run (`runFrom`) is such a program:

* **the sponge** (`duplexF`, `absorbSF`, `squeezeSF`): each permutation the duplex input of the sponge
  (`duplexInput`: the pending scalars and their tags in the rate lanes `0 … 15`, the rest of the rate zero, the
  capacity `16 … 24` the previous answer's);
* **the proof of work** (`powStepF`, `searchF`, `findNonceF`): each nonce tried a tracked absorb and squeeze; the
  step `runFrom` repeats after a successful search (`powStepM` on the nonce found, an edge the search made) is a
  black-box step (`.step`), but at `0` bits (no search) it is tracked;
* **the Merkle trees** of the committed words (`buildTreeF`): each leaf's and each parent's Keccak-256 with its blocks
  tracked (`PcsPhaseF.keccakF`: the first block's input has capacity zero, each later block's the previous answer's).

**`interpWith_runF`**: for every answer function `P` (the real lazily sampled permutation, the simulator's `simPerm`,
or the ideal uniform answers), `interpWith P (runF P fuel prog S sp cs) = runFrom P fuel prog S sp cs` over
`StateT (Edges × A) ProbComp`. The pieces' equalities (`interpWith_duplexF`, `interpWith_absorbSF`,
`interpWith_squeezeSF`, `interpWith_powStepF`, `interpWith_findNonceF`, `interpWith_keccakF`, `interpWith_buildTreeF`)
are stated for every `P` too, for reuse.
-/

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Tracked

open FProg

noncomputable section

variable {A : Type}

/-! ### Keccak-256 with tracked blocks, for any answers -/

section Interp

variable (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

theorem interpWith_absorbF : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
    interpWith P (absorbF (A := A) b st d) = absorbWith P b st d
  | 0, st, d => by simp [absorbF, interpWith, absorbWith, absorbBlockWith, blockIn]
  | b + 1, st, d => by
    simp only [absorbF, interpWith, absorbWith, absorbBlockWith, blockIn]
    exact congrArg _ (funext fun st' ↦ interpWith_absorbF b st' _)

theorem interpWith_keccakF (data : List UInt8) :
    interpWith P (keccakF (A := A) data) = keccak256With P data := by
  simp only [keccakF, interpWith_bind, interpWith_absorbF, interpWith, keccak256With, digestOf]

theorem interpWith_listF {β γ : Type} (f : β → FProg A γ) :
    ∀ l : List β, interpWith P (listF l f) = l.mapM fun b ↦ interpWith P (f b)
  | [] => by simp [listF, interpWith]
  | b :: l => by
    simp only [listF, interpWith_bind, interpWith, List.mapM_cons, interpWith_listF f l]

end Interp

/-! ### The sponge -/

/-- **A duplexing, tracked**: the permutation of `duplexInput sp`, the queue emptied. -/
def duplexF (sp : Sponge) : FProg A Sponge :=
  .q (duplexInput sp) fun st ↦ .ret ⟨st, []⟩

/-- **`absorb`, tracked**: a full queue is permuted first. -/
def absorbSF (sp : Sponge) (x : E) (tag : ℕ) : FProg A Sponge :=
  (if sp.pending.length = rateScalars then duplexF sp else .ret sp).bind fun sp ↦
    .ret { sp with pending := sp.pending ++ [(x, tag)] }

/-- **`squeeze`, tracked.** -/
def squeezeSF (sp : Sponge) : FProg A (E × Sponge) :=
  (duplexF sp).bind fun sp ↦ .ret (challengeOf sp.state, sp)

/-- **A proof-of-work step, tracked**: the nonce absorbed with tag `4`, then a squeeze. -/
def powStepF (sp : Sponge) (n : E) : FProg A (E × Sponge) :=
  (absorbSF sp n dsPowNonce).bind squeezeSF

/-- **The nonce search, tracked.** -/
def searchF (bits : ℕ) (sp : Sponge) : ℕ → ℕ → FProg A (Option E)
  | _, 0 => .ret none
  | n, count + 1 => (powStepF sp (LeanVM.Prover.nonceOf n)).bind fun r ↦
    if powOk bits (LeanVM.Prover.nonceOf n) r.1 then .ret (some (LeanVM.Prover.nonceOf n)) else searchF bits sp (n + 1) count

/-- **The proof-of-work search, tracked.** -/
def findNonceF (bits : ℕ) (sp : Sponge) (fuel : ℕ) : FProg A (Option E) :=
  if bits = 0 then .ret (some (LeanVM.Prover.nonceOf 0)) else searchF bits sp 0 fuel

section Interp

variable (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

theorem interpWith_duplexF (sp : Sponge) : interpWith P (duplexF (A := A) sp) = duplex P sp := by
  simp [duplexF, interpWith, duplex]

theorem interpWith_absorbSF (sp : Sponge) (x : E) (tag : ℕ) :
    interpWith P (absorbSF (A := A) sp x tag) = absorb P sp x tag := by
  unfold absorbSF Compile.absorb
  rw [interpWith_bind]
  split_ifs
  · simp [interpWith_duplexF, interpWith]
  · simp [interpWith]

theorem interpWith_squeezeSF (sp : Sponge) : interpWith P (squeezeSF (A := A) sp) = squeeze P sp := by
  simp [squeezeSF, interpWith_bind, interpWith_duplexF, interpWith, squeeze]

theorem interpWith_powStepF (sp : Sponge) (n : E) :
    interpWith P (powStepF (A := A) sp n) = powStepM P sp n := by
  simp [powStepF, powStepM, interpWith_bind, interpWith_absorbSF, interpWith_squeezeSF]

theorem interpWith_searchF (bits : ℕ) (sp : Sponge) :
    ∀ n count, interpWith P (searchF (A := A) bits sp n count) = searchM P bits sp n count
  | _, 0 => by simp [searchF, searchM, interpWith]
  | n, count + 1 => by
    simp only [searchF, searchM, interpWith_bind, interpWith_powStepF]
    refine bind_congr fun r ↦ ?_
    split_ifs
    · simp [interpWith]
    · exact interpWith_searchF bits sp (n + 1) count

theorem interpWith_findNonceF (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    interpWith P (findNonceF (A := A) bits sp fuel) = findNonceM P bits sp fuel := by
  unfold findNonceF findNonceM
  split_ifs
  · simp [interpWith]
  · exact interpWith_searchF P bits sp 0 fuel

end Interp

/-! ### The Merkle trees -/

/-- **The leaf digests, tracked**: each row's Keccak-256. -/
def leafDigestsF (height : ℕ) (word : Word) : FProg A (Array Digest) :=
  (listF (List.range (2 ^ height)) fun i ↦ keccakF ((word i).flatMap kBytes)).bind fun l ↦ .ret l.toArray

/-- **The first `n` parents of a level, tracked.** -/
def parentsF (level : Array Digest) (n : ℕ) : FProg A (Array Digest) :=
  (listF (List.range n) fun j ↦
    keccakF (digestBytes (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default))).bind
    fun l ↦ .ret l.toArray

/-- **The levels of a tree, tracked.** -/
def levelsF : ℕ → Array Digest → FProg A (List (Array Digest))
  | 0, level => .ret [level]
  | k + 1, level => (parentsF level (2 ^ k)).bind fun up ↦ (levelsF k up).bind fun rest ↦ .ret (level :: rest)

/-- **A Merkle tree, tracked.** -/
def buildTreeF (height : ℕ) (word : Word) : FProg A Tree :=
  (leafDigestsF height word).bind fun leaves ↦ (levelsF height leaves).bind fun levels ↦
    .ret ⟨height, word, levels.toArray⟩

section Interp

variable (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

theorem mapM_range_toArray {β : Type} (f : ℕ → StateT (Edges × A) ProbComp β) (n : ℕ) :
    (Array.range n).mapM f = (fun l : List β ↦ l.toArray) <$> (List.range n).mapM f := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]

theorem interpWith_leafDigestsF (height : ℕ) (word : Word) :
    interpWith P (leafDigestsF (A := A) height word) = leafDigestsM P height word := by
  simp only [leafDigestsF, leafDigestsM, interpWith_bind, interpWith_listF, interpWith_keccakF, interpWith,
    mapM_range_toArray, map_eq_bind_pure_comp]
  rfl

theorem interpWith_parentsF (level : Array Digest) (n : ℕ) :
    interpWith P (parentsF (A := A) level n) = parentsM P level n := by
  simp only [parentsF, parentsM, interpWith_bind, interpWith_listF, interpWith_keccakF, interpWith,
    mapM_range_toArray, map_eq_bind_pure_comp]
  rfl

theorem interpWith_levelsF : ∀ (k : ℕ) (level : Array Digest),
    interpWith P (levelsF (A := A) k level) = levelsM P k level
  | 0, level => by simp [levelsF, levelsM, interpWith]
  | k + 1, level => by
    simp only [levelsF, levelsM, interpWith_bind, interpWith_parentsF, interpWith]
    refine bind_congr fun up ↦ ?_
    rw [interpWith_levelsF k up]

theorem interpWith_buildTreeF (height : ℕ) (word : Word) :
    interpWith P (buildTreeF (A := A) height word) = buildTreeM P height word := by
  simp only [buildTreeF, buildTreeM, interpWith_bind, interpWith_leafDigestsF, interpWith_levelsF, interpWith]

end Interp

/-! ### The run -/

variable (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

/-- **mumbai's `runFrom` with tracked queries**: each permutation call of the sponge, the nonce search and the
Merkle trees of the committed words a tracked query; the proof-of-work step repeated after a successful search
(`bits ≠ 0`) a black-box step of `P`. -/
def runF (fuel : ℕ) {α β : Type} :
    Prog α → Option (Script β) → Sponge → List Tree → FProg A (Option (List E × List Opening))
  | .ret _, _, _, _ => .ret (some ([], []))
  | .fail, _, _, _ => .ret (some ([], []))
  | .read k, S, sp, cs =>
    (absorbSF sp (Script.msgOf S) dsObserve).bind fun sp' ↦
      (runF fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs).bind fun r ↦
        .ret (r.map fun t ↦ (Script.msgOf S :: t.1, t.2))
  | .sample k, S, sp, cs =>
    (squeezeSF sp).bind fun r ↦ runF fuel (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs =>
    (findNonceF bits sp fuel).bind fun o ↦
      match o with
      | none => .ret none
      | some n =>
        (if bits = 0 then powStepF sp n else .step (powStepM P sp n) .ret).bind fun r ↦
          (runF fuel k (Script.afterGrind S) r.2 cs).bind fun t ↦ .ret (t.map fun t ↦ (n :: t.1, t.2))
  | .commit ht _ k, S, sp, cs =>
    (buildTreeF ht (Script.wordOf S)).bind fun tree ↦
      (absorbSF sp (digestScalars tree.root).1 dsObserve).bind fun sp0 ↦
        (absorbSF sp0 (digestScalars tree.root).2 dsObserve).bind fun sp1 ↦
          (runF fuel k (Script.afterCommit S) sp1 (cs ++ [tree])).bind fun r ↦
            .ret (r.map fun t ↦ ((digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2))
  | .query i ps k, S, sp, cs =>
    match cs[i]? with
    | none => .ret (some ([], []))
    | some tree =>
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      (runF fuel (k rows) (Script.afterQuery rows S) sp cs).bind fun r ↦
        .ret (r.map fun t ↦ (t.1, ps.map tree.opening ++ t.2))

/-- **The tracked run is `runFrom`**, for every answer function `P`. -/
theorem interpWith_runF (fuel : ℕ) {α β : Type} :
    ∀ (prog : Prog α) (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      interpWith P (runF P fuel prog S sp cs) = runFrom P fuel prog S sp cs
  | .ret _, _, _, _ => by simp [runF, runFrom, interpWith]
  | .fail, _, _, _ => by simp [runF, runFrom, interpWith]
  | .read k, S, sp, cs => by
    simp only [runF, runFrom, interpWith_bind, interpWith_absorbSF, interpWith]
    refine bind_congr fun sp' ↦ ?_
    rw [interpWith_runF fuel (k _) _ sp' cs]
  | .sample k, S, sp, cs => by
    simp only [runF, runFrom, interpWith_bind, interpWith_squeezeSF]
    refine bind_congr fun r ↦ ?_
    exact interpWith_runF fuel (k r.1) _ r.2 cs
  | .grind bits k, S, sp, cs => by
    simp only [runF, runFrom, interpWith_bind, interpWith_findNonceF]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | n
    · simp [interpWith]
    · simp only [interpWith_bind]
      have hp : interpWith P (if bits = 0 then powStepF sp n else .step (powStepM P sp n) .ret) =
          powStepM P sp n := by
        split_ifs
        · exact interpWith_powStepF P sp n
        · simp [interpWith]
      rw [hp]
      refine bind_congr fun r ↦ ?_
      rw [interpWith_runF fuel k _ r.2 cs]
      simp [interpWith]
  | .commit ht _ k, S, sp, cs => by
    simp only [runF, runFrom, interpWith_bind, interpWith_buildTreeF, interpWith_absorbSF]
    refine bind_congr fun tree ↦ bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ?_
    rw [interpWith_runF fuel k _ sp1 _]
    simp [interpWith]
  | .query i ps k, S, sp, cs => by
    simp only [runF, runFrom]
    rcases cs[i]? with _ | tree
    · simp [interpWith]
    · simp only [interpWith_bind]
      rw [interpWith_runF fuel (k _) _ sp cs]
      simp [interpWith]

/-- **The tracked run is `runFrom`**, for every answer function `P` (`interpWith_runF`). -/
def RunFEq : Prop :=
  ∀ (fuel : ℕ) {α β : Type} (prog : Prog α) (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
    interpWith P (runF P fuel prog S sp cs) = runFrom P fuel prog S sp cs

theorem runFEq : RunFEq P := fun fuel _ _ prog S sp cs ↦ interpWith_runF P fuel prog S sp cs

end

end V5z.Tracked

/-- info: 'V5z.Tracked.interpWith_runF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Tracked.interpWith_runF

/-! ### The split after `λ` -/

namespace V5z.Tracked

open FProg

noncomputable section

variable {A : Type} (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)

/-- **The opening before its table is read** (`proveClaimWith` up to `λ`): the claim's sponge, the root's halves,
the out-of-domain point, the batching challenge `λ` squeezed. Returns the sponge after `λ`, the out-of-domain point
and `λ`; nothing here reads the table. -/
def prefixP (root : Digest) (c : Commitment) (claim : Claim) :
    StateT (Edges × A) ProbComp (Sponge × List E × E) := do
  let sp ← pcsSpongeWith P c claim
  let sp ← absorb P sp (digestScalars root).1 dsObserve
  let sp ← absorb P sp (digestScalars root).2 dsObserve
  let z ← oodPointWith P claim.point.length c.root
  let r ← squeeze P sp
  pure (r.2, z, r.1)

/-- A program's continuation after a sample at `lam` (the program itself if it does not sample first). -/
def afterSampleP {α : Type} : Prog α → E → Prog α
  | .sample k, lam => k lam
  | p, _ => p

/-- **The opening's program after `λ`.** -/
def progAfter (z : List E) (c : Commitment) (claim : Claim) (lam : E) : Prog Unit :=
  afterSampleP (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim)) lam

/-- **The opening's script after `λ`.** -/
def scriptAfter (table : Array K) (z : List E) (c : Commitment) (claim : Claim) (lam : E) : Option (Script Unit) :=
  Script.afterSample lam (some (pcsOpeningScript claim.point.length table z c claim))

/-- **The opening after `λ`, tracked**: `runF` from the sponge after `λ`, the table's tree as commitment `0`, the
root's halves put in front of the proof's stream. -/
def restF (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (pre : Sponge × List E × E) : FProg A (Option Compile.Proof) :=
  (runF P fuel (progAfter pre.2.1 c claim pre.2.2) (scriptAfter table pre.2.1 c claim pre.2.2) pre.1 [tree]).bind
    fun r ↦ .ret (r.map fun t ↦ ⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2⟩)

theorem verifyStackedOpening_sample (n R : ℕ) (cl : List StackClaim) :
    verifyStackedOpening n R cl = .sample fun lam ↦ afterSampleP (verifyStackedOpening n R cl) lam := rfl

/-- **The opening is its table-free prefix, then the tracked rest** (any answers `P`). -/
theorem proveClaimWith_split_lam (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith P fuel tree table c claim =
      prefixP P tree.root c claim >>= fun pre ↦ interpWith P (restF P fuel tree table c claim pre) := by
  unfold proveClaimWith prefixP restF
  simp only [bind_assoc, pure_bind, interpWith_bind, interpWith_runF, interpWith]
  refine bind_congr fun sp ↦ bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ bind_congr fun z ↦ ?_
  rw [verifyStackedOpening_sample]
  simp only [runFrom, bind_assoc, progAfter, scriptAfter]

/-! ### The coins' steps (`PlainZkTable.Coins`), tracked -/

open V5zCore.PlainZkTable

/-- `Coins.readM`, tracked. -/
def readF (sp : Sponge) (S : Option (Script Unit)) : FProg A (Sponge × Option (Script Unit)) :=
  (absorbSF sp (Script.msgOf S) dsObserve).bind fun sp ↦ .ret (sp, Script.afterSend S)

/-- `Coins.readsM`, tracked. -/
def readsF : ℕ → Sponge → Option (Script Unit) → FProg A (Sponge × Option (Script Unit))
  | 0, sp, S => .ret (sp, S)
  | k + 1, sp, S => (readF sp S).bind fun r ↦ readsF k r.1 r.2

/-- `Coins.sampleM`, tracked. -/
def sampleF (sp : Sponge) (S : Option (Script Unit)) : FProg A (E × Sponge × Option (Script Unit)) :=
  (squeezeSF sp).bind fun r ↦ .ret (r.1, r.2, Script.afterSample r.1 S)

/-- `Coins.laneRoundsM`, tracked. -/
def laneRoundsF : ℕ → Sponge → Option (Script Unit) → FProg A (List E × Sponge × Option (Script Unit))
  | 0, sp, S => .ret ([], sp, S)
  | k + 1, sp, S => (sampleF sp S).bind fun a ↦ (readsF 2 a.2.1 a.2.2).bind fun b ↦
      (laneRoundsF k b.1 b.2).bind fun c ↦ .ret (a.1 :: c.1, c.2.1, c.2.2)

/-- `Coins.samplesM`, tracked. -/
def samplesF : ℕ → Sponge → Option (Script Unit) → FProg A (Sponge × Option (Script Unit))
  | 0, sp, S => .ret (sp, S)
  | k + 1, sp, S => (sampleF sp S).bind fun a ↦ samplesF k a.2.1 a.2.2

/-- `Coins.queriesM`, tracked. -/
def queriesF (depth : ℕ) : ℕ → ℕ → Sponge → FProg A (List ℕ)
  | 0, _, _ => .ret []
  | fuel + 1, remaining, sp =>
    if remaining = 0 then .ret []
    else (squeezeSF sp).bind fun r ↦
      let bits := eToNat r.1
      let k := min (192 / depth) remaining
      let chunk := (List.range k).map fun i ↦ (bits >>> (i * depth)) % 2 ^ depth
      (queriesF depth fuel (remaining - k) r.2).bind fun rest ↦ .ret (chunk ++ rest)

theorem interpWith_readF (sp : Sponge) (S : Option (Script Unit)) :
    interpWith P (readF (A := A) sp S) = Coins.readM P sp S := by
  simp [readF, Coins.readM, interpWith_bind, interpWith_absorbSF, interpWith]

theorem interpWith_readsF : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpWith P (readsF (A := A) k sp S) = Coins.readsM P k sp S
  | 0, sp, S => by simp [readsF, Coins.readsM, interpWith]
  | k + 1, sp, S => by
    simp only [readsF, Coins.readsM, interpWith_bind, interpWith_readF]
    exact bind_congr fun r ↦ interpWith_readsF k r.1 r.2

theorem interpWith_sampleF (sp : Sponge) (S : Option (Script Unit)) :
    interpWith P (sampleF (A := A) sp S) = Coins.sampleM P sp S := by
  simp [sampleF, Coins.sampleM, interpWith_bind, interpWith_squeezeSF, interpWith]

theorem interpWith_laneRoundsF : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpWith P (laneRoundsF (A := A) k sp S) = Coins.laneRoundsM P k sp S
  | 0, sp, S => by simp [laneRoundsF, Coins.laneRoundsM, interpWith]
  | k + 1, sp, S => by
    simp only [laneRoundsF, Coins.laneRoundsM, interpWith_bind, interpWith_sampleF, interpWith_readsF]
    refine bind_congr fun a ↦ bind_congr fun b ↦ ?_
    rw [interpWith_laneRoundsF k b.1 b.2]
    simp [interpWith]

theorem interpWith_samplesF : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    interpWith P (samplesF (A := A) k sp S) = Coins.samplesM P k sp S
  | 0, sp, S => by simp [samplesF, Coins.samplesM, interpWith]
  | k + 1, sp, S => by
    simp only [samplesF, Coins.samplesM, interpWith_bind, interpWith_sampleF]
    exact bind_congr fun a ↦ interpWith_samplesF k a.2.1 a.2.2

theorem interpWith_queriesF (depth : ℕ) : ∀ (fuel remaining : ℕ) (sp : Sponge),
    interpWith P (queriesF (A := A) depth fuel remaining sp) = Coins.queriesM P depth fuel remaining sp
  | 0, _, _ => by simp [queriesF, Coins.queriesM, interpWith]
  | fuel + 1, remaining, sp => by
    unfold queriesF Coins.queriesM
    split_ifs
    · simp [interpWith]
    · simp only [interpWith_bind, interpWith_squeezeSF]
      refine bind_congr fun r ↦ ?_
      rw [interpWith_queriesF depth fuel _ r.2]
      simp [interpWith]

end

end V5z.Tracked

/-- info: 'V5z.Tracked.proveClaimWith_split_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Tracked.proveClaimWith_split_lam

/-- info: 'V5z.Tracked.interpWith_queriesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Tracked.interpWith_queriesF

/-- info: 'V5z.Tracked.interpWith_laneRoundsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Tracked.interpWith_laneRoundsF
