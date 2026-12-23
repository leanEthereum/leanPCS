-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). The opening is leanerVM `mumbai`'s (6175f1a0,
-- MIT OR Apache-2.0) WHIR prover run against its verifier program (`runFrom`, `traceRun`'s path), its sponge
-- (`absorb`, `squeeze`, `findNonceM`, `powStepM`) and Merkle trees (`levelsM`, `buildTreeM`).
import PlainZkTable.PrefixWhir

/-!
# The opening's coins as a computation over `π`

`coinsOf L nq p z` (`PrefixWhir.lean`) reads the coins of the honest opening off a run's final state: the path's
out-of-domain point, `λ`, the six lane challenges and level 0's query positions (`WhirView.pathCoins`), with `π` the
run's edges (`edgeF`), the table a table of the run (`runTable`) and the leaf digests the prover started on.

* **`coinsAt L nq p F t dg`**: the same expression for a function `F`, a table `t` and leaf digests `dg`
  (`coinsOf L nq p z = coinsAt L nq p (edgeF z.2.1) (runTable …) (Array.ofFn (startDigests …))`, `coinsOf_eq`).
* **`coinPrefix`**: the opening up to its query positions, in any monad, over a permutation `F`: level 0's tree
  above the leaf digests, the out-of-domain point, the claim's sponge and seed, `λ`, the six lane rounds, level 1's
  commitment, its out-of-domain samples and values, the proof of work, the query positions. Its result is the
  coins' scalars and positions (`CoinTail`); **`mkCoins`** makes the coins of them.
* **`coinsM`**: the leaf digests of the table's rows, then `coinPrefix`: the computation whose run, over the
  lazily sampled permutation, is WP-O's object.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ## The coins of a function, a table and leaf digests -/

/-- **The expression of `coinsOf`** at a function `F`, a table `t` and leaf digests `dg`. -/
def coinsAt (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n)
    (dg : Array Digest) : OpenCoins L.n 1 nq :=
  let tree := hybTree F L.n t dg
  let zo := oodPoint F L.n ⟨tree.root, 0⟩
  let com : Commitment := ⟨tree.root, tableEval t.toArray zo⟩
  let point := List.ofFn (L.point p)
  pathCoins L.n nq zo (openTrace F nonceFuel tree t.toArray com ⟨point, tableEval t.toArray point⟩)

theorem coinsOf_eq (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (z : Bool × (honestG L).FState) :
    coinsOf L nq p z = coinsAt L nq p (edgeF z.2.1) (runTable L p z.2.2.1)
      (Array.ofFn (startDigests (N := nLeaves L) z.2.2.1.1)) := rfl

/-! ## The opening up to its query positions, over a permutation -/

/-- The scalars and positions the coins are made of: `λ`, the six lane challenges, and the query positions (`none`
if the proof of work found no nonce). -/
structure CoinTail where
  lam : E
  α : List E
  qs : Option (List ℕ)

/-- **The coins** of an out-of-domain point and a tail (`pathCoins`'s reading). -/
def mkCoins (n nq : ℕ) (zo : List E) (c : CoinTail) : OpenCoins n 1 nq where
  z _ i := zo.getD i 0
  lam := c.lam
  α i := c.α.getD i 0
  Q j := ⟨((c.qs.getD []).getD j 0) % 2 ^ (n - 5), Nat.mod_lt _ (by positivity)⟩

section Monadic

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- A read of the verifier program: the script's scalar absorbed (`runFrom`'s and `traceRun`'s `.read`). -/
def readM (sp : Sponge) (S : Option (Script Unit)) : m (Sponge × Option (Script Unit)) := do
  let sp ← absorb F sp (Script.msgOf S) dsObserve
  return (sp, Script.afterSend S)

/-- `k` reads. -/
def readsM : ℕ → Sponge → Option (Script Unit) → m (Sponge × Option (Script Unit))
  | 0, sp, S => pure (sp, S)
  | k + 1, sp, S => do
    let (sp, S) ← readM F sp S
    readsM k sp S

/-- A sample: a challenge squeezed, given to the script. -/
def sampleM (sp : Sponge) (S : Option (Script Unit)) : m (E × Sponge × Option (Script Unit)) := do
  let (c, sp) ← squeeze F sp
  return (c, sp, Script.afterSample c S)

/-- The lane rounds: `k` times a sample and two reads (the round polynomial `sumcheckRoundPoly 3 _ none`). -/
def laneRoundsM : ℕ → Sponge → Option (Script Unit) → m (List E × Sponge × Option (Script Unit))
  | 0, sp, S => pure ([], sp, S)
  | k + 1, sp, S => do
    let (c, sp, S) ← sampleM F sp S
    let (sp, S) ← readsM F 2 sp S
    let (cs, sp, S) ← laneRoundsM k sp S
    return (c :: cs, sp, S)

/-- `k` samples (an out-of-domain point's coordinates). -/
def samplesM : ℕ → Sponge → Option (Script Unit) → m (Sponge × Option (Script Unit))
  | 0, sp, S => pure (sp, S)
  | k + 1, sp, S => do
    let (_, sp, S) ← sampleM F sp S
    samplesM k sp S

/-- The query positions (`sampleQueriesAux depth fuel remaining`): each sample yields up to `192 / depth`
positions of `depth` bits, low bits first. -/
def queriesM (depth : ℕ) : ℕ → ℕ → Sponge → m (List ℕ)
  | 0, _, _ => pure []
  | fuel + 1, remaining, sp =>
    if remaining = 0 then pure []
    else do
      let (c, sp) ← squeeze F sp
      let bits := eToNat c
      let k := min (192 / depth) remaining
      let chunk := (List.range k).map fun i ↦ (bits >>> (i * depth)) % 2 ^ depth
      let rest ← queriesM depth fuel (remaining - k) sp
      return chunk ++ rest

/-- **The opening up to its query positions** (`n` variables, `q0 n` positions), from level 0's leaf digests `dg`:
level 0's tree above them, the out-of-domain point and the commitment, the claim at the point `point`, the
opening's sponge and the root's halves, then the path of the verifier program: `λ`, two reads, six lane rounds,
level 1's commitment (`n − 6` levels, the script's word), `n − 6` out-of-domain samples, three reads, the proof of
work (`17` bits, `nonceFuel` nonces), the query positions (`n − 5` bits each). Returns the out-of-domain point and
the tail. -/
def coinPrefix (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) : m (List E × CoinTail) := do
  let levels ← levelsM F (n - 6 + 1) dg
  let tree : Tree := ⟨n - 6 + 1, stackWordFast n 1 t, levels.toArray⟩
  let zo ← oodPointWith F n tree.root
  let com : Commitment := ⟨tree.root, tableEval t zo⟩
  let claim : Claim := ⟨point, tableEval t point⟩
  let sp ← pcsSpongeWith F com claim
  let sp ← absorb F sp (digestScalars tree.root).1 dsObserve
  let sp ← absorb F sp (digestScalars tree.root).2 dsObserve
  let S : Option (Script Unit) := some (pcsOpeningScript n t zo com claim)
  let (lam, sp, S) ← sampleM F sp S
  let (sp, S) ← readsM F 2 sp S
  let (α, sp, S) ← laneRoundsM F 6 sp S
  let tree₁ ← buildTreeM F (n - 6) (Script.wordOf S)
  let sp ← absorb F sp (digestScalars tree₁.root).1 dsObserve
  let sp ← absorb F sp (digestScalars tree₁.root).2 dsObserve
  let S := Script.afterCommit S
  let (sp, S) ← samplesM F (n - 6) sp S
  let (sp, _) ← readsM F 3 sp S
  match ← findNonceM F Whir.queryGrindingBits sp nonceFuel with
  | none => return (zo, ⟨lam, α, none⟩)
  | some nonce => do
    let r ← powStepM F sp nonce
    let qs ← queriesM F (n - 5) (q0 n) (q0 n) r.2
    return (zo, ⟨lam, α, some qs⟩)

/-- The rows of a table's leaves (`rowOf`, as a function of the table). -/
def rowsOf {n : ℕ} (t : Table n) (i : ℕ) : List K := List.ofFn (leaf t i)

/-- **Level 0's leaf digests** of a table over `F`: Keccak-256 of each leaf's bytes. -/
def leafDigs (n : ℕ) (t : Table n) : m (Array Digest) :=
  (Array.range (2 ^ (n - 6 + 1))).mapM fun i ↦ keccak256With F ((rowsOf t i).flatMap kBytes)

/-- **The coins' computation** over `F`: the leaf digests, then the opening up to its query positions. -/
def coinsM (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) : m (OpenCoins L.n 1 nq) := do
  let dg ← leafDigs F L.n t
  let r ← coinPrefix F L.n t.toArray (List.ofFn (L.point p)) dg
  return mkCoins L.n nq r.1 r.2

end Monadic

/-! ## A permutation drawn first, the edges recorded -/

section Eager

open OracleComp OracleSpec Common MerkleHide

/-- **`π` answering, its edges recorded as the lazily sampled permutation records them**: a known input or output
is looked up, a new one answered by `π` (or `π⁻¹`) and recorded. -/
def permRec (π : Equiv.Perm KeccakState) :
    QueryImpl (permutationOracleSpec KeccakState) (StateT (PermutationEdges KeccakState) ProbComp)
  | .forward x => StateT.mk fun E ↦ match forwardLookup E x with
    | some y => pure (y, E)
    | none => pure (π x, (x, π x) :: E)
  | .inverse y => StateT.mk fun E ↦ match inverseLookup E y with
    | some x => pure (x, E)
    | none => pure (π.symm y, (π.symm y, y) :: E)

/-- **The game's oracles with `π` drawn first** (`worldImpl` with `permRec π` for the lazily sampled permutation,
no fixed edges). -/
def worldImplπ {Ω DS DQ DA : Type} {N : ℕ} (π : Equiv.Perm KeccakState) (D : DataOracle Ω DS DQ DA N) (ω : Ω) :
    QueryImpl (GSpec KeccakState DQ DA) (StateT (PermutationEdges KeccakState × DS) ProbComp)
  | .inl (.inl n) => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr q) => StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> (permRec π q).run s.1
  | .inr d => StateT.mk fun s ↦ pure ((D.step ω s.2 d).1, (s.1, (D.step ω s.2 d).2))

/-- **The flagged real run with `π` drawn first** (`TGame.flagRun` with `worldImplπ`). -/
def flagRunπ {L : Layout} (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop) (D : Fin L.dataDim → K)
    (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) (π : Equiv.Perm KeccakState) :
    ProbComp (Bool × Γ.FState) :=
  (simulateQ (worldImplπ π ((Γ.flag bad).toGame.data D p) ω) (Γ.realComp D p A ω)).run ([], (Γ.d₀, none))

end Eager

end

end V5zCore.PlainZkTable.Coins
