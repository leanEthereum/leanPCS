module

public import VerifierCircuit.Proof.WhirLevelUBack
public import VerifierCircuit.Proof.WhirRun

/-! # The state of the level loop against the stock opening of a class

`FoldShapeBound` holds the bounds of the circuit's `FoldState`. Before the last level of the class `c`, the state reads
as the stock state of `c` (`LevelMatchU`), and the sums of the last level's residual, values and coordinates read zero.
From the last level of `c` on, the state reads as what the stock's last level reads up to its openings
(`LastMatchU`): the folds of `c` then zeros, the residual zero padded, and for each query of the class its value and
the first coordinates of its point. The glued claims match by their values at the terminal point (`GluedReadsU`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The bounds of the state of the level loop, with `logN` the stack log of the top config, `rounds` the final rounds
and `slots` the query slots of the last levels. -/
structure FoldShapeBound (logN rounds slots : Nat) (st : FoldState) (b : Builder) : Prop where
  claim : ValBound st.claim b
  root : Bounded st.root b
  folds : ListBound st.folds b
  glued : ∀ g ∈ st.glued, ValBound g.lam b ∧ ListBound g.ood b ∧ (∀ c ∈ g.what, ListBound c b) ∧
    ListBound g.weights b ∧ g.start + g.ood.length = logN
  residual : ListBound st.residual b ∧ st.residual.length = 2 ^ rounds
  values : ListBound st.values b ∧ st.values.length = slots
  normalized : (∀ cs ∈ st.normalized, ListBound cs b ∧ cs.length = rounds) ∧ st.normalized.length = slots

theorem FoldShapeBound.grow {logN rounds slots : Nat} {st : FoldState} {s t : Builder}
    (h : FoldShapeBound logN rounds slots st s)
      (st' : s.values.size ≤ t.values.size) : FoldShapeBound logN rounds slots st t :=
  ⟨valBound_grow h.claim st', fun i hi => Nat.lt_of_lt_of_le (h.root i hi) st', listBound_grow h.folds st',
    fun g hg => let ⟨a, b, c, d, e⟩ := h.glued g hg
      ⟨valBound_grow a st', listBound_grow b st', fun x hx => listBound_grow (c x hx) st', listBound_grow d st', e⟩,
    ⟨listBound_grow h.residual.1 st', h.residual.2⟩, ⟨listBound_grow h.values.1 st', h.values.2⟩,
    ⟨fun cs hcs => ⟨listBound_grow (h.normalized.1 cs hcs).1 st', (h.normalized.1 cs hcs).2⟩, h.normalized.2⟩⟩

/-- The glued claims `gs` of the circuit read as the stock glued claims `cs`: at each point that reads as a point of
`logN` coordinates followed by zeros, the sum of their values reads as the stock sum. -/
def GluedReadsU (w : Word → UInt64) (logN : Nat) (gs : List Whir.Glued) (cs : List GluedClaim) : Prop :=
  ∀ point y, PointReads w point y → y.length = logN →
    Reads w (gs.foldlM (fun acc g => do acc.add (← g.atPoint point)) (.constant 0))
      (fun v => eval w v = (cs.map fun g => g.scalar * g.weightAt (y.drop g.foldStart)).sum)

/-- The state before level `k < c.folds.length` reads as the stock state `ss` and the roots `roots` of the class `c`
with level-0 rows of `lanes` words. -/
structure LevelMatchU (w : Word → UInt64) (c : Config) (lanes k : Nat) (st : FoldState) (ss : WhirState)
    (roots : Roots) : Prop where
  claim : ss.claim = eval w st.claim
  alphas : ss.alphas = st.folds.map (eval w)
  glued : GluedReadsU w c.logN st.glued ss.glued
  count : roots.length = k + 1
  root : roots[k]? = some (((st.root.map w), (classHeight c k), (classRow c lanes k)))
  residual : ∀ x ∈ st.residual, eval w x = 0
  values : ∀ x ∈ st.values, eval w x = 0
  normalized : ∀ cs ∈ st.normalized, ∀ x ∈ cs, eval w x = 0

/-- The state after the last level of the class `c` reads as `last`, what the stock's last level reads up to its
openings: the claim, the folds of `c` then zeros, the glued claims, the residual zero padded, and for each query its
folded row as a value and the first coordinates of its point. -/
structure LastMatchU (w : Word → UInt64) (c : Config) (st : FoldState) (last : LastRead) : Prop where
  claim : last.state.claim = eval w st.claim
  length : c.folds.sum ≤ st.folds.length
  alphas : last.state.alphas = (st.folds.take c.folds.sum).map (eval w)
  zeros : ∀ x ∈ st.folds.drop c.folds.sum, eval w x = 0
  glued : GluedReadsU w c.logN st.glued last.state.glued
  folded : last.folded.length = 2 ^ (c.logN - c.folds.sum)
  residual : ∃ k, st.residual.map (eval w) = last.folded ++ List.replicate k 0
  words : last.words.length = last.queries.length
  queries : ∀ (j q : Nat) (row : List K), last.queries[j]? = some q → last.words[j]? = some row →
    ∃ (v : Val) (cs : List Val), st.values[j]? = some v ∧ st.normalized[j]? = some cs ∧
    eval w v = foldRow (lanesOf (c.folds.length - 1) c.folds[c.folds.length - 1]! row) last.alphas ∧
    ∃ (n : Nat) (extra : List K), c.logN - c.folds.sum ≤ n ∧
      cs.map (eval w) = ((subspaceAt n (K.ofBits q)).take (c.logN - c.folds.sum) ++ extra).map ofK
/-- The query slots of the levels that can be the last, the count of values and coordinates of the state. -/
def ladderSlots (ladder : Ladder) : Nat :=
  ((ladder.levels.filter (·.last ≠ .constant 0)).map (·.queries.length)).max?.getD 0

/-- The records of the pool are bounded and the pool has no unit. -/
def PoolBoundU (pool : Universal.Merkle.Pool) (b : Builder) : Prop :=
  (∀ g ∈ pool.gives, PackedBound g b) ∧ (∀ g ∈ pool.takes, PackedBound g b) ∧ pool.units = #[]

/-- The stock run of level `k` of the class `c` from `t` to `u`, with `back` the bytes that open its tree: a step to
the next level before the last level, the last level up to its openings, and no read after the last level. -/
structure LevelRuns (w : Word → UInt64) (c : Config) (lanes k : Nat) (st st' : FoldState) (t u : Transcript)
    (back : Bytes) : Prop where
  step : k + 1 < c.folds.length → ∀ l next ss roots, c.levels[k]? = some l → c.levels[k + 1]? = some next →
    LevelMatchU w c lanes k st ss roots → ∃ ss' added,
      BackRunU w t u roots added back (stockStep c.logN k l next ss) ss' ∧
      LevelMatchU w c lanes (k + 1) st' ss' (roots ++ added)
  last : k + 1 = c.folds.length → ∀ l ss roots, c.levels[k]? = some l → LevelMatchU w c lanes k st ss roots →
    ∃ last, BackRunU w t u roots [] back (stockLastHead c.logN k l ss) last ∧ LastMatchU w c st' last
  after : c.folds.length ≤ k → ∀ last, LastMatchU w c st last →
    (∀ roots, BackRunU w t u roots [] [] (Pure.pure ()) ()) ∧ LastMatchU w c st' last

end VerifierCircuit.Proof
