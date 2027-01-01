module

public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import VerifierCircuit.Proof.SizesUBase
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusTableWalk

/-! # The query indices of a WHIR level at a tree height that is data

`Universal.Whir.queries` cuts each query sample into windows of each tree height of the level, selects the windows of
the class's height by the height one-hot, and copies slot 0 into each slot past the class's count. Its stock
counterpart is `sampleQueriesAfter`, the stock indices of `sampleQueries` after the first sample
(`sampleQueries_after`) in the closed form `stockIndices`: index `j` is window `j % (192 / h)` of sample
`j / (192 / h)`. `QueriesShape` holds the facts of the ladder at the class, `QueriesRead` the readings of the one-hot
and the masks at an assignment. `queriesU_eq` splits the walk into the loop over the samples (`sampleWindows`) and
the selection of the slots (`slotsOf`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (eToNat sampleQueries sampleQueriesAux)

/-- The samples of `count` queries at `depth` bits, `192 / depth` queries a sample. -/
def sampleCount (depth count : Nat) : Nat := (count + 192 / depth - 1) / (192 / depth)

/-- Index `j` of `count` at `depth` bits: window `j % (192 / depth)` of sample `j / (192 / depth)`, low bits first. -/
def stockIndices (depth count : Nat) (samples : List Nat) : List Nat :=
  (List.range count).map fun j => (samples.getD (j / (192 / depth)) 0 >>> (j % (192 / depth) * depth)) % 2 ^ depth

/-- The stock query indices after their first sample `first`. -/
def sampleQueriesAfter (depth count : Nat) (first : E) : VerifierProgram (List Nat) := do
  let rest ← VerifierProgram.sampleChallenges (sampleCount depth count - 1)
  return stockIndices depth count ((first :: rest).map eToNat)

/-- The query slots of a class with the stock indices `xs`: `xs`, then copies of its first index up to `slots`. -/
def slotIndices (slots : Nat) (xs : List Nat) : List Nat := xs ++ List.replicate (slots - xs.length) (xs.headD 0)

/-- The integers that the first `count` query slots read at `w`. -/
def readIndices (w : Word → UInt64) (count : Nat) (positions : List Val) : List Nat :=
  (positions.take count).map fun q => eToNat (eval w q)

theorem sampleCount_zero (depth : Nat) (hw : 0 < 192 / depth) : sampleCount depth 0 = 0 :=
  Nat.div_eq_of_lt (by omega)

theorem sampleCount_sub {depth r : Nat} (hw : 0 < 192 / depth) (hr : 0 < r) :
    sampleCount depth (r - min (192 / depth) r) + 1 = sampleCount depth r := by
  unfold sampleCount
  by_cases h : r ≤ 192 / depth
  · rw [Nat.min_eq_right h, Nat.sub_self, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  · rw [Nat.min_eq_left (by omega), ← Nat.add_div_right _ hw]
    congr 1
    omega

/-- The first sample gives the first `min (192 / depth) count` indices. -/
theorem stockIndices_cons {depth : Nat} (hw : 0 < 192 / depth) (count N : Nat) (rest : List Nat) :
    stockIndices depth count (N :: rest) =
      (List.range (min (192 / depth) count)).map (fun c => (N >>> (c * depth)) % 2 ^ depth) ++
        stockIndices depth (count - min (192 / depth) count) rest := by
  unfold stockIndices
  conv_lhs => rw [show count = min (192 / depth) count + (count - min (192 / depth) count) by omega]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj : j < 192 / depth := (List.mem_range.mp hj).trans_le (Nat.min_le_left _ _)
    simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  · by_cases h : count ≤ 192 / depth
    · simp [Nat.min_eq_right h]
    · refine List.map_congr_left fun j _ => ?_
      rw [Nat.min_eq_left (by omega)]
      simp only [Function.comp_apply, Nat.add_comm (192 / depth) j, Nat.add_div_right _ hw, Nat.add_mod_right,
        List.getD_cons_succ]

/-- The stock loop of the query samples in closed form: the samples first, then their windows. -/
theorem sampleQueriesAux_closed {depth : Nat} (hw : 0 < 192 / depth) :
    ∀ fuel r, sampleCount depth r ≤ fuel → sampleQueriesAux depth fuel r = (do
      let samples ← VerifierProgram.sampleChallenges (sampleCount depth r)
      return stockIndices depth r (samples.map eToNat)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by
      by_contra h
      have := sampleCount_sub hw (Nat.pos_of_ne_zero h)
      omega
    rw [sampleCount_zero depth hw]
    rfl
  | succ fuel ih =>
    intro r hr
    by_cases r0 : r = 0
    · subst r0
      rw [sampleCount_zero depth hw]
      rfl
    have sub := sampleCount_sub hw (Nat.pos_of_ne_zero r0)
    rw [← sub, VerifierProgram.sampleChallenges]
    simp only [sampleQueriesAux, r0, ↓reduceIte, program_bind_assoc]
    congr 1
    funext N
    rw [ih _ (by omega), program_bind_assoc]
    congr 1
    funext rest
    show _ = VerifierProgram.ret (stockIndices depth r (eToNat N :: rest.map eToNat))
    rw [stockIndices_cons hw]
    rfl

/-- The facts of the ladder at a level that the class has, at the class's tree height `height` and query count
`count`. The level has a query (the stock ladder has one at each level), the window fits a word and the samples hold
at least one window (`0 < height ≤ 64`, as the guard of the stock `Whir.queries`), and the largest count at the
height, the sample masks and the query masks cover the class's windows, samples and slots. -/
structure QueriesShape (level : Universal.Whir.Level) (height count : Nat) : Prop where
  positive : 0 < count
  fits : 0 < height ∧ height ≤ 64
  counts : count ≤ level.counts.getD (height - level.height.low) 0
  samples : sampleCount height count ≤ level.samples.length
  queries : count ≤ level.queries.length

/-- The readings at `w` of a level's one-hot and masks at a class: the one-hot reads the tree height `height`, the
sample masks read `[i < samples]` and the query masks `[j < count]`. -/
structure QueriesRead (w : Word → UInt64) (level : Universal.Whir.Level) (height samples count : Nat) : Prop where
  height : OneHotReads w level.height height
  samples : level.samples.map (eval w) = (List.range level.samples.length).map fun i => if i < samples then 1 else 0
  queries : level.queries.map (eval w) = (List.range level.queries.length).map fun j => if j < count then 1 else 0

/-- The cells of a level's one-hot and masks are bounded by `s`. -/
def QueriesBound (level : Universal.Whir.Level) (s : Builder) : Prop :=
  OneHotBound level.height s ∧ ListBound level.samples s ∧ ListBound level.queries s

/-- The tree heights of a level, each with the largest query count of a class at that height. -/
def heightsOf (level : Universal.Whir.Level) : List (Nat × Nat) :=
  (List.range' level.height.low level.counts.length).zip level.counts

/-- The slots `(start, stop)` of sample `i` at each tree height. -/
def slotsAt (heights : List (Nat × Nat)) (i : Nat) : List (Nat × Nat) :=
  heights.map fun (depth, count) => (min (i * (192 / depth)) count, min ((i + 1) * (192 / depth)) count)

/-- The bits of sample `i` that its windows read. -/
def stopAt (heights : List (Nat × Nat)) (i : Nat) : Nat :=
  ((heights.zip (slotsAt heights i)).map fun ((depth, _), (start, stop)) => (stop - start) * depth).max?.getD 0

/-- The prefix packs `P_t = Σ_(j < t) b_j x^j` of bits, which the windows read where the level has several tree
heights. -/
def prefixPacks (bits : List Val) : Build (Array Val) :=
  forIn bits.zipIdx #[Val.constant 0] fun (bit, j) prefixes => do
    return .yield (prefixes.push (← prefixes[j]!.add (← bit.mul (.constant (gen ^ j)))))

/-- The window of `depth` bits at `a`: packed from the bits with one tree height, `(P_(a + depth) + P_a) x^(-a)` with
several. -/
def windowAt (heights : List (Nat × Nat)) (bits : List Val) (prefixes : Array Val) (a depth : Nat) : Build Val :=
  match heights.length with
  | 1 => pack ((bits.drop a).take depth) 0
  | _ => do (← prefixes[a + depth]!.add prefixes[a]!).mul (.constant (gen ^ a)⁻¹)

/-- The windows that sample `i` adds at each tree height, as in `Universal.Whir.queries`. -/
def addWindows (heights : List (Nat × Nat)) (i : Nat) (sample : Val) (windows : List (List Val)) :
    Build (List (List Val)) := do
  let bits := (← ((← sample.limbs).toList.take ((stopAt heights i + 63) / 64)).mapM (bits · 0)).flatten
  let prefixes ← if heights.length > 1 then prefixPacks (bits.take (stopAt heights i)) else pure #[Val.constant 0]
  ((heights.zip (slotsAt heights i)).zip windows).mapM fun (((depth, _), start, stop), ws) => do
    return ws ++ (← (List.range (stop - start)).mapM fun c => windowAt heights bits prefixes (c * depth) depth)

/-- The loop of `Universal.Whir.queries` over the samples: `first` and the switched samples after it, each cut into
the windows of each tree height. -/
def sampleWindows (first : Val) (level : Universal.Whir.Level) : Walk (List (List Val)) :=
  forIn level.samples.zipIdx ((heightsOf level).map fun _ => []) fun (sel, i) windows => do
    let sample ← if i = 0 then pure first else Transcript.switched sel (.constant 0) Transcript.sample
    return .yield (← liftM (addWindows (heightsOf level) i sample windows))

/-- The slots of `Universal.Whir.queries`: the windows of the class's height, and slot 0 where the query mask is off. -/
def slotsOf (level : Universal.Whir.Level) (windows : List (List Val)) : Build (List Val) := do
  let slot := fun (j : Nat) => level.height.select (windows.map fun windows => windows.getD j (.constant 0))
  let first ← slot 0
  let rest ← (level.queries.zipIdx.drop 1).mapM fun (active, j) => do mux active (← slot j) first
  return first :: rest

theorem lift_mapM {α β : Type} (xs : List α) (f : α → Build β) :
    (liftM (xs.mapM f) : Walk (List β)) = xs.mapM (fun x => liftM (f x)) := by
  induction xs with
  | nil => simp [liftM_pure]
  | cons x xs ih => simp only [List.mapM_cons, ih, liftM_bind, liftM_pure]

theorem queriesU_eq (first : Val) (level : Universal.Whir.Level) :
    Universal.Whir.queries first level =
      sampleWindows first level >>= fun windows => liftM (slotsOf level windows) := by
  unfold Universal.Whir.queries sampleWindows
  simp only [heightsOf, slotsOf, liftM_bind, liftM_pure, lift_mapM, pure_bind]
  unfold addWindows stopAt slotsAt prefixPacks windowAt
  refine congrArg (· >>= _) (congrArg (forIn _ _) (funext fun x => funext fun windows => ?_))
  obtain ⟨sel, i⟩ := x
  generalize ((List.range' level.height.low level.counts.length).zip level.counts).length = n
  by_cases h : i = 0 <;> rcases n with _ | _ | n <;>
    simp only [h, ↓reduceIte, bind_assoc, pure_bind, liftM_bind, liftM_pure, lift_forIn, lift_mapM, Nat.lt_irrefl,
      Nat.not_lt_zero, gt_iff_lt, Nat.one_lt_succ_succ]

end VerifierCircuit.Proof
