module

public import Membership.Contract.Reduce
public import Mathlib.Tactic.IntervalCases

/-!
# The graph's transcript is the verifier's

On a contract input `d` (322 bytes, its claim's lengths `32, 40`), the verifier (`Spec.Membership.reduceWith` at
Keccak-f[1600]) reads the statement and the stream of `parseInput d` (`stmtOf`, `rootAt`, `scalarAt`, at byte
offsets) and draws `α, s` and then `t, r` from its chain (`chain0`, `draw1`, `draw2`, `draw3`: one step of two
challenges); then it is `claimsAt` at those leaves (`reduce_eq`, by unfolding). The graph's first 26 nodes compute the
same chain: a hash node's 40 bytes (`St`) are the chain's state, the seed's the first (`St_seed`: the seed's prefix,
the name and the circuit's IV, and the calldata's first 74 bytes are the label), each `hash` node's the next
(`St_hash`: the bytes it reads are the stream's bytes the verifier absorbs, `absorbed_eq`); a hash node's word is its
last 32 bytes (`W_shake`), so each `low` node holds the step's first challenge, the state's last 24 bytes (`V_low`),
and the `wide` node its second, the rate's bytes `40 .. 64` (`V_wide`); the stream's scalars are the calldata's
(`toE_calldata16`, `toE_calldata24`) and the statement's words (`toE_calldata8`). So the graph's leaves hold the
verifier's (`leafOK`).
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership Spec.Field LeanPcs.Protocol Base.Evm Program Formula

/-! ## The verifier's transcript -/

section Verifier

variable (d : Bytes)

/-- The scalar at byte `o` (`parseInput`'s `scalar`). -/
def scalarAt (o : Nat) : E := elementOfBytes ((d.drop o).take 24)

/-- The two scalars of the root at byte `o` (`parseInput`'s `root`). -/
def rootAt (o : Nat) : E × E := rootHalves ((d.drop o).take 40)

/-- The statement the input names. -/
def stmtOf : Statement := (parseInput d).1

/-- The stream the input carries. -/
def streamOf : List E :=
  [(rootAt d 74).1, (rootAt d 74).2, scalarAt d 114, (rootAt d 138).1, (rootAt d 138).2, scalarAt d 178,
    scalarAt d 202, scalarAt d 226, scalarAt d 250, scalarAt d 274, scalarAt d 298]

theorem parseInput_eq : parseInput d = (stmtOf d, streamOf d) := rfl

/-- A root's bytes as the verifier absorbs them: `halvesRoot` of its two scalars. -/
def rootBytesAt (o : Nat) : Bytes := (halvesRoot (rootAt d o)).getD []

/-- The five revealed values' bytes. -/
def valuesBytes : Bytes :=
  [scalarAt d 202, scalarAt d 226, scalarAt d 250, scalarAt d 274, scalarAt d 298].flatMap elementBytes

/-- The chain on the label. -/
def chain0 : Chain := Id.run (Chain.initWith keccakPerm (label Data.indexCommitment (stmtOf d)))

/-- `α`, after `W`'s root and answer. -/
def draw1 : E × Chain :=
  Id.run (((chain0 d).absorb (rootBytesAt d 74 ++ elementBytes (scalarAt d 114))).sampleWith keccakPerm)

/-- `s`, after `T`'s root and answer. -/
def draw2 : E × Chain :=
  Id.run (((draw1 d).2.absorb (rootBytesAt d 138 ++ elementBytes (scalarAt d 178))).sampleWith keccakPerm)

/-- `t, r`, one step after `X, C, S, next_u, next_v`. -/
def draw3 : (E × E) × Chain := Id.run (((draw2 d).2.absorb (valuesBytes d)).sampleTwoWith keccakPerm)

/-- The verifier's leaves on `d`. -/
def leafVals : Vals :=
  ⟨(stmtOf d).words, (draw1 d).1, (draw2 d).1, (draw3 d).1.1, (draw3 d).1.2, scalarAt d 202, scalarAt d 226,
    scalarAt d 250, scalarAt d 274, scalarAt d 298⟩

/-- **The verifier's reduction** on `d` is `claimsAt` at its leaves. -/
theorem reduce_eq : Id.run (reduceWith Frame.keccakPermutation Data.indexCommitment (stmtOf d) (streamOf d) 22) =
    (claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
      (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV).map fun claims ↦
        (⟨(rootAt d 74, rootAt d 138), (scalarAt d 114, scalarAt d 178), claims,
          (scalarAt d 202, scalarAt d 226, scalarAt d 250)⟩ : Reduced) := rfl

end Verifier

/-! ## The graph's transcript -/

variable {d : Bytes}

local notation "W" => Base.Evm.W Spec.Membership.Data.graph
attribute [local irreducible] Base.Evm.W

local notation "V" => Base.Evm.V Spec.Membership.Data.graph

theorem length_sample_state (c : Chain) : (Id.run (c.sampleWith keccakPerm)).2.state.length = 40 := by
  show ((rateBytes _).take 40).length = 40
  simp

theorem length_sampleTwo_state (c : Chain) : (Id.run (c.sampleTwoWith keccakPerm)).2.state.length = 40 := by
  show ((rateBytes _).take 40).length = 40
  simp

theorem chain0_pending (d : Bytes) : (chain0 d).pending = [] := rfl

/-- **A hash node's 40 bytes** (`Value.state`): a chain state. -/
def St (d : Bytes) (k : Nat) : Bytes := ((vals Data.graph d).getD k (.word 0)).state

/-- A hash node's word is its 40 bytes' last 32. -/
theorem W_shake {k : Nat} {S : Spec.Keccak.KeccakState} (h : (vals Data.graph d).getD k (.word 0) = .shake S) :
    W d k = beNat ((St d k).drop 8) := by
  rw [W_def, wordAt, h, toWord_shake, St, h]

/-- **A `hash` node is the chain's next state**: from a state node holding the chain's state, on the calldata the
chain holds pending. -/
theorem St_hash {k st fr upto : Nat} (h : nodesL[k]? = some (.hash st fr upto)) (c : Chain)
    (hst : St d st = c.state) (hpend : bytesAt d fr (upto - fr) = c.pending) :
    St d k = (Id.run (c.sampleWith keccakPerm)).2.state := by
  rw [St, vals_hash replayable d h, state_shake]
  show _ = (rateBytes _).take 40
  rw [show Base.Evm.St Data.graph d st = St d st from rfl, hst, hpend]
  rfl

/-- A `hash` node's word: its 40 bytes' last 32. -/
theorem W_hash {k st fr upto : Nat} (h : nodesL[k]? = some (.hash st fr upto)) {b : Bytes}
    (hb : St d k = b) : W d k = beNat (b.drop 8) := by
  rw [W_shake (vals_hash replayable d h), hb]

/-- **A `low` node is the chain's challenge**: the state's last 24 bytes. -/
theorem V_low {j k : Nat} (h : nodesL[j]? = some (.low k)) {st : Bytes} (hW : W d k = beNat (st.drop 8))
    (hl : st.length = 40) : V d j = elementOfBytes (st.drop 16) := by
  rw [Base.Evm.V, W_low replayable d h, hW, toE_low (by simp [hl])]
  simp only [List.drop_drop]

/-- The seed's prefix: the name and the circuit's IV (one Keccak-f[1600], evaluated by the kernel). -/
theorem seedPrefix_eq : Data.graph.seedPrefix = name ++ iv Data.indexCommitment := by
  decide +kernel

theorem take_split (d : Bytes) (a b : Nat) : d.take (a + b) = d.take a ++ (d.drop a).take b := List.take_add ..

/-- The frame's resolved claim is the input's first 74 bytes. -/
theorem resolvedClaim_bytes (hlen : d.length = 322) (h2 : d.take 2 = [32, 40]) :
    (stmtOf d).resolvedClaim.bytes = d.take 74 := by
  have l1 : ((d.drop 2).take 32).length = 32 := by simp [hlen]
  have l2 : ((d.drop 34).take 40).length = 40 := by simp [hlen]
  simp only [stmtOf, parseInput, Statement.resolvedClaim, Frame.ResolvedClaim.bytes, l1, l2]
  rw [show (74 : Nat) = 2 + (32 + 40) from rfl, take_split, h2, take_split, List.drop_drop]
  rfl

theorem St_seed (hlen : d.length = 322) (h2 : d.take 2 = [32, 40]) : St d 0 = (chain0 d).state := by
  have hn : nodesL[0]? = some .shakeSeed := rfl
  rw [St, vals_shakeSeed replayable d hn, state_shake]
  show _ = (rateBytes _).take 40
  rw [label, ← seedPrefix_eq, resolvedClaim_bytes hlen h2,
    show Data.graph.seedLen = 74 from rfl, bytesAt_eq (by omega)]
  rfl

/-! ## The leaves -/

theorem V_calldata {k o len : Nat} (h : nodesL[k]? = some (.calldata o len)) :
    V d k = toE (beNat (bytesAt d o len) % wordModulus) := by
  rw [Base.Evm.V, W_calldata replayable d h]

section Leaves

variable (hlen : d.length = 322) (h2 : d.take 2 = [32, 40])
include hlen

/-- A calldata node of 24 bytes holds the scalar there. -/
theorem V_scalar {k o : Nat} (h : nodesL[k]? = some (.calldata o 24)) (ho : o + 24 ≤ 322) :
    V d k = scalarAt d o := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata24 (by simp [hlen]; omega)]
  rfl

theorem V_rootFst {k o : Nat} (h : nodesL[k]? = some (.calldata o 16)) (ho : o + 40 ≤ 322) :
    V d k = (rootAt d o).1 := by
  show _ = (rootHalves ((d.drop o).take 40)).1
  rw [V_calldata h, bytesAt_eq (by omega),
      ← toE_calldata16 (r := (d.drop o).take 40) (by simp [hlen]; omega), List.take_take]
  rfl

theorem V_rootSnd {k o : Nat} (h : nodesL[k]? = some (.calldata (o + 16) 24)) (ho : o + 40 ≤ 322) :
    V d k = (rootAt d o).2 := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata24 (by simp [hlen]; omega)]
  simp only [rootAt, rootHalves, List.drop_take, List.drop_drop, List.take_take]
  congr 2

theorem V_word {k i : Nat} (h : nodesL[k]? = some (.calldata (34 + 8 * i) 8)) (hi : i < 5) :
    V d k = ofK ((stmtOf d).words.getD i 0) := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata8 (by simp [hlen]; omega)]
  congr 1
  have hm : (stmtOf d).msg = (d.drop 34).take 40 := rfl
  simp only [Statement.words, hm, wordsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : 8 ≤ 40 - 8 * i), List.drop_drop]

/-- A commitment's bytes as the verifier absorbs them (its root's, then its answer's) are the calldata's 64 at its
offset. -/
theorem commitment_bytes {o : Nat} (ho : o + 64 ≤ 322) :
    rootBytesAt d o ++ elementBytes (scalarAt d (o + 40)) = bytesAt d o 64 := by
  rw [rootBytesAt, rootAt, halvesRoot_rootHalves (by simp [hlen]; omega), Option.getD_some, scalarAt,
    Base.Keccak.elementBytes_elementOfBytes (by simp [hlen]; omega), bytesAt_eq (by omega),
    show (64 : Nat) = 40 + 24 from rfl, take_split]
  simp [List.drop_drop, Nat.add_comm]

/-- The revealed values' bytes are the calldata's last 120. -/
theorem values_bytes : valuesBytes d = bytesAt d 202 120 := by
  have e (o : Nat) (ho : o + 24 ≤ 322) : elementBytes (scalarAt d o) = (d.drop o).take 24 :=
    Base.Keccak.elementBytes_elementOfBytes (by simp [hlen]; omega)
  simp only [valuesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, e 202 (by omega), e 226 (by omega),
    e 250 (by omega), e 274 (by omega), e 298 (by omega)]
  rw [bytesAt_eq (by omega)]
  simp only [show (120 : Nat) = 24 + (24 + (24 + (24 + 24))) from rfl, take_split, List.drop_drop]

include h2

theorem St_11 : St d 11 = (draw1 d).2.state :=
  St_hash (st := 0) (fr := 74) (upto := 138) rfl _ (St_seed hlen h2)
    (by rw [show (138 : Nat) - 74 = 64 from rfl, ← commitment_bytes hlen (o := 74) (by omega)]; rfl)

theorem St_16 : St d 16 = (draw2 d).2.state :=
  St_hash (st := 11) (fr := 138) (upto := 202) rfl _ (St_11 hlen h2)
    (by rw [show (202 : Nat) - 138 = 64 from rfl, ← commitment_bytes hlen (o := 138) (by omega)]; rfl)

/-- The last step's node holds the chain sponge whose rate `draw3` reads. -/
theorem vals_23 : (vals Data.graph d).getD 23 (.word 0) =
    .shake (Id.run (Spec.Chain.spongeStateWith keccakPerm Spec.Chain.chainDomain
      ((draw2 d).2.state ++ valuesBytes d))) := by
  rw [vals_hash replayable d (k := 23) (s := 16) (fr := 202) (upto := 322) rfl,
    show Base.Evm.St Data.graph d 16 = St d 16 from rfl, St_16 hlen h2, values_bytes hlen]

theorem St_23 : St d 23 = (draw3 d).2.state := by
  rw [St, vals_23 hlen h2, state_shake]
  rfl

theorem V_wide : V d 25 = (draw3 d).1.2 := by
  rw [Base.Evm.V, W_wide replayable d (k := 25) (a := 23) (j := 1) rfl, vals_23 hlen h2]
  show toE (beNat (((rateBytes _).drop 40).take 24)) = _
  rw [toE_beNat (by simp)]
  rfl

/-- **The graph's leaves hold the verifier's.** -/
theorem leafOK : LeafOK d (leafVals d) where
  s := by
    intro k hk
    interval_cases k <;> exact V_word hlen (by decide +kernel) (by omega)
  α := V_low (j := 12) (k := 11) rfl (W_hash (st := 0) (fr := 74) (upto := 138) rfl (St_11 hlen h2))
    (length_sample_state _)
  sp := V_low (j := 17) (k := 16) rfl (W_hash (st := 11) (fr := 138) (upto := 202) rfl (St_16 hlen h2))
    (length_sample_state _)
  x := V_scalar hlen (o := 202) rfl (by omega)
  c := V_scalar hlen (o := 226) rfl (by omega)
  sm := V_scalar hlen (o := 250) rfl (by omega)
  nU := V_scalar hlen (o := 274) rfl (by omega)
  nV := V_scalar hlen (o := 298) rfl (by omega)
  tc := V_low (j := 24) (k := 23) rfl (W_hash (st := 16) (fr := 202) (upto := 322) rfl (St_23 hlen h2))
    (length_sampleTwo_state _)
  r := V_wide hlen h2

end Leaves

end Membership.Contract

end
