module

public import Membership.Contract.Reduce
public import Mathlib.Tactic.IntervalCases

/-!
# The graph's transcript is the verifier's

On a contract input `d` (346 bytes, its claim's lengths `32, 64`), the verifier (`Spec.Membership.reduceWith` at
Keccak-f[1600]) reads the statement and the stream of `parseInput d` (`stmtOf`, `rootAt`, `scalarAt`) and draws
`α, s, t, r` from its SHAKE256-320 chain (`chain0`, `draw1` … `draw4`); then it is `claimsAt` at those leaves
(`reduce_eq`, by unfolding). The graph's first 30 nodes compute the same chain: a hash node's 40 bytes (`St`) are the
chain's state, the seed's the first (`St_seed`: the seed's prefix and the calldata's first 98 bytes are the label),
each `shakeAbsorb` node's the next (`St_shakeAbsorb`); a hash node's word is its last 32 bytes (`W_shake`), so each
`low` node holds the challenge, the state's last 24 bytes (`V_low`); the scalars hashed are the calldata's words,
which are the stream's scalars (`toE_calldata16`, `toE_calldata24`) and the statement's words (`toE_calldata8`). So
the graph's leaves hold the verifier's (`leafOK`).
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership Spec.Field LeanPcs.Protocol Base.Evm Program Formula

/-! ## The verifier's transcript -/

section Verifier

variable (d : Bytes)

/-- Scalar `i` after the roots (`parseInput`'s `scalar`). -/
def scalarAt (i : Nat) : E := elementOfBytes ((d.drop (178 + 24 * i)).take 24)

/-- Root `k`'s two scalars (`parseInput`'s `root`). -/
def rootAt (k : Nat) : E × E := rootHalves ((d.drop (98 + 40 * k)).take 40)

/-- The statement the input names. -/
def stmtOf : Statement := (parseInput d).1

/-- The stream the input carries. -/
def streamOf : List E :=
  [(rootAt d 0).1, (rootAt d 0).2, scalarAt d 0, (rootAt d 1).1, (rootAt d 1).2, scalarAt d 1, scalarAt d 2,
    scalarAt d 3, scalarAt d 4, scalarAt d 5, scalarAt d 6]

theorem parseInput_eq : parseInput d = (stmtOf d, streamOf d) := rfl

/-- The chain on the label. -/
def chain0 : Chain := Id.run (Chain.initWith keccakPerm (label Data.indexCommitment (stmtOf d)))

/-- `α`, after `W`'s root and answer. -/
def draw1 : E × Chain :=
  Id.run (((chain0 d).absorbAll [(rootAt d 0).1, (rootAt d 0).2, scalarAt d 0]).sampleWith keccakPerm)

/-- `s`, after `T`'s root and answer. -/
def draw2 : E × Chain :=
  Id.run (((draw1 d).2.absorbAll [(rootAt d 1).1, (rootAt d 1).2, scalarAt d 1]).sampleWith keccakPerm)

/-- `t`, after `X, C, S, next_u, next_v`. -/
def draw3 : E × Chain :=
  Id.run (((draw2 d).2.absorbAll [scalarAt d 2, scalarAt d 3, scalarAt d 4, scalarAt d 5, scalarAt d 6]).sampleWith
    keccakPerm)

/-- `r`. -/
def draw4 : E × Chain := Id.run ((draw3 d).2.sampleWith keccakPerm)

/-- The verifier's leaves on `d`. -/
def leafVals : Vals :=
  ⟨(stmtOf d).words, (draw1 d).1, (draw2 d).1, (draw3 d).1, (draw4 d).1, scalarAt d 2, scalarAt d 3, scalarAt d 4,
    scalarAt d 5, scalarAt d 6⟩

/-- **The verifier's reduction** on `d` is `claimsAt` at its leaves. -/
theorem reduce_eq : Id.run (reduceWith Frame.keccakPermutation Data.indexCommitment (stmtOf d) (streamOf d) 22) =
    (claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
      (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV).map fun claims ↦
        (⟨(rootAt d 0, rootAt d 1), (scalarAt d 0, scalarAt d 1), claims, (scalarAt d 2, scalarAt d 3, scalarAt d 4)⟩ :
          Reduced) := rfl

end Verifier

/-! ## The graph's transcript -/

variable {d : Bytes}

local notation "W" => Base.Evm.W Spec.Membership.Data.graph
attribute [local irreducible] Base.Evm.W

local notation "V" => Base.Evm.V Spec.Membership.Data.graph

theorem absorbAll_state (c : Chain) (xs : List E) : (c.absorbAll xs).state = c.state := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem absorbAll_pending (c : Chain) (xs : List E) : (c.absorbAll xs).pending = c.pending ++ xs := by
  induction xs generalizing c with
  | nil => simp [Chain.absorbAll]
  | cons x xs ih =>
    simp only [Chain.absorbAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [Chain.absorb]

/-- The chaining function at Keccak-f[1600] is its sponge's first 40 bytes. -/
theorem chainHash_eq (data : Bytes) : Id.run (chainHashWith keccakPerm data) =
    (rateBytes (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm data))).take 40 :=
  digestBytes_shake256_320 data

theorem length_sample_state (c : Chain) : (Id.run (c.sampleWith keccakPerm)).2.state.length = 40 := by
  show (Id.run (chainHashWith keccakPerm _)).length = 40
  rw [chainHash_eq]
  simp

theorem chain0_pending (d : Bytes) : (chain0 d).pending = [] := rfl

/-- **A hash node's 40 bytes** (`Value.state`): a chain state. -/
def St (d : Bytes) (k : Nat) : Bytes := ((vals Data.graph d).getD k (.word 0)).state

/-- A SHAKE256-320 node's word is its 40 bytes' last 32. -/
theorem W_shake {k : Nat} {S : Spec.Keccak.KeccakState} (h : (vals Data.graph d).getD k (.word 0) = .shake S) :
    W d k = beNat ((St d k).drop 8) := by
  rw [W_def, wordAt, h, toWord_shake, St, h]

/-- **A `shakeAbsorb` node is the chain's next state**: from a state node holding the chain's state and scalar nodes
holding its pending scalars. -/
theorem St_shakeAbsorb {k st : Nat} {xs : List Nat} (h : nodesL[k]? = some (.shakeAbsorb st xs)) (c : Chain)
    (hst : St d st = c.state) (hxs : ∀ i ∈ xs, isWord nodesL i = true) (hpend : xs.map (V d) = c.pending) :
    St d k = (Id.run (c.sampleWith keccakPerm)).2.state := by
  rw [St, vals_shakeAbsorb replayable d h, state_shake]
  have e : (((vals Data.graph d).getD st (.word 0)).state ++ xs.flatMap fun i ↦ wordBytes (W d i)) =
      c.state ++ c.pending.flatMap fun x ↦ List.replicate 8 0 ++ elementBytes x := by
    rw [show ((vals Data.graph d).getD st (.word 0)).state = St d st from rfl, hst, ← hpend, List.flatMap_map]
    refine congrArg (c.state ++ ·) ?_
    exact List.flatMap_congr fun i hi ↦ by rw [ofE_V replayable d (hxs i hi), wordBytes_ofE]
  rw [e]
  show _ = Id.run (chainHashWith keccakPerm _)
  rw [chainHash_eq]

/-- A `shakeAbsorb` node's word: its 40 bytes' last 32. -/
theorem W_hash {k st : Nat} {xs : List Nat} (h : nodesL[k]? = some (.shakeAbsorb st xs)) {b : Bytes}
    (hb : St d k = b) : W d k = beNat (b.drop 8) := by
  rw [W_shake (vals_shakeAbsorb replayable d h), hb]

/-- **A `low` node is the chain's challenge**: the state's last 24 bytes. -/
theorem V_low {j k : Nat} (h : nodesL[j]? = some (.low k)) {st : Bytes} (hW : W d k = beNat (st.drop 8))
    (hl : st.length = 40) : V d j = elementOfBytes (st.drop 16) := by
  rw [Base.Evm.V, W_low replayable d h, hW, toE_low (by simp [hl])]
  simp only [List.drop_drop]

/-- The seed's prefix: the name, the index commitment's root and answer. -/
theorem seedPrefix_eq : Data.graph.seedPrefix =
    name ++ Spec.LeanPcs.digestBytes Data.indexCommitment.root ++ elementBytes Data.indexCommitment.oodValue := by
  decide +kernel

theorem take_split (d : Bytes) (a b : Nat) : d.take (a + b) = d.take a ++ (d.drop a).take b := List.take_add ..

/-- The frame's resolved claim is the input's first 98 bytes. -/
theorem resolvedClaim_bytes (hlen : d.length = 346) (h2 : d.take 2 = [32, 64]) :
    (stmtOf d).resolvedClaim.bytes = d.take 98 := by
  have l1 : ((d.drop 2).take 32).length = 32 := by simp [hlen]
  have l2 : ((d.drop 34).take 24 ++ (d.drop 58).take 40).length = 64 := by simp [hlen]
  simp only [stmtOf, parseInput, Statement.resolvedClaim, Statement.msg, Frame.ResolvedClaim.bytes, l1, l2]
  rw [show (98 : Nat) = 2 + (32 + (24 + 40)) from rfl, take_split, h2, take_split, take_split, List.drop_drop,
    List.drop_drop]
  rfl

theorem St_seed (hlen : d.length = 346) (h2 : d.take 2 = [32, 64]) : St d 0 = (chain0 d).state := by
  have hn : nodesL[0]? = some .shakeSeed := rfl
  rw [St, vals_shakeSeed replayable d hn, state_shake]
  show _ = Id.run (chainHashWith keccakPerm _)
  rw [chainHash_eq, label, seedPrefix_eq, resolvedClaim_bytes hlen h2,
    show Data.graph.seedLen = 98 from rfl, bytesAt_eq (by omega)]
  rfl

/-! ## The leaves -/

theorem V_calldata {k o len : Nat} (h : nodesL[k]? = some (.calldata o len)) :
    V d k = toE (beNat (bytesAt d o len) % wordModulus) := by
  rw [Base.Evm.V, W_calldata replayable d h]

section Leaves

variable (hlen : d.length = 346) (h2 : d.take 2 = [32, 64])
include hlen

/-- A calldata node at a scalar's offset holds the stream's `i`-th scalar. -/
theorem V_scalar {k i : Nat} (h : nodesL[k]? = some (.calldata (178 + 24 * i) 24)) (hi : i < 7) :
    V d k = scalarAt d i := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata24 (by simp [hlen]; omega)]
  rfl

theorem V_rootFst {k j : Nat} (h : nodesL[k]? = some (.calldata (98 + 40 * j) 16)) (hj : j < 2) :
    V d k = (rootAt d j).1 := by
  show _ = (rootHalves ((d.drop (98 + 40 * j)).take 40)).1
  rw [V_calldata h, bytesAt_eq (by omega),
      ← toE_calldata16 (r := (d.drop (98 + 40 * j)).take 40) (by simp [hlen]; omega),
    List.take_take]
  rfl

theorem V_rootSnd {k j : Nat} (h : nodesL[k]? = some (.calldata (98 + 40 * j + 16) 24)) (hj : j < 2) :
    V d k = (rootAt d j).2 := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata24 (by simp [hlen]; omega)]
  simp only [rootAt, rootHalves, List.drop_take, List.drop_drop, List.take_take]
  congr 2

theorem V_word {k i : Nat} (h : nodesL[k]? = some (.calldata (34 + 8 * i) 8)) (hi : i < 8) :
    V d k = ofK ((stmtOf d).words.getD i 0) := by
  rw [V_calldata h, bytesAt_eq (by omega), toE_calldata8 (by simp [hlen]; omega)]
  congr 1
  have hm : (stmtOf d).msg = (d.drop 34).take 64 := by
    simp only [stmtOf, parseInput, Statement.msg]
    rw [show (64 : Nat) = 24 + 40 from rfl, take_split, List.drop_drop]
  simp only [Statement.words, hm, wordsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : 8 ≤ 64 - 8 * i), List.drop_drop]

include h2

theorem St_14 : St d 14 = (draw1 d).2.state := by
  have hc := absorbAll_state (chain0 d) [(rootAt d 0).1, (rootAt d 0).2, scalarAt d 0]
  refine St_shakeAbsorb (st := 0) (xs := [11, 12, 13]) rfl
    ((chain0 d).absorbAll [(rootAt d 0).1, (rootAt d 0).2, scalarAt d 0]) (by rw [hc]; exact St_seed hlen h2)
    (by decide +kernel) ?_
  rw [absorbAll_pending, chain0_pending]
  simp only [List.map_cons, List.map_nil, List.nil_append]
  rw [V_rootFst hlen (j := 0) rfl (by omega), V_rootSnd hlen (j := 0) rfl (by omega),
    V_scalar hlen (i := 0) rfl (by omega)]

theorem St_19 : St d 19 = (draw2 d).2.state := by
  have hc := absorbAll_state (draw1 d).2 [(rootAt d 1).1, (rootAt d 1).2, scalarAt d 1]
  refine St_shakeAbsorb (st := 14) (xs := [16, 17, 18]) rfl
    ((draw1 d).2.absorbAll [(rootAt d 1).1, (rootAt d 1).2, scalarAt d 1]) (by rw [hc]; exact St_14 hlen h2)
    (by decide +kernel) ?_
  rw [absorbAll_pending, show (draw1 d).2.pending = [] from rfl]
  simp only [List.map_cons, List.map_nil, List.nil_append]
  rw [V_rootFst hlen (j := 1) rfl (by omega), V_rootSnd hlen (j := 1) rfl (by omega),
    V_scalar hlen (i := 1) rfl (by omega)]

theorem St_26 : St d 26 = (draw3 d).2.state := by
  have hc := absorbAll_state (draw2 d).2 [scalarAt d 2, scalarAt d 3, scalarAt d 4, scalarAt d 5, scalarAt d 6]
  refine St_shakeAbsorb (st := 19) (xs := [21, 22, 23, 24, 25]) rfl
    ((draw2 d).2.absorbAll [scalarAt d 2, scalarAt d 3, scalarAt d 4, scalarAt d 5, scalarAt d 6])
    (by rw [hc]; exact St_19 hlen h2) (by decide +kernel) ?_
  rw [absorbAll_pending, show (draw2 d).2.pending = [] from rfl]
  simp only [List.map_cons, List.map_nil, List.nil_append]
  rw [V_scalar hlen (i := 2) rfl (by omega), V_scalar hlen (i := 3) rfl (by omega),
    V_scalar hlen (i := 4) rfl (by omega), V_scalar hlen (i := 5) rfl (by omega),
    V_scalar hlen (i := 6) rfl (by omega)]

theorem St_28 : St d 28 = (draw4 d).2.state :=
  St_shakeAbsorb (st := 26) (xs := []) rfl (draw3 d).2 (St_26 hlen h2) (by decide) rfl

/-- **The graph's leaves hold the verifier's.** -/
theorem leafOK : LeafOK d (leafVals d) where
  s := by
    intro k hk
    interval_cases k <;> exact V_word hlen (by decide +kernel) (by omega)
  α := V_low (j := 15) (k := 14) rfl (W_hash (st := 0) (xs := [11, 12, 13]) rfl (St_14 hlen h2))
    (length_sample_state _)
  sp := V_low (j := 20) (k := 19) rfl (W_hash (st := 14) (xs := [16, 17, 18]) rfl (St_19 hlen h2))
    (length_sample_state _)
  x := V_scalar hlen (i := 2) rfl (by omega)
  c := V_scalar hlen (i := 3) rfl (by omega)
  sm := V_scalar hlen (i := 4) rfl (by omega)
  nU := V_scalar hlen (i := 5) rfl (by omega)
  nV := V_scalar hlen (i := 6) rfl (by omega)
  tc := V_low (j := 27) (k := 26) rfl (W_hash (st := 19) (xs := [21, 22, 23, 24, 25]) rfl (St_26 hlen h2))
    (length_sample_state _)
  r := V_low (j := 29) (k := 28) rfl (W_hash (st := 26) (xs := []) rfl (St_28 hlen h2)) (length_sample_state _)

end Leaves

end Membership.Contract

end
