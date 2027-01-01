-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.BridgeKeccak

open LeanPCS

@[expose] public section

/-!
# The membershipT rows: the two builders make the same rows

`sim_membershipBuilder`: from every builder, the statement's `membershipBuilder` and `ChiCircuit`'s
`membershipBuild` make the same rows and inputs and return the same wires of the message
(read by `srcTr`).
-/

namespace Membership.F0.ChiBridge

/-! ## The statement's builder, its loops named -/

namespace Q

open Spec.Membership Spec.Membership.Build

/-- One bit of a level's swap. -/
def swapStep (node sibling : List Src) (keep : Src) (i : ℕ) (lr : Array Src × Array Src) :
    BuildM (ForInStep (Array Src × Array Src)) := do
  let differ ← xor (node.getD i .zero) (sibling.getD i .zero)
  let l ← chi (node.getD i .zero) keep differ
  let r ← xor l differ
  pure (ForInStep.yield (lr.1.push l, lr.2.push r))

/-- One level of the path. -/
def levelStep (node : List Src) : BuildM (ForInStep (List Src)) := do
  let sibling ← (List.range 320).mapM fun _ => input
  let direction ← input
  let keep ← not direction
  let lr ← forIn [:320] ((#[] : Array Src), (#[] : Array Src)) fun i lr => swapStep node sibling keep i lr
  let node ← shake (tagBlock nodeTag ++ lr.1.toList ++ lr.2.toList) 40
  pure (ForInStep.yield node)

/-- The membershipT rows. -/
def membershipBuilder : BuildM (List Src) := do
  let x ← (List.range 256).mapM fun _ => input
  let xh ← shake (tagBlock xTag ++ x) xhBytes
  let root ← forIn [:depth] (xh.take 320) fun _ node => levelStep node
  shake (tagBlock msgTag ++ xh.drop 320 ++ root) 40

end Q

theorem membershipBuilder_eq : Spec.Membership.membershipBuilder = Q.membershipBuilder := by
  simp only [Spec.Membership.membershipBuilder, Q.membershipBuilder, Q.levelStep, Q.swapStep]

/-! ## Wires -/

/-- `getD` of the translated sources is `srcTr` of `getD` of the sources. -/
theorem getD_toArray_map (l : List Spec.Membership.Src) (k : ℕ) :
    (l.map srcTr).toArray.getD k .zero = srcTr (l.getD k .zero) := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases l[k]? <;> rfl

/-- The low bit of `b >>> k` is set iff bit `k` of `b` is. -/
theorem u8_bit (b : UInt8) (k : ℕ) (hk : k < 8) :
    (b >>> k.toUInt8 &&& 1 = 1) ↔ b.toNat.testBit k = true := by
  rw [← UInt8.toNat_inj, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have hk' : k.toUInt8.toNat % 8 = k := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  rw [hk', UInt8.toNat_one, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (b.toNat >>> k) with h | h <;> simp [h]

theorem tagBlock_map (tag : List UInt8) :
    ((Spec.Membership.tagBlock tag).map srcTr).toArray = ChiCircuit.tagBlock tag := by
  unfold Spec.Membership.tagBlock ChiCircuit.tagBlock
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp]
  generalize (Spec.Frame.tag32 tag).getD (i / 8) 0 = byte
  by_cases h : byte.toNat.testBit (i % 8) = true
  · rw [ite_eq_left ((u8_bit byte (i % 8) (Nat.mod_lt _ (by norm_num))).mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun h' => h ((u8_bit byte (i % 8) (Nat.mod_lt _ (by norm_num))).mp h')),
      ite_eq_right h]; rfl

theorem depth_eq : Spec.Membership.depth = PcsCircuit.depth := rfl

/-! ## A level, the membershipT rows -/

theorem sim_levelStep (node : List Spec.Membership.Src) :
    SimR (Q.levelStep node) (ChiCircuit.level (node.map srcTr).toArray)
      (fun st t => ∃ s', st = .yield s' ∧ t = (s'.map srcTr).toArray) := by
  unfold Q.levelStep ChiCircuit.level
  simp only [ChiCircuit.Builder.freeBits, bind_assoc, pure_bind]
  refine (simS_mapM (List.range 320) _ _ fun _ _ => sim_input).bind fun sib sib' hsib => ?_
  subst hsib
  refine sim_input.bind fun d d' hd => ?_
  subst hd
  refine (sim_not d).bind fun keep keep' hk => ?_
  subst hk
  rw [forIn_range]
  refine (sim_forIn (List.range 320) _ _
    (fun lrs (lr : Array Spec.Membership.Src × Array Spec.Membership.Src) =>
      lr.1.toList.map srcTr = lrs.map Prod.fst ∧ lr.2.toList.map srcTr = lrs.map Prod.snd)
    [] (#[], #[]) ⟨rfl, rfl⟩ fun i hi acc lr _ hlr => ?_).bind fun lr lrs h => ?_
  · simp only [List.getElem_range]
    unfold Q.swapStep
    rw [getD_toArray_map, getD_toArray_map]
    refine (sim_xor _ _).bind fun df df' hdf => ?_
    subst hdf
    refine (sim_chi _ _ _).bind fun l l' hl => ?_
    subst hl
    refine (sim_xor _ _).bind fun r r' hr => ?_
    subst hr
    exact Sim.pure ⟨_, rfl, by simp [hlr.1], by simp [hlr.2]⟩
  · simp only [List.nil_append] at h
    have hm : ((Spec.Membership.tagBlock Spec.Membership.nodeTag ++ lr.1.toList ++ lr.2.toList).map
        srcTr).toArray = ChiCircuit.tagBlock Spec.Membership.nodeTag ++ (lrs.map Prod.fst).toArray ++
          (lrs.map Prod.snd).toArray := by
      rw [List.map_append, List.map_append, h.1.1, h.1.2, ← tagBlock_map, ← List.append_toArray,
        ← List.append_toArray]
    rw [← hm]
    exact (sim_shake _ _).bind_left fun o o' ho => Sim.pure ⟨o, rfl, ho⟩

/-- **The membershipT rows**: the same rows and inputs, the same wires of the message. -/
theorem sim_membershipBuilder :
    SimR Spec.Membership.membershipBuilder ChiCircuit.membershipBuild
      (fun r r' => r' = (r.map srcTr).toArray) := by
  rw [membershipBuilder_eq]
  unfold Q.membershipBuilder ChiCircuit.membershipBuild
  simp only [ChiCircuit.Builder.freeBits, bind_assoc, pure_bind]
  refine (simS_mapM (List.range 256) _ _ fun _ _ => sim_input).bind fun x x' hx => ?_
  subst hx
  have hx : ((Spec.Membership.tagBlock Spec.Membership.xTag ++ x).map srcTr).toArray =
      ChiCircuit.tagBlock Spec.Membership.xTag ++ (x.map srcTr).toArray := by
    rw [List.map_append, ← tagBlock_map, ← List.append_toArray]
  rw [← hx]
  refine (sim_shake _ _).bind fun xh xh' hxh => ?_
  subst hxh
  have hleaf : ((xh.map srcTr).toArray.toList.take 320).toArray = ((xh.take 320).map srcTr).toArray := by
    rw [List.toList_toArray, List.map_take]
  rw [forIn_range, ← depth_eq, hleaf]
  refine (sim_forIn_foldlM (List.range Spec.Membership.depth) _ _
    (fun s t => t = (s.map srcTr).toArray) (xh.take 320) _ rfl fun _ _ s t hst => by
      subst hst
      exact sim_levelStep s).bind fun root root' hr => ?_
  subst hr
  have hm : ((Spec.Membership.tagBlock Spec.Membership.msgTag ++ xh.drop 320 ++ root).map srcTr).toArray =
      ChiCircuit.tagBlock Spec.Membership.msgTag ++ ((xh.map srcTr).toArray.toList.drop 320).toArray ++
        (root.map srcTr).toArray := by
    rw [List.toList_toArray, ← List.map_drop, List.map_append, List.map_append, ← tagBlock_map, ← List.append_toArray,
      ← List.append_toArray]
  rw [← hm]
  exact sim_shake _ _

end Membership.F0.ChiBridge

end
