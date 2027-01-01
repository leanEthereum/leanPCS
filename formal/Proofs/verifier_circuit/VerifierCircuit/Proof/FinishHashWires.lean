module

public import VerifierCircuit.Proof.FinishHashBlocks
public import VerifierCircuit.Proof.FinishArithmeticReady
public import Spec.VerifierCircuit.Merkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem map_facts {α β : Type} {f : α → Build β} (P : α → β → Prop)
    (point : ∀ a {s t b}, (f a).run s = some (b,t) → P a b) (xs : List α) {s t : Builder} {ys : List β}
    (done : (xs.mapM f).run s = some (ys,t)) : List.Forall₂ P xs ys := by
  induction xs generalizing s ys with
  | nil => cases done; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    change (((f x).run s).bind _) = _ at done
    obtain ⟨⟨v,q⟩,r,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨vs,u⟩,read,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq; exact .cons (point x r) (ih read)

private def paddedLane (ws : List Word) (j : Fin 17) : Build Word := do
  if let some w := ws[j.val]? then return w
  let pad : Nat := (if j.val = ws.length then 1 else 0) + (if j.val = 16 then 2 ^ 63 else 0)
  Word.constant pad.toUInt64

private theorem block_prefix (ws : List Word) {s t : Builder} {input : Vector Word 17}
    (run : ((Vector.finRange 17).mapM (paddedLane ws)).run s = some (input,t)) (k : Fin 17)
    {w : Word} (atWord : ws[k.val]? = some w) : input[k] = w := by
  let P (j : Fin 17) (v : Word) := ∀ d, ws[j.val]? = some d → v = d
  have point (j : Fin 17) {s t : Builder} {v : Word} (h : ((paddedLane ws j).run s) = some (v,t)) : P j v := by
    intro d hd; simp [paddedLane,hd] at h; exact h.1.symm
  have eq : Array.toList <$> (Vector.toArray <$> (Vector.finRange 17).mapM (paddedLane ws)) =
      (Vector.finRange 17).toList.mapM (paddedLane ws) := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have rel := map_facts P point (Vector.finRange 17).toList (s := s) (t := t) (ys := input.toList)
    (by rw [← eq]; simp only [StateT.run_map,run]; rfl)
  have h := (List.forall₂_iff_get.mp rel).2 k.val (by simp) (by simp)
  simpa [P] using h w (by simpa using atWord)

private def rowLanes (input : Vector Word 17) : Lanes := Vector.ofFn fun j => if h : j.val < 17 then input[j.val] else 0

private def hashBlock (ws : List Word) : Build Digest := do
  let input ← (Vector.finRange 17).mapM (paddedLane ws)
  let full ← keccak_f (rowLanes input)
  return #v[full[0],full[1],full[2],full[3]]

private theorem hash_one_block (ws : List Word) (small : ws.length < 17) : Merkle.hash ws = hashBlock ws := by
  simp only [Merkle.hash,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Nat.div_eq_of_lt small,List.range'_succ,List.range'_zero,
    List.forIn_cons,List.forIn_nil,Nat.mul_zero,List.drop_zero,List.take_of_length_le (by omega : ws.length ≤ 17),
    Option.isNone_none,ite_true,bind_assoc,pure_bind]
  rfl

/-- Every word of a short Merkle row or digest pair survives the permutation call, including folded calls. -/
theorem merkle_short_hash_covered {ws : List Word} (small : ws.length < 17) {s t : Builder} {d : Digest}
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ i ∈ ws ++ d.toList, CoveredWord t i := by
  rw [hash_one_block ws small] at run
  simp only [hashBlock,StateT.run_bind] at run
  obtain ⟨⟨input,b⟩,block,next⟩ := Option.bind_eq_some_iff.mp run
  let lanes := rowLanes input
  obtain ⟨⟨full,u⟩,perm,done⟩ := Option.bind_eq_some_iff.mp next
  change some (#v[full[0],full[1],full[2],full[3]],u) = some (d,t) at done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  intro i hi
  apply keccak_covered (s := b) (a := lanes) (b := full) perm i
  rcases List.mem_append.mp hi with word | out
  · obtain ⟨k,atWord⟩ := List.mem_iff_getElem?.mp word
    have bound := (List.getElem?_eq_some_iff.mp atWord).1
    let pos : Fin 17 := ⟨k,Nat.lt_trans bound small⟩
    let j : Fin 25 := ⟨k,Nat.lt_trans pos.2 (by decide : 17 < 25)⟩
    have val := block_prefix ws (s := s) (t := b) block pos atWord
    have atLane : lanes[j] = i := by simpa [lanes,rowLanes,j,pos,pos.2] using val
    apply List.mem_append_left
    exact atLane ▸ (show lanes[j] ∈ lanes.toList by simp)
  · apply List.mem_append_right
    change i ∈ [full[0],full[1],full[2],full[3]] at out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl | rfl <;> simp

attribute [local instance] growthInvariant

private def hashResult (st : Option Lanes) : Build Digest := do
  let some full := st | failure
  return #v[full[0],full[1],full[2],full[3]]

private def hashRound (ws : List Word) (i : Nat) (state : Option Lanes) : Build (ForInStep (Option Lanes)) := do
  let block := (ws.drop (17*i)).take 17
  let input ← (Vector.finRange 17).mapM (paddedLane block)
  let mut lanes := state.getD (Vector.replicate 25 0)
  if state.isNone then
    lanes := rowLanes input
  else
    for group in [:6] do
      let start := 3*group
      let grab (xs : List Word) := Val.fromLimbs (Vector.ofFn fun j => xs.getD (start+j.val) 0)
      if ((input.toList.drop start).take 3).any (· != 0) then
        let sum ← (← (grab (lanes.toList.take 17)).add (grab input.toList)).limbs
        for j in [:min 3 (17-start)] do lanes := lanes.set! (start+j) sum[j]!
  return .yield (some (← keccak_f lanes))

private theorem by_round (ws : List Word) : Merkle.hash ws =
    (forIn (List.range' 0 (ws.length/17+1)) none (hashRound ws) >>= hashResult) := by
  simp only [Merkle.hash,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one]
  congr 1
  congr 1
  funext i st
  unfold hashRound
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rfl

private theorem round_growth (ws : List Word) (i : Nat) (state : Option Lanes) : PortsKept (hashRound ws i state) := by
  unfold hashRound
  apply PortActions.bind
  · apply keepPorts_vec; intro j; unfold paddedLane; split <;> repeat port_step
  · intro input; cases state <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false,
      Std.Legacy.Range.forIn_eq_forIn_range']
    all_goals repeat port_step

private theorem lane_mem (v : Vector Word 17) (p : Fin 17) : v[p] ∈ (rowLanes v).toList := by
  let j : Fin 25 := ⟨p.val,p.isLt.trans (by decide : 17 < 25)⟩
  have atLane : (rowLanes v)[j.val]'j.isLt = v[p] := by
    simp [rowLanes,j,p.isLt]
  exact atLane ▸ (show (rowLanes v)[j.val]'j.isLt ∈ (rowLanes v).toList by simp)

private theorem first_lanes (ws : List Word) {input : Vector Word 17} {s b q : Builder} {full : Lanes}
    (block : ((Vector.finRange 17).mapM (paddedLane (ws.take 17))).run s = some (input,b))
    (perm : (keccak_f (rowLanes input)).run b = some (full,q)) :
    ∀ i ∈ ws.take 17, CoveredWord q i := by
  intro i hi
  obtain ⟨k,atWord⟩ := List.mem_iff_getElem?.mp hi
  have bound := (List.getElem?_eq_some_iff.mp atWord).1
  let pos : Fin 17 := ⟨k,bound.trans_le (by simp)⟩
  have val := block_prefix (ws.take 17) (s := s) (t := b) block pos atWord
  apply keccak_covered (a := rowLanes input) perm i
  apply List.mem_append_left
  exact val ▸ lane_mem input pos

/-- Every word in the first absorption block of an arbitrary-length row reaches a permutation or a pin. -/
theorem merkle_hash_prefix_covered (ws : List Word) {s t : Builder} {d : Digest}
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ i ∈ ws.take 17, CoveredWord t i := by
  rw [by_round,List.range'_succ,List.forIn_cons,bind_assoc] at run
  change ((hashRound ws 0 none).run s).bind _ = _ at run
  obtain ⟨⟨first,e⟩,firstRun,rest⟩ := Option.bind_eq_some_iff.mp run
  simp only [hashRound,Nat.mul_zero,List.drop_zero,Option.isNone_none,ite_true,StateT.run_bind] at firstRun
  obtain ⟨⟨input,b⟩,block,next⟩ := Option.bind_eq_some_iff.mp firstRun
  obtain ⟨⟨full,q⟩,perm,done⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  change ((forIn _ (some full) (hashRound ws) >>= hashResult).run q) = _ at rest
  have keep : PortsKept (m := Build) (forIn (List.range' (0+1) (ws.length/17) 1) (some full) (hashRound ws) >>=
      hashResult) := by
    apply PortActions.bind (keepPorts_for _ _ (round_growth ws))
    intro last; cases last <;> first | exact keepPorts_buildFailure | apply PortActions.pure
  have after := (show KeepsPorts _ from keep).eq rest
  exact fun i hi => after.covered (first_lanes ws block perm i hi)

private def EmitsCovered {α : Type} (f : Build α) (P : α → Builder → Prop) :=
  ∀ {s b x}, f.run s = some (x,b) → P x b

private theorem skipBuild {α β : Type} {f : Build α} {g : α → Build β} {P : β → Builder → Prop}
    (rest : ∀ a, EmitsCovered (g a) P) : EmitsCovered (f >>= g) P := by
  intro s b x run; change (f.run s).bind _ = _ at run
  obtain ⟨⟨a,q⟩,_,tail⟩ := Option.bind_eq_some_iff.mp run
  exact rest a tail

private def HasState (st : Option Lanes) (b : Builder) := ∃ full, st = some full ∧ ∀ j ∈ full.toList, CoveredWord b j

private theorem emittedRound (ws : List Word) (i : Nat) (st : Option Lanes) :
    EmitsCovered (hashRound ws i st)
    (fun step b => ∃ full, step = .yield (some full) ∧ ∀ j ∈ full.toList, CoveredWord b j) := by
  have finish (v : Lanes) : EmitsCovered (do return .yield (some (← keccak_f v)) : Build (ForInStep (Option Lanes)))
      (fun step b => ∃ full, step = .yield (some full) ∧ ∀ j ∈ full.toList, CoveredWord b j) := by
    intro s b r run
    change ((keccak_f v).run s).bind _ = _ at run
    obtain ⟨⟨lanes,e⟩,call,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    exact ⟨lanes,rfl,fun j h => keccak_covered call j (List.mem_append_right _ h)⟩
  unfold hashRound
  apply skipBuild; intro input
  cases st with
  | none => exact finish _
  | some full => apply skipBuild; intro out; exact finish _

private theorem hashTailState (ws : List Word) (ks : List Nat) {s t : Builder} {st last : Option Lanes}
    (start : HasState st s) (run : (forIn ks st (hashRound ws)).run s = some (last,t)) : HasState last t := by
  induction ks generalizing s st with
  | nil => cases run; exact start
  | cons k ks ih =>
    rw [List.forIn_cons] at run
    change ((hashRound ws k st).run s).bind _ = _ at run
    obtain ⟨⟨step,q⟩,call,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨full,rfl,h⟩ := emittedRound ws k st call
    exact ih ⟨full,rfl,h⟩ tail

private theorem mixed_round (ws : List Word) (idx : Nat) (prior : Lanes) : hashRound ws idx (some prior) =
    (do let input ← (Vector.finRange 17).mapM (paddedLane ((ws.drop (17*idx)).take 17))
        let mixed ← (List.range 6).foldlM (MerkleBlock.mix input) prior
        return .yield (some (← keccak_f mixed))) := by
  unfold hashRound
  apply congrArg (Bind.bind ((Vector.finRange 17).mapM (paddedLane ((ws.drop (17*idx)).take 17))))
  funext input
  simp only [Option.isNone_some,Bool.false_eq_true,ite_false,Option.getD_some,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [← forIn_fold]
  congr 1
  congr 1
  funext g a
  by_cases active : ((input.toList.drop (3*g)).take 3).any (· != 0) = true
  · simp [MerkleBlock.mix,MerkleBlock.grab,MerkleBlock.write,active,List.range_eq_range',List.forIn_pure_yield_eq_foldl]
  · simp [MerkleBlock.mix,active]

private theorem mixed_reads (ws : List Word) (idx : Nat) (prior : Lanes) {s b : Builder} {step}
    (hs : ForestReady s) (old : ∀ j ∈ prior.toList, CoveredWord s j)
    (run : (hashRound ws idx (some prior)).run s = some (step,b)) :
    ∀ j ∈ (ws.drop (17*idx)).take 17, RawDependency b j := by
  have total := (show KeepsPorts _ from round_growth ws idx (some prior)).eq run
  rw [mixed_round] at run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨input,a⟩,pad,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lanes,d⟩,mix,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨out,q⟩,perm,done⟩ := Option.bind_eq_some_iff.mp tail
  cases done
  have growth := (show KeepsPorts _ from keepPorts_keccak lanes).eq perm
  have reached := MerkleBlock.mix_block_reaches mix growth (total.forest hs)
    (fun j hj => .covered (total.covered (old j hj)))
    (fun j hj => .covered (keccak_covered perm j (List.mem_append_left _ hj)))
  intro j hj
  obtain ⟨k,atWord⟩ := List.mem_iff_getElem?.mp hj
  have hk := (List.getElem?_eq_some_iff.mp atWord).1
  let pos : Fin 17 := ⟨k,hk.trans_le (by simp)⟩
  exact (block_prefix _ pad pos atWord) ▸ reached input[pos] (by simp)

private theorem hashTail_reaches (ws : List Word) (ks : List Nat) {prior : Lanes} {last : Option Lanes} {s t : Builder}
    (hs : ForestReady s) (old : ∀ j ∈ prior.toList, CoveredWord s j)
    (run : (forIn ks (some prior) (hashRound ws)).run s = some (last,t)) :
    ∀ k ∈ ks, ∀ j ∈ (ws.drop (17*k)).take 17, RawDependency t j := by
  induction ks generalizing s prior with
  | nil => simp
  | cons k ks ih =>
    rw [List.forIn_cons] at run
    change ((hashRound ws k (some prior)).run s).bind _ = _ at run
    obtain ⟨⟨step,q⟩,call,tail⟩ := Option.bind_eq_some_iff.mp run
    have words := mixed_reads ws k prior hs old call
    have forest := ((show KeepsPorts _ from round_growth ws k (some prior)).eq call).forest hs
    obtain ⟨full,rfl,covers⟩ := emittedRound ws k (some prior) call
    have grow := (show KeepsPorts _ from keepPorts_for (m := Build) ks (some full) (round_growth ws)).eq tail
    intro g hit j hj
    rcases List.mem_cons.mp hit with rfl | hit
    · exact grow.dependency (words j hj)
    · exact ih forest covers tail g hit j hj

/-- Every input of every Merkle row reaches a permutation or pin through the actual raw gates. -/
theorem merkle_hash_dependencies (ws : List Word) {s t : Builder} {d : Digest} (forest : ForestReady s)
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ j ∈ ws, RawDependency t j := by
  have initial := merkle_hash_prefix_covered ws run
  rw [by_round,List.range'_succ,List.forIn_cons,bind_assoc] at run
  change ((hashRound ws 0 none).run s).bind _ = _ at run
  obtain ⟨⟨step,b⟩,call,tail⟩ := Option.bind_eq_some_iff.mp run
  have hb := ((show KeepsPorts _ from round_growth ws 0 none).eq call).forest forest
  obtain ⟨full,rfl,covered⟩ := emittedRound ws 0 none call
  change ((forIn (List.range' 1 (ws.length/17)) (some full) (hashRound ws)).run b).bind _ = _ at tail
  obtain ⟨⟨st,e⟩,rest,endRun⟩ := Option.bind_eq_some_iff.mp tail
  have words := hashTail_reaches ws _ hb covered rest
  obtain ⟨lanes,rfl,_⟩ := hashTailState ws _ ⟨full,rfl,covered⟩ rest
  cases endRun
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hj
  by_cases low : k < 17
  · apply RawDependency.covered
    apply initial
    exact List.mem_iff_getElem.mpr ⟨k,by simp [hk,low],by simp⟩
  · let n := k/17
    have hlevel : n ∈ List.range' 1 (ws.length/17) :=
      List.mem_range'.mpr ⟨n-1,by dsimp [n]; omega,by dsimp [n]; omega⟩
    apply words n hlevel
    have eq : 17*n+k%17 = k := by dsimp [n]; omega
    exact List.mem_iff_getElem.mpr ⟨k%17,by simp; omega,by simp [eq]⟩

section
variable {I : Builder → Prop} [steps : HashInputSteps I]

private theorem padded_ready {ws : List Word} {s : Builder} (bounds : ∀ w ∈ ws, w < s.values.size) :
    StateStep I s ((Vector.finRange 17).mapM (paddedLane ws)) Bounded := by
  apply StateStep.mapVector _ (P := fun w t => w < t.values.size) (fun h sz => h.trans_le sz)
  intro j _ t st
  unfold paddedLane
  cases atWord : ws[j.val]? with
  | none => exact steps.constant _ _
  | some w => exact .pure ((bounds w (List.mem_of_getElem? atWord)).trans_le st)

private theorem grab_ready {s : Builder} (hs : I s) {ws : List Word}
    (bounds : ∀ w ∈ ws, w < s.values.size) (k : Nat) : Bounded (MerkleBlock.grab ws k) s := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [MerkleBlock.grab,Vector.getElem_toList,Vector.getElem_ofFn,List.getD_eq_getElem?_getD]
  cases h : ws[k+j]? with
  | none => exact Nat.zero_lt_of_lt (steps.allocated hs).base
  | some w => exact bounds w (List.mem_of_getElem? h)

private theorem write_ready {b : Builder} {lanes : Lanes} {words : Ext} (h : Bounded lanes b)
    (w : Bounded words b) (start : Nat) (xs : List Nat) (inside : ∀ j ∈ xs, j < 3) :
    Bounded (MerkleBlock.write start words xs lanes) b := by
  induction xs generalizing lanes with
  | nil => exact h
  | cons j js ih =>
    apply ih _ (fun i hit => inside i (.tail _ hit))
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
    have lim : k < 25 := by simpa using hk
    simp only [Vector.getElem_toList]
    by_cases eq : start+j = k
    · subst k
      rw [Vector.getElem_set!_self lim,getElem!_pos words j (inside j (by simp))]
      apply w; simp
    · rw [Vector.getElem_set!_ne lim eq]
      exact h _ (by simp)

private theorem xor_ready {s : Builder} {x y : Ext} (hx : Bounded x s) (hy : Bounded y s) :
    StateStep I s (do let z ← (Val.fromLimbs x).add (.fromLimbs y); z.limbs) Bounded := by
  by_cases eq : x = y
  · subst y
    simp only [Val.add,Val.fromLimbs,beq_self_eq_true,ite_true,pure_bind,Val.limbs]
    exact StateStep.mapVector _ (P := fun w b => w < b.values.size) (fun h sz => h.trans_le sz) (fun x _ t _ =>
        steps.constant x t)
  · simp only [Val.add,Val.fromLimbs,beq_iff_eq,eq,ite_false,bind_assoc,map_eq_pure_bind]
    apply StateStep.of_ready; intro hs
    apply (steps.gate hx (base_bounds (steps.allocated hs)).1 hy).bind; intro d t _ _ hd
    simp only [pure_bind,Val.limbs,add_zero,ite_true]
    exact .pure hd

private theorem mix_ready {s : Builder} {input : Vector Word 17} {lanes : Lanes}
    (hi : Bounded input s) (hl : Bounded lanes s) (group : Nat) :
    StateStep I s (MerkleBlock.mix input lanes group) Bounded := by
  simp only [MerkleBlock.mix]
  split
  · exact .pure hl
  · apply StateStep.of_ready; intro hs
    have xor := xor_ready (I := I) (grab_ready (ws := lanes.toList.take 17) hs
        (fun i h => hl i (List.mem_of_mem_take h)) (3*group))
      (grab_ready hs hi (3*group))
    rw [← bind_assoc]
    apply xor.bind; intro out b _ sz bounded
    exact .pure (write_ready (fun i h => (hl i h).trans_le sz) bounded _ _
        (by intro j hj; have := List.mem_range.mp hj; omega))

private theorem all_mix_ready (gs : List Nat) {s : Builder} {input : Vector Word 17} {lanes : Lanes}
    (hi : Bounded input s) (hl : Bounded lanes s) : StateStep I s
    (gs.foldlM (MerkleBlock.mix input) lanes) Bounded := by
  induction gs generalizing s lanes with
  | nil => exact .pure hl
  | cons g gs ih =>
    rw [List.foldlM_cons]
    apply (mix_ready hi hl g).bind
    exact fun _ _ _ sz bound => ih (fun i h => (hi i h).trans_le sz) bound

private theorem rowLanes_ready {s : Builder} (hs : I s) {input : Vector Word 17}
    (hi : Bounded input s) : Bounded (rowLanes input) s := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [rowLanes,Vector.getElem_toList,Vector.getElem_ofFn]
  split
  · apply hi; simp
  · exact Nat.zero_lt_of_lt (steps.allocated hs).base

private theorem hashRound_ready (ws : List Word) (i : Nat) (st : Option Lanes) {s : Builder}
    (words : ∀ j ∈ ws, j < s.values.size) (prev : ∀ x ∈ st, Bounded x s) :
    StateStep I s (hashRound ws i st) (fun step b => ∃ v, step = .yield (some v) ∧ Bounded v b) := by
  have source := padded_ready (I := I) (ws := (ws.drop (17*i)).take 17) (fun j h =>
      words j (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  cases st with
  | none =>
    simp only [hashRound,Option.isNone_none,ite_true]
    apply source.bind; intro input b hb _ hi
    apply (steps.permutation (rowLanes_ready hb hi)).bind; intro out q _ _ ho
    exact .pure ⟨_,rfl,ho⟩
  | some lanes =>
    rw [mixed_round]
    apply source.bind; intro input b _ sz hi
    apply (all_mix_ready (List.range 6) hi (fun j h => (prev lanes rfl j h).trans_le sz)).bind; intro mixed q _ _ h
    apply (steps.permutation h).bind; intro out t _ _ bound
    exact .pure ⟨_,rfl,bound⟩

/-- Every Merkle hash round bounds all gate operands and permutation inputs, including the
    inter-block XORs and the padding-only block of a row of length divisible by seventeen. -/
theorem merkle_hash_inputs (ws : List Word) {s : Builder} (words : ∀ j ∈ ws, j < s.values.size) :
    StateStep I s (Merkle.hash ws) Bounded := by
  rw [by_round]
  have loop (ks : List Nat) (st : Option Lanes) {q : Builder} (w : ∀ j ∈ ws, j < q.values.size)
      (prior : ∀ x ∈ st, Bounded x q) :
      StateStep I q (forIn ks st (hashRound ws)) (fun last b => ∀ x ∈ last, Bounded x b) := by
    induction ks generalizing st q with
    | nil => exact .pure prior
    | cons k ks ih =>
      rw [List.forIn_cons]
      apply (hashRound_ready ws k st w prior).bind
      rintro _ t _ sz ⟨out,rfl,ho⟩
      exact ih (some out) (fun j h => (w j h).trans_le sz) (by intro v e; cases e; exact ho)
  apply (loop _ none words (by simp)).bind
  intro opt b _ _ atEnd
  cases opt with
  | none => constructor; intro _ _ _ r; simp [hashResult,Option.failure_eq_none] at r
  | some lanes =>
    apply StateStep.pure
    intro i hi
    change i ∈ [lanes[0],lanes[1],lanes[2],lanes[3]] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> apply atEnd lanes rfl <;> simp

end

end VerifierCircuit.Proof
