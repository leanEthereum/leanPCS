module

public import VerifierCircuit.Proof.MerkleAbsorb
public import VerifierCircuit.Proof.FinishMerklePorts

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

open HashBlocks

attribute [local instance] growthInvariant

private theorem pad_growth (ws : List Word) : PortsKept (pads ws) := by
  unfold pads padWord
  repeat port_step

private theorem round_growth (ws : List Word) (i : Nat) (st : Option Lanes) :
    PortsKept (hashRound ws i st) :=
  PortActions.bind (absorbBlock_ports _ _) fun _ => PortActions.pure _

private theorem pad_at {ws xs : List Word} {s t : Builder}
    (run : (pads ws).run s = some (xs,t)) (k : Nat) (hk : k < ws.length) : xs[k]? = ws[k]? := by
  let P := fun (j : Nat) (x : Word) => ∀ i, ws[j]? = some i → x = i
  have each : ∀ j {a b x}, (padWord ws j).run a = some (x,b) → P j x := by
    intro j a b x h i e
    simp only [padWord, e] at h
    cases h
    rfl
  have rel := map_facts P each _ run
  have len := rel.length_eq
  simp only [List.length_range] at len
  have hit : k < xs.length := by omega
  have eq := (List.forall₂_iff_get.mp rel).2 k (by simp; omega) hit
  simp only [P, List.get_eq_getElem, List.getElem_range] at eq
  rw [List.getElem?_eq_getElem hit, eq _ (List.getElem?_eq_getElem hk), List.getElem?_eq_getElem hk]

private theorem input_at (xs : List Word) (n : Nat) (p : Fin 17) {i : Word}
    (h : xs[17*n+p.val]? = some i) : (input xs n)[p] = i := by
  simp [input, List.getD_eq_getElem?_getD, List.getElem?_take, p.isLt, List.getElem?_drop, h]

private def rowLanes (input : Vector Word 17) : Lanes := Vector.ofFn fun j => if h : j.val < 17 then input[j.val] else 0

private theorem lane_mem (v : Vector Word 17) (p : Fin 17) : v[p] ∈ (rowLanes v).toList := by
  let j : Fin 25 := ⟨p.val,p.isLt.trans (by decide : 17 < 25)⟩
  have atLane : (rowLanes v)[j.val]'j.isLt = v[p] := by
    simp [rowLanes,j,p.isLt]
  exact atLane ▸ (show (rowLanes v)[j.val]'j.isLt ∈ (rowLanes v).toList by simp)

theorem absorb_dep {prev : Option Lanes} {v : Vector Word 17} {s t : Builder} {out : Lanes}
    (hs : ForestReady s) (old : ∀ a, prev = some a → ∀ j ∈ a.toList, CoveredWord s j)
    (run : (Merkle.absorbBlock prev v).run s = some (out,t)) :
    (∀ j : Fin 17, RawDependency t v[j]) ∧ ∀ j ∈ out.toList, CoveredWord t j := by
  have total := (show KeepsPorts _ from absorbBlock_ports _ _).eq run
  cases prev with
  | none =>
    simp only [Merkle.absorbBlock, pure_bind] at run
    have perm : (keccak_f (rowLanes v)).run s = some (out,t) := run
    exact ⟨fun j => .covered (keccak_covered perm _ (List.mem_append_left _ (lane_mem v j))),
      fun j hj => keccak_covered perm j (List.mem_append_right _ hj)⟩
  | some xs =>
    rw [Merkle.absorbBlock, StateT.run_bind] at run
    obtain ⟨⟨a,b⟩,mix,perm⟩ := Option.bind_eq_some_iff.mp run
    have growth := (show KeepsPorts _ from keepPorts_keccak a).eq perm
    have reached := Merkle.mix_block_reaches (lanes:=xs) (input:=v) mix growth (total.forest hs)
      (fun j hj => .covered (total.covered (old xs rfl j hj)))
      (fun j hj => .covered (keccak_covered perm j (List.mem_append_left _ hj)))
    exact ⟨fun j => reached _ (by simp),fun j hj => keccak_covered perm j (List.mem_append_right _ hj)⟩

private theorem first_lanes {ws xs : List Word} {s b q : Builder} {full : Lanes}
    (block : (pads ws).run s = some (xs,b))
    (perm : (keccak_f (rowLanes (input xs 0))).run b = some (full,q)) :
    ∀ i ∈ ws.take 17, CoveredWord q i := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
  simp only [List.length_take] at hk
  let pos : Fin 17 := ⟨k,by omega⟩
  have val : (input xs 0)[pos] = (ws.take 17)[k] := by
    apply input_at
    simpa [pos, List.getElem?_eq_getElem (show k < ws.length by omega)] using pad_at block k (by omega)
  apply keccak_covered perm
  apply List.mem_append_left
  exact val ▸ lane_mem _ pos

/-- Every word in the first absorption block of an arbitrary-length row reaches a permutation or a pin. -/
theorem merkle_hash_prefix_covered (ws : List Word) {s t : Builder} {d : Digest}
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ i ∈ ws.take 17, CoveredWord t i := by
  rw [by_round, StateT.run_bind] at run
  obtain ⟨⟨xs,b⟩,block,tail⟩ := Option.bind_eq_some_iff.mp run
  rw [List.range'_succ,List.forIn_cons,bind_assoc] at tail
  simp only [hashRound, Merkle.absorbBlock, pure_bind, bind_assoc, StateT.run_bind] at tail
  obtain ⟨⟨full,q⟩,perm,rest⟩ := Option.bind_eq_some_iff.mp tail
  have keep : PortsKept (m := Build) (forIn (List.range' 1 (ws.length/17)) (some full) (hashRound xs) >>=
      hashResult) := by
    apply PortActions.bind (keepPorts_for _ _ (round_growth xs))
    intro last
    unfold hashResult
    repeat port_step
  have after := (show KeepsPorts _ from keep).eq rest
  exact fun i hi => after.covered (first_lanes block perm i hi)

/-- Every word of a short Merkle row or digest pair survives the permutation call, including folded calls. -/
theorem merkle_short_hash_covered {ws : List Word} (small : ws.length < 17) {s t : Builder} {d : Digest}
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ i ∈ ws ++ d.toList, CoveredWord t i := by
  have prefix := merkle_hash_prefix_covered ws run
  rw [List.take_of_length_le small.le] at prefix
  rw [by_round, StateT.run_bind] at run
  obtain ⟨⟨xs,b⟩,_,tail⟩ := Option.bind_eq_some_iff.mp run
  simp only [Nat.div_eq_of_lt small, List.range'_succ, List.forIn_cons, hashRound, Merkle.absorbBlock,
    bind_assoc, pure_bind, List.range'_zero, List.forIn_nil, StateT.run_bind] at tail
  obtain ⟨⟨full,u⟩,perm,done⟩ := Option.bind_eq_some_iff.mp tail
  change some (headDigest full,u) = some (d,t) at done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  intro i hi
  rcases List.mem_append.mp hi with word | out
  · exact prefix i word
  · apply keccak_covered perm
    apply List.mem_append_right
    change i ∈ [full[0],full[1],full[2],full[3]] at out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl | rfl <;> simp

private def HasState (st : Option Lanes) (b : Builder) := ∃ full, st = some full ∧ ∀ j ∈ full.toList, CoveredWord b j

private theorem hashTail_reaches (xs : List Word) (ks : List Nat) {prior : Lanes} {last : Option Lanes} {s t : Builder}
    (hs : ForestReady s) (old : ∀ j ∈ prior.toList, CoveredWord s j)
    (run : (forIn ks (some prior) (hashRound xs)).run s = some (last,t)) :
    HasState last t ∧ ∀ k ∈ ks, ∀ p : Fin 17, RawDependency t (input xs k)[p] := by
  induction ks generalizing s prior with
  | nil => cases run; exact ⟨⟨prior,rfl,old⟩, by simp⟩
  | cons k ks ih =>
    rw [List.forIn_cons, hashRound, bind_assoc] at run
    simp only [pure_bind, StateT.run_bind] at run
    obtain ⟨⟨v,b⟩,call,tail⟩ := Option.bind_eq_some_iff.mp run
    have growth := (show KeepsPorts _ from absorbBlock_ports _ _).eq call
    obtain ⟨deps,covered⟩ := absorb_dep hs (by intro a e; cases e; exact old) call
    obtain ⟨state,rest⟩ := ih (growth.forest hs) covered tail
    refine ⟨state, fun j hj p => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hit
    · have grow := (show KeepsPorts _ from keepPorts_for (m := Build) ks (some v) (round_growth xs)).eq tail
      exact grow.dependency (deps p)
    · exact rest j hit p

/-- Every input of every Merkle row reaches a permutation or pin through the actual raw gates. -/
theorem merkle_hash_dependencies (ws : List Word) {s t : Builder} {d : Digest} (forest : ForestReady s)
    (run : (Merkle.hash ws).run s = some (d,t)) : ∀ j ∈ ws, RawDependency t j := by
  have initial := merkle_hash_prefix_covered ws run
  rw [by_round, StateT.run_bind] at run
  obtain ⟨⟨xs,a⟩,pad,r⟩ := Option.bind_eq_some_iff.mp run
  have ha := ((show KeepsPorts _ from pad_growth ws).eq pad).forest forest
  rw [List.range'_succ, List.forIn_cons] at r
  simp only [hashRound, bind_assoc, pure_bind] at r
  rw [StateT.run_bind] at r
  obtain ⟨⟨full,b⟩,call,tail⟩ := Option.bind_eq_some_iff.mp r
  have hb := ((show KeepsPorts _ from absorbBlock_ports _ _).eq call).forest ha
  obtain ⟨_,covered⟩ := absorb_dep ha (by simp) call
  rw [StateT.run_bind] at tail
  obtain ⟨⟨st,e⟩,rest,endRun⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨lanes,rfl,_⟩,words⟩ := hashTail_reaches xs _ hb covered rest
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
    let p : Fin 17 := ⟨k%17, by omega⟩
    have val : (input xs n)[p] = ws[k] := by
      apply input_at
      rw [show 17*n + p.val = k by dsimp [n,p]; omega, pad_at pad k hk, List.getElem?_eq_getElem hk]
    exact val ▸ words n hlevel p

section
variable {I : Builder → Prop} [steps : HashInputSteps I]

private theorem padded_ready {ws : List Word} {s : Builder} (bounds : ∀ w ∈ ws, w < s.values.size) :
    StateStep I s (pads ws) (fun xs t => ∀ w ∈ xs, w < t.values.size) := by
  apply StateStep.mapList _ (P := fun w t => w < t.values.size) (fun h sz => h.trans_le sz)
  intro j _ t st
  unfold padWord
  cases atWord : ws[j]? with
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

theorem absorbBlock_ready {s : Builder} {v : Vector Word 17} {prev : Option Lanes}
    (hv : Bounded v s) (hp : ∀ l, prev = some l → Bounded l s) :
    StateStep I s (Merkle.absorbBlock prev v) Bounded := by
  apply StateStep.of_ready
  intro hs
  unfold Merkle.absorbBlock
  cases prev with
  | none =>
    rw [pure_bind]
    exact steps.permutation (rowLanes_ready hs hv)
  | some l =>
    apply (all_mix_ready (List.range 6) hv (hp l rfl)).bind
    exact fun _ _ _ _ h => steps.permutation h

private theorem hashRound_ready (ws : List Word) (i : Nat) (st : Option Lanes) {s : Builder}
    (words : ∀ j ∈ ws, j < s.values.size) (prev : ∀ x ∈ st, Bounded x s) :
    StateStep I s (hashRound ws i st) (fun step b => ∃ v, step = .yield (some v) ∧ Bounded v b) := by
  apply StateStep.of_ready
  intro hs
  have hi : Bounded (input ws i) s := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [input, Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
    cases h : ((ws.drop (17*i)).take 17)[j]? with
    | none => exact Nat.zero_lt_of_lt (steps.allocated hs).base
    | some w => exact words w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_getElem? h)))
  refine (absorbBlock_ready (I := I) (prev := st) hi fun l e => prev l e).bind fun out _ _ _ ho =>
    .pure ⟨out,rfl,ho⟩

/-- Every Merkle hash round bounds all gate operands and permutation inputs, including the
    inter-block XORs and the padding-only block of a row of length divisible by seventeen. -/
theorem merkle_hash_inputs (ws : List Word) {s : Builder} (words : ∀ j ∈ ws, j < s.values.size) :
    StateStep I s (Merkle.hash ws) Bounded := by
  rw [by_round]
  apply (padded_ready (I := I) words).bind
  intro xs t _ _ bounds
  have loop (ks : List Nat) (st : Option Lanes) {q : Builder} (w : ∀ j ∈ xs, j < q.values.size)
      (prior : ∀ x ∈ st, Bounded x q) :
      StateStep I q (forIn ks st (hashRound xs)) (fun last b => ∀ x ∈ last, Bounded x b) := by
    induction ks generalizing st q with
    | nil => exact .pure prior
    | cons k ks ih =>
      rw [List.forIn_cons]
      apply (hashRound_ready xs k st w prior).bind
      rintro _ t _ sz ⟨out,rfl,ho⟩
      exact ih (some out) (fun j h => (w j h).trans_le sz) (by intro v e; cases e; exact ho)
  apply (loop _ none bounds (by simp)).bind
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
