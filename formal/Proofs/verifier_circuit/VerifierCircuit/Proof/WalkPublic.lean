module

public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.BusTableWalk
public import VerifierCircuit.Proof.WalkClaims

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout)

def ColumnsBound (claims : List ColumnClaim) (s : Builder) :=
  ∀ c ∈ claims, ListBound c.point s ∧ ValBound c.value s

theorem ColumnsBound.grow {cs : List ColumnClaim} {s b : Builder} (h : ColumnsBound cs s)
    (sb : s.values.size≤b.values.size) :
    ColumnsBound cs b := fun x hx => ⟨listBound_grow (h x hx).1 sb,valBound_grow (h x hx).2 sb⟩

def tableColumns (rs : List TableEvaluations) : List ColumnClaim :=
  (Spec.Verifier.globalColumnBases.zip rs).flatMap fun (base,pt,vs) => vs.zipIdx.map fun (v,k) => ⟨base+k,pt,v⟩

theorem tableColumns_bound {s : Builder} (rs : List TableEvaluations) (h : RowsBound rs s) : ColumnsBound
    (tableColumns rs) s := by
  intro c hc
  obtain ⟨⟨base,pt,vs⟩,hit,inner⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨v,k⟩,hv,rfl⟩ := List.mem_map.mp inner
  have row := h (pt,vs) (List.of_mem_zip hit).2
  exact ⟨row.1,row.2 v (List.fst_mem_of_mem_zipIdx hv)⟩

theorem publicColumns_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (input : Digest) (before : List ColumnClaim) (hi : Bounded input s) (hc : ColumnsBound before s) :
    Stage s t (publicColumns l input before) ColumnsBound := by
  unfold publicColumns
  apply (sample_stage hs ht.1).bind
  intro r u b hb sb hu hr
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind]
  let ws := input.map Val.ofWord
  have atw (i : Fin 4) : ValBound ws[i] b := by
    change ValBound (input.map Val.ofWord)[i.val] b
    rw [Vector.getElem_map]
    have ix : i.val<input.toList.length := by simp
    exact ofWord_bound hb ((hi _ (by simpa only [Vector.getElem_toList] using List.getElem_mem ix)).trans_le sb.size)
  let pt := r :: List.replicate ((l.placement Spec.Verifier.memory0).variableCount-1) (Val.constant 0)
  have hp : ListBound pt b := by
    intro val h
    rcases List.mem_cons.mp h with rfl | h
    · exact hr
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; exact constant_bound _ _
  have two {d : Builder} (hd : Allocated d) (a z : Val) (ha : ValBound a d) (hz : ValBound z d) (hR : ValBound r d) :=
    multilinearEval_replay hd [a,
        z] [r]
        (by intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl <;> assumption)
      (by intro v h; simpa only [List.mem_singleton.mp h] using hR) (by rfl)
  apply (Stage.liftBuild hu (two hb _ _ (atw 0) (atw 2) hr)).bind
  intro a v d hd bd hv ha
  apply (Stage.liftBuild hv (two hd _ _ ((atw 1).lift bd) ((atw 3).lift bd) (hr.lift bd))).bind
  intro z x e he de hx hz
  apply (Stage.liftBuild hx (two he (.constant 0) (.constant 0) (constant_bound _ _) (constant_bound _ _)
      (hr.lift (bd.trans de)))).bind
  intro y q f hf ef hq hy
  apply Stage.pure hf hq
  let bf := (bd.trans de).trans ef
  have endPt := hp.lift bf
  intro c h
  simp only [List.mem_append,List.mem_singleton] at h
  rcases h with ((old | rfl) | rfl) | rfl
  · exact hc.grow (sb.trans bf).size c old
  · exact ⟨endPt,ha.lift (de.trans ef)⟩
  · exact ⟨endPt,hz.lift ef⟩
  · exact ⟨endPt,hy⟩

theorem publicColumns_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (input : Digest) (before : List ColumnClaim) (hi : Bounded input s) (hc : ColumnsBound before s) :
    CheckedWalk s t (publicColumns l input before)
      (fun w => do let pubs ← Spec.Verifier.publicInputPhase l (input.map w)
                   pure (before.map (columnValue w) ++ pubs))
      (fun w => List.map (columnValue w)) ColumnsBound :=
  CheckedWalk.ofStage (publicColumns_stage hs ht l input before hi hc) (fun w h =>
      publicColumns_stock w h l input before)

end VerifierCircuit.Proof
