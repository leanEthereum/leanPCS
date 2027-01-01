module

public import VerifierCircuit.Proof.WalkReplay
import LeanVM.Protocol.OpenPruned
import LeanPcs.Protocol.Rpm.Lanes
import LeanVM.Facts.Lanes

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (takeBytes_eq_some takeBytes_append)

private theorem four {α : Type} (v : Vector α 4) : v.toList = [v[0],v[1],v[2],v[3]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have bound : i < 4 := by simpa using hi
  interval_cases i <;> rfl

theorem digest_read_bytes {bs rest : Bytes} {d : Digest256} (h : takeDigest bs = some (d,rest)) :
    bs = digestBytes d ++ rest := by
  cases cut : takeBytes 32 bs with
  | none => simp [takeDigest,cut] at h
  | some pair =>
    rcases pair with ⟨pre,tail⟩
    obtain ⟨len,bytes⟩ := takeBytes_eq_some cut
    simp only [takeDigest,cut,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [bytes]
    congr 1
    exact (LeanVM.RpmVcv.lanesBytes_ofFn_leLane pre 4 len).symm

private theorem recordedWord {s : Builder} {t : Transcript} (hs : Allocated s) (x : UInt64) (rest : Bytes)
    (pre : t.cursor.proof = wordBytes x ++ rest) :
    Replay s (Transcript.word.run t) (fun (i,u) b => i < b.values.size ∧ u.sponge = t.sponge ∧
      u.cursor = ⟨rest,t.cursor.exhausted⟩ ∧ Names x i b) := by
  apply (word_replay hs t).imp
  rintro ⟨i,u⟩ b _ _ ⟨hi,hp,_,hc,hn⟩
  have cut : takeBytes 8 t.cursor.proof = some (wordBytes x,rest) := pre ▸ takeBytes_append (pre := wordBytes x) rest
  have lane := LeanVM.Protocol.KeccakHash.littleEndianLane_wordBytes_append x []
  simp only [List.append_nil] at lane
  simp only [Cursor.read,Side.take,cut,lane] at hc hn
  exact ⟨hi,hp,hc,hn⟩

private def fourCells : Walk Digest := do
  return #v[← Transcript.word,← Transcript.word,← Transcript.word,← Transcript.word]

private theorem digestCells {s : Builder} {t : Transcript} (hs : Allocated s) (d : Digest256) (rest : Bytes)
    (pre : t.cursor.proof = digestBytes d ++ rest) :
    Replay s (fourCells.run t) (fun (ds,u) b => Bounded ds b ∧ u.sponge = t.sponge ∧
      u.cursor = ⟨rest,t.cursor.exhausted⟩ ∧ ∀ w, Agrees w b → ds.map w = d) := by
  simp only [digestBytes,four d,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at pre
  simp only [fourCells,StateT.run_bind,StateT.run_pure]
  apply (recordedWord hs _ _ pre).bind
  rintro ⟨i,u⟩ b hb _ ⟨hi,hu,cu,wi⟩
  apply (recordedWord hb _ _ (congrArg Cursor.proof cu)).bind
  rintro ⟨j,v⟩ c hc bc ⟨hj,hv,cv,wj⟩
  apply (recordedWord hc _ _ (congrArg Cursor.proof cv)).bind
  rintro ⟨k,z⟩ f hf cf ⟨hk,hz,cz,wk⟩
  apply (recordedWord hf _ _ (congrArg Cursor.proof cz)).bind
  rintro ⟨n,r⟩ g hg fg ⟨hn,hr,cr,wn⟩
  apply Replay.pure hg
  refine ⟨?_,hr.trans (hz.trans (hv.trans hu)),by simpa only [cz,cv,cu] using cr,?_⟩
  · simpa only [Bounded,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      using And.intro (Nat.lt_of_lt_of_le hi (bc.size.trans (cf.size.trans fg.size)))
        (And.intro (Nat.lt_of_lt_of_le hj (cf.size.trans fg.size)) (And.intro (Nat.lt_of_lt_of_le hk fg.size) hn))
  · intro w hw
    apply Vector.toList_inj.mp
    rw [Vector.toList_map,four d]
    change [w i,w j,w k,w n] = _
    rw [wi w (bc.agrees (cf.agrees (fg.agrees hw))),wj w (cf.agrees (fg.agrees hw)),wk w (fg.agrees hw),wn w hw]

private theorem observeStage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (x : Val) (hx : ValBound x s) : Replay s ((Transcript.observe x).run t)
      (fun (_,u) b => Ready u b ∧ u.cursor = t.cursor) := by
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,
    pure_bind,bind_assoc]
  apply (absorb_replay hs ht.1 hx 1 ht.2).bind
  intro p b hb _ hp
  exact Replay.pure hb ⟨hp,rfl⟩

theorem nextDigest_replay {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (d : Digest256) (rest : Bytes) (read : takeDigest t.cursor.proof = some (d,rest)) :
    Replay s (Transcript.nextDigest.run t) (fun (ds,u) b => Ready u b ∧ Bounded ds b ∧
      u.cursor = ⟨rest,t.cursor.exhausted⟩ ∧ ∀ w, Agrees w b → ds.map w = d) := by
  let lo := fun (a : Digest) => Val.fromLimbs #v[a[0],a[1],0]
  let hi := fun (a : Digest) => Val.fromLimbs #v[a[2],a[3],0]
  have eq : Transcript.nextDigest =
      (do let ds ← fourCells; Transcript.observe (lo ds); Transcript.observe (hi ds); pure ds) := by
    simp only [Transcript.nextDigest,fourCells,bind_assoc,pure_bind,lo,hi]
  rw [eq,StateT.run_bind]
  apply (digestCells hs d rest (digest_read_bytes read)).bind
  rintro ⟨ds,u⟩ b hb sb ⟨hd,sponge,cu,names⟩
  have get (i : Fin 4) : ds[i] < b.values.size := hd _ (by simp)
  have three (i j : Fin 4) : ValBound (Val.fromLimbs #v[ds[i],ds[j],0]) b := by
    rintro _ ⟨⟩
    simp [Bounded]
    exact ⟨get i,get j,Nat.lt_trans (by decide : 0 < 1) hb.base⟩
  rw [StateT.run_bind]
  apply (observeStage hb (show Ready u b from ⟨sponge ▸ ht.1.lift sb,sponge ▸ ht.2⟩) (lo ds) (three 0 1)).bind
  rintro ⟨_,v⟩ c hc bc ⟨hv,cv⟩
  rw [StateT.run_bind]
  apply (observeStage hc hv (hi ds) ((three 2 3).lift bc)).bind
  rintro ⟨_,z⟩ f hf cf ⟨hz,cz⟩
  exact Replay.pure hf ⟨hz,(hd.lift bc).lift cf,cz.trans (cv.trans cu),fun w hw => names w (bc.agrees (cf.agrees hw))⟩

theorem frontDigest_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.nextDigest Bounded := by
  let lo := fun (a : Digest) => Val.fromLimbs #v[a[0],a[1],0]
  let hi := fun (a : Digest) => Val.fromLimbs #v[a[2],a[3],0]
  have one {b : Builder} {u : Transcript} (hb : Allocated b) (hu : Ready u b) :
      Stage b u Transcript.word (fun i q => i<q.values.size) :=
    (word_replay hb u).imp (fun (_,_) _ _ bd ⟨hv,hp,_,_⟩ => ⟨⟨hp ▸ hu.1.lift bd,hp ▸ hu.2⟩,hv⟩)
  have fourStage : Stage s t fourCells Bounded := by
    apply (one hs ht).bind; intro i u b hb _ hu hi
    apply (one hb hu).bind; intro j v d hd bd hv hj
    apply (one hd hv).bind; intro k z f hf df hz hk
    apply (one hf hz).bind; intro n q e he fe hN hn
    apply Stage.pure he hN
    simpa only [Bounded,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      And.intro (hi.trans_le ((bd.trans df).trans fe).size) ⟨hj.trans_le (df.trans fe).size,hk.trans_le fe.size,hn⟩
  have eq : Transcript.nextDigest =
      (do let ds ← fourCells; Transcript.observe (lo ds); Transcript.observe (hi ds); pure ds) := by
    simp only [Transcript.nextDigest,fourCells,bind_assoc,pure_bind,lo,hi]
  rw [eq]
  apply fourStage.bind
  intro ds u b hb _ hu hd
  have three (i j : Fin 4) : ValBound (Val.fromLimbs #v[ds[i],ds[j],0]) b := by
    rintro _ ⟨⟩
    simp [Bounded]
    exact ⟨hd _ (by simp),hd _ (by simp),Nat.lt_trans (by decide : 0<1) hb.base⟩
  apply (show Stage b u (Transcript.observe (lo ds)) (fun _ _ => True) from
    (observeStage hb hu (lo ds) (three 0 1)).imp (fun _ _ _ _ h => ⟨h.1,trivial⟩)).bind
  intro _ v d hD bd hv _
  apply (show Stage d v (Transcript.observe (hi ds)) (fun _ _ => True) from
    (observeStage hD hv (hi ds) ((three 2 3).lift bd)).imp (fun _ _ _ _ h => ⟨h.1,trivial⟩)).bind
  exact fun _ _ _ hf df ht _ => Stage.pure hf ht (hd.lift (bd.trans df))

end VerifierCircuit.Proof
