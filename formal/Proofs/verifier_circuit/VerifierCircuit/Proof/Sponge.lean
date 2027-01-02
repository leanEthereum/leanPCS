module

public import VerifierCircuit.Proof.Transcript

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def readSponge (w : Word → UInt64) (s : Sponge) : LeanVM.Protocol.Compile.Sponge :=
  ⟨s.state.map w, s.pending.map (fun (a,k) => (eval w a,k.toNat)), s.ground.map (eval w)⟩

private def block (w : Word → UInt64) (p : Val × UInt64) := (words (eval w p.1)).toList ++ [p.2]

private theorem extWords (w : Word → UInt64) (d : Ext) : d.toList.map w = (words (readExt w d)).toList := by
  rw [← Vector.toList_map, Vector.toList_inj]
  ext i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [words, readExt]

private theorem readBlock (w : Word → UInt64) (ho : readExt w oneExt = 1) (p : Val × UInt64) :
    Reads w (do return (← p.1.limbs).toList ++ [← Word.constant p.2])
      (fun b => b.map w = block w p) := by
  apply (limbs_reads w ho p.1).bind (Q := fun d b => b.map w = (words (readExt w d)).toList ++ [p.2])
  · intro d
    apply Reads.bind (Emits.reads (const_emits w p.2)) (fun i => Reads.pure w _ (P := (· = d.toList ++ [i])) rfl)
    rintro i _ hi rfl
    simp [extWords w d,hi]
  · intro d b hd hb
    simpa [block,hd] using hb

private theorem pending (s : Sponge) (w : Word → UInt64) (gs : List (List Word))
    (h : gs.map (List.map w) = s.pending.map (block w)) :
    gs.flatten.map w = LeanVM.Protocol.Compile.pendingLanes (readSponge w s).pending := by
  rw [List.map_flatten, h]
  rw [← List.flatMap_def]
  simp only [readSponge, LeanVM.Protocol.Compile.pendingLanes, List.flatMap_map]
  apply congrArg (fun f => s.pending.flatMap f)
  funext ⟨v,k⟩
  simp [block, words, E.limb]

theorem duplex_reads (w : Word → UInt64) (hz : w 0 = 0) (ho : readExt w oneExt = 1) (s : Sponge) :
    Reads w s.duplex
    (fun t => readSponge w t = Id.run (LeanVM.Protocol.Compile.duplex (m := Id) keccakF1600 (readSponge w s))) := by
  apply (Reads.mapList (block w) (List.map w) (readBlock w ho) s.pending).bind
    (Q := fun gs t => readSponge w t = ⟨keccakF1600 ((Sponge.duplexLanes 0 s.state gs.flatten).map w),
      [], (readSponge w s).ground⟩)
  · intro gs
    apply Reads.bind (Emits.reads (keccak_f_emits _ w))
      (fun out => Reads.pure w _ (P := (· = {s with state := out, pending := []})) rfl)
    rintro out _ he rfl
    simp [readSponge, he]
  · intro gs t hg ht
    rw [ht, duplexLanes_map w 0 hz s.state gs.flatten _ (pending s w gs hg)]
    rfl

theorem sample_reads (w : Word → UInt64) (hz : w 0 = 0) (h₁ : w 1 = 1) (s : Sponge) :
    Reads w s.sample (fun p => (eval w p.1, readSponge w p.2) =
      Id.run (LeanVM.Protocol.Compile.squeeze (m := Id) keccakF1600 (readSponge w s))) := by
  have ho : readExt w oneExt = 1 := by simp [readExt, oneExt, hz, h₁]; rfl
  cases hg : s.ground with
  | some c =>
    simp only [Sponge.sample, hg]
    apply Reads.pure
    simp [LeanVM.Protocol.Compile.squeeze, readSponge, hg]
  | none =>
    simp only [Sponge.sample, hg]
    apply (duplex_reads w hz ho s).bind
      (Q := fun d p => (eval w p.1, readSponge w p.2) =
        (LeanVM.Protocol.Compile.challengeOf (readSponge w d).state, readSponge w d))
    · intro d
      apply Reads.bind (Emits.reads (challenge_emits d w hz h₁)) (fun v => Reads.pure w _ (P := (· = (v,d))) rfl)
      rintro v _ hv rfl
      simp [readSponge,hv]
    · intro d p hd hp
      rw [hp,hd]
      simp [LeanVM.Protocol.Compile.squeeze, readSponge, hg]

theorem absorb_reads (w : Word → UInt64) (hz : w 0 = 0) (ho : readExt w oneExt = 1)
    (s : Sponge) (v : Val) (k : UInt64) (hg : s.ground = none) :
    Reads w (s.absorb v k) (fun t => readSponge w t =
      Id.run (LeanVM.Protocol.Compile.absorb (m := Id) keccakF1600 (readSponge w s) (eval w v) k.toNat)) := by
  by_cases hl : s.pending.length = 4
  · simp [Sponge.absorb, hg, hl]
    apply (duplex_reads w hz ho s).map
    intro d hd
    have he := congrArg (fun (u : LeanVM.Protocol.Compile.Sponge) =>
        {u with pending := u.pending ++ [(eval w v,k.toNat)]}) hd
    simpa [LeanVM.Protocol.Compile.absorb, LeanVM.Protocol.Compile.rateScalars, readSponge, hl] using he
  · simp [Sponge.absorb, hg, hl]
    apply Reads.pure
    simp [LeanVM.Protocol.Compile.absorb, LeanVM.Protocol.Compile.rateScalars, readSponge, hl, hg]

private def nonceOutput (s : LeanVM.Protocol.Compile.Sponge) : UInt64 × LeanVM.Protocol.Compile.Sponge :=
  (LeanVM.Semantics.Keccak.lane s.state 3, {s with ground := some (LeanVM.Protocol.Compile.challengeOf s.state)})

theorem absorbNonce_reads (w : Word → UInt64) (hz : w 0 = 0) (h₁ : w 1 = 1)
    (s : Sponge) (v : Val) (hg : s.ground = none) :
    Reads w (s.absorbNonce v) (fun p => (w p.1, readSponge w p.2) =
      Id.run (LeanVM.Protocol.Compile.absorbNonce (m := Id) keccakF1600 (readSponge w s) (eval w v))) := by
  have ho : readExt w oneExt = 1 := by simp [readExt, oneExt, hz, h₁]; rfl
  apply (absorb_reads w hz ho s v 4 hg).bind
    (Q := fun a p => (w p.1, readSponge w p.2) =
      nonceOutput (Id.run (LeanVM.Protocol.Compile.duplex (m := Id) keccakF1600 (readSponge w a))))
  · intro a
    apply (duplex_reads w hz ho a).bind (Q := fun d p => (w p.1, readSponge w p.2) = nonceOutput (readSponge w d))
    · intro d
      apply Reads.bind (Emits.reads (challenge_emits d w hz h₁))
        (fun c => Reads.pure w _ (P := (· = (d.state[3], {d with ground := some c}))) rfl)
      rintro c _ hc rfl
      simp [readSponge, nonceOutput, LeanVM.Semantics.Keccak.lane, hc]
    · intro d p hd he
      simpa [hd] using he
  · intro a p ha he
    rw [he,ha]
    rfl

end VerifierCircuit.Proof
