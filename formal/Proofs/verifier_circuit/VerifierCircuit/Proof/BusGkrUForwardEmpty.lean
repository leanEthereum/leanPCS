module

public import VerifierCircuit.Proof.BusGkrUForwardSwitch
public import VerifierCircuit.Proof.BusGkrURead
public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import VerifierCircuit.Proof.WalkForwardQuiet

/-! # Reads inside an inactive step

Inside an inactive switched step the proof is empty. A scalar read there gives zero (`nextScalar_empty`), so a round
on an equality factor reads the polynomial that is the claim, and the switched sumcheck keeps its claim
(`switchedSumcheck_empty`). A scalar read with padding gives its padding (`nextScalarOr_padding`), so the children of a
tree are its value, then ones (`paddedTree_padding`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A word read from a cursor with no proof bytes is the free word zero, and the cursor keeps no proof bytes. -/
private theorem word_empty {s : Builder} (hs : Allocated s) {t : Transcript} (proof : t.cursor.proof = []) :
    Replay s (Transcript.word.run t) (fun (i, u) b =>
      i < b.values.size ∧ u.sponge = t.sponge ∧ u.cursor.proof = [] ∧ Names 0 i b) := by
  have read : t.cursor.read .front 8 = (List.replicate 8 0, { t.cursor with exhausted := true }) := by
    simp [Cursor.read, Side.take, proof, takeBytes]
  have lane : littleEndianLane (List.replicate 8 0) 0 = 0 := by decide
  refine (word_replay hs t).imp fun ⟨i, u⟩ b _ _ ⟨hi, hsp, _, hc, hn⟩ => ⟨hi, hsp, ?_, ?_⟩
  · rw [hc, read]
    exact proof
  · simpa only [read, lane] using hn

/-- A scalar read from a cursor with no proof bytes gives zero, and the cursor keeps no proof bytes. -/
theorem next_empty {s : Builder} (hs : Allocated s) {t : Transcript} (proof : t.cursor.proof = []) :
    Replay s (Transcript.next.run t) (fun (v, u) b =>
      ValBound v b ∧ u.sponge = t.sponge ∧ u.cursor.proof = [] ∧ ∀ w, Agrees w b → eval w v = 0) := by
  unfold Transcript.next
  simp only [StateT.run_bind, StateT.run_pure]
  refine (word_empty hs proof).bind fun ⟨i, t₁⟩ b₁ hb₁ e₁ ⟨hi, hs₁, hp₁, hn₁⟩ => ?_
  refine (word_empty hb₁ hp₁).bind fun ⟨j, t₂⟩ b₂ hb₂ e₂ ⟨hj, hs₂, hp₂, hn₂⟩ => ?_
  refine (word_empty hb₂ hp₂).bind fun ⟨k, t₃⟩ b₃ hb₃ e₃ ⟨hk, hs₃, hp₃, hn₃⟩ => ?_
  refine Replay.pure hb₃ ⟨fun x e => ?_, by rw [hs₃, hs₂, hs₁], hp₃, fun w hw => ?_⟩
  · cases e
    intro l hl
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le hi (e₂.size.trans e₃.size)
    · exact Nat.lt_of_lt_of_le hj e₃.size
    · exact hk
  · simp only [eval, Val.fromLimbs, Option.elim_some, add_zero, readExt]
    change E.ofLimbs ⟨w i⟩ ⟨w j⟩ ⟨w k⟩ = 0
    rw [hn₁ w (e₂.agrees (e₃.agrees hw)), hn₂ w (e₃.agrees hw), hn₃ w hw]
    rfl

/-- A scalar read and its observation from a cursor with no proof bytes give zero. -/
theorem nextScalar_empty {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (proof : t.cursor.proof = []) :
    Replay s (Transcript.nextScalar.run t) (fun (v, u) b =>
      Ready u b ∧ ValBound v b ∧ u.cursor.proof = [] ∧ ∀ w, Agrees w b → eval w v = 0) := by
  unfold Transcript.nextScalar
  rw [StateT.run_bind]
  refine (next_empty hs proof).bind fun ⟨v, u⟩ b hb e ⟨hv, hp, hc, zero⟩ => ?_
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc]
  refine (absorb_replay hb (by rw [hp]; exact ht.1.lift e) hv 1 (by rw [hp]; exact ht.2)).bind
    fun p q hq eq h => Replay.pure hq ⟨h, hv.lift eq, hc, fun w hw => zero w (eq.agrees hw)⟩

/-- Scalar reads from a cursor with no proof bytes give zeros. -/
theorem nextScalars_empty {α : Type} (xs : List α) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (proof : t.cursor.proof = []) :
    Replay s ((xs.mapM fun _ => Transcript.nextScalar).run t) (fun (vs, u) b =>
      Ready u b ∧ ListBound vs b ∧ u.cursor.proof = [] ∧ ∀ w, Agrees w b → vs.map (eval w) =
        List.replicate xs.length 0) := by
  induction xs generalizing s t with
  | nil => exact Replay.pure hs ⟨ht, fun _ h => by simp at h, proof, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons, StateT.run_bind]
    refine (nextScalar_empty hs ht proof).bind fun ⟨v, u⟩ b hb e ⟨hu, hv, hp, zero⟩ => ?_
    rw [StateT.run_bind]
    refine (ih hb hu hp).bind fun ⟨vs, u'⟩ c hc ec ⟨hu', hvs, hp', zeros⟩ => ?_
    refine Replay.pure hc ⟨hu', fun y hy => ?_, hp', fun w hw => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hv.lift ec
      · exact hvs y hy
    · simp [zero w (ec.agrees hw), zeros w hw, List.replicate_succ]

private theorem sumE_zeros (n : Nat) : LeanVM.Protocol.Verifier.sumE (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', LeanVM.Protocol.Verifier.sumE, List.foldl_append, ←
                      LeanVM.Protocol.Verifier.sumE, ih]; simp

private theorem polyEval_zeros (c x : E) (n : Nat) : LeanVM.Protocol.Verifier.polyEval (c :: List.replicate n 0) x = c
    := by
  have zeros : ∀ n, (List.replicate n (0 : E)).foldr (fun c acc => acc * x + c) 0 = 0 := by
    intro n
    induction n <;> simp_all [List.replicate_succ]
  simp [LeanVM.Protocol.Verifier.polyEval, zeros]

/-- A round polynomial on an equality factor from a cursor with no proof bytes is the claim, then zeros. -/
theorem sumcheckRoundPoly_empty {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (honest : Honest s)
    (proof : t.cursor.proof = []) (count : Nat) {claim r : Val} (hc : ValBound claim s) (hr : ValBound r s) :
    HonestRun s t (Transcript.sumcheckRoundPoly count claim (some r)) (fun (cs, u) b =>
      Ready u b ∧ ListBound cs b ∧ u.cursor.proof = [] ∧
        ∀ w, Agrees w b → cs.map (eval w) = eval w claim :: List.replicate (count - 1) 0) := by
  simp only [Transcript.sumcheckRoundPoly]
  refine (HonestRun.ofReplay honest (nextScalars_empty _ hs ht proof)).bind
    fun xs u b hb hon sb ab ⟨hu, hxs, hp, zeros⟩ => ?_
  refine (HonestRun.lift hon hu (sum_replay hb xs hxs) fun w h _ => sum_reads w h xs).bind
    fun y u₁ b₁ hb₁ hon₁ s₁ a₁ ⟨eu₁, hu₁, hy, ey⟩ => ?_
  obtain rfl : u₁ = u := eu₁
  refine (HonestRun.lift hon₁ hu₁ (mul_replay hb₁ r y (valBound_grow hr (sb.trans s₁)) hy) fun w h _ =>
    mul_reads w h.oneExt h.zeroExt r y).bind fun z u₂ b₂ hb₂ hon₂ s₂ a₂ ⟨eu₂, hu₂, hz, ez⟩ => ?_
  obtain rfl : u₂ = u₁ := eu₂
  refine (HonestRun.lift hon₂ hu₂ (add_replay hb₂ claim z (valBound_grow hc (sb.trans (s₁.trans s₂))) hz) fun w h _ =>
    Emits.reads (add_emits w h.oneExt claim z)).bind fun a u₃ b₃ hb₃ hon₃ s₃ a₃ ⟨eu₃, hu₃, ha, ea⟩ => ?_
  obtain rfl : u₃ = u₂ := eu₃
  refine HonestRun.pure hb₃ hon₃ _ ⟨hu₃, fun v hv => ?_, hp, fun w hw => ?_⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact valBound_grow (hxs v hv) (s₁.trans (s₂.trans s₃))
  · have w₂ := a₃ w hw
    have w₁ := a₂ w w₂
    rw [List.map_cons, ea w hw, ez w w₂, ey w w₁, zeros w (a₁ w w₁), sumE_zeros, List.length_range, mul_zero,
      add_zero]

/-- A round on an equality factor from a cursor with no proof bytes keeps the claim. -/
theorem sumcheckRound_empty {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (honest : Honest s)
    (proof : t.cursor.proof = []) (count : Nat) {claim r : Val} (hc : ValBound claim s) (hr : ValBound r s) :
    HonestRun s t (sumcheckRound count claim (some r)) (fun (x, u) b =>
      Ready u b ∧ u.sponge.pending = [] ∧ u.cursor.proof = [] ∧ u.reads = t.reads ∧ ValBound x.1 b ∧ ValBound x.2 b ∧
        ∀ w, Agrees w b → eval w x.2 = eval w claim) := by
  unfold sumcheckRound
  refine ((sumcheckRoundPoly_empty hs ht honest proof count hc hr).withRun fun _ _ re =>
    ((KeepsUnits.sumcheckRoundPoly count claim (some r)).run re).2.1).bind
      fun cs u b hb hon sb ab ⟨⟨hu, hcs, hp, values⟩, reads⟩ => ?_
  obtain ⟨⟨x, u₁⟩, b₁, sampled, hb₁, e₁, hu₁, hx, drained⟩ := sample_empty hb hu
  refine (HonestRun.ofReplay hon (P := fun r b => Ready r.2 b ∧ ValBound r.1 b ∧ r.2.sponge.pending = [] ∧
    r.2.cursor = u.cursor ∧ r.2.reads = u.reads) ⟨(x, u₁), b₁, sampled, hb₁, e₁, hu₁, hx, drained,
      (sample_keepsCursor sampled).1, (KeepsUnits.sample.run sampled).2.1⟩).bind
    fun x u₁ b₁ hb₁ hon₁ s₁ a₁ ⟨hu₁, hx, drained, cursor, reads₁⟩ => ?_
  refine (HonestRun.lift hon₁ hu₁ (polyEval_replay hb₁ cs (listBound_grow hcs s₁) x hx) fun w h _ =>
    polyEval_reads w h cs x).bind fun c u₂ b₂ hb₂ hon₂ s₂ a₂ ⟨eu₂, hu₂, hc', ec⟩ => ?_
  obtain rfl : u₂ = u₁ := eu₂
  refine HonestRun.pure hb₂ hon₂ _ ⟨hu₂, drained, by rw [cursor, hp], reads₁.trans reads, valBound_grow hx s₂, hc',
    fun w hw => ?_⟩
  rw [ec w hw, values w (a₁ w (a₂ w hw)), polyEval_zeros]

private theorem pairs_replay : MuxReplay (Val × Val) (fun p b => ValBound p.1 b ∧ ValBound p.2 b) :=
  MuxReplay.prod (A := ValBound) (B := ValBound) (fun h size => valBound_grow h size)
    (fun h size => valBound_grow h size) MuxReplay.val MuxReplay.val

/-- A switched round on an equality factor from a cursor with no proof bytes keeps the claim, at a selector whose hint
is boolean. -/
private theorem switchedRound_empty {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (honest : Honest s) (empty : t.sponge.pending = []) (proof : t.cursor.proof = []) (count : Nat) {claim sel p : Val}
    (hc : ValBound claim s) (hsel : ValBound sel s) (hp : ValBound p s)
    (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1) :
    HonestRun s t (Transcript.switched sel (Val.constant 0, claim) (sumcheckRound count claim (some p)))
      (fun (x, u) b => Ready u b ∧ u.sponge.pending = [] ∧ u.cursor.proof = [] ∧ u.reads = t.reads ∧
        ValBound x.1 b ∧ ValBound x.2 b ∧ ∀ w, Agrees w b → eval w x.2 = eval w claim) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rw [switched_one]
    exact sumcheckRound_empty hs ht honest proof count hc hp
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact HonestRun.pure hs honest _ ⟨ht, empty, proof, rfl, constant_bound 0 s, hc, fun _ _ => rfl⟩
  have first : ∃ y v c, ((Transcript.readIf sel (sumcheckRound count claim (some p))).run t).run s =
      some ((y, v), c) ∧ Allocated c ∧ Honest c ∧ s.values.size ≤ c.values.size ∧ (∀ w, Agrees w c → Agrees w s) ∧
      Ready v c ∧ v.sponge.pending = [] ∧ v.cursor.proof = [] ∧ v.reads = t.reads ∧ ValBound y.1 c ∧ ValBound y.2 c ∧
      ∀ w, Agrees w c → eval w y.2 = eval w claim := by
    by_cases hint : sel.assigned (s.values[·]!) = 1
    · obtain ⟨⟨y, v⟩, c, run, hc, hon, size, agrees, hv, drained, hp, reads, hy, value⟩ :=
        sumcheckRound_empty hs ht honest proof count hc hp
      refine ⟨y, { v with units := v.units.push (t.front.size, v.front.size, sel) }, c, ?_, hc, hon, size, agrees,
        hv, drained, hp, reads, hy, value⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨⟨y, v⟩, c, run, hc, hon, size, agrees, hv, drained, -, -, hy, value⟩ :=
        sumcheckRound_empty (t := { t with cursor := { proof := [] }, reads := false }) hs ht honest rfl count hc hp
      refine ⟨y, { v with cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size,
        sel) }, c, ?_, hc, hon, size, agrees, hv, drained, proof, rfl, hy, value⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨y, v, c, run, hcb, hon, size, agrees, hv, drained, hp, reads, hy₁, hy₂, value⟩ := first
  obtain ⟨z, sp, e, run, he, ce, hu, hz, pending, law⟩ :=
    readIf_select (MuxChecked.prod MuxChecked.val MuxChecked.val) pairs_replay
      (keep := (Val.constant 0, claim)) c1 c0 run hcb hon size ht hv hsel ⟨constant_bound 0 s, hc⟩ ⟨hy₁, hy₂⟩
      (drained.trans empty.symm)
  refine ⟨_, e, run, he, ce.honest hon, size.trans ce.size, fun w hw => agrees w (ce.agrees hw), hu, pending empty,
    hp, reads, hz.1, hz.2, fun w hw => ?_⟩
  have hint : eval w sel = eval (hints s) sel := eval_agrees hsel (agrees w (ce.agrees hw))
  rcases bool with zero | one
  · exact congrArg Prod.snd ((law w hw).2 (hint.trans zero)).1
  · exact (congrArg Prod.snd ((law w hw).1 (hint.trans one)).1).trans (value w (ce.agrees hw))

/-- From a cursor with no proof bytes and a sponge with no pending value, the switched sumcheck on equality factors
keeps its claim, at selectors whose hints are boolean. -/
theorem switchedSumcheck_empty {count : Nat} :
    ∀ (rounds : List (Val × Val)) {s : Builder} {t : Transcript} {claim : Val}, Allocated s → Ready t s →
      Honest s → t.sponge.pending = [] → t.cursor.proof = [] → ValBound claim s →
      (∀ r ∈ rounds, ValBound r.1 s ∧ ValBound r.2 s) → (∀ r ∈ rounds,
        eval (hints s) r.1 = 0 ∨ eval (hints s) r.1 = 1) →
    HonestRun s t (Universal.switchedSumcheck claim count (rounds.map fun r => (r.1, some r.2))) (fun (x, u) b =>
      Ready u b ∧ u.sponge.pending = [] ∧ u.cursor.proof = [] ∧ u.reads = t.reads ∧ ListBound x.1 b ∧ ValBound x.2 b ∧
        ∀ w, Agrees w b → eval w x.2 = eval w claim)
  | [], s, _, _, hs, ht, honest, empty, proof, hc, _, _ => by
    rw [List.map_nil, switchedSumcheck_nil]
    exact HonestRun.pure hs honest _ ⟨ht, empty, proof, rfl, fun _ h => by simp at h, hc, fun _ _ => rfl⟩
  | (sel, p) :: rounds, s, t, claim, hs, ht, honest, empty, proof, hc, bounds, bools => by
    rw [List.map_cons, switchedSumcheck_cons]
    refine (switchedRound_empty hs ht honest empty proof count hc (bounds _ (by simp)).1 (bounds _ (by simp)).2
      (bools _ (by simp))).bind fun ⟨r, c⟩ u b hb hon sb ab ⟨hu, empty', proof', reads', hr, hc', kept⟩ => ?_
    have bounds' (x : Val × Val) (mem : x ∈ rounds) : ValBound x.1 b ∧ ValBound x.2 b :=
      ⟨valBound_grow (bounds x (by simp [mem])).1 sb, valBound_grow (bounds x (by simp [mem])).2 sb⟩
    have bools' (x : Val × Val) (mem : x ∈ rounds) : eval (hints b) x.1 = 0 ∨ eval (hints b) x.1 = 1 := by
      rw [eval_agrees (bounds x (by simp [mem])).1 (ab _ fun _ _ => rfl)]
      exact bools x (by simp [mem])
    refine (switchedSumcheck_empty rounds hb hu hon empty' proof' hc' bounds' bools').bind
      fun ⟨pt, y⟩ v d hd hon' bd ad ⟨hv, empty'', proof'', reads'', hpt, hy, value⟩ => ?_
    refine HonestRun.pure hd hon' _ ⟨hv, empty'', proof'', reads''.trans reads', fun x hx => ?_, hy, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact valBound_grow hr bd
      · exact hpt x hx
    · exact (value w hw).trans (kept w (ad w hw))

/-- Inside an inactive step a scalar read with padding gives the padding and keeps the reads flag off. -/
theorem nextScalarOr_padding {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (h : t.reads = false)
    (padding : E) :
    Replay s ((Transcript.nextScalarOr padding).run t) (fun (v, u) b =>
      Ready u b ∧ u.reads = false ∧ ValBound v b ∧ ∀ w, Agrees w b → eval w v = padding) := by
  have three {m : Type → Type} [Monad m] [LawfulMonad m] (f : UInt64 → m Word) :
      (words padding).mapM f = do return #v[← f padding.c0.lane, ← f padding.c1.lane, ← f padding.c2.lane] := by
    apply Vector.map_toArray_inj.mp
    simp [words]
  have run : ((Transcript.nextScalarOr padding).run t).run s = (((words padding).mapM Word.free).run s).bind
      fun (ws, c) => Option.map (fun ((_, u), b) => ((Val.fromLimbs ws, u), b))
        (((Transcript.observe (Val.fromLimbs ws)).run { t with front := t.front ++ ws.toArray }).run c) := by
    unfold Transcript.nextScalarOr
    simp [three, h, StateT.run_bind, StateT.run_monadLift, monadLift_self, Option.bind_assoc, Option.bind_map,
      ← Array.append_singleton, Array.append_assoc]
  obtain ⟨ws, c, frees, hc, sc, named⟩ := frees_replay (words padding) hs
  have hv : ValBound (Val.fromLimbs ws) c := fun _ e => by cases e; exact named.1
  obtain ⟨p, e, absorbed, he, ce, hp⟩ := absorb_replay hc (ht.1.lift sc) hv 1 ht.2
  refine ⟨(Val.fromLimbs ws, { t with front := t.front ++ ws.toArray, sponge := p }), e, ?_, he, sc.trans ce,
    ⟨hp.1, hp.2⟩, h, hv.lift ce, fun w hw => ?_⟩
  · rw [run, frees]
    simp [Transcript.observe, StateT.run_bind, StateT.run_monadLift, absorbed]
  · simpa [eval, Val.fromLimbs] using named_read named (ce.agrees hw)

/-- Scalar reads with padding inside an inactive step give their paddings. -/
private theorem paddings (pads : List E) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (h : t.reads = false) :
    Replay s ((pads.mapM Transcript.nextScalarOr).run t) (fun (xs, u) b =>
      Ready u b ∧ u.reads = false ∧ ListBound xs b ∧ ∀ w, Agrees w b → xs.map (eval w) = pads) := by
  induction pads generalizing s t with
  | nil => exact Replay.pure hs ⟨ht, h, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons pad pads ih =>
    rw [List.mapM_cons, StateT.run_bind]
    refine (nextScalarOr_padding hs ht h pad).bind fun ⟨v, u⟩ b hb e ⟨hu, hr, hv, value⟩ => ?_
    rw [StateT.run_bind]
    refine (ih hb hu hr).bind fun ⟨vs, u'⟩ c hc ec ⟨hu', hr', hvs, values⟩ => ?_
    refine Replay.pure hc ⟨hu', hr', fun y hy => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hv.lift ec
      · exact hvs y hy
    · simp [value w (ec.agrees hw), values w hw]

/-- Inside an inactive step the children of a tree read as its value, then ones. -/
theorem paddedTree_padding {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (h : t.reads = false)
    (value : Val) (n : Nat) :
    Replay s ((paddedTree value n).run t) (fun (xs, u) b => Ready u b ∧ u.reads = false ∧ ListBound xs b ∧
      ∀ w, Agrees w b → xs.map (eval w) = (List.range n).map fun k => if k = 0 then eval (hints s) value else 1) := by
  unfold paddedTree
  rw [StateT.run_bind]
  refine Replay.bind (P := fun r b => r = (eval (hints s) value, t) ∧ b = s)
    ⟨_, s, rfl, hs, ⟨le_rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => id⟩, rfl, rfl⟩ fun r b _ _ ⟨hr, hb⟩ => ?_
  subst r b
  have trees := paddings ((List.range n).map fun k => if k = 0 then eval (hints s) value else 1) hs ht h
  rw [List.mapM_map] at trees
  exact trees

end VerifierCircuit.Proof
