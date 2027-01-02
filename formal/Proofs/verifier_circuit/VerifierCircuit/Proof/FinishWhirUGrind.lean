module

public import VerifierCircuit.Proof.SwitchRecords
public import VerifierCircuit.Proof.MerkleHonestSteps

/-! # The guarded grind of a WHIR level for any hints

`grindCheckIf sel n` records from an allocated builder at any selector and any hints, as `grindCheck_runs` gives it
for `grindCheck`, and with the first query sample after it, it ends at a ready transcript (`grindSampleIf_records`).
Where the selector reads zero, the recording is honest for its own hints (`grindCheckIf_honestly`,
`grindSampleIf_honestly`): each guarded bit check is `sel * bit = 0`, so no nonce has to pass the grind. An inactive
step of a level ends with this tail, and `Honestly.honest` gives the honest end builder that `switched_lands_zero`
asks for.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A fold of lifted recordings runs the fold of the recordings and keeps the transcript. -/
theorem liftFold_run {α : Type} (g : α → Build Unit) (u : Transcript) (xs : List α) :
    (xs.foldlM (fun _ x => liftM (g x)) PUnit.unit : Walk PUnit).run u =
      (xs.foldlM (fun _ x => g x) PUnit.unit : Build PUnit) >>= fun r => pure (r, u) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.foldlM_cons, StateT.run_bind, ih]

private theorem challenge_offset (p : Sponge) : BuildReturns p.challenge (fun v => v.offset = 0) :=
  (add_offset _ _).imp fun _ h => by rw [h]; exact neg_add_cancel 0

private theorem absorbNonce_offset (p : Sponge) (v : Val) :
    BuildReturns (p.absorbNonce v) (fun r => ∀ c, r.2.ground = some c → c.offset = 0) := by
  unfold Sponge.absorbNonce
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun d =>
    (challenge_offset d).bind fun _ h => .pure fun c e => by cases e; exact h

private theorem sample_offset (p : Sponge) (hp : ∀ c, p.ground = some c → c.offset = 0) :
    BuildReturns p.sample (fun r => r.1.offset = 0) := by
  unfold Sponge.sample
  cases hg : p.ground with
  | some c => exact .pure (hp c hg)
  | none => exact BuildReturns.skip _ fun d => (challenge_offset d).bind fun _ h => .pure h

/-- A run that keeps the builder is honest. -/
private theorem stays_honestly {α : Type} {s : Builder} (hs : Allocated s) {f : Build α} {x : α}
    {pre : (Word → UInt64) → Prop} (run : f.run s = some (x, s)) :
    Honestly s f (fun a _ => a = x) (fun _ _ => True) pre :=
  ⟨x, s, run, hs, .refl s, rfl, fun _ _ h _ => ⟨h, trivial⟩⟩

/-- A guarded assertion at a selector that is not the constant one, on two values whose offsets cancel, is honest for
its recorded hints under a condition `pre` that makes its constraint `sel (a + b) = 0` hold. -/
theorem assertEqIf_honestly {s : Builder} (hs : Allocated s) {sel a b : Val} {pre : (Word → UInt64) → Prop}
    (one : sel ≠ .constant 1) (hsel : ValBound sel s) (ha : ValBound a s) (hb : ValBound b s)
    (ho : a.offset + b.offset = 0) (eq : ∀ w, Agrees w s → pre w → eval w sel * (eval w a + eval w b) = 0) :
    Honestly s (assertEqIf sel a b) (fun _ _ => True) (fun _ _ => True) pre := by
  unfold assertEqIf
  simp only [one, ↓reduceIte]
  split
  · exact Honestly.pure hs trivial fun _ _ _ => trivial
  refine ((Honestly.ofChecked (pre := pre) (add_checked hs ha hb) ((add_replay hs a b ha hb).imp
    fun _ _ _ _ _ => trivial)).withRun fun _ _ h => add_run_offset h).seq fun d t ht kt ⟨hd, od, _⟩ => ?_
  split
  · rename_i nonzero
    have cells : d.cells.isSome := by
      obtain ⟨_ | x, k⟩ := d
      · exact absurd (congrArg (Val.mk none) (od.trans ho)) nonzero
      · rfl
    have other (z : E) : d ≠ .constant z := fun e => by simp [e, Val.constant] at cells
    simp only [ne_eq, other, not_false_eq_true, guard_true, pure_bind]
    refine (stays_honestly ht (x := d.assigned (t.values[·]!)) rfl).seq fun _ u hu ku _ => ?_
    have hsu := valBound_grow hsel (kt.size.trans ku.size)
    have hdu := valBound_grow hd ku.size
    refine ((Honestly.ofChecked (mul_checked hu hsu hdu) ((mul_replay hu sel d hsu hdu).imp
      fun _ _ _ _ _ => trivial)).withRun fun _ _ h => mul_run_offset h).seq fun m r hr kr ⟨hm, om⟩ => ?_
    have m0 : m.offset = 0 := by rw [om]; split <;> simp [od, ho]
    refine Honestly.assertEq hr hm (constant_bound 0 r) ⟨fun _ => 0, by rw [eval_zero m0, eval_constant]⟩
      fun w hw ⟨⟨⟨hpre, e₁⟩, _⟩, e₂⟩ => ?_
    rw [e₂, e₁, eval_constant]
    exact eq w ((kt.trans (ku.trans kr)).agrees hw) hpre
  · exact Honestly.pure ht trivial fun _ _ _ => trivial

/-- The guarded grind records from an allocated builder at any selector and any hints, with a bounded sponge that
holds no challenge or a challenge with no offset. Where its selector reads zero it is honest for its recorded hints:
each assignment that agrees with the end values, satisfies the start state and reads the selector as zero satisfies
the end state. -/
theorem grindCheckIf_honestly {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    (hsel : ValBound sel s) (n : Nat) (hn : n ≤ 64) :
    Honestly s ((Transcript.grindCheckIf sel n).run t)
      (fun r b => SpongeBound r.2.sponge b ∧ ∀ c, r.2.sponge.ground = some c → c.offset = 0)
      (fun _ _ => True) (fun w => eval w sel = 0) := by
  by_cases h0 : n = 0
  · subst n
    refine ⟨((), t), s, ?_, hs, .refl s, ⟨ht.1, fun c hc => by rw [ht.2] at hc; cases hc⟩,
      fun _ _ h _ => ⟨h, trivial⟩⟩
    simp [Transcript.grindCheckIf, Transcript.grindCheck]
  obtain ⟨⟨v, q⟩, c, hv, hc, sc, bv, hq, _⟩ := next_replay hs t
  have hg : q.sponge.ground = none := by rw [hq]; exact ht.2
  have hps : SpongeBound q.sponge c := by rw [hq]; exact ht.1.lift sc
  obtain ⟨⟨i, p⟩, d, hi, hd, cd, bi, bp⟩ := nonce_replay hc hps bv hg
  have ground := (absorbNonce_offset q.sponge v).run hi
  have kd : Keeps s d := sc.keeps.trans cd.keeps
  have holds (w : Word → UInt64) (hw : Agrees w d) (h : Holds w s) : Holds w d :=
    have hc' : Holds w c := ⟨sc.raw w (cd.agrees hw) h.1, (sc.copies w).mpr h.2⟩
    ⟨cd.raw w hw hc'.1, (cd.copies w).mpr hc'.2⟩
  by_cases one : sel = .constant 1
  · subst one
    obtain ⟨ids, e, hb, _, _, _, checks⟩ := bits_replay hd i bi n hn
    refine ⟨((), { q with sponge := p }), e, ?_, checks.allocated, kd.trans ⟨checks.size, checks.values⟩,
      ⟨spongeBound_grow bp checks.size, ground⟩, fun w _ _ zero => absurd zero (by simp)⟩
    simp only [Transcript.grindCheckIf, ↓reduceIte, true_or, Transcript.grindCheck, h0,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc]
    simp only [hv, monadLift_self, discard, Option.bind_eq_bind, Option.bind_some, hi]
    change ((((fun _ : List Val => ()) <$> (liftM (bits i n) : Walk _)).run { q with sponge := p }).run d) = _
    simp [StateT.run_map, StateT.run_monadLift, hb]
  have whole : ¬ (sel = .constant 1 ∨ n = 0) := fun h => h.elim one h0
  obtain ⟨ids, e, hb, _, bounds, vals, checks⟩ := bits_replay hd i bi 0 (by omega)
  have ke : Keeps d e := ⟨checks.size, checks.values⟩
  have se : s.values.size ≤ e.values.size := kd.size.trans checks.size
  have loop : Honestly e (forIn ((ids.map Val.ofWord).take n) PUnit.unit fun bit _ => do
      assertEqIf sel bit (.constant 0); pure (ForInStep.yield PUnit.unit)) (fun _ _ => True) (fun _ _ => True)
      (fun w => eval w sel = 0) := by
    refine Honestly.loop _ _ _ (fun _ _ _ => True) (fun _ _ _ => True) checks.allocated trivial
      (fun _ _ _ => trivial) fun pre x rest _ r split hr kr _ => ?_
    have hx : x ∈ ids.map Val.ofWord :=
      List.mem_of_mem_take (split ▸ List.mem_append_right pre (List.mem_cons_self ..))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact (assertEqIf_honestly hr one (valBound_grow hsel (se.trans kr.size))
      (valBound_grow (ofWord_bound checks.allocated (bounds j hj)) kr.size) (constant_bound 0 r)
      (by simp [Val.ofWord, Val.fromLimbs, Val.constant]) fun w _ h => by rw [h.1, zero_mul]).seq
      fun _ r' hr' _ _ => Honestly.pure hr' ⟨_, rfl, trivial⟩ fun _ _ _ => ⟨_, rfl, trivial⟩
  obtain ⟨⟨⟩, b, loopRun, hb', kb, -, clause⟩ := loop
  refine ⟨((), { q with sponge := p }), b, ?_, hb', kd.trans (ke.trans kb),
    ⟨spongeBound_grow bp (checks.size.trans kb.size), ground⟩, fun w hw h zero => ⟨(clause w hw ?_ zero).1, trivial⟩⟩
  · simp only [bind_pure_comp, List.forIn_yield_eq_foldlM, id_map'] at loopRun
    simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_monadLift, bind_assoc]
    simp only [hv, monadLift_self, bind_pure_comp, List.forIn_yield_eq_foldlM, id_map', liftFold_run,
      StateT.run_map, Option.map_eq_map, StateT.run_pure, Option.pure_def, Option.bind_eq_bind, Option.bind_some, hi,
      hb, loopRun, Option.map_some]
  · have he : Agrees w e := kb.agrees hw
    have hd' := holds w (checks.agrees he) h
    have raw := checks.forward w he hd'.1
    exact ⟨raw, (checks.copies w (base_reads checks.allocated he) raw).mpr
      ⟨hd'.2, fun j hj => absurd hj (Nat.not_lt_zero j), vals w he⟩⟩

/-- The guarded grind records from an allocated builder at any selector and any hints. Its sponge is bounded and
holds no challenge or a challenge with no offset. -/
theorem grindCheckIf_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    (hsel : ValBound sel s) (n : Nat) (hn : n ≤ 64) :
    ∃ u b, ((Transcript.grindCheckIf sel n).run t).run s = some (((), u), b) ∧ Allocated b ∧
      s.values.size ≤ b.values.size ∧ SpongeBound u.sponge b ∧ ∀ c, u.sponge.ground = some c → c.offset = 0 :=
  let ⟨⟨⟨⟩, u⟩, b, run, hb, kb, ⟨hu, ground⟩, _⟩ := grindCheckIf_honestly hs ht hsel n hn
  ⟨u, b, run, hb, kb.size, hu, ground⟩

private theorem sample_run_offset {u v : Transcript} {b c : Builder} {x : Val}
    (ground : ∀ c, u.sponge.ground = some c → c.offset = 0)
    (run : (Transcript.sample.run u).run b = some ((x, v), c)) : x.offset = 0 := by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_monadLift, pure_bind,
    bind_assoc] at run
  obtain ⟨r, hr, re⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, re⟩ := Option.bind_eq_some_iff.mp re
  cases re
  exact (sample_offset u.sponge ground).run hr

/-- The guarded grind and the first query sample after it record from an allocated builder at any selector and any
hints, and end at a ready transcript with a bounded sample of no offset. -/
theorem grindSampleIf_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    (hsel : ValBound sel s) (n : Nat) (hn : n ≤ 64) :
    RecordingStage s t (do Transcript.grindCheckIf sel n; Transcript.sample)
      (fun v b => ValBound v b ∧ v.offset = 0) := by
  obtain ⟨u, b, run, hb, sb, hu, ground⟩ := grindCheckIf_records hs ht hsel n hn
  obtain ⟨⟨v, u'⟩, c, run', hc, bc, ready, hv⟩ := sample_stage hb hu
  refine ⟨v, u', c, ?_, hc, sb.trans bc.size, ready, hv, sample_run_offset ground run'⟩
  simp [StateT.run_bind, run, run']

end VerifierCircuit.Proof
