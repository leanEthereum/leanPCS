module

public import VerifierCircuit.Proof.WhirLevelUForwardSwitch
public import VerifierCircuit.Proof.WalkForwardGrind
import LeanPcs.Field
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirForward

/-! # The guarded grind from an accepting stock run

Where the hint of its selector is one, `grindCheckIf` replays the stock grind (`grindCheckIf_forward`,
`grindIfSample_forward` with the sample after it). Where the hint is zero, it records honestly from any proof, since
each guarded equality has the selector zero (`grindCheckIf_zero_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The grind and its guarded form keep the units and the reads flag, and append front words. -/
private theorem KeepsUnits.grindCheckIf (sel : Val) (n : Nat) : KeepsUnits (Transcript.grindCheckIf sel n) := by
  unfold Transcript.grindCheckIf
  split
  · exact KeepsUnits.grindCheck n
  by_cases h : n ≤ 64
  swap
  · refine ⟨fun {s b t u a} run => ?_⟩
    simp [guard, h, StateT.run_failure, Option.failure_eq_none] at run
  simp only [guard, h, ↓reduceIte, pure_bind]
  have tail (x : Word) : KeepsUnits (do
      let bs ← (liftM (bits x 0) : Walk (List Val))
      ForIn.forIn (List.take n bs) PUnit.unit fun bit (_ : PUnit) => do
        (liftM (assertEqIf sel bit (.constant 0)) : Walk Unit)
        Pure.pure (ForInStep.yield PUnit.unit)
      Pure.pure ()) :=
    (KeepsUnits.lift _).bind fun _ => (KeepsUnits.forIn (fun _ _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _) _ _).bind fun _ => KeepsUnits.pure _
  refine KeepsUnits.next.bind fun nonce => ⟨fun {s b t u a} run => ?_⟩
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨x, sp⟩, c⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  exact (tail x).run (t := { t with sponge := sp }) (s := c) (b := b) (u := u) (a := a)
    (by simpa only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure, bind_assoc, pure_bind]
      using run)

/-- `Val.assertEq` records honestly where the two values read equal at each agreeing assignment. -/
theorem assertEq_honest {s : Builder} (hs : Allocated s) (hon : Honest s) {a b : Val} (ha : ValBound a s)
    (hb : ValBound b s) (right : ∀ w, Agrees w s → eval w a = eval w b) :
    ∃ d, (a.assertEq b).run s = some ((), d) ∧ Allocated d ∧ Honest d ∧ s.values.size ≤ d.values.size ∧
      ∀ w, Agrees w d → Agrees w s := by
  obtain ⟨d, re, law⟩ := assertEq_replay hs ha hb (right _ (fun _ _ => rfl))
  refine ⟨d, re, law.allocated, fun w hw => ?_, law.size, fun _ hw => law.checks.agrees hw⟩
  have prior := hon w (law.checks.agrees hw)
  have raw := law.raw_write w hw prior.1
  have base : Base w := base_reads law.allocated hw
  exact ⟨raw, (law.copies w base.fields.1 raw).mpr ⟨prior.2, right w (law.checks.agrees hw)⟩⟩

/-- The guarded equality of a value with cells and the constant zero records honestly where the selector times the
value reads zero at each agreeing assignment. -/
private theorem assertEqIf_honest {s : Builder} (hs : Allocated s) (hon : Honest s) {sel a : Val}
    (hsel : ValBound sel s) (ha : ValBound a s) (cells : a.cells ≠ none)
    (zero : ∀ w, Agrees w s → eval w sel * eval w a = 0) :
    ∃ d, (assertEqIf sel a (.constant 0)).run s = some ((), d) ∧ Allocated d ∧ Honest d ∧
      s.values.size ≤ d.values.size ∧ ∀ w, Agrees w d → Agrees w s := by
  unfold assertEqIf
  split
  · rename_i h
    subst h
    exact assertEq_honest hs hon ha (constant_bound 0 s) fun w hw => by
      simpa [eval_constant] using zero w hw
  split
  · exact ⟨s, rfl, hs, hon, le_rfl, fun _ h => h⟩
  obtain ⟨cs, k⟩ := a
  obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp cells
  have diff : (Val.add ⟨some x, k⟩ (.constant 0)).run s = some (⟨some x, k + 0⟩, s) := rfl
  obtain ⟨m, b, mr, hb, eb, hm⟩ := mul_replay hs sel ⟨some x, k⟩ hsel ha
  have honB := eb.honest hon
  have value (w : Word → UInt64) (hw : Agrees w b) : eval w m = 0 := by
    have base := baseWords_of hb hw
    rw [((mul_reads w base.oneExt base.zeroExt sel _).read mr (honB w hw).1).2]
    exact zero w (eb.agrees hw)
  obtain ⟨d, dr, hd', hond, sd, ad⟩ := assertEq_honest hb honB hm (constant_bound 0 b)
    fun w hw => by rw [value w hw, eval_constant]
  have dr' : (m.assertEq ⟨none, 0⟩).run b = some ((), d) := dr
  refine ⟨d, ?_, hd', hond, eb.size.trans sd, fun w hw => eb.agrees (ad w hw)⟩
  simp only [StateT.run_bind, diff, ne_eq]
  simp [Val.value, Val.constant, StateT.run_bind, mr, dr']

/-- A loop of guarded equalities with the constant zero keeps the transcript, and records honestly where the selector
times each value reads zero at each agreeing assignment. -/
private theorem assertEqIfs_honest {sel : Val} (t : Transcript) : ∀ (bs : List Val) {s : Builder}, Allocated s →
    Honest s → ValBound sel s → (∀ x ∈ bs, ValBound x s ∧ x.cells ≠ none) →
    (∀ w, Agrees w s → ∀ x ∈ bs, eval w sel * eval w x = 0) →
    ∃ d, ((List.foldlM (fun (_ : Unit) bit => (liftM (assertEqIf sel bit (.constant 0)) : Walk Unit)) ()
        bs).run t).run s = some (((), t), d) ∧ Allocated d ∧ Honest d ∧ s.values.size ≤ d.values.size ∧
      ∀ w, Agrees w d → Agrees w s
  | [], s, hs, hon, _, _, _ => ⟨s, rfl, hs, hon, le_rfl, fun _ h => h⟩
  | x :: bs, s, hs, hon, hsel, hb, zero => by
    obtain ⟨d, dr, hd, hond, sd, ad⟩ := assertEqIf_honest hs hon hsel (hb x (by simp)).1 (hb x (by simp)).2
      fun w hw => zero w hw x (by simp)
    obtain ⟨e, er, he, hone, se, ae⟩ := assertEqIfs_honest t bs hd hond (valBound_grow hsel sd)
      (fun y hy => ⟨valBound_grow (hb y (by simp [hy])).1 sd, (hb y (by simp [hy])).2⟩)
      fun w hw y hy => zero w (ad w hw) y (by simp [hy])
    refine ⟨e, ?_, he, hone, sd.trans se, fun w hw => ad w (ae w hw)⟩
    simp [List.foldlM_cons, StateT.run_bind, StateT.run_monadLift, dr, er]

/-- A grind whose selector is not a constant one records honestly from a ready sponge where, at each agreeing
assignment, the selector reads zero or the proof starts with a nonce whose grind word has its low `n` bits zero. It
reads the nonce as `next` does and leaves the absorbed sponge. -/
private theorem grindCheckIf_core {s : Builder} {t : Transcript} {sel : Val} {n : Nat}
    (whole : ¬(sel = .constant 1 ∨ n = 0)) (width : n ≤ 64) (hs : Allocated s) (ht : Ready t s) (hon : Honest s)
    (hsel : ValBound sel s)
    (good : ∀ w, Agrees w s → eval w sel = 0 ∨ ∃ nonce rest, takeScalar t.cursor.proof = some (nonce, rest) ∧
      powOk n (Id.run (absorbNonce (m := Id) keccakF1600 (readSponge w t.sponge) nonce)).1 = true) :
    ∃ v x c i p f, (Transcript.next.run t).run s = some ((v, x), c) ∧ x.sponge = t.sponge ∧
      (∀ nonce rest, takeScalar t.cursor.proof = some (nonce, rest) →
        x.cursor = ⟨rest, t.cursor.exhausted⟩ ∧ ∀ w, Agrees w c → eval w v = nonce) ∧
      ((Transcript.grindCheckIf sel n).run t).run s = some (((), { x with sponge := p }), f) ∧ Allocated f ∧
      Honest f ∧ c.values.size ≤ f.values.size ∧ Extends s c ∧ (∀ w, Agrees w f → Agrees w c) ∧
      SpongeBound p f ∧ ∀ w, Agrees w f → (w i, readSponge w p) =
        Id.run (absorbNonce (m := Id) keccakF1600 (readSponge w t.sponge) (eval w v)) := by
  have hn : n ≤ 64 := width
  obtain ⟨⟨v, x⟩, c, scalar, hc, sc, hv, sp, raw⟩ := next_replay hs t
  have hg : x.sponge.ground = none := sp ▸ ht.2
  obtain ⟨⟨i, p⟩, d, absorb, hd, cd, hi, hp⟩ := nonce_replay hc (sp ▸ ht.1.lift sc) hv hg
  have honC := sc.honest hon
  have honD := cd.honest honC
  have nonceState (w : Word → UInt64) (hw : Agrees w d) : (w i, readSponge w p) =
      Id.run (absorbNonce (m := Id) keccakF1600 (readSponge w t.sponge) (eval w v)) := by
    have one := (hw 1 hd.base).trans hd.one
    have zero := (hw 0 (by have := hd.base; omega)).trans hd.zero
    have state := ((absorbNonce_reads w zero one x.sponge v hg).read absorb (honD w hw).1).2
    simpa only [sp] using state
  obtain ⟨ids, e, bitsRun, len, bound, word, laws⟩ := bits_replay hd i hi 0 (by omega)
  have honE : Honest e := by
    intro w hw
    have prior := honD w (laws.agrees hw)
    have rawE := laws.forward w hw prior.1
    have base : Base w := ⟨(hw 0 (by have := laws.allocated.base; omega)).trans laws.allocated.zero,
      (hw 1 laws.allocated.base).trans laws.allocated.one⟩
    exact ⟨rawE, (laws.copies w base rawE).mpr ⟨prior.2, fun j hj => absurd hj (Nat.not_lt_zero j), word w hw⟩⟩
  have agreesE (w : Word → UInt64) (hw : Agrees w e) : Agrees w s := sc.agrees (cd.agrees (laws.agrees hw))
  have zeros (w : Word → UInt64) (hw : Agrees w e) : ∀ y ∈ (ids.map Val.ofWord).take n, eval w sel * eval w y = 0 := by
    intro y hy
    rcases good w (agreesE w hw) with off | ⟨nonce, rest, cut, pass⟩
    · rw [off, zero_mul]
    obtain ⟨-, named⟩ := raw nonce rest cut
    have wi : w i = (Id.run (absorbNonce (m := Id) keccakF1600 (readSponge w t.sponge) nonce)).1 := by
      have h := congrArg Prod.fst (nonceState w (laws.agrees hw))
      rwa [named w (cd.agrees (laws.agrees hw))] at h
    have low : (w i).toNat % 2 ^ n = 0 := by rw [wi]; exact of_decide_eq_true pass
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    simp only [List.length_take, List.length_map, Nat.lt_min] at hj
    have hz : w 0 = 0 := (hw 0 (by have := laws.allocated.base; omega)).trans laws.allocated.zero
    rw [List.getElem_take, List.getElem_map, ofWord_eval w hz]
    have bit := congrArg (·[j]?) (word w hw)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj.2, Option.map_some, bitValues,
      List.getElem?_range hj.2, Nat.zero_add, Option.some.injEq] at bit
    have tb : (w i).toNat.testBit j = false := by
      have h := congrArg (fun z => z.testBit j) low
      simpa [Nat.testBit_mod_two_pow, hj.1] using h
    rw [bit, tb]
    simp only [bitWord, Bool.false_eq_true, ↓reduceIte, mul_eq_zero]
    exact Or.inr LeanVM.Parameters.ofK_zero
  obtain ⟨f, loop, hf, honF, sf, af⟩ := assertEqIfs_honest { x with sponge := p } ((ids.map Val.ofWord).take n)
    laws.allocated honE (valBound_grow hsel (sc.size.trans (cd.size.trans laws.size)))
    (fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      exact ⟨ofWord_bound laws.allocated (bound k hk), by simp [Val.ofWord, Val.fromLimbs]⟩) zeros
  refine ⟨v, x, c, i, p, f, scalar, sp, fun nonce rest cut => raw nonce rest cut, ?_, hf, honF,
    cd.size.trans (laws.size.trans sf), sc, fun w hw => cd.agrees (laws.agrees (af w hw)), ?_,
    fun w hw => nonceState w (laws.agrees (af w hw))⟩
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte, guard, hn, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    simp [scalar, absorb, bitsRun, loop]
  · exact ⟨fun j h => (hp.state j h).trans_le (laws.size.trans sf), fun z h => valBound_grow (hp.pending z h)
      (laws.size.trans sf), fun z h => valBound_grow (hp.ground z h) (laws.size.trans sf)⟩

/-- Where the stock grind accepts, the guarded grind replays it and leaves the challenge of the nonce retained, for any
selector. -/
private theorem grindCheckIf_forward {s : Builder} {t : Transcript} {q q' : VerifierProgramState} {sel : Val} (n : Nat)
    (width : n ≤ 64) (hsel : ValBound sel s) (sync : Synchronized s t q)
    (run : stockRun (VerifierProgram.grindProofOfWork n) q = some ((), q')) :
    ∃ u b, ((Transcript.grindCheckIf sel n).run t).run s = some (((), u), b) ∧ ForwardPrefix s t b u ∧
      SpongeSynchronized b u q' := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]
    exact grindCheck_forward n width sync run
  have zero : n ≠ 0 := fun h => whole (.inr h)
  have ground : q.sponge.ground = none := by
    rw [sync.sponge (hints s) (fun _ _ => rfl)]
    simp [readSponge, sync.ready.2]
  cases cut : takeScalar q.proof with
  | none => simp [stockRun, VerifierProgram.grindProofOfWork, zero, LeanVM.Protocol.Compile.run, cut] at run
  | some pair =>
    obtain ⟨nonce, rest⟩ := pair
    let result := Id.run (absorbNonce (m := Id) keccakF1600 q.sponge nonce)
    have form : (if powOk n result.1 then some
        ((), { q with sponge := result.2, proof := rest, read.scalars := q.read.scalars ++ [nonce] }) else none) =
        some ((), q') := by
      simp only [stockRun, VerifierProgram.grindProofOfWork, zero, ite_false, LeanVM.Protocol.Compile.run, cut, ground,
        bind] at run
      split at run
      rename_i pow sponge eq
      have pair : result = (pow, sponge) := eq
      rw [pair]
      exact run
    by_cases pass : powOk n result.1 = true
    · rw [ite_eq_left pass] at form
      have out := congrArg Prod.snd (Option.some.inj form)
      change _ = q' at out
      subst q'
      have cut' : takeScalar t.cursor.proof = some (nonce, rest) := sync.proof ▸ cut
      obtain ⟨v, x, c, i, p, f, scalar, sp, raw, rep, hf, honF, cf, sc, fc, hp, nonceState⟩ :=
        grindCheckIf_core whole width sync.allocated sync.ready sync.honest hsel fun w hw =>
          Or.inr ⟨nonce, rest, cut', by rw [← sync.sponge w hw]; exact pass⟩
      obtain ⟨cur, named⟩ := raw nonce rest cut'
      let cells := x.front.toList.drop t.front.size
      have front (w : Word → UInt64) (hw : Agrees w f) :
          x.front.toList = t.front.toList ++ cells ∧ frontBytes w cells = nonce.toBytes := by
        have hc := (sc.honest sync.honest) w (fc w hw)
        obtain ⟨_, fs, app, _, bytes⟩ := (next_prefix w t).read scalar hc.1
        have same : cells = fs := by simp [cells, app]
        exact ⟨same ▸ app, same ▸ (bytes.trans (congrArg E.toBytes (named w (fc w hw))))⟩
      refine ⟨{ x with sponge := p }, f, rep, ⟨sc.size.trans cf, fun w hw => sc.agrees (fc w hw), cells,
        (front (hints f) (fun _ _ => rfl)).1, fun w hw => ?_⟩,
        ⟨hf, hp, honF, by simp [cur], by simpa [cur] using sync.live, fun w hw => ?_⟩⟩
      · simpa only [cur, (front w hw).2] using sync.proof.symm.trans (scalar_read_bytes cut)
      · have h := congrArg Prod.snd (nonceState w hw)
        rw [named w (fc w hw), ← sync.sponge w (sc.agrees (fc w hw))] at h
        exact h.symm
    · simp [pass] at form

/-- Where the selector reads zero, the guarded grind records honestly from any proof. -/
theorem grindCheckIf_zero_forward {s : Builder} {t : Transcript} {sel : Val} (n : Nat) (width : n ≤ 64)
    (hs : Allocated s)
    (ht : Ready t s) (hon : Honest s) (hsel : ValBound sel s) (zero : eval (hints s) sel = 0) :
    ∃ u b, ((Transcript.grindCheckIf sel n).run t).run s = some (((), u), b) ∧ Allocated b ∧
      s.values.size ≤ b.values.size ∧ (∀ w, Agrees w b → Agrees w s) ∧ Honest b ∧ SpongeBound u.sponge b := by
  by_cases n0 : n = 0
  · subst n0
    refine ⟨t, s, ?_, hs, le_rfl, fun _ h => h, hon, ht.1⟩
    simp [Transcript.grindCheckIf, Transcript.grindCheck]
  have c1 : sel ≠ .constant 1 := by
    rintro rfl
    simp at zero
  obtain ⟨v, x, c, i, p, f, -, -, -, rep, hf, honF, cf, sc, fc, hp, -⟩ :=
    grindCheckIf_core (by tauto) width hs ht hon hsel fun w hw => Or.inl ((eval_agrees hsel hw).trans zero)
  exact ⟨_, f, rep, hf, sc.size.trans cf, fun w hw => sc.agrees (fc w hw), honF, hp⟩

/-- The guarded grind and the sample after it replay the stock grind and its first sample. -/
theorem grindIfSample_forward (s : Builder) (t : Transcript) {sel : Val} (n : Nat) (width : n ≤ 64)
    (hsel : ValBound sel s) :
    ForwardU s t (do Transcript.grindCheckIf sel n; Transcript.sample)
      (do VerifierProgram.grindProofOfWork n; VerifierProgram.sampleChallenge) ValBound
      (fun w v y => eval w v = y) := by
  refine Forward.toU ⟨fun {q q' y} sync actual => ?_⟩ ((KeepsUnits.grindCheckIf sel n).bind fun _ => KeepsUnits.sample)
  change stockRun (_ >>= _) q = _ at actual
  rw [stockRun_bind] at actual
  obtain ⟨⟨⟨⟩, mid⟩, left, right⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨u, b, step, pre, waiting⟩ := grindCheckIf_forward n width hsel sync left
  obtain ⟨v, tr, d, rest, pref, out, bv, eq⟩ := sample_pending_forward waiting right
  refine ⟨v, tr, d, ?_, pre.trans pref, out, bv, eq⟩
  change ((((Transcript.grindCheckIf sel n).run t).run s).bind _) = _
  rw [step]
  exact rest

end VerifierCircuit.Proof
