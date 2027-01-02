module

public import VerifierCircuit.Proof.FinishWhirUClassesQueriesSwitch
import VerifierCircuit.Proof.FinishComputedTranscript
import VerifierCircuit.Proof.FinishReadOrigins
import VerifierCircuit.Proof.FinishFrontCoverage
import VerifierCircuit.Proof.FinishQueue

/-! # Copy classes of the two branches of a WHIR level

A residual block reads four scalars. Where its selector is not a constant, the selection gives data values with no
offset, and the reads cover each word that the sponge held before (`block_classes`). The guarded grind covers each word
that the sponge holds and retains a data value with no offset (`grindCheckIf_classes`). So the branch of the last level
gives a residual and a first query sample of data values with no offset (`lastBranch_classes`), and the branch of
another level gives its value and its first query sample in the same form (`nextBranch_classes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

private theorem scalarStep {s b : Builder} {tr u : Transcript} {v : Val} (queue : QueueReady tr.sponge)
    (run : (Transcript.nextScalar.run tr).run s = some ((v, u), b)) :
    (∀ w, Backed s tr.sponge w → CoveredWord b w) ∨ u.sponge.pending.length = tr.sponge.pending.length + 1 := by
  obtain ⟨x, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d, rfl, sp, _⟩ := next_cells read
  obtain ⟨⟨⟩, p', c', obs, done⟩ := seqWalk (f := Transcript.observe _) rest
  cases done
  have g₁ := (next_ports tr).eq read
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at obs
  obtain ⟨⟨q, e⟩, absorb, h⟩ := Option.bind_eq_some_iff.mp obs
  cases h
  rw [sp] at absorb
  cases ground : tr.sponge.ground with
  | some _ => simp [Sponge.absorb, ground, Option.failure_eq_none] at absorb
  | none =>
    by_cases full : tr.sponge.pending.length = 4
    · simp only [Sponge.absorb, ground, Option.isNone_none, guard_true, pure_bind, full, ite_true] at absorb
      obtain ⟨⟨sp', t'⟩, duplex, done⟩ := Option.bind_eq_some_iff.mp absorb
      cases done
      exact .inl fun w h => duplex_flush queue.rate duplex (backed_lift g₁ h)
    · simp [Sponge.absorb, ground, full] at absorb
      obtain ⟨rfl, rfl⟩ := absorb
      exact .inr (by simp)

private theorem scalarsCover : ∀ (xs : List Nat) {s b : Builder} {tr u : Transcript} {vs : List Val},
    QueueReady tr.sponge → 5 ≤ tr.sponge.pending.length + xs.length →
    ((xs.mapM fun _ => Transcript.nextScalar).run tr).run s = some ((vs, u), b) →
    ∀ w, Backed s tr.sponge w → CoveredWord b w
  | [], _, _, _, _, _, queue, many, _ => by have := queue.rate; simp at many; omega
  | x :: xs, s, b, tr, u, vs, queue, many, run => by
    rw [List.mapM_cons] at run
    obtain ⟨a, p, c, head, rest⟩ := seqWalk run
    obtain ⟨as, q, e, tail, last⟩ := seqWalk rest
    cases last
    have gt := ((keepPorts_list (m := Walk) xs fun _ => scalar_ports) p).eq tail
    rcases scalarStep queue head with cover | longer
    · exact fun w h => gt.covered (cover w h)
    · obtain ⟨step, -, -⟩ := buffered_scalar queue head
      have := scalarsCover xs step.queue (by simp at many; omega) tail
      exact fun w h => this w (step.keep w h)

/-- Four scalar reads from a ready queue cover each word that the sponge held before. -/
private theorem blockCover {s b : Builder} {tr u : Transcript} {vs : List Val} (queue : QueueReady tr.sponge)
    (run : ((Transcript.nextScalars 4).run tr).run s = some ((vs, u), b)) :
    ∀ w, Backed s tr.sponge w → CoveredWord b w := by
  by_cases empty : tr.sponge.pending = []
  · have g := ((keepPorts_list (m := Walk) _ fun _ => scalar_ports) tr).eq run
    rintro w (cover | ⟨_, _, m, _⟩)
    · exact g.covered cover
    · simp [empty] at m
  · unfold Transcript.nextScalars at run
    exact scalarsCover _ queue (by have := List.length_pos_of_ne_nil empty; simp; omega) run

/-- The selection of two lists keeps the classes and gives data values with no offset where the selection of each pair
does. -/
theorem Mux.list_data {on keep : List Val} {sel : Val} {s : Builder} (hs : ForestReady s)
    (each : ∀ a ∈ on, ∀ k ∈ keep, ∀ b, ForestReady b → RecordingGrowth s b →
      InputRun b (mux sel a k) (fun v c => DataValue c v ∧ v.offset = 0)) :
    InputRun s (Mux.mux on sel keep) (fun vs b => ∀ v ∈ vs, DataValue b v ∧ v.offset = 0) := by
  show InputRun s (do guard (on.length = keep.length); (on.zip keep).mapM fun x => Mux.mux x.1 sel x.2) _
  refine (InputRun.quiet hs (keepPorts_guard _) (Pins.Quietly.guard _) (P := fun _ b => RecordingGrowth s b)
    fun r => (keepPorts_guard _).eq r).bind fun _ b g _ => ?_
  exact InputRun.mapM _ _ _ (g.forest hs) (fun h hc gc => ⟨h.1.grow hc gc, h.2⟩) fun x m c hc gc =>
    each x.1 (List.of_mem_zip m).1 x.2 (List.of_mem_zip m).2 c hc (growthInvariant.trans g gc)

/-- A residual block keeps the classes of the input words and a ready queue with no retained challenge, and keeps each
word that the sponge backs. Each value of the block is a data value with no offset or a value of words that the sponge
backs. -/
theorem block_classes (sel : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (clear : tr.sponge.ground = none) :
    InputWalk s tr (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
      (fun vs u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ (∀ w, Backed s tr.sponge w → Backed b u.sponge w) ∧
        ∀ v ∈ vs, DataValue b v ∧ v.offset = 0 ∨ BufferedVal b u v) := by
  have scalars : PortsKept (Transcript.nextScalars 4) := keepPorts_list _ fun _ => scalar_ports
  refine InputWalk.switched (P := fun vs u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧
      (∀ w, Backed s tr.sponge w → Backed b u.sponge w) ∧ (∀ w, Backed s tr.sponge w → CoveredWord b w) ∧
      ∀ v ∈ vs, BufferedVal b u v) hs
    (fun a => Mux.list_classes (fun x y => Mux.val_ports x sel y) (fun x y => Pins.Mux.val_quiet x sel y) a _)
    (fun tr' e => InputWalk.quiet hs scalars (Pins.Transcript.nextScalars_quiet 4) fun r => ?_)
    (fun _ _ _ _ ⟨q, c, k, _, h⟩ => ⟨q, c, k, fun v m => .inr (h v m)⟩)
    (fun _ => ⟨queue, clear, fun _ => id, fun v m => .inl (by
      rw [List.eq_of_mem_replicate m]; exact ⟨ComputedVal.none rfl, rfl⟩)⟩) ?_
  · rw [← e]
    obtain ⟨step, vals, gr⟩ := buffered_scalars 4 (e ▸ queue) r
    exact ⟨step.queue, gr (e ▸ clear), step.keep, blockCover (e ▸ queue) r, vals⟩
  · rintro one - x v c sp d y t u g ⟨q, -, -, cover, vals⟩ hsp hy eu
    obtain ⟨qs, cs⟩ := mux_queue q clear hsp
    have gd := (Mux.sponge_ports _ _ _).eq hsp
    have hd := gd.forest (g.forest hs)
    obtain ⟨gt, -, outs⟩ := (Mux.list_data (on := x) (keep := List.replicate 4 (Val.constant 0)) hd
      fun a ma k mk b hb gb => InputRun.quiet hb (mux_ports _ _ _) (Pins.mux_quiet _ _ _) fun r => by
        rw [List.eq_of_mem_replicate mk] at r
        obtain ⟨_, rfl, -⟩ := vals a ma
        exact computed_muxZero one rfl r).run hy
    exact ⟨eu ▸ qs, eu ▸ cs, fun w h => .inl ((growthInvariant.trans gd gt).covered (cover w h)),
      fun v m => .inl (outs v m)⟩

private theorem nonceGround {s b : Builder} {p q : Sponge} {v : Val} {j : Word}
    (run : (p.absorbNonce v).run s = some ((j, q), b)) :
    CoveredWord b j ∧ ∀ c, q.ground = some c → DataValue b c ∧ c.offset = 0 := by
  obtain ⟨cover, ground⟩ := groundNonce run
  refine ⟨cover, fun c hc => ⟨ground c hc, ?_⟩⟩
  simp only [Sponge.absorbNonce, StateT.run_bind] at run
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨sp, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨cv, _⟩, challenge, last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  cases hc
  unfold Sponge.challenge at challenge
  simpa [Val.fromLimbs] using (add_offset _ _).run challenge

private theorem nonceRun {s c a : Builder} {tr p : Transcript} {y : Val} {j : Word} {q : Sponge}
    (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (read : (Transcript.next.run tr).run s = some ((y, p), c))
    (nonce : (p.sponge.absorbNonce y).run c = some ((j, q), a)) :
    RecordingGrowth s a ∧ InputClassesKept s a ∧ CoveredWord a j ∧ QueueReady q ∧
      (∀ v, q.ground = some v → DataValue a v ∧ v.offset = 0) ∧ ∀ w, Backed s tr.sponge w → CoveredWord a w := by
  obtain ⟨d, rfl, sp, _⟩ := next_cells read
  have one := (next_ports tr).eq read
  have hc := one.forest hs
  have two := (show KeepsPorts _ from nonce_ports p.sponge _).eq nonce
  obtain ⟨empty, cover⟩ := nonce_flushes (sp ▸ queue) nonce
  obtain ⟨word, ground⟩ := nonceGround nonce
  have quiet₁ := Pins.Transcript.next_quiet tr read hs.allocated.size
  have quiet₂ := Pins.Sponge.absorbNonce_quiet _ _ nonce hc.allocated.size
  exact ⟨growthInvariant.trans one two, fun w _ h => (h.quiet hs one quiet₁).quiet hc two quiet₂, word,
    ⟨by simp [empty], fun _ => empty⟩, ground, fun w h => cover w (.inl (sp ▸ backed_lift one h))⟩

/-- The guarded grind of at least one bit keeps the classes of the input words, ends at a ready queue whose retained
challenge is a data value with no offset, and covers each word that the sponge backs, at any selector. -/
theorem grindCheckIf_classes (sel : Val) {n : Nat} (pos : 0 < n) {s : Builder} {tr : Transcript}
    (hs : ForestReady s) (queue : QueueReady tr.sponge) :
    InputWalk s tr (Transcript.grindCheckIf sel n) (fun _ u b => QueueReady u.sponge ∧
      (∀ c, u.sponge.ground = some c → DataValue b c ∧ c.offset = 0) ∧
        ∀ w, Backed s tr.sponge w → CoveredWord b w) := by
  constructor; intro x u t run
  have nz : n ≠ 0 := Nat.pos_iff_ne_zero.mp pos
  by_cases whole : sel = .constant 1 ∨ n = 0
  · obtain rfl := whole.resolve_right nz
    simp only [Transcript.grindCheckIf, true_or, ↓reduceIte, Transcript.grindCheck, nz] at run
    obtain ⟨y, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
    obtain ⟨⟨⟨j, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
    change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {p with sponge := q}).run a) = _ at done
    simp only [StateT.run_map, StateT.run_monadLift, StateT.run_bind, StateT.run_pure] at done
    cases bs : (bits j n).run a with
    | none => simp [bs] at done
    | some pair =>
      obtain ⟨vs, e⟩ := pair
      simp [bs] at done
      obtain ⟨rfl, rfl⟩ := done
      obtain ⟨g, k, word, qq, ground, cover⟩ := nonceRun hs queue read nonce
      have ha := g.forest hs
      have g₃ := (bits_ports j n).eq bs
      exact ⟨growthInvariant.trans g g₃, k.trans g (computed_bits ha (.inr (.inr (.inl word))) bs), qq,
        fun v h => (ground v h).imp (·.grow ha g₃) id, fun w h => g₃.covered (cover w h)⟩
  by_cases hn : n ≤ 64
  swap
  · simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure, Option.failure_eq_none] at run
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind] at run
  obtain ⟨y, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨j, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨bs, a'⟩, bitsRun, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨⟨_, u'⟩, b'⟩, loop, done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  obtain ⟨g, k, word, qq, ground, cover⟩ := nonceRun hs queue read nonce
  have ha := g.forest hs
  have g₃ := (bits_ports j 0).eq bitsRun
  have ha' := g₃.forest ha
  have k₃ := computed_bits ha (.inr (.inr (.inl word))) bitsRun
  refine (fun (h : RecordingGrowth a' b' ∧ InputClassesKept a' b' ∧ u' = {p with sponge := q}) => ?_)
    ((?tail : InputWalk a' {p with sponge := q} _ (fun _ v _ => v = {p with sponge := q})).run loop)
  case tail =>
    refine InputWalk.loop _ _ _ (fun _ v _ => v = {p with sponge := q}) ha' rfl fun bit _ _ v c hc e => ?_
    subst e
    refine (InputWalk.lift (assertEqIf_ports _ _ _) (P := fun _ v _ => v = {p with sponge := q}) fun r =>
      ⟨fun j _ h => ((assertEqIf_classes _ _ fun _ => rfl) hc r).2 j h, rfl⟩).bind fun _ v _ _ e => ?_
    subst e
    exact InputWalk.pure rfl
  obtain ⟨g₄, k₄, rfl⟩ := h
  have all := growthInvariant.trans g₃ g₄
  exact ⟨growthInvariant.trans g all, k.trans g (k₃.trans g₃ k₄), qq,
    fun v h => (ground v h).imp (·.grow ha all) id, fun w h => all.covered (cover w h)⟩

/-- A selection of two pairs is the selection of the first entries and then of the second entries. -/
theorem Mux.prod_run {α β : Type} [Mux α] [Mux β] {a k : α} {b l : β} {sel : Val} {s t : Builder} {y : α × β}
    (run : (Mux.mux (a, b) sel (k, l)).run s = some (y, t)) :
    ∃ y₁ y₂ e, (Mux.mux a sel k).run s = some (y₁, e) ∧ (Mux.mux b sel l).run e = some (y₂, t) ∧ y = (y₁, y₂) := by
  change ((do return (← Mux.mux a sel k, ← Mux.mux b sel l)) : Build _).run s = _ at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨y₁, e⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨y₂, e'⟩, second, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact ⟨y₁, y₂, e, first, second, rfl⟩

/-- The branch of the last level keeps the classes of the input words and a ready queue with no retained challenge, and
gives a residual and a first query sample of data values with no offset, at any selectors. -/
theorem lastBranch_classes (last : Val) (blocks : List Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) :
    InputWalk s tr (Transcript.switched last (List.replicate (4 * blocks.length) (Val.constant 0), Val.constant 0) (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf last LeanVM.Parameters.Whir.queryGrindingBits
      return (residual.flatten, ← Transcript.sample)))
      (fun p u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ (∀ v ∈ p.1, DataValue b v ∧ v.offset = 0) ∧
        DataValue b p.2 ∧ p.2.offset = 0) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  refine InputWalk.switched hs (fun a => Mux.prod_classes (fun x y => Mux.list_classes (fun x y => Mux.val_ports x _ y)
      (fun x y => Pins.Mux.val_quiet x _ y) x y) (fun x y => Mux.val_classes x _ y) a _)
    (fun tr' e => ?_) (fun _ _ _ _ => id) (fun _ => ⟨queue, clear, fun v m => by
      rw [List.eq_of_mem_replicate m]; exact ⟨ComputedVal.none rfl, rfl⟩, ComputedVal.none rfl, rfl⟩) ?_
  · refine (InputWalk.mapM _ _ (fun u b => QueueReady u.sponge ∧ u.sponge.ground = none)
      (fun vs u b => ∀ v ∈ vs, DataValue b v ∧ v.offset = 0 ∨ BufferedVal b u v) hs ⟨e ▸ queue, e ▸ clear⟩
      fun block _ u b hb _ ⟨q, c⟩ => (block_classes block hb q c).imp fun vs v c' g ⟨q', c'', keep, h⟩ =>
        ⟨⟨q', c''⟩, h, fun z hz x mx => (hz x mx).imp (fun d => ⟨d.1.grow hb g, d.2⟩)
          fun ⟨d, eq, ws⟩ => ⟨d, eq, fun w m => keep w (ws w m)⟩⟩).bind fun res u b g ⟨⟨q, c⟩, hres, _⟩ => ?_
    have hb := g.forest hs
    refine (grindCheckIf_classes last pos hb q).bind fun _ u₁ b₁ g₁ ⟨q₁, ground, cover⟩ => ?_
    have h₁ := g₁.forest hb
    refine (sample_classes h₁ q₁ ground).bind fun first u₂ b₂ g₂ ⟨hf, zf, q₂, c₂⟩ => InputWalk.pure
      ⟨q₂, c₂, fun v m => ?_, hf, zf⟩
    obtain ⟨l, ml, hv⟩ := List.mem_flatten.mp m
    rcases hres l ml v hv with d | ⟨d, rfl, ws⟩
    · exact ⟨d.1.grow hb (growthInvariant.trans g₁ g₂), d.2⟩
    · exact ⟨ComputedVal.fromLimbs fun w m => .inr (.inr (.inl (g₂.covered (cover w (ws w m))))), rfl⟩
  · rintro one - ⟨res, f⟩ v c sp d y t u g ⟨q, -, hres, hf, zf⟩ hsp hy eu
    obtain ⟨qs, cs⟩ := mux_queue q clear hsp
    have hc := g.forest hs
    have gd := (Mux.sponge_ports _ _ _).eq hsp
    have hd := gd.forest hc
    obtain ⟨y₁, y₂, e, first, second, rfl⟩ := Mux.prod_run hy
    obtain ⟨ge, -, outs⟩ := (Mux.list_data (on := res) (keep := List.replicate (4 * blocks.length) (Val.constant 0)) hd
      fun a ma k mk b hb gb => InputRun.quiet hb (mux_ports _ _ _) (Pins.mux_quiet _ _ _) fun r => by
        rw [List.eq_of_mem_replicate mk] at r
        exact computed_mux hb ((hres a ma).1.grow hc (growthInvariant.trans gd gb)) (hres a ma).2
          (ComputedVal.none rfl) rfl r).run first
    have he := ge.forest hd
    have gt := (Mux.val_ports f _ _).eq second
    exact ⟨eu ▸ qs, eu ▸ cs, fun v m => ⟨(outs v m).1.grow he gt, (outs v m).2⟩,
      computed_mux he (hf.grow hc (growthInvariant.trans gd ge)) zf (ComputedVal.none rfl) rfl second⟩

/-- A digest read leaves no retained challenge. -/
theorem nextDigest_ground {s b : Builder} {tr u : Transcript} {d : Digest}
    (run : (Transcript.nextDigest.run tr).run s = some ((d, u), b)) : u.sponge.ground = none := by
  let lo (r : Digest) : Ext := #v[r[0], r[1], 0]
  let hi (r : Digest) : Ext := #v[r[2], r[3], 0]
  have form : Transcript.nextDigest = (do
      let r ← readFour
      Transcript.observe (.fromLimbs (lo r))
      Transcript.observe (.fromLimbs (hi r))
      pure r) := by
    simp only [readFour, Transcript.nextDigest, bind_assoc, pure_bind, lo, hi]
  rw [form] at run
  obtain ⟨r, p, c, read, more⟩ := seqWalk (f := readFour) run
  obtain ⟨⟨⟩, x, a, obs, more⟩ := seqWalk (f := Transcript.observe _) more
  obtain ⟨⟨⟩, y, e, obs', last⟩ := seqWalk (f := Transcript.observe _) more
  cases last
  exact observeClear obs'

/-- The branch of a level that is not the last keeps the classes of the input words and a ready queue with no retained
challenge, and gives a value and a first query sample of data values with no offset, at any selectors, where the kept
first sample is one. -/
theorem nextBranch_classes (next : Val) (ood : List Val) (root : Digest) (first : Val) {s : Builder}
    {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none)
    (hf : DataValue s first) (zf : first.offset = 0) :
    InputWalk s tr (Transcript.switched next ((root, List.replicate ood.length (Val.constant 0)),
      (Val.constant 0, first)) (do
        let root ← Transcript.nextDigest
        let ood ← ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
        let value ← Transcript.nextScalar
        Transcript.grindCheckIf next LeanVM.Parameters.Whir.queryGrindingBits
        return ((root, ood), (value, ← Transcript.sample))))
      (fun p u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.2.1 ∧ p.2.1.offset = 0 ∧
        DataValue b p.2.2 ∧ p.2.2.offset = 0) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  have val (sel : Val) (x y : Val) : ClassAction (Mux.mux x sel y) := Mux.val_classes x sel y
  refine InputWalk.switched hs (fun a => Mux.prod_classes (fun x y => Mux.prod_classes
      (fun x y => Mux.vector_classes x _ y) (fun x y => Mux.list_classes (fun x y => Mux.val_ports x _ y)
        (fun x y => Pins.Mux.val_quiet x _ y) x y) x y) (fun x y => Mux.prod_classes (val _) (val _) x y) a _)
    (fun tr' e => ?_) (fun _ _ _ _ => id) (fun _ => ⟨queue, clear, ComputedVal.none rfl, rfl, hf, zf⟩) ?_
  · refine (InputWalk.quiet hs digest_ports Pins.Transcript.nextDigest_quiet
      (P := fun _ u _ => QueueReady u.sponge ∧ u.sponge.ground = none) fun r =>
        ⟨(buffered_digest (e ▸ queue) r).1.queue, nextDigest_ground r⟩).bind fun _ u b g ⟨q, c⟩ => ?_
    have hb := g.forest hs
    refine (InputWalk.mapM _ _ (fun u _ => QueueReady u.sponge ∧ u.sponge.ground = none) (fun _ _ _ => True) hb
      ⟨q, c⟩ fun sel _ u b' hb' _ ⟨q', c'⟩ => (switchedSample_classes sel hb' q' c').imp
        fun _ _ _ _ ⟨_, _, q'', c''⟩ => ⟨⟨q'', c''⟩, trivial, fun _ _ => trivial⟩).bind
      fun _ u₁ b₁ g₁ ⟨⟨q₁, c₁⟩, _, _⟩ => ?_
    have h₁ := g₁.forest hb
    refine (InputWalk.quiet h₁ scalar_ports Pins.Transcript.nextScalar_quiet
      (P := fun v u b => QueueReady u.sponge ∧ BufferedVal b u v) fun r =>
        ⟨(buffered_scalar q₁ r).1.queue, (buffered_scalar q₁ r).2.1⟩).bind fun value u₂ b₂ g₂ ⟨q₂, hv⟩ => ?_
    have h₂ := g₂.forest h₁
    refine (grindCheckIf_classes next pos h₂ q₂).bind fun _ u₃ b₃ g₃ ⟨q₃, ground, cover⟩ => ?_
    refine (sample_classes (g₃.forest h₂) q₃ ground).bind fun f u₄ b₄ g₄ ⟨hf', zf', q₄, c₄⟩ => InputWalk.pure
      ⟨q₄, c₄, ?_, ?_, hf', zf'⟩
    all_goals obtain ⟨d, rfl, ws⟩ := hv
    · exact ComputedVal.fromLimbs fun w m => .inr (.inr (.inl (g₄.covered (cover w (ws w m)))))
    · rfl
  · rintro one - ⟨⟨r, o⟩, value, f⟩ v c sp d y t u g ⟨q, -, hv, zv, hf', zf'⟩ hsp hy eu
    obtain ⟨qs, cs⟩ := mux_queue q clear hsp
    have hc := g.forest hs
    have gd := (Mux.sponge_ports _ _ _).eq hsp
    have hd := gd.forest hc
    obtain ⟨y₁, y₂, e, first', second, rfl⟩ := Mux.prod_run hy
    have ge := (Mux.prod_ports (fun a b => Mux.vector_ports a _ b) (Mux.list_ports fun x y => Mux.val_ports x _ y)
      _ _).eq first'
    have he := ge.forest hd
    obtain ⟨z₁, z₂, e', third, fourth, rfl⟩ := Mux.prod_run second
    have ge' := (Mux.val_ports value _ _).eq third
    have all := growthInvariant.trans gd ge
    exact ⟨eu ▸ qs, eu ▸ cs,
      (computed_mux he (hv.grow hc all) zv (ComputedVal.none rfl) rfl third).1.grow (ge'.forest he)
        ((Mux.val_ports f _ _).eq fourth),
      (computed_mux he (hv.grow hc all) zv (ComputedVal.none rfl) rfl third).2,
      computed_mux (ge'.forest he) (hf'.grow hc (growthInvariant.trans all ge'))
        zf' (hf.grow hs (growthInvariant.trans g (growthInvariant.trans all ge'))) zf fourth⟩

end VerifierCircuit.Proof
