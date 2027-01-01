module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.SwitchRecords
public import VerifierCircuit.Proof.KeccakUSponge
public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.WhirRunsLevel
public import VerifierCircuit.Proof.BusGkrURecords

open LeanPCS

/-! # The records of the steps of a level of a range

The records direction of the level loop takes the query slots and the Merkle opening of a level as hypotheses
(`QueriesRecords`, `OpenRecords`). A step of a level records from a sponge with no pending value and ends with none,
and it keeps the constant zero, which the record of a claim needs (`CleanStage`). A switched step records so where
its step records from both cursors and ends with a clear sponge (`switched_clean`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The query slots of a level in the records direction (`queriesU_stage`). From a sponge with no
pending value, for any hints, the slots record, end with no pending value and give a bounded value for each query
mask. The selection of a slot needs a count for each height, and the window of one height needs a height of at most
64. -/
structure QueriesRecords : Prop where
  records : ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → t.sponge.pending = [] →
    ∀ {first : Val} {slot : Level}, ValBound first s → OneHotBound slot.height s → ListBound slot.samples s →
      ListBound slot.queries s → slot.height.entries.length = slot.counts.length → 0 < slot.counts.length →
      (slot.counts.length = 1 → slot.height.low ≤ 64) → 0 < slot.queries.length →
      ∃ positions u b, ((Universal.Whir.queries first slot).run t).run s = some ((positions, u), b) ∧
        Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ u.sponge.pending = [] ∧
        ListBound positions b ∧ positions.length = slot.queries.length

/-- The Merkle opening of a level in the records direction: `LeafClaims.opening_records` after the reading
of the entries. For any hints and from each cursor, the opening records, keeps the sponge and the constant zero,
appends one opening to the pool after the nodes that its entries read, and returns a value with offset zero for each
query slot. -/
structure OpenRecords : Prop where
  records : ∀ {s : Builder} {t : Transcript}, Allocated s → s.constants[(0 : UInt64)]? = some 0 →
    ∀ (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
      (leafWords : Nat) (fold : List Word → Build Val),
      ListBound queries s → queries ≠ [] → Bounded tree.root s → ValBound tree.active s →
      OneHotBound tree.height s → OneHotBound rowWords s → LeafClaims.InK tree.active →
      (∀ x ∈ tree.height.entries, LeafClaims.InK x) → tree.number < 2 ^ 31 → tree.height.entries ≠ [] →
      tree.height.high < 64 → tree.height.value ≤ 64 → 0 < rowWords.high → rowWords.high ≤ leafWords →
      rowWords.value ≤ leafWords →
      (∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
        (∀ i ∈ ws, i < q.values.size) → ws.length = leafWords →
        Records q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) →
      ∃ r u b, ((Universal.Merkle.open pool tree queries rowWords leafWords fold).run t).run s = some ((r, u), b) ∧
        Allocated b ∧ s.values.size ≤ b.values.size ∧ u.sponge = t.sponge ∧
        b.constants[(0 : UInt64)]? = some 0 ∧
        LeafClaims.Appended { pool with nodes := r.2.nodes } r.2 tree rowWords queries queries.length b ∧
        ListBound r.1 b ∧ ZeroOffsets r.1 ∧ r.1.length = queries.length

/-- The guarded grind and the first query sample after it record for any hints and give a sample with offset zero
(`grindSampleIf_records`). -/
structure GrindRecords : Prop where
  records : ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → ∀ {sel : Val}, ValBound sel s → ∀ n, n ≤ 64 →
    RecordingStage s t (do Transcript.grindCheckIf sel n; Transcript.sample) (fun v b => ValBound v b ∧ v.offset = 0)

/-- The bounds of the state of the level loop, with `mu` the final rounds and `high` the largest stack log. The
residual and the values have offset zero, and the OOD samples of a glued claim cover the point after its folds. -/
structure StateRecords (mu high : Nat) (state : FoldState) (b : Builder) : Prop where
  claim : ValBound state.claim b
  root : Bounded state.root b
  folds : ListBound state.folds b
  glued : ∀ g ∈ state.glued, ValBound g.lam b ∧ ListBound g.ood b ∧ (∀ o ∈ g.what, ListBound o b) ∧
    ListBound g.weights b ∧ g.ood.length = high - g.start
  residual : ListBound state.residual b ∧ state.residual.length = 2 ^ mu ∧ ZeroOffsets state.residual
  values : ListBound state.values b ∧ ZeroOffsets state.values
  normalized : ∀ c ∈ state.normalized, ListBound c b ∧ c.length = mu

theorem StateRecords.grow {mu high : Nat} {state : FoldState} {b c : Builder} (h : StateRecords mu high state b)
    (size : b.values.size ≤ c.values.size) : StateRecords mu high state c where
  claim := valBound_grow h.claim size
  root := h.root.grow size
  folds := listBound_grow h.folds size
  glued g hg := let ⟨a, o, w, x, l⟩ := h.glued g hg
    ⟨valBound_grow a size, listBound_grow o size, fun v hv => listBound_grow (w v hv) size, listBound_grow x size, l⟩
  residual := ⟨listBound_grow h.residual.1 size, h.residual.2⟩
  values := ⟨listBound_grow h.values.1 size, h.values.2⟩
  normalized c hc := ⟨listBound_grow (h.normalized c hc).1 size, (h.normalized c hc).2⟩

/-- The relation of two builders where the second keeps the constant zero of the first as the cell zero. -/
@[instance_reducible] def zeroCached : BuilderInvariant where
  rel s t := s.constants[(0 : UInt64)]? = some 0 → t.constants[(0 : UInt64)]? = some 0
  refl _ := id
  trans h k := k ∘ h
  free := by rintro _ _ _ _ ⟨⟩; exact id
  constant := by
    intro s t v i run zero
    cases h : s.constants[v]? <;> simp [Word.constant, h, Word.free] at run <;> obtain ⟨_, rfl⟩ := run
    · have ne : v ≠ 0 := by rintro rfl; simp [h] at zero
      simpa [Std.TreeMap.getElem?_insert, ne] using zero
    · exact zero
  join := by rintro _ _ _ _ ⟨⟩; exact id
  gate _ h _ _ := h

instance : PermutationInvariant zeroCached := ⟨fun _ _ _ => id⟩

instance : ShuffleInvariant zeroCached := ⟨fun _ _ _ => id⟩

/-- Each run of the walk keeps the constant zero. -/
abbrev ZeroWalk {α : Type} (f : Walk α) : Prop := @PortsKept Walk _ (instPortActionsWalk (inv := zeroCached)) _ f

/-- Each run of the build step keeps the constant zero. -/
abbrev ZeroBuild {α : Type} (f : Build α) : Prop := @KeepsPorts zeroCached _ f

/-- A recording from `t` that ends with no pending sponge value and keeps the constant zero. -/
def CleanStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) : Prop :=
  ∃ a u b, (f.run t).run s = some ((a, u), b) ∧ Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧
    u.sponge.pending = [] ∧ b.constants[(0 : UInt64)]? = some 0 ∧ P a b

namespace CleanStage

variable {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α → Builder → Prop}

theorem pure (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = [])
    (zero : s.constants[(0 : UInt64)]? = some 0) {a : α} (h : P a s) : CleanStage s t (Pure.pure a) P :=
  ⟨a, t, s, rfl, hs, le_rfl, ht, empty, zero, h⟩

theorem bind {g : α → Walk β} {R : β → Builder → Prop} (h : CleanStage s t f P)
    (k : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → u.sponge.pending = [] →
      b.constants[(0 : UInt64)]? = some 0 → P a b → CleanStage b u (g a) R) :
    CleanStage s t (f >>= g) R := by
  obtain ⟨a, u, b, run, hb, sb, hu, eu, zb, hp⟩ := h
  obtain ⟨c, v, d, last, hd, bd, hv, ev, zd, hr⟩ := k a u b hb sb hu eu zb hp
  exact ⟨c, v, d, Option.bind_eq_some_iff.mpr ⟨_, run, last⟩, hd, sb.trans bd, hv, ev, zd, hr⟩

theorem imp (h : CleanStage s t f P) (law : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → Q a b) :
    CleanStage s t f Q :=
  let ⟨a, u, b, run, hb, sb, hu, eu, zb, hp⟩ := h
  ⟨a, u, b, run, hb, sb, hu, eu, zb, law a b hb sb hp⟩

theorem withRun (h : CleanStage s t f P) (law : ∀ a u b, (f.run t).run s = some ((a, u), b) → P a b → Q a b) :
    CleanStage s t f Q :=
  let ⟨a, u, b, run, hb, sb, hu, eu, zb, hp⟩ := h
  ⟨a, u, b, run, hb, sb, hu, eu, zb, law a u b run hp⟩

/-- A recording of a walk that clears the sponge and keeps the constant zero. -/
theorem of {R : Sponge → Prop} (h : RecordingStage s t f P) (clear : SpongeRuns f R Clear) (start : R t.sponge)
    (ports : ZeroWalk f) (zero : s.constants[(0 : UInt64)]? = some 0) : CleanStage s t f P :=
  let ⟨a, u, b, run, hb, sb, hu, hp⟩ := h
  ⟨a, u, b, run, hb, sb, hu, (clear.run run start).1, KeepsPorts.eq (inv := zeroCached) (ports t) run zero, hp⟩

/-- A recording of a build step keeps the transcript. -/
theorem lift {f : Build α} (h : Records s f P) (ports : ZeroBuild f) (ht : Ready t s) (empty : t.sponge.pending = [])
    (zero : s.constants[(0 : UInt64)]? = some 0) : CleanStage s t (liftM f) P := by
  obtain ⟨a, b, run, hb, sb, hp⟩ := h
  refine ⟨a, t, b, ?_, hb, sb, ht.grow sb, empty, KeepsPorts.eq (inv := zeroCached) ports run zero, hp⟩
  change (f >>= fun a => Pure.pure (a, t)).run s = _
  simp [run]

end CleanStage

/-- The tags of the pending values of the sponge are `k` ones, and it retains no challenge. -/
def Ones (k : Nat) (p : Sponge) : Prop := p.pending.map Prod.snd = List.replicate k 1 ∧ p.ground = none

/-- The count of pending values after one more absorption. -/
def Ones.next (k : Nat) : Nat := if k = 4 then 1 else k + 1

private theorem keeps_sponge {α : Type} {f : Walk α}
    (h : ∀ {s b t u a}, (f.run t).run s = some ((a, u), b) → u.sponge = t.sponge) (P : Sponge → Prop) :
    SpongeRuns f P P :=
  ⟨fun run hp => by rw [h run]; exact hp⟩

private theorem word_sponge (P : Sponge → Prop) : SpongeRuns Transcript.word P P :=
  keeps_sponge (fun run => by cases run; rfl) P

private theorem next_sponge (P : Sponge → Prop) : SpongeRuns Transcript.next P P :=
  keeps_sponge (fun run => by cases run; rfl) P

private theorem duplex_run {p q : Sponge} {b c : Builder} (run : p.duplex.run b = some (q, c)) :
    q.pending = [] ∧ q.ground = p.ground := by
  simp only [Sponge.duplex, StateT.run_bind] at run
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, _⟩, _, done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  exact ⟨rfl, rfl⟩

private theorem observe_ones (v : Val) (k : Nat) :
    SpongeRuns (Transcript.observe v) (Ones k) (Ones (Ones.next k)) := by
  constructor
  intro s b t u a run ⟨tags, ground⟩
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind,
    bind_assoc] at run
  obtain ⟨⟨q, d⟩, absorbed, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  have length : t.sponge.pending.length = k := by simpa using congrArg List.length tags
  by_cases full : k = 4
  · simp only [Sponge.absorb, ground, Option.isNone_none, guard_true, pure_bind, length, full, ite_true] at absorbed
    obtain ⟨⟨sp, e⟩, duplex, done⟩ := Option.bind_eq_some_iff.mp absorbed
    cases done
    obtain ⟨flushed, same⟩ := duplex_run duplex
    exact ⟨by simp [flushed, Ones.next, full], by simp [same, ground]⟩
  · simp [Sponge.absorb, ground, length, full] at absorbed
    obtain ⟨rfl, rfl⟩ := absorbed
    exact ⟨by simp [tags, Ones.next, full, List.replicate_succ'], rfl⟩

private theorem scalar_ones (k : Nat) : SpongeRuns Transcript.nextScalar (Ones k) (Ones (Ones.next k)) :=
  (next_sponge _).bind fun v => (observe_ones v k).bind fun _ => SpongeRuns.pure _ _

private theorem scalars_ones (k : Nat) :
    ∀ xs : List Nat, SpongeRuns (xs.mapM fun _ => Transcript.nextScalar) (Ones k) (Ones (Ones.next^[xs.length] k))
  | [] => SpongeRuns.pure _ _
  | _ :: xs => by
    rw [List.mapM_cons]
    exact (scalar_ones k).bind fun _ => ((scalars_ones (Ones.next k) xs).imp (fun _ h => h)
      fun _ h => by simpa [Function.iterate_succ_apply] using h).bind fun _ => SpongeRuns.pure _ _

/-- Four scalar reads from no pending value or four pending values leave four. -/
theorem scalars_four : SpongeRuns (Transcript.nextScalars 4) (fun p => Ones 0 p ∨ Ones 4 p) (Ones 4) := by
  constructor
  intro s b t u a run h
  rcases h with h | h
  · exact (scalars_ones 0 (List.range 4)).run run h
  · exact (scalars_ones 4 (List.range 4)).run run h

/-- The root of a digest read adds two pending values. -/
theorem digest_ones : SpongeRuns Transcript.nextDigest (Ones 0) (Ones 2) := by
  unfold Transcript.nextDigest
  exact (word_sponge _).bind fun _ => (word_sponge _).bind fun _ => (word_sponge _).bind fun _ =>
    (word_sponge _).bind fun _ => (observe_ones _ 0).bind fun _ => (observe_ones _ 1).bind fun _ =>
      SpongeRuns.pure _ _

/-- A sample from a sponge with no pending value or with no retained challenge clears it. -/
theorem sample_clear : SpongeRuns Transcript.sample (fun p => p.pending = [] ∨ p.ground = none) Clear := by
  constructor
  intro s b t u v run h
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sampled, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  cases grd : t.sponge.ground with
  | some x =>
    simp only [Sponge.sample, grd] at sampled
    cases sampled
    exact ⟨h.resolve_right (by simp [grd]), rfl⟩
  | none =>
    simp only [Sponge.sample, grd] at sampled
    obtain ⟨⟨sp, d⟩, flushed, rest⟩ := Option.bind_eq_some_iff.mp sampled
    obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨pending, same⟩ := duplex_run flushed
    exact ⟨pending, same.trans grd⟩

private theorem nonce_flushed {s b : Builder} {p q : Sponge} {v : Val} {w : Word}
    (run : (p.absorbNonce v).run s = some ((w, q), b)) : q.pending = [] := by
  simp only [Sponge.absorbNonce, StateT.run_bind] at run
  obtain ⟨⟨a, c⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨d, e⟩, flushed, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact (duplex_run flushed).1

private theorem nonce_flushes (nonce : Val) {β : Type} (k : Word × Sponge → Walk β)
    (hk : ∀ x, SpongeRuns (k x) (·.pending = []) (·.pending = [])) (P : Sponge → Prop) :
    SpongeRuns (do
      let s ← get
      let x ← liftM (s.sponge.absorbNonce nonce)
      set { s with sponge := x.2 }
      k x) P (·.pending = []) := by
  constructor
  intro s b t u a run _
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
    bind_assoc] at run
  obtain ⟨⟨⟨w, q⟩, c⟩, absorbed, run⟩ := Option.bind_eq_some_iff.mp run
  exact (hk (w, q)).run run (nonce_flushed absorbed)

theorem grindCheckIf_flushes (sel : Val) (n : Nat) :
    SpongeRuns (Transcript.grindCheckIf sel n) (·.ground = none) (fun p => p.pending = [] ∨ p.ground = none) := by
  have kept {β : Type} (f : Build β) : SpongeRuns (liftM f : Walk β) (·.pending = []) (·.pending = []) :=
    SpongeRuns.lift f _
  have flushed {β : Type} {f : Walk β} (h : SpongeRuns f (·.ground = none) (·.pending = [])) :
      SpongeRuns f (·.ground = none) (fun p => p.pending = [] ∨ p.ground = none) :=
    h.imp (fun _ h => h) fun _ h => .inl h
  unfold Transcript.grindCheckIf Transcript.grindCheck
  split
  · split
    · exact (SpongeRuns.pure _ _).imp (fun _ h => h) fun _ h => .inr h
    · refine flushed ((next_sponge _).bind fun nonce => ?_)
      exact nonce_flushes nonce _ (fun _ => (kept _).bind fun _ => SpongeRuns.pure _ _) _
  · refine flushed ((SpongeRuns.guard _ _).bind fun _ => (next_sponge _).bind fun nonce => ?_)
    refine nonce_flushes nonce _ (fun _ => (kept _).bind fun _ => ?_) _
    exact (SpongeRuns.forIn (fun _ _ => (kept _).bind fun _ => SpongeRuns.pure _ _) _ _).bind fun _ =>
      SpongeRuns.pure _ _

/-- A grind from a sponge with no retained challenge, and the sample after it, clear the sponge. -/
theorem grindSample_clear (sel : Val) (n : Nat) :
    SpongeRuns (do Transcript.grindCheckIf sel n; Transcript.sample) (·.ground = none) Clear :=
  (grindCheckIf_flushes sel n).bind fun _ => sample_clear

-- Copied from `WhirRunsLevel` (`challenge_zero`, `sample_records`, `roundHead`, `polyEval_head`) and from
-- `BusGkrURecords` (`RecordingStage.bindSponge`, `switched_records`, renamed `switched_clearRecords`).

theorem sample_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    RecordingStage s t Transcript.sample (fun v b => ValBound v b ∧ v.offset = 0) := by
  refine (sample_stage hs ht.1).recording.strengthen fun x u b re hx => ⟨hx, ?_⟩
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_monadLift, pure_bind,
    bind_assoc] at re
  obtain ⟨p, hp, re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨_, -, re⟩ := Option.bind_eq_some_iff.mp re
  cases re
  have zero : BuildReturns t.sponge.sample (fun r => r.1.offset = 0) := by
    unfold Spec.VerifierCircuit.Sponge.sample
    rw [ht.2]
    exact BuildReturns.skip _ fun d => (challenge_zero d).bind fun v hv => BuildReturns.pure hv
  exact zero.run hp

private theorem roundHead (n : Nat) (c : Val) :
    WalkReturns (Transcript.sumcheckRoundPoly n c none) (fun cs => ∃ x xs, cs = x :: xs ∧ x.offset = 0) := by
  unfold Transcript.sumcheckRoundPoly
  exact nextScalar_wire.bind fun x hx => WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ =>
    WalkReturns.skip _ fun _ => WalkReturns.pure ⟨x, _, rfl, hx.2⟩

private theorem polyEval_head {x r : Val} (xs : List Val) (hx : x.offset = 0) (hr : r.offset = 0) :
    BuildReturns (Spec.VerifierCircuit.polyEval (x :: xs) r) (fun v => v.offset = 0) := by
  unfold Spec.VerifierCircuit.polyEval
  rw [List.reverse_cons, List.foldlM_append]
  refine BuildReturns.skip _ fun acc => ?_
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  exact (mul_offset_zero acc r (.inr hr)).bind fun v hv => (add_offset v x).imp fun _ h => by
    rw [h, hv, hx]; exact neg_add_cancel 0

theorem switched_clearRecords {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {s : Builder} {t : Transcript} {sel : Val} {keep : α} {step : Walk α}
    (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = []) (hsel : ValBound sel s) (hkeep : Bound keep s)
    (clear : SpongeRuns step Clear Clear) (on : RecordingStage s t step Bound)
    (off : RecordingStage s { t with cursor := { proof := [] }, reads := false } step Bound) :
    RecordingStage s t (Transcript.switched sel keep step) Bound := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact (Stage.pure hs ht hkeep).recording
  have first : ∃ y v c, ((Transcript.readIf sel step).run t).run s = some ((y, v), c) ∧ Allocated c ∧
      s.values.size ≤ c.values.size ∧ Ready v c ∧ Bound y c ∧ v.sponge.pending = [] := by
    by_cases hint : sel.assigned (s.values[·]!) = 1
    · obtain ⟨y, v, c, run, hc, sc, hv, hy⟩ := on
      refine ⟨y, { v with units := v.units.push (t.front.size, v.front.size, sel) }, c, ?_, hc, sc, hv, hy,
        (clear.run run ⟨empty, ht.2⟩).1⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨y, v, c, run, hc, sc, hv, hy⟩ := off
      let unit := (t.front.size, v.front.size, sel)
      refine ⟨y, { v with cursor := t.cursor, reads := t.reads, units := v.units.push unit }, c, ?_, hc, sc, hv, hy,
        (clear.run run ⟨empty, ht.2⟩).1⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨y, v, c, run, hc, sc, hv, hy, drained⟩ := first
  obtain ⟨sp, d, spRun, hd, cd, hsp⟩ :=
    sponge_replay hc (valBound_grow hsel sc) hv (Ready.grow ht sc) (by rw [drained, empty])
  obtain ⟨x, e, xRun, he, de, hx⟩ :=
    replay hd (valBound_grow hsel (sc.trans cd.size)) (grow hy cd.size) (grow hkeep (sc.trans cd.size))
  refine ⟨x, { v with sponge := sp }, e, ?_, he, sc.trans (cd.size.trans de.size), ⟨hsp.1.lift de, hsp.2⟩, hx⟩
  rw [switched_run_eq c1 c0]
  simp [StateT.run_bind, run, spRun, xRun]

section

attribute [local instance] zeroCached

/-- A switched step from a clear sponge records where its step records from both cursors and clears the sponge, and
it keeps the constant zero where its step and the selection of its output do. -/
theorem switched_clean {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {s : Builder} {t : Transcript} {sel : Val} {keep : α} {step : Walk α}
    (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = [])
    (zero : s.constants[(0 : UInt64)]? = some 0) (hsel : ValBound sel s) (hkeep : Bound keep s)
    (clear : SpongeRuns step Clear Clear) (ports : ZeroWalk step) (out : ∀ a, PortsKept (Mux.mux a sel keep))
    (on : RecordingStage s t step Bound)
    (off : RecordingStage s { t with cursor := { proof := [] }, reads := false } step Bound) :
    CleanStage s t (Transcript.switched sel keep step) Bound :=
  .of (switched_clearRecords replay grow hs ht empty hsel hkeep clear on off) (switched_clear sel keep clear)
    ⟨empty, ht.2⟩ (switched_ports sel keep ports out) zero

/-- The selection of two values with offset zero has offset zero. -/
theorem mux_offset (sel on off : Val) (hon : on.offset = 0) (hoff : off.offset = 0) :
    BuildReturns (mux sel on off) (fun v => v.offset = 0) := by
  unfold mux
  split
  · exact .pure hon
  split
  · exact .pure hoff
  exact (add_zero_offsets on off hon hoff).bind fun d hd => (mul_offset_zero sel d (.inr hd)).bind fun m hm =>
    add_zero_offsets m off hm hoff

/-- The selection of values with offset zero succeeds for any hints. -/
theorem MuxReplay.zero : MuxReplay Val (fun v b => ValBound v b ∧ v.offset = 0) :=
  fun hs hsel hon hkeep => (mux_replay hs hsel hon.1 hkeep.1).withResult (mux_offset _ _ _ hon.2 hkeep.2)

private theorem round_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (claim : Val)
    (hc : ValBound claim s) :
    RecordingStage s t (sumcheckRound 3 claim none)
      (fun r b => ValBound r.1 b ∧ ValBound r.2 b ∧ r.2.offset = 0) := by
  unfold sumcheckRound
  refine ((sumcheckRoundPoly_stage hs ht 3 claim hc none (by simp)).withResult (roundHead 3 claim)).recording.bind
    fun cs u₁ b₁ hb₁ sb₁ hu₁ ⟨hcs, x, xs, hx, zx⟩ => ?_
  subst hx
  refine (sample_records hb₁ hu₁).bind fun r u₂ b₂ hb₂ sb₂ hu₂ ⟨hr, zr⟩ => ?_
  refine ((polyEval_replay hb₂ _ (listBound_grow hcs sb₂) r hr).withResult (polyEval_head xs zx zr)).records.stage
    hu₂ |>.bind fun v u₃ b₃ hb₃ sb₃ hu₃ ⟨hv, zv⟩ => ?_
  exact (Stage.pure hb₃ hu₃ ⟨valBound_grow hr sb₃, hv, zv⟩).recording

private theorem round_ports (claim : Val) : PortsKept (sumcheckRound 3 claim none) := by
  unfold sumcheckRound Transcript.sumcheckRoundPoly
  exact PortActions.bind (PortActions.bind scalar_ports fun _ =>
    PortActions.bind (keepPorts_list _ fun _ => scalar_ports) fun _ =>
    PortActions.bind (keepPorts_lift (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
    PortActions.bind (keepPorts_lift (keepPorts_add _ _)) fun _ => PortActions.pure _) fun _ =>
    PortActions.bind sample_ports fun _ => PortActions.bind (keepPorts_lift (polyEval_ports _ _)) fun _ =>
    PortActions.pure _

/-- A fold round of a level records from a clear sponge and clears it. Where the selector is not the constant one, the
claim has offset zero, so the claim after the round has offset zero. -/
theorem round_clean {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {sel claim : Val}
    (hsel : ValBound sel s) (hc : ValBound claim s) (offset : sel = .constant 1 ∨ claim.offset = 0) :
    CleanStage s t (Transcript.switched sel (Val.constant 0, claim) (sumcheckRound 3 claim none))
      (fun r b => ValBound r.1 b ∧ ValBound r.2 b ∧ r.2.offset = 0) := by
  have clear : SpongeRuns (sumcheckRound 3 claim none) Clear Clear :=
    (round_clear 3 claim none).imp (fun _ h => h.2) fun _ h => h
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one]
    exact .of (round_records hs ht claim hc) clear ⟨empty, ht.2⟩ (round_ports claim) zero
  have zc := offset.resolve_left one
  have replay : MuxReplay (Val × Val) (fun r b => ValBound r.1 b ∧ ValBound r.2 b ∧ r.2.offset = 0) :=
    MuxReplay.prod (A := ValBound) (B := fun v b => ValBound v b ∧ v.offset = 0) (fun h size => valBound_grow h size)
      (fun h size => ⟨valBound_grow h.1 size, h.2⟩) MuxReplay.val MuxReplay.zero
  have out (a : Val × Val) : PortsKept (Mux.mux a sel (Val.constant 0, claim)) :=
    Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _
  have keep : ValBound (Val.constant 0) s ∧ ValBound claim s ∧ claim.offset = 0 := ⟨(fun _ e => nomatch e), hc, zc⟩
  have grow {x : Val × Val} {b c : Builder} (h : ValBound x.1 b ∧ ValBound x.2 b ∧ x.2.offset = 0)
      (size : b.values.size ≤ c.values.size) : ValBound x.1 c ∧ ValBound x.2 c ∧ x.2.offset = 0 :=
    ⟨valBound_grow h.1 size, valBound_grow h.2.1 size, h.2.2⟩
  exact switched_clean (Bound := fun r b => ValBound r.1 b ∧ ValBound r.2 b ∧ r.2.offset = 0)
    (keep := (Val.constant 0, claim)) (step := sumcheckRound 3 claim none) replay grow hs ht empty zero hsel keep clear
    (round_ports claim) out (round_records hs ht claim hc)
    (round_records (t := { t with cursor := { proof := [] }, reads := false }) hs ht claim hc)

private theorem mux_tags (sel : Val) :
    ∀ xs : List ((Val × UInt64) × (Val × UInt64)),
      BuildReturns (xs.mapM fun ((a, tag), (b, _)) => do return (← mux sel a b, tag))
        (fun ys => ys.map Prod.snd = xs.map (·.1.2))
  | [] => .pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    have head : BuildReturns (do return (← mux sel x.1.1 x.2.1, x.1.2)) (fun y => y.2 = x.1.2) :=
      BuildReturns.skip _ fun _ => .pure rfl
    exact head.bind fun y hy => (mux_tags sel xs).bind fun _ h => .pure (by simp [hy, h])

private theorem sponge_tags {on keep sp : Sponge} {sel : Val} {s t : Builder}
    (run : (Mux.mux on sel keep).run s = some (sp, t)) : sp.pending.map Prod.snd = on.pending.map Prod.snd := by
  have tags := (Mux.sponge_run run).1
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨_, s1⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, s2⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ps, s3⟩, hp, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, s4⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  have pending : sp.pending = ps := by
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
      cases run; rfl
    · cases run; rfl
  have length : on.pending.length ≤ keep.pending.length := by
    simpa using (congrArg List.length tags).le
  rw [pending, (mux_tags sel _).run hp,
    show (fun x : (Val × UInt64) × (Val × UInt64) => x.1.2) = Prod.snd ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip length]

/-- A switched step keeps `k` pending values with tag one where its step does. -/
theorem switched_ones {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} {k : Nat}
    (h : SpongeRuns step (Ones k) (Ones k)) : SpongeRuns (Transcript.switched sel keep step) (Ones k) (Ones k) := by
  by_cases one : sel = .constant 1
  · subst one; simpa using h
  by_cases zero : sel = .constant 0
  · subst zero; simpa using SpongeRuns.pure keep (Ones k)
  constructor
  intro s b t u x run hk
  obtain ⟨y, v, c, sp, d, hr, hs, -, rfl⟩ := switched_run one zero run
  obtain ⟨tr', u', stepRun, same, -, sponge, -⟩ := readIf_step hr
  have hv : Ones k v.sponge := sponge ▸ h.run stepRun (same ▸ hk)
  exact ⟨(sponge_tags hs).trans hv.1, (Mux.sponge_run hs).2.2 hk.2⟩

/-- A switched step keeps a sponge with no retained challenge where its step does. -/
theorem switched_ground {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : SpongeRuns step (·.ground = none) (·.ground = none)) :
    SpongeRuns (Transcript.switched sel keep step) (·.ground = none) (·.ground = none) := by
  by_cases one : sel = .constant 1
  · subst one; simpa using h
  by_cases zero : sel = .constant 0
  · subst zero; simpa using SpongeRuns.pure keep (·.ground = none)
  constructor
  intro s b t u x run hk
  obtain ⟨y, v, c, sp, d, hr, hs, -, rfl⟩ := switched_run one zero run
  exact (Mux.sponge_run hs).2.2 hk

private theorem mapM_length {α β : Type} (f : α → Walk β) :
    ∀ xs : List α, WalkReturns (xs.mapM f) (fun ys => ys.length = xs.length)
  | [] => WalkReturns.pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact WalkReturns.skip _ fun _ => (mapM_length f xs).bind fun _ h => WalkReturns.pure (by simp [h])

/-- Four scalars, bounded and with offset zero. -/
def Four (xs : List Val) (b : Builder) : Prop := xs.length = 4 ∧ ∀ x ∈ xs, ValBound x b ∧ x.offset = 0

theorem Four.grow {xs : List Val} {b c : Builder} (h : Four xs b) (size : b.values.size ≤ c.values.size) :
    Four xs c :=
  ⟨h.1, fun x hx => ⟨valBound_grow (h.2 x hx).1 size, (h.2 x hx).2⟩⟩

private theorem scalars_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    RecordingStage s t (Transcript.nextScalars 4) Four :=
  (((nextScalars_stage hs ht 4).withResult (scalars_offsets 4)).withResult
    (mapM_length (fun _ => Transcript.nextScalar) (List.range 4))).recording.strengthen
    fun _ _ _ _ ⟨⟨hb, zo⟩, hl⟩ => ⟨by simpa using hl, fun x hx => ⟨hb x hx, zo x hx⟩⟩

private theorem blocks_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (ones : Ones 4 t.sponge) :
    ∀ rest : List Val, ListBound rest s →
      RecordingStage s t (rest.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
        (fun rs b => rs.length = rest.length ∧ ∀ r ∈ rs, Four r b)
  | [], _ => (Stage.pure hs ht ⟨rfl, fun _ h => nomatch h⟩).recording
  | block :: rest, hrest => by
    rw [List.mapM_cons]
    have keep : Four (List.replicate 4 (Val.constant 0)) s :=
      ⟨rfl, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact ⟨(fun _ e => nomatch e), rfl⟩⟩
    have tags {t' : Transcript} {a u b} (same : t'.sponge = t.sponge)
        (run : ((Transcript.nextScalars 4).run t').run s = some ((a, u), b)) :
        u.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd :=
      ((scalars_four.run run (same ▸ .inr ones)).1).trans ones.1.symm
    refine (switched_records block _ hs ht (hrest block (by simp)) keep (fun h size => h.grow size)
      (scalars_records hs ht) (scalars_records hs ht) tags fun a b hb sb ha =>
        (MuxReplay.list (Bound := fun v b => ValBound v b ∧ v.offset = 0)
          (fun h size => ⟨valBound_grow h.1 size, h.2⟩) MuxReplay.zero 4 hb
          (valBound_grow (hrest block (by simp)) sb) ha (keep.grow sb)).records).bindSponge
      (switched_ones block _ ((scalars_four.imp (fun _ h => .inr h) fun _ h => h))) ones
      fun r u b hb sb hu hones hr => ?_
    refine (blocks_records hb hu hones rest fun x hx => valBound_grow (hrest x (by simp [hx])) sb).bind
      fun rs v c hc bc hv ⟨hl, hrs⟩ => ?_
    refine (Stage.pure hc hv ⟨by simp [hl], fun x hx => ?_⟩).recording
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr.grow bc
    · exact hrs x hx

private theorem flatten_four {rs : List (List Val)} {b : Builder} (h : ∀ r ∈ rs, Four r b) :
    rs.flatten.length = 4 * rs.length ∧ ∀ x ∈ rs.flatten, ValBound x b ∧ x.offset = 0 := by
  refine ⟨?_, fun x hx => ?_⟩
  · induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, (h r (by simp)).1,
        ih fun r' hr' => h r' (by simp [hr'])]
      omega
  · obtain ⟨r, hr, hx⟩ := List.mem_flatten.mp hx
    exact (h r hr).2 x hx

/-- The residual of a level and the first query sample, a switched step from a clear sponge. The first block is the
constant one, so the blocks after it select sponges with four pending values each. -/
theorem residual_clean (grind : GrindRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {last : Val}
    {blocks : List Val} (hlast : ValBound last s) (hblocks : ListBound blocks s)
    (head : ∀ x ∈ blocks.head?, x = .constant 1) (n : Nat) (hn : n ≤ 64) :
    CleanStage s t (Transcript.switched last (List.replicate (4 * blocks.length) (Val.constant 0), Val.constant 0) (do
        let residual ← blocks.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
        Transcript.grindCheckIf last n
        return (residual.flatten, ← Transcript.sample)))
      (fun r b => (r.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1, ValBound x b ∧ x.offset = 0) ∧ ValBound r.2 b) := by
  let Bound : List Val × Val → Builder → Prop := fun r b =>
    (r.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1, ValBound x b ∧ x.offset = 0) ∧ ValBound r.2 b
  have grow {x : List Val × Val} {b c : Builder} (h : Bound x b) (size : b.values.size ≤ c.values.size) :
      Bound x c := ⟨⟨h.1.1, fun v hv => ⟨valBound_grow (h.1.2 v hv).1 size, (h.1.2 v hv).2⟩⟩, valBound_grow h.2 size⟩
  have replay : MuxReplay (List Val × Val) Bound :=
    MuxReplay.prod (A := fun (xs : List Val) b => xs.length = 4 * blocks.length ∧ ∀ x ∈ xs, ValBound x b ∧ x.offset = 0)
      (B := ValBound) (fun h size => ⟨h.1, fun v hv => ⟨valBound_grow (h.2 v hv).1 size, (h.2 v hv).2⟩⟩)
      (fun h size => valBound_grow h size)
      (MuxReplay.list (fun h size => ⟨valBound_grow h.1 size, h.2⟩) MuxReplay.zero _) MuxReplay.val
  have keep : Bound (List.replicate (4 * blocks.length) (Val.constant 0), Val.constant 0) s :=
    ⟨⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact ⟨(fun _ e => nomatch e), rfl⟩⟩,
      fun _ e => nomatch e⟩
  have tail (rs : List (List Val)) {q : Builder} {u : Transcript} (hq : Allocated q) (hu : Ready u q)
      (hl : ValBound last q) (hrs : rs.length = blocks.length ∧ ∀ r ∈ rs, Four r q) :
      RecordingStage q u (do Transcript.grindCheckIf last n; return (rs.flatten, ← Transcript.sample)) Bound := by
    have h := (grind.records hq hu hl n hn).bind (g := fun x => (pure (rs.flatten, x) : Walk _))
      fun x v c hc qc hv hx => (Stage.pure hc hv (P := Bound)
        ⟨⟨by rw [(flatten_four hrs.2).1, hrs.1], fun y hy => ⟨valBound_grow ((flatten_four hrs.2).2 y hy).1 qc,
          ((flatten_four hrs.2).2 y hy).2⟩⟩, hx.1⟩).recording
    rwa [bind_assoc] at h
  have blocksRun (u : Transcript) (hu : Ready u s) (hc : Clear u.sponge) :
      RecordingStage s u (blocks.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
        (fun rs b => rs.length = blocks.length ∧ ∀ r ∈ rs, Four r b) := by
    cases blocks with
    | nil => exact (Stage.pure hs hu ⟨rfl, fun _ h => nomatch h⟩).recording
    | cons first rest =>
      rw [List.mapM_cons, head first rfl, switched_one]
      refine (scalars_records hs hu).bindSponge scalars_four (.inl ⟨by simp [hc.1], hc.2⟩)
        fun r v b hb sb hv hones hr => ?_
      refine (blocks_records hb hv hones rest fun x hx => valBound_grow (hblocks x (by simp [hx])) sb).bind
        fun rs w c hc' bc hw ⟨hl, hrs⟩ => ?_
      refine (Stage.pure hc' hw ⟨by simp [hl], fun x hx => ?_⟩).recording
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr.grow bc
      · exact hrs x hx
  have step (u : Transcript) (hu : Ready u s) (hc : Clear u.sponge) : RecordingStage s u (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf last n
      return (residual.flatten, ← Transcript.sample)) Bound :=
    (blocksRun u hu hc).bind fun rs v b hb sb hv hrs => tail rs hb hv (valBound_grow hlast sb) hrs
  have clear : SpongeRuns (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf last n
      return (residual.flatten, ← Transcript.sample)) Clear Clear :=
    ((SpongeRuns.mapM (fun block => switched_ground block _ (nextScalars_ground 4)) blocks).imp
      (fun _ h => h.2) fun _ h => h).bind fun _ => (grindCheckIf_flushes last n).bind fun _ =>
        sample_clear.bind fun _ => SpongeRuns.pure _ _
  have ports : ZeroWalk (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf last n
      return (residual.flatten, ← Transcript.sample)) :=
    PortActions.bind (keepPorts_list _ fun block => switched_ports block _ (keepPorts_list _ fun _ => scalar_ports)
      fun a => Mux.list_ports (fun a b => Mux.val_ports a block b) a _) fun _ =>
      PortActions.bind (grindCheckIf_ports _ _) fun _ => PortActions.bind sample_ports fun _ => PortActions.pure _
  exact switched_clean (Bound := Bound) replay grow hs ht empty zero hlast keep clear ports
    (fun a => Mux.prod_ports (fun a b => Mux.list_ports (fun x y => Mux.val_ports x last y) a b)
      (fun a b => Mux.val_ports a last b) a _)
    (step t ht ⟨empty, ht.2⟩) (step _ ht ⟨empty, ht.2⟩)

end

end VerifierCircuit.Proof
