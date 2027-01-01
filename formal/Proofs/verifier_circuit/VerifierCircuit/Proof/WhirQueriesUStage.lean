module

public import VerifierCircuit.Proof.WhirQueriesU
public import VerifierCircuit.Proof.SizesUBaseReplay
public import VerifierCircuit.Proof.WalkRecordChecks

/-! # The query slots of a WHIR level for any hints

From a ready transcript with no pending sponge value, `Universal.Whir.queries` records for any hints and ends with no
pending value (`queriesU_stage`, `queriesU_recording`). The bit checks of the windows add copies, so the run does not
extend its start state. Each assignment that agrees with the end values and satisfies the start state satisfies the
end state in its place. The walk reads no front word, keeps the cursor and adds one unit for each switched sample
(`queriesU_keeps`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

/-- A run that keeps the values of `s`, where each assignment that agrees with the end values and satisfies `s`
satisfies the end state. -/
private def Completes {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ∃ a b, f.run s = some (a, b) ∧ Allocated b ∧ s.values.size ≤ b.values.size ∧ (∀ w, Agrees w b → Agrees w s) ∧
    (∀ w, Agrees w b → Holds w s → Holds w b) ∧ P a b

private theorem Completes.pure {α : Type} {s : Builder} (hs : Allocated s) {a : α} {P : α → Builder → Prop}
    (h : P a s) : Completes s (Pure.pure a) P :=
  ⟨a, s, rfl, hs, le_rfl, fun _ hw => hw, fun _ _ h => h, h⟩

private theorem Completes.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : Completes s f P)
    (hg : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → Completes b (g a) Q) :
    Completes s (f >>= g) Q := by
  obtain ⟨a, b, he, hb, sb, ab, holds, pa⟩ := hf
  obtain ⟨c, d, hg', hd, bd, ad, holds', qc⟩ := hg a b hb sb pa
  exact ⟨c, d, by simp [he, hg'], hd, sb.trans bd, fun w hw => ab w (ad w hw),
    fun w hw h => holds' w hw (holds w (ad w hw) h), qc⟩

private theorem Completes.ofReplay {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
    (h : Replay s f P) : Completes s f P :=
  let ⟨a, b, he, hb, e, p⟩ := h
  ⟨a, b, he, hb, e.size, fun _ hw => e.agrees hw, fun w hw h => ⟨e.raw w hw h.1, (e.copies w).mpr h.2⟩, p⟩

private theorem Completes.lift {α : Type} {s : Builder} {t : Transcript} {f : Build α} {P : α → Builder → Prop}
    (h : Completes s f P) : Completes s ((liftM f : Walk α).run t) (fun r b => r.2 = t ∧ P r.1 b) := by
  change Completes s (f >>= fun a => Pure.pure (a, t)) _
  exact h.bind fun a b hb _ pa => Completes.pure hb ⟨rfl, pa⟩

/-- A loop whose body completes from each state of the invariant `P` and yields. -/
private theorem Completes.forIn {α β : Type} {f : α → β → Walk (ForInStep β)}
    {P : β → Transcript → Builder → Prop} :
    ∀ (xs : List α) {s : Builder} {t : Transcript} {b : β}, Allocated s → P b t s →
      (∀ x ∈ xs, ∀ c u q, Allocated q → s.values.size ≤ q.values.size → P c u q →
        Completes q ((f x c).run u) (fun r d => ∃ c', r.1 = .yield c' ∧ P c' r.2 d)) →
      Completes s ((forIn xs b f).run t) (fun r d => P r.1 r.2 d)
  | [], _, _, _, hs, hb, _ => Completes.pure hs hb
  | x :: xs, s, t, b, hs, hb, step => by
    rw [List.forIn_cons, StateT.run_bind]
    refine (step x List.mem_cons_self b t s hs le_rfl hb).bind fun ⟨r, u⟩ q hq sq ⟨c, hr, hc⟩ => ?_
    subst hr
    exact Completes.forIn xs hq hc fun y hy c' u' q' hq' sq' hc' =>
      step y (List.mem_cons_of_mem _ hy) c' u' q' hq' (sq.trans sq') hc'

private theorem bits_completes {s : Builder} (hs : Allocated s) {i : Word} (hi : i < s.values.size) :
    Completes s (bits i 0) ListBound := by
  obtain ⟨ids, t, run, _, bounds, assigned, checks⟩ := bits_replay hs i hi 0 (by decide)
  refine ⟨_, t, run, checks.allocated, checks.size, fun _ hw => checks.agrees hw, fun w hw h => ?_, ?_⟩
  · have raw := checks.forward w hw h.1
    obtain ⟨z, o⟩ := base_reads checks.allocated hw
    exact ⟨raw, (checks.copies w ⟨z, o⟩ raw).mpr ⟨h.2, fun _ h => absurd h (Nat.not_lt_zero _), assigned w hw⟩⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact ofWord_bound checks.allocated (bounds j hj)

private theorem bitsMap_completes {s : Builder} (hs : Allocated s) :
    ∀ (ws : List Word), (∀ j ∈ ws, j < s.values.size) →
      Completes s (ws.mapM fun x => bits x 0) (fun ls b => ListBound ls.flatten b)
  | [], _ => Completes.pure hs (fun _ h => nomatch h)
  | j :: ws, h => by
    rw [List.mapM_cons]
    refine (bits_completes hs (h j List.mem_cons_self)).bind fun l b hb sb hl => ?_
    refine (bitsMap_completes hb ws fun k hk => Nat.lt_of_lt_of_le (h k (List.mem_cons_of_mem _ hk)) sb).bind
      fun ls c hc bc hls => Completes.pure hc fun v hv => ?_
    rw [List.flatten_cons, List.mem_append] at hv
    exact hv.elim (fun hv => valBound_grow (hl v hv) bc) (hls v)

private theorem Replay.forIn {α β : Type} {xs : List α} {b : β} {f : α → β → Build (ForInStep β)}
    {P : β → Builder → Prop} {s : Builder} (hs : Allocated s) (hb : P b s)
    (step : ∀ a ∈ xs, ∀ c t, Allocated t → s.values.size ≤ t.values.size → P c t →
      Replay t (f a c) (fun r u => P r.value u)) :
    Replay s (forIn xs b f) P := by
  induction xs generalizing s b with
  | nil => exact Replay.pure hs hb
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine (step a List.mem_cons_self b s hs le_rfl hb).bind fun r t ht st hr => ?_
    cases r with
    | done c => exact Replay.pure ht hr
    | yield c => exact ih ht hr fun a ha c u hu tu hc => step a (List.mem_cons_of_mem _ ha) c u hu (st.size.trans tu) hc

private theorem Replay.mapLength {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (lift : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f a) P) :
    Replay s (xs.mapM f) (fun ys t => (∀ y ∈ ys, P y t) ∧ ys.length = xs.length) := by
  obtain ⟨ys, t, run, ht, st, hys⟩ := Replay.listMap xs hs (P := P) lift step
  exact ⟨ys, t, run, ht, st, hys, mapM_run_length f xs run⟩

private theorem Replay.iteBind {α β : Type} {s : Builder} {p : Prop} [Decidable p] {f g : Build α}
    {k : α → Build β} {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : p → Replay s f P)
    (hg : ¬p → Replay s g P) (hk : ∀ a t, Allocated t → Extends s t → P a t → Replay t (k a) Q) :
    Replay s (if p then f >>= k else g >>= k) Q := by
  split
  · exact (hf ‹_›).bind hk
  · exact (hg ‹_›).bind hk

private theorem getElem!_bound {xs : Array Val} {s : Builder} (h : ListBound xs.toList s) (j : Nat) :
    ValBound xs[j]! s := by
  by_cases hj : j < xs.size
  · rw [getElem!_pos xs j hj]
    exact h _ (Array.getElem_mem_toList hj)
  · rw [getElem!_neg xs j hj]
    exact constant_bound 0 s

/-- The prefix packs record for any hints. -/
theorem prefixPacks_replay {s : Builder} (hs : Allocated s) {bits : List Val} (hbits : ListBound bits s) :
    Replay s (prefixPacks bits) (fun prefixes b => ListBound prefixes.toList b) := by
  refine Replay.forIn hs (by simpa [ListBound] using constant_bound 0 s) fun ⟨bit, j⟩ hj prefixes t ht st hp => ?_
  refine (mul_replay ht bit _ (valBound_grow (hbits bit (List.fst_mem_of_mem_zipIdx hj)) st)
    (constant_bound _ t)).bind fun m u hu tu hm => ?_
  refine (add_replay hu _ m ((getElem!_bound hp j).lift tu) hm).bind fun a v hv uv ha => Replay.pure hv ?_
  intro y hy
  change y ∈ (prefixes.push a).toList at hy
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  exact hy.elim (fun hy => ((hp y hy).lift tu).lift uv) fun hy => hy ▸ ha

/-- A window records for any hints, where the bits and the prefix packs are bounded and a window of the one tree
height fits a word. -/
theorem windowAt_replay {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) {bits : List Val}
    {prefixes : Array Val} (hbits : ListBound bits s) (hp : ListBound prefixes.toList s) (a : Nat) {depth : Nat}
    (fits : heights.length = 1 → depth ≤ 64) : Replay s (windowAt heights bits prefixes a depth) ValBound := by
  unfold windowAt
  split
  · rename_i one
    refine pack_replay hs _ 0 ?_ fun v hv => hbits v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    have := fits one
    simp only [List.length_take]
    omega
  · exact (add_replay hs _ _ (getElem!_bound hp _) (getElem!_bound hp _)).bind fun d t ht _ hd =>
      mul_replay ht d _ hd (constant_bound _ t)

/-- The windows that a sample adds complete for any hints. A window of the one tree height fits a word. -/
private theorem addWindows_completes {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat)
    {sample : Val} (hsample : ValBound sample s) {windows : List (List Val)}
    (hwindows : ∀ ws ∈ windows, ListBound ws s) (len : windows.length = heights.length)
    (single : heights.length = 1 → ∀ h ∈ heights, h.1 ≤ 64) :
    Completes s (addWindows heights i sample windows)
      (fun out b => (∀ ws ∈ out, ListBound ws b) ∧ out.length = heights.length) := by
  unfold addWindows
  refine (Completes.ofReplay (limbs_replay hs sample hsample)).bind fun x b hb sb hx => ?_
  refine (bitsMap_completes hb _ fun j hj => hx j (List.mem_of_mem_take hj)).bind fun ls c hc bc hls => ?_
  dsimp only
  refine Completes.ofReplay (Replay.iteBind (P := fun (prefixes : Array Val) d => ListBound prefixes.toList d)
    (fun _ => prefixPacks_replay hc fun v hv => hls v (List.mem_of_mem_take hv))
    (fun _ => Replay.pure hc (by simpa [ListBound] using constant_bound 0 c)) fun prefixes d hd cd hp => ?_)
  refine (Replay.mapLength _ hd (P := ListBound) (fun h e v hv => (h v hv).lift e) fun x hx e he de => ?_).imp
    fun out f _ _ ⟨bound, length⟩ => ⟨bound, by simp [length, slotsAt, len]⟩
  obtain ⟨⟨⟨depth, count⟩, start, stop⟩, ws⟩ := x
  obtain ⟨hh, hws⟩ := List.of_mem_zip hx
  refine (Replay.listMap _ he (P := ValBound) (fun h e => h.lift e) fun k _ r hr er =>
    windowAt_replay hr heights (listBound_grow hls (cd.size.trans (de.trans er))) (listBound_grow hp (de.trans er))
      _ fun one => single one _ (List.of_mem_zip hh).1).bind fun l q hq eq hl => Replay.pure hq fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv
  · exact valBound_grow (hwindows ws hws v hv) (sb.trans (bc.trans (cd.size.trans (de.trans eq.size))))
  · exact hl v hv

/-- The loop over the samples completes for any hints and ends with no pending value. -/
private theorem sampleWindows_completes {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) {first : Val} (hfirst : ValBound first s) {level : Universal.Whir.Level}
    (samples : ListBound level.samples s) (single : (heightsOf level).length = 1 → ∀ h ∈ heightsOf level, h.1 ≤ 64) :
    Completes s ((sampleWindows first level).run t) (fun r b => Ready r.2 b ∧ r.2.sponge.pending = [] ∧
      (∀ ws ∈ r.1, ListBound ws b) ∧ r.1.length = (heightsOf level).length) := by
  unfold sampleWindows
  refine Completes.forIn (P := fun (windows : List (List Val)) u b => Ready u b ∧ u.sponge.pending = [] ∧
    (∀ ws ∈ windows, ListBound ws b) ∧ windows.length = (heightsOf level).length) _ hs
    ⟨ht, empty, fun ws hws => (List.mem_map.mp hws).elim fun _ h => h.2 ▸ (fun _ h => nomatch h), by simp⟩
    fun ⟨sel, i⟩ hx windows u q hq sq ⟨hu, eu, hw, len⟩ => ?_
  have tail (sample : Val) (v : Transcript) (d : Builder) (hd : Allocated d) (qd : q.values.size ≤ d.values.size)
      (hv : Ready v d) (ev : v.sponge.pending = []) (hsample : ValBound sample d) :
      Completes d ((do
        let l ← liftM (addWindows (heightsOf level) i sample windows)
        pure (ForInStep.yield l) : Walk _).run v) (fun r e => ∃ c, r.1 = .yield c ∧ Ready r.2 e ∧
          r.2.sponge.pending = [] ∧ (∀ ws ∈ c, ListBound ws e) ∧ c.length = (heightsOf level).length) := by
    rw [StateT.run_bind]
    exact (Completes.lift (addWindows_completes hd _ i hsample (fun ws h => listBound_grow (hw ws h) qd) len
      single)).bind fun ⟨l, v'⟩ e he de ⟨same, hl, ll⟩ =>
        Completes.pure he ⟨l, rfl, same ▸ hv.grow de, same ▸ ev, hl, ll⟩
  dsimp only
  split
  · rw [pure_bind]
    exact tail first u q hq le_rfl hu eu (valBound_grow hfirst sq)
  · rw [StateT.run_bind]
    refine (Completes.ofReplay (switched_stage MuxReplay.val (fun h size => valBound_grow h size) hq hu eu
      (valBound_grow (samples sel (List.fst_mem_of_mem_zipIdx hx)) sq) (constant_bound 0 q) (sample_empty hq hu)
      (sample_empty (t := { u with cursor := { proof := [] }, reads := false }) hq hu))).bind
      fun ⟨y, v⟩ d hd qd ⟨hv, hy, ev⟩ => tail y v d hd qd hv ev hy

/-- The slots record for any hints where the one-hot has an entry for each list of windows. -/
theorem slotsOf_replay {s : Builder} (hs : Allocated s) {level : Universal.Whir.Level}
    (height : OneHotBound level.height s) (queries : ListBound level.queries s) {windows : List (List Val)}
    (hwindows : ∀ ws ∈ windows, ListBound ws s) (len : level.height.entries.length = windows.length)
    (nonempty : 0 < windows.length) (hq : 0 < level.queries.length) :
    Replay s (slotsOf level windows) (fun out b => ListBound out b ∧ out.length = level.queries.length) := by
  have slot (j : Nat) {b : Builder} (hb : Allocated b) (sb : s.values.size ≤ b.values.size) :
      Replay b (level.height.select (windows.map fun ws => ws.getD j (.constant 0))) ValBound := by
    refine oneHot_select_replay hb _ _ (height.grow sb) (fun v hv => ?_) (by simp [len])
      (List.ne_nil_of_length_pos (by simpa using nonempty))
    obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hv
    rw [List.getD_eq_getElem?_getD]
    cases e : ws[j]? with
    | none => exact constant_bound 0 b
    | some v => exact valBound_grow (hwindows ws hws v (List.mem_of_getElem? e)) sb
  unfold slotsOf
  refine (slot 0 hs le_rfl).bind fun first b hb sb hfirst => ?_
  refine (Replay.mapLength _ hb (P := ValBound) (fun h e => h.lift e) fun ⟨active, j⟩ hj c hc bc => ?step).bind
    fun rest d hd bd ⟨hrest, length⟩ => Replay.pure hd ⟨fun v hv => ?bound, ?count⟩
  case step =>
    exact (slot j hc (sb.size.trans bc)).bind fun v e he ce hv =>
      mux_replay he (valBound_grow (queries active (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_drop hj)))
        (sb.size.trans (bc.trans ce.size))) hv (valBound_grow hfirst (bc.trans ce.size))
  case bound =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hfirst.lift bd
    · exact hrest v hv
  case count =>
    simp only [List.length_cons, length, List.length_drop, List.length_zipIdx]
    omega

/-- From a ready transcript with no pending sponge value, `queries` records for any hints and ends with no pending
value. The run keeps the values of `s`. Each assignment that agrees with the end values and satisfies the start state
satisfies the end state. -/
theorem queriesU_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) {first : Val} (hfirst : ValBound first s) {level : Universal.Whir.Level}
    (hlevel : QueriesBound level s) (heights : level.height.entries.length = level.counts.length)
    (some : 0 < level.counts.length) (single : level.counts.length = 1 → level.height.low ≤ 64)
    (hq : 0 < level.queries.length) :
    ∃ positions u b, ((Universal.Whir.queries first level).run t).run s = .some ((positions, u), b) ∧
      Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ u.sponge.pending = [] ∧
      (ListBound positions b ∧ positions.length = level.queries.length) ∧
      (∀ w, Agrees w b → Agrees w s) ∧ ∀ w, Agrees w b → Holds w s → Holds w b := by
  have length : (heightsOf level).length = level.counts.length := by simp [heightsOf]
  have depth (one : (heightsOf level).length = 1) (h : Nat × Nat) (hh : h ∈ heightsOf level) : h.1 ≤ 64 := by
    have := List.mem_range'_1.mp (List.of_mem_zip hh).1
    have := single (length ▸ one)
    omega
  obtain ⟨⟨windows, u⟩, b, run, hb, sb, ab, holds, hu, eu, hw, len⟩ :=
    sampleWindows_completes hs ht empty hfirst hlevel.2.1 depth
  obtain ⟨positions, d, run', hd, bd, hp⟩ := slotsOf_replay hb (hlevel.1.grow sb) (listBound_grow hlevel.2.2 sb) hw
    (by rw [len, length, heights]) (by rw [len, length]; exact some) hq
  refine ⟨positions, u, d, ?_, hd, sb.trans bd.size, hu.lift bd, eu, hp, fun w hw => ab w (bd.agrees hw),
    fun w hw h => ?_⟩
  · rw [queriesU_eq]
    simp [StateT.run_bind, run, run']
  · have h' := holds w (bd.agrees hw) h
    exact ⟨bd.raw w hw h'.1, (bd.copies w).mpr h'.2⟩

/-- Each run keeps the cursor, the reads flag and the front words, and appends units over no front word. -/
structure ReadsNoWord {α : Type} (f : Walk α) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a : α}, (f.run t).run s = some ((a, u), b) →
    u.cursor = t.cursor ∧ u.reads = t.reads ∧ u.front = t.front ∧
      ∃ units, u.units.toList = t.units.toList ++ units ∧ ∀ x ∈ units, x.1 = t.front.size ∧ x.2.1 = t.front.size

/-- A pure walk reads nothing. -/
theorem ReadsNoWord.pure {α : Type} (a : α) : ReadsNoWord (pure a : Walk α) := by
  constructor
  intro s b t u x run
  cases run
  exact ⟨rfl, rfl, rfl, [], by simp, by simp⟩

/-- Two walks in a row that read no front word read none. -/
theorem ReadsNoWord.bind {α β : Type} {f : Walk α} {g : α → Walk β} (hf : ReadsNoWord f)
    (hg : ∀ a, ReadsNoWord (g a)) : ReadsNoWord (f >>= g) := by
  constructor
  intro s b t u y run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, v⟩, c⟩, first, last⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨c₁, r₁, f₁, us, hus, rus⟩ := hf.run first
  obtain ⟨c₂, r₂, f₂, vs, hvs, rvs⟩ := (hg a).run last
  refine ⟨c₂.trans c₁, r₂.trans r₁, f₂.trans f₁, us ++ vs, by simp [hvs, hus], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact rus x hx
  · exact f₁ ▸ rvs x hx

/-- A lifted recorder step keeps the transcript. -/
theorem ReadsNoWord.lift {α : Type} (f : Build α) : ReadsNoWord (liftM f : Walk α) := by
  constructor
  intro s b t u a run
  obtain ⟨⟨x, d⟩, -, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl, rfl, rfl, [], by simp, by simp⟩

/-- A sample changes only the sponge. -/
theorem ReadsNoWord.sample : ReadsNoWord Transcript.sample := by
  constructor
  intro s b t u a run
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc] at run
  obtain ⟨⟨_, _⟩, -, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl, rfl, rfl, [], by simp, by simp⟩

/-- A loop whose body reads no front word reads none. -/
theorem ReadsNoWord.forIn {α β : Type} {f : α → β → Walk (ForInStep β)} (h : ∀ a b, ReadsNoWord (f a b)) :
    ∀ (xs : List α) (b : β), ReadsNoWord (forIn xs b f)
  | [], _ => ReadsNoWord.pure _
  | x :: xs, b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun step => ?_
    cases step with
    | done => exact ReadsNoWord.pure _
    | yield c => exact ReadsNoWord.forIn h xs c

/-- A switched step of a step that reads no front word adds one unit over no front word. -/
theorem ReadsNoWord.switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : ReadsNoWord step) :
    ReadsNoWord (Transcript.switched sel keep step) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact ReadsNoWord.pure keep
  constructor
  intro s b t u a run
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run c1 c0 run
  rw [readIf_run] at hr
  obtain ⟨⟨⟨y', v'⟩, c'⟩, inner, e⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  have unit (us : List (Nat × Nat × Val)) (hus : ∀ x ∈ us, x.1 = t.front.size ∧ x.2.1 = t.front.size)
      (front : v'.front = t.front) :
      ∀ x ∈ us ++ [(t.front.size, v'.front.size, sel)], x.1 = t.front.size ∧ x.2.1 = t.front.size := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hus x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨rfl, by rw [front]⟩
  split at inner
  · obtain ⟨cursor, reads, front, us, hus, rus⟩ := h.run inner
    exact ⟨cursor, reads, front, _, by simp [hus], unit us rus front⟩
  · obtain ⟨⟨⟨z, x⟩, d'⟩, hz, e⟩ := Option.map_eq_some_iff.mp inner
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨-, -, front, us, hus, rus⟩ := h.run hz
    exact ⟨rfl, rfl, front, _, by simp [hus], unit us rus front⟩

/-- A walk that reads no front word appends no front word and its units. -/
theorem ReadsNoWord.appends {α : Type} {f : Walk α} (h : ReadsNoWord f) : Appends f := by
  constructor
  intro s b t u a run
  obtain ⟨-, -, front, units, hus, rus⟩ := h.run run
  exact ⟨[], units, by simp [front], hus, fun x hx => ⟨(rus x hx).1.ge, by rw [front]; exact (rus x hx).2.le⟩⟩

/-- The query slots read no front word. Each run keeps the cursor, the reads flag and the front words, and adds
one unit over no front word for each switched sample. -/
theorem queriesU_keeps (first : Val) (level : Universal.Whir.Level) :
    ReadsNoWord (Universal.Whir.queries first level) := by
  rw [queriesU_eq, sampleWindows]
  refine (ReadsNoWord.forIn (fun ⟨sel, i⟩ windows => ?_) _ _).bind fun _ => ReadsNoWord.lift _
  dsimp only
  split
  · exact (ReadsNoWord.pure _).bind fun _ => (ReadsNoWord.lift _).bind fun _ => ReadsNoWord.pure _
  · exact (ReadsNoWord.sample.switched _ _).bind fun _ => (ReadsNoWord.lift _).bind fun _ => ReadsNoWord.pure _

/-- The query slots append no front word and their units. -/
theorem Appends.queriesU (first : Val) (level : Universal.Whir.Level) :
    Appends (Universal.Whir.queries first level) :=
  (queriesU_keeps first level).appends

end VerifierCircuit.Proof
