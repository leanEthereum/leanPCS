module

public import VerifierCircuit.Proof.WhirLevelUForward
import VerifierCircuit.Proof.WhirQueriesUForward
import VerifierCircuit.Proof.WhirLevelUQueries
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.SizesUOrderStep
public import VerifierCircuit.Proof.BusGkrU

open LeanPCS

/-! # The query slots of a level from an accepting stock run

`queriesForward` proves `QueriesForward`. Where the masks read a count of queries, the slots replay the stock positions
after the first sample (`queriesU_forward` with `sampleQueriesFrom_eq`). Where each sample mask reads zero, they replay
a pure stock program (`queriesU_forward_off`). Where `first` also reads zero, each slot reads zero (`queriesU_zero`)
because each sample, its bits, its windows at each depth, each `select` of the windows and each `mux` read zero.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open Spec.Verifier (eToNat)
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Level)

/-- A fold whose step keeps a bound and keeps a fact of its value. -/
private theorem foldlM_keeps {α β : Type} (f : β → α → Build β) (B : β → Builder → Prop)
    (P : (Word → UInt64) → β → Prop) (xs : List α) {s : Builder} (b₀ : β) (hs : Allocated s) (h₀ : B b₀ s)
    (each : ∀ x ∈ xs, ∀ b t, Allocated t → s.values.size ≤ t.values.size → B b t →
      Checked t (f b x) B (fun w b' => P w b → P w b')) :
    Checked s (xs.foldlM f b₀) B (fun w b => P w b₀ → P w b) := by
  induction xs generalizing s b₀ with
  | nil => exact Checked.pure hs h₀ fun _ _ h => h
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (each x List.mem_cons_self b₀ s hs (Nat.le_refl _) h₀).bind (Q := fun b w c => P w b → P w c)
      (fun b t ht st hb => ih b ht hb fun y hy b' u hu tu hb' =>
        each y (List.mem_cons_of_mem _ hy) b' u hu (st.trans tu) hb')
      fun _ _ _ _ p q h => q (p h)

/-- The values of the pairs after `addTo` are the values before it and the new value. -/
private theorem addTo_in {values : List Val} {s : Builder} (hs : Allocated s) (d : List (Val × Val))
    (entry value : Val) (hd : ∀ p ∈ d, ValBound p.1 s ∧ ValBound p.2 s ∧ p.1 ∈ values) (he : ValBound entry s)
    (hv : ValBound value s) (mem : value ∈ values) :
    Checked s (OneHot.addTo d entry value) (fun d t => ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t ∧ p.1 ∈ values)
      (fun _ _ => True) := by
  induction d generalizing s with
  | nil =>
    refine Checked.pure hs (fun p hp => ?_) fun _ _ => trivial
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hv, he, mem⟩
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    have grow {q : Val × Val} (hq : q ∈ rest) {t : Builder} (st : s.values.size ≤ t.values.size) :
        ValBound q.1 t ∧ ValBound q.2 t ∧ q.1 ∈ values :=
      let ⟨b₁, b₂, m⟩ := hd q (List.mem_cons_of_mem _ hq)
      ⟨valBound_grow b₁ st, valBound_grow b₂ st, m⟩
    obtain ⟨b₁, b₂, m⟩ := hd _ List.mem_cons_self
    rw [OneHot.addTo]
    split
    · refine Checked.seq (add_checked hs b₂ he) fun x t ht st hx => ?_
      refine Checked.pure ht (fun q hq => ?_) fun _ _ _ => trivial
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨valBound_grow b₁ st, hx, m⟩
      · exact grow hq st
    · refine Checked.seq (ih hs (fun q hq => grow hq le_rfl) he hv) fun r t ht st hr => ?_
      refine Checked.pure ht (fun q hq => ?_) fun _ _ _ => trivial
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨valBound_grow b₁ st, valBound_grow b₂ st, m⟩
      · exact hr q hq

/-- `select` of values that read zero reads zero, for any entries. -/
private theorem select_zero {s : Builder} (hs : Allocated s) (o : OneHot) {values : List Val}
    (ho : OneHotBound o s) (hv : ListBound values s) :
    Checked s (o.select values) ValBound (fun w v => (∀ x ∈ values, eval w x = 0) → eval w v = 0) := by
  unfold OneHot.select
  refine Checked.guard fun _ => ?_
  cases values with
  | nil => exact ⟨fun he => by simp at he⟩
  | cons first rest =>
    simp only
    split
    · exact Checked.pure hs (hv first List.mem_cons_self) fun w _ zero => zero first List.mem_cons_self
    · refine Checked.seq (foldlM_keeps _ (fun d t => ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t ∧ p.1 ∈ first :: rest)
        (fun _ _ => True) _ [] hs (fun _ h => nomatch h) fun p hp d t ht st hd => ?_) fun d t ht st hd => ?_
      · obtain ⟨he, hx⟩ := List.of_mem_zip hp
        exact (addTo_in ht d p.1 p.2 hd (valBound_grow (ho _ he) st) (valBound_grow (hv _ hx) st) hx).imp
          (fun _ _ _ _ h => h) fun _ _ _ _ _ => trivial
      · refine (foldlM_keeps _ ValBound (fun w a => (∀ x ∈ first :: rest, eval w x = 0) → eval w a = 0) _
          (Val.constant 0) ht (constant_bound 0 t) fun p hp a u hu tu ha => ?_).imp
          (fun _ _ _ _ h => h) fun w _ _ h _ => h fun _ => eval_constant w 0
        have hp' := hd p (List.mem_of_mem_filter hp)
        refine Checked.seq (mul_checked hu (valBound_grow hp'.2.1 tu) (valBound_grow hp'.1 tu))
          fun m v hv' uv hm => ?_
        refine (add_checked hv' (valBound_grow ha uv) hm).imp (fun _ _ _ _ h => h)
          fun w _ _ addRead mulRead before zero => ?_
        rw [addRead, mulRead, before zero, zero _ hp'.2.2]
        simp

/-- The slots of windows that read zero read zero. -/
private theorem slotsOf_zero {s : Builder} (hs : Allocated s) {level : Level} (hheight : OneHotBound level.height s)
    (hq : ListBound level.queries s) {windows : List (List Val)} (hw : ∀ ws ∈ windows, ListBound ws s) :
    Checked s (slotsOf level windows) (fun _ _ => True)
      (fun w positions => (∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0) → ∀ v ∈ positions, eval w v = 0) := by
  have slot (j : Nat) {t : Builder} (ht : Allocated t) (st : s.values.size ≤ t.values.size) :
      Checked t (level.height.select (windows.map fun ws => ws.getD j (.constant 0))) ValBound
        (fun w x => (∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0) → eval w x = 0) := by
    refine (select_zero ht _ (hheight.grow st) fun v hv => ?_).imp (fun _ _ _ _ h => h)
      fun w x _ h zero => h fun v hv => ?_
    · obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hv
      rw [List.getD_eq_getElem?_getD]
      cases e : ws[j]? with
      | none => exact constant_bound 0 t
      | some v => exact valBound_grow (hw ws hws v (List.mem_of_getElem? e)) st
    · obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hv
      rw [List.getD_eq_getElem?_getD]
      cases e : ws[j]? with
      | none => exact eval_constant w 0
      | some v => exact zero ws hws v (List.mem_of_getElem? e)
  unfold slotsOf
  refine Checked.seq (slot 0 hs le_rfl) fun first t ht st hfirst => ?_
  refine Checked.seq (Checked.mapM _ ValBound (fun w (_ : Val × Nat) v =>
      (∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0) → eval w first = 0 → eval w v = 0)
    (fun _ _ _ h st => valBound_grow h st) _ ht fun x hx u hu tu => ?_) fun rest u hu tu _ => ?_
  · obtain ⟨active, j⟩ := x
    have hactive : ValBound active u := by
      obtain ⟨_, e⟩ := List.mem_zipIdx' (List.mem_of_mem_drop hx)
      exact valBound_grow (hq active (e ▸ List.getElem_mem _)) (st.trans tu)
    refine Checked.seq (slot j hu (st.trans tu)) fun sl v hv uv hsl => ?_
    refine (mux_checked hv (valBound_grow hactive uv) hsl (valBound_grow hfirst (tu.trans uv))).imp
      (fun _ _ _ _ h => h) fun w _ _ muxRead slRead zero firstZero => ?_
    rw [muxRead, slRead zero, firstZero]
    simp
  · refine Checked.pure hu trivial fun w _ restRead firstRead zero v hv => ?_
    rcases List.mem_cons.mp hv with rfl | hv
    · exact firstRead zero
    · obtain ⟨_, _, r⟩ := forall₂_mem restRead hv
      exact r zero (firstRead zero)

private theorem getElem!_zero {p : Array Val} {w : Word → UInt64} (h : ∀ v ∈ p.toList, eval w v = 0) (a : Nat) :
    eval w p[a]! = 0 := by
  by_cases ha : a < p.size
  · rw [getElem!_pos p a ha]
    exact h _ (Array.getElem_mem_toList ha)
  · rw [getElem!_neg p a ha]
    show (0 : E) + default = 0
    rw [zero_add]
    decide

private theorem packedLimbs_zero (w : Word → UInt64) :
    ∀ {vs : List Val} {n : Nat}, (∀ v ∈ vs, eval w v = 0) → packedLimbs w vs n = 0
  | [], _, _ => rfl
  | v :: vs, n, h => by
    rw [packedLimbs, h v List.mem_cons_self, packedLimbs_zero w fun x hx => h x (List.mem_cons_of_mem _ hx)]
    show (0 : K) * K.ofBits (2 ^ n) + 0 = 0
    simp

/-- The bits of a sample that reads zero read zero. -/
private theorem bits_zero {w : Word → UInt64} (base : BaseWords w) {ws : Ext} {L : Nat} {bits : List Val}
    (read : ∃ ids : List Word, bits = ids.map Val.ofWord ∧
      ids.map w = (List.range L).map fun p => bitWord ((eToNat (readExt w ws)).testBit p))
    (zero : readExt w ws = 0) : ∀ v ∈ bits, eval w v = 0 := by
  obtain ⟨ids, rfl, h⟩ := read
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  obtain ⟨p, -, e⟩ := List.mem_map.mp (h ▸ List.mem_map_of_mem hj)
  have zeroNat : eToNat (0 : E) = 0 := by decide
  rw [ofWord_eval w base.zero j, ← e, zero, zeroNat, Nat.zero_testBit]
  rfl

/-- The prefix packs of bits that read zero read zero. -/
private theorem prefixPacks_zero {s : Builder} (hs : Allocated s) (bs : List Val) (hb : ListBound bs s) :
    Checked s (prefixPacks bs) (fun p b => ListBound p.toList b)
      (fun w p => (∀ x ∈ bs, eval w x = 0) → ∀ v ∈ p.toList, eval w v = 0) := by
  unfold prefixPacks
  refine (Checked.loop bs.zipIdx #[Val.constant 0] _ (fun _ p b => ListBound p.toList b ∧ ListBound bs b)
    (fun w _ p => (∀ x ∈ bs, eval w x = 0) → ∀ v ∈ p.toList, eval w v = 0)
    hs ⟨fun v hv => by simp at hv; exact hv ▸ constant_bound 0 s, hb⟩ (fun w _ _ v hv => by simp at hv; simp [hv])
    ?_).imp (fun _ _ _ _ h => h.1) fun _ _ _ h => h
  intro pre x rest p q hxs hq ⟨hp, hbq⟩
  obtain ⟨bit, j⟩ := x
  have mem : bit ∈ bs := by
    obtain ⟨_, e⟩ := List.mem_zipIdx' (show (bit, j) ∈ bs.zipIdx by rw [hxs]; simp)
    exact e ▸ List.getElem_mem _
  dsimp only
  refine Checked.seq (mul_checked hq (hbq bit mem) (constant_bound _ q)) fun m t ht qt hm => ?_
  refine Checked.seq (add_checked ht (getElem!_bound (listBound_grow hp qt) _) hm) fun n u hu tu hn => ?_
  refine Checked.pure hu ⟨_, rfl, fun v hv => ?_, listBound_grow (listBound_grow hbq qt) tu⟩
    fun w _ addRead mulRead before => ⟨_, rfl, fun zero v hv => ?_⟩
  · rw [Array.toList_push] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact listBound_grow (listBound_grow hp qt) tu v hv
    · exact List.mem_singleton.mp hv ▸ hn
  · rw [Array.toList_push] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact before zero v hv
    · rw [List.mem_singleton.mp hv, addRead, mulRead, getElem!_zero (before zero), zero bit mem]
      simp

/-- A window of bits and prefix packs that read zero reads zero. -/
private theorem windowAt_zero {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) {bits : List Val}
    (hbits : ListBound bits s) {p : Array Val} (hp : ListBound p.toList s) (a d : Nat) :
    Checked s (windowAt heights bits p a d) ValBound
      (fun w v => (∀ x ∈ bits, eval w x = 0) → (∀ x ∈ p.toList, eval w x = 0) → eval w v = 0) := by
  unfold windowAt
  split
  · refine (pack_checked' hs _ fun v hv => hbits v (List.mem_of_mem_drop (List.mem_of_mem_take hv))).imp
      (fun _ _ _ _ h => h) fun w _ _ read zero _ => ?_
    rw [read, packedLimbs_zero w fun v hv => zero v (List.mem_of_mem_drop (List.mem_of_mem_take hv))]
    rfl
  · refine Checked.seq (add_checked hs (getElem!_bound hp _) (getElem!_bound hp _)) fun x t ht st hx => ?_
    refine (mul_checked ht hx (constant_bound _ t)).imp (fun _ _ _ _ h => h) fun w _ _ mulRead addRead _ zero => ?_
    rw [mulRead, addRead, getElem!_zero zero, getElem!_zero zero]
    simp

/-- The windows that a sample that reads zero adds read zero, at each depth. -/
private theorem addWindows_zero {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat)
    {sample : Val} (hv : ValBound sample s) {windows : List (List Val)} (hw : ∀ ws ∈ windows, ListBound ws s) :
    Checked s (addWindows heights i sample windows) (fun out b => ∀ ws ∈ out, ListBound ws b)
      (fun w out => eval w sample = 0 → (∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0) →
        ∀ ws ∈ out, ∀ v ∈ ws, eval w v = 0) := by
  unfold addWindows
  refine Checked.seq (limbs_checked hs hv) fun ws b hb sb hws => ?_
  refine Checked.seq (limbBits_checked hb hws _) fun ys c hc bc ⟨ids, hflat, _, hids⟩ => ?_
  have bound : ListBound ys.flatten c := by
    rw [hflat]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact ofWord_bound hc (hids j hj)
  have cont (pk : Array Val) (d : Builder) (hd : Allocated d) (cd : c.values.size ≤ d.values.size)
      (hpk : ListBound pk.toList d) :
      Checked d (((heights.zip (slotsAt heights i)).zip windows).mapM fun x => do
          let l ← (List.range (x.1.2.2 - x.1.2.1)).mapM fun j => windowAt heights ys.flatten pk (j * x.1.1.1) x.1.1.1
          pure (x.2 ++ l))
        (fun out b => ∀ ws ∈ out, ListBound ws b)
        (fun w out => (∀ v ∈ ys.flatten, eval w v = 0) → (∀ v ∈ pk.toList, eval w v = 0) →
          (∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0) → ∀ ws ∈ out, ∀ v ∈ ws, eval w v = 0) := by
    refine (Checked.mapM _ ListBound (fun w (x : ((Nat × Nat) × Nat × Nat) × List Val) out =>
        (∀ v ∈ x.2, eval w v = 0) → (∀ v ∈ ys.flatten, eval w v = 0) → (∀ v ∈ pk.toList, eval w v = 0) →
          ∀ v ∈ out, eval w v = 0)
      (fun _ _ _ h st => listBound_grow h st) _ hd ?_).imp (fun _ _ _ _ h => h.2)
      fun w out _ h zeroBits zeroPacks zeroWindows ws' hws' => ?_
    · rintro ⟨x, ws'⟩ hx t ht st
      have hws' := hw ws' (List.of_mem_zip hx).2
      refine Checked.seq (Checked.mapM _ ValBound (fun w (_ : Nat) v =>
          (∀ v ∈ ys.flatten, eval w v = 0) → (∀ v ∈ pk.toList, eval w v = 0) → eval w v = 0)
        (fun _ _ _ h st => valBound_grow h st) _ ht fun j _ u hu tu => ?_) fun l u hu tu ⟨_, hl⟩ => ?_
      · exact (windowAt_zero hu heights (listBound_grow bound (by omega)) (listBound_grow hpk (by omega)) _ _).imp
          (fun _ _ _ _ h => h) fun _ _ _ h => h
      · refine Checked.pure hu (fun v hv => ?_) fun w _ windowsRead zeroWs zeroBits zeroPacks v hv => ?_
        · rcases List.mem_append.mp hv with hv | hv
          · exact listBound_grow hws' (by omega) v hv
          · exact hl v hv
        · rcases List.mem_append.mp hv with hv | hv
          · exact zeroWs v hv
          · obtain ⟨_, _, r⟩ := forall₂_mem windowsRead hv
            exact r zeroBits zeroPacks
    · obtain ⟨x, hx, r⟩ := forall₂_mem h hws'
      exact r (zeroWindows x.2 (List.of_mem_zip hx).2) zeroBits zeroPacks
  dsimp only
  split
  · refine Checked.seq (prefixPacks_zero hc _ fun v hv => bound v (List.mem_of_mem_take hv))
      fun pk d hd cd hpk => (cont pk d hd cd hpk).imp (fun _ _ _ _ h => h)
      fun w out base h packsRead bitsRead limbsRead zero zeroWindows => ?_
    have zeroBits := bits_zero base bitsRead (limbsRead.trans zero)
    exact h zeroBits (packsRead fun x hx => zeroBits x (List.mem_of_mem_take hx)) zeroWindows
  · rw [pure_bind]
    refine (cont _ c hc le_rfl fun v hv => ?_).imp (fun _ _ _ _ h => h)
      fun w out base h bitsRead limbsRead zero zeroWindows => ?_
    · simp at hv
      exact hv ▸ constant_bound 0 c
    · exact h (bits_zero base bitsRead (limbsRead.trans zero)) (fun v hv => by simp at hv; simp [hv]) zeroWindows

/-- One step of the loop of `sampleWindows`. -/
private def sampleStep (first : Val) (level : Level) (x : Val × Nat) (windows : List (List Val)) :
    Walk (ForInStep (List (List Val))) := do
  let sample ← if x.2 = 0 then pure first else Transcript.switched x.1 (.constant 0) Transcript.sample
  return .yield (← liftM (addWindows (heightsOf level) x.2 sample windows))

private theorem sampleWindows_step (first : Val) (level : Level) :
    sampleWindows first level =
      forIn level.samples.zipIdx ((heightsOf level).map fun _ => []) (sampleStep first level) := rfl

/-- The samples after the first where each sample mask reads zero. Each sample and its windows read zero, so the slots
read zero where the windows so far read zero. -/
private theorem loopZero_at {w : Word → UInt64} (base : BaseWords w) (first : Val) {level : Level} (n : Nat) :
    ∀ (i : Nat), level.samples.length - i = n → ∀ (windows : List (List Val)) {s : Builder} {t : Transcript},
      0 < i → Allocated s → Ready t s → QueriesBound level s → (∀ ws ∈ windows, ListBound ws s) →
      CheckedAtU w s t (forIn (level.samples.zipIdx.drop i) windows (sampleStep first level) >>= fun ws =>
          liftM (slotsOf level ws))
        (Pure.pure ()) (fun _ => ()) (fun _ _ => True)
        ((∀ sel ∈ level.samples, eval w sel = 0) ∧ ∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0)
        (fun positions => ∀ v ∈ positions, eval w v = 0) := by
  induction n with
  | zero =>
    intro i hn windows s t hi hs ht hlevel hw
    rw [List.drop_eq_nil_of_le (by simp; omega), List.forIn_nil, pure_bind]
    exact lift_at base ht (slotsOf_zero hs hlevel.1 hlevel.2.2 hw) fun _ ok read => ⟨read ok.2, rfl⟩
  | succ n ih =>
    intro i hn windows s t hi hs ht hlevel hw
    have lt : i < level.samples.length := by omega
    rw [List.drop_eq_getElem_cons (by simpa using lt), List.forIn_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, hi.ne', ↓reduceIte, bind_assoc, pure_bind]
    have hsel : ValBound level.samples[i] s := hlevel.2.1 _ (List.getElem_mem lt)
    let P := (∀ sel ∈ level.samples, eval w sel = 0) ∧ ∀ ws ∈ windows, ∀ v ∈ ws, eval w v = 0
    have sample (t' : Transcript) (ht' : Ready t' s) :
        CheckedAtU w s t' Transcript.sample VerifierProgram.sampleChallenge (eval w) ValBound P (fun _ => True) :=
      (CheckedWalk.ofStage (sample_stage hs ht'.1) (p := fun _ => VerifierProgram.sampleChallenge)
        (v := fun w => eval w) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w base P
    have head := (((switched_at MuxChecked.val base hs ht hsel (keep := Val.constant 0) (constant_bound 0 s)
      (post := fun _ => True) (sample t ht) (sample _ ht)).weaken (pre' := P)
        fun h => ⟨h, .inl (h.1 _ (List.getElem_mem lt))⟩).program (p' := Pure.pure 0)
      fun h => by rw [h.1 _ (List.getElem_mem lt), eval_constant]; simp).pureValue
    refine (head.bind (k := fun _ => (Pure.pure () : VerifierProgram Unit) >>= fun _ => Pure.pure ())
      fun smp u b hb sb hu hsmp => (lift_at base hu
      (addWindows_zero hb (heightsOf level) i hsmp fun ws h => listBound_grow (hw ws h) sb)
      (v := fun _ => ()) (x := ()) (post := fun ws' => ∀ ws ∈ ws', ∀ v ∈ ws, eval w v = 0)
      fun _ ⟨⟨_, zeroWs⟩, _, zeroSample⟩ read => ⟨read zeroSample zeroWs, rfl⟩).bind
      fun ws' v d hd bd hv hws' => ?_).program fun _ => rfl
    exact (ih (i + 1) (by omega) ws' (by omega) hd hv
      ⟨hlevel.1.grow (sb.trans bd), listBound_grow hlevel.2.1 (sb.trans bd), listBound_grow hlevel.2.2 (sb.trans bd)⟩
      hws').weaken fun ⟨⟨⟨masks, _⟩, _⟩, zero⟩ => ⟨masks, zero⟩

/-- Where `first` and each sample mask read zero, each query slot reads zero. -/
private theorem queriesU_zero {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {w : Word → UInt64} (base : BaseWords w) {first : Val} (hfirst : ValBound first s) {level : Level}
    (hlevel : QueriesBound level s) :
    CheckedAtU w s t (Universal.Whir.queries first level) (pure ()) (fun _ => ()) (fun _ _ => True)
      ((∀ sel ∈ level.samples, eval w sel = 0) ∧ eval w first = 0)
      (fun positions => ∀ v ∈ positions, eval w v = 0) := by
  have init : ∀ ws ∈ (heightsOf level).map fun _ => [], ListBound ws s := fun ws h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact fun _ h => nomatch h
  have empty : ∀ ws ∈ (heightsOf level).map fun _ => ([] : List Val), ∀ v ∈ ws, eval w v = 0 := fun ws h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact fun _ h => nomatch h
  rw [queriesU_eq, sampleWindows_step]
  by_cases some : 0 < level.samples.length
  · rw [← List.drop_zero (l := level.samples.zipIdx), List.drop_eq_getElem_cons (by simpa using some),
      List.forIn_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, ↓reduceIte, bind_assoc, pure_bind]
    refine ((lift_at base ht (addWindows_zero hs (heightsOf level) 0 hfirst init) (v := fun _ => ()) (x := ())
      (post := fun ws => ∀ ws' ∈ ws, ∀ v ∈ ws', eval w v = 0) fun _ ok read => ⟨read ok.2 empty, rfl⟩).bind
      (k := fun _ => (Pure.pure () : VerifierProgram Unit) >>= fun _ => Pure.pure ())
      fun ws u b hb sb hu hws => ?_).program fun _ => rfl
    exact (loopZero_at base first _ 1 rfl ws (by omega) hb hu
      ⟨hlevel.1.grow sb, listBound_grow hlevel.2.1 sb, listBound_grow hlevel.2.2 sb⟩ hws).weaken
      fun ⟨⟨masks, _⟩, zero⟩ => ⟨masks, zero⟩
  · rw [List.eq_nil_of_length_eq_zero (show level.samples.zipIdx.length = 0 by rw [List.length_zipIdx]; omega),
      List.forIn_nil, pure_bind]
    exact lift_at base ht (slotsOf_zero hs hlevel.1 hlevel.2.2 init) fun _ _ read => ⟨read empty, rfl⟩

/-- A replay whose walk has a fact at each honest assignment of its end replays with this fact. -/
private theorem ForwardU.withPost {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R)
    {S : (Word → UInt64) → α → Prop}
    (extra : Allocated s → Ready t s → ∀ a u b, (f.run t).run s = some ((a, u), b) →
      ∀ w, Agrees w b → Agrees w s → Holds w b → S w a) :
    ForwardU s t f p B (fun w a _ => S w a) := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, re, pre, sync', hB, -⟩ := h.replay sync run
  exact ⟨a, u, b, re, pre, sync', hB, fun w hw =>
    extra sync.allocated sync.ready a u b re w hw (pre.agrees w hw) (sync'.honest w hw)⟩

/-- The query slots of a level in the replay direction. -/
theorem queriesForward : QueriesForward := by
  constructor
  · intro s t empty first hfirst slot hheight hsamples hqueries heights height count hc hfits hcounts hsc hqc hreads
      hsm hqm
    rw [sampleQueriesFrom_eq (Nat.div_pos (by omega) hfits.1)]
    exact queriesU_forward empty hfirst ⟨hheight, hsamples, hqueries⟩ heights ⟨hc, hfits, hcounts, hsc, hqc⟩
      ⟨hreads, hsm, hqm⟩
  · intro s t empty first hfirst slot hheight hsamples hqueries heights some single hq off
    refine (queriesU_forward_off empty hfirst ⟨hheight, hsamples, hqueries⟩ heights some single hq off ()).withPost
      (S := fun w positions => eval w first = 0 → ∀ v ∈ positions, eval w v = 0)
      fun hs ht _ _ _ run w _ ws holds zero => ?_
    have masks : ∀ sel ∈ slot.samples, eval w sel = 0 := fun sel hsel =>
      (eval_agrees (hsamples sel hsel) ws).trans (off sel hsel)
    exact ((((queriesU_zero hs ht (baseWords_of_agrees hs ws) hfirst ⟨hheight, hsamples, hqueries⟩).check run).2.2.2.2
      holds).2 ⟨masks, zero⟩).1

end VerifierCircuit.Proof
