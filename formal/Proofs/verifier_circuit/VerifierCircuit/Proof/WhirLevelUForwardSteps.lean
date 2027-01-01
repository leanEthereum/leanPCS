module

public import VerifierCircuit.Proof.WhirLevelUForwardGrind
public import VerifierCircuit.Proof.WhirLevelUKeptSteps
public import VerifierCircuit.Proof.WhirLevelURecordsSteps
public import VerifierCircuit.Proof.WalkOodUForward
public import VerifierCircuit.Proof.WalkForwardDigest

/-! # Masked switched steps from an accepting stock run

A list of switched steps whose selectors read `m` ones and then zeros replays `m` stock steps, and the other steps read
as `keep` (`switchedMasks_forwardU`). The residual blocks of a level and its OOD samples have this form. Each step
keeps an invariant of the sponge that fixes the tags of its pending values, as the selection of the sponge needs.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The stock program of `n` switched steps whose selectors read `m` ones and then zeros. -/
def maskStock {β : Type} (p : VerifierProgram β) (y₀ : β) : Nat → Nat → VerifierProgram (List β)
  | _, 0 => Pure.pure []
  | m, n + 1 => (if 0 < m then p else Pure.pure y₀) >>= fun y => do
    let ys ← maskStock p y₀ (m - 1) n
    Pure.pure (y :: ys)

/-- A step that records from the empty proof and keeps an invariant of the sponge that fixes its pending tags runs
honestly from the empty proof. -/
theorem Stage.honestEmpty {α : Type} {s : Builder} {t : Transcript} {step : Walk α} {Bound : α → Builder → Prop}
    {I : Spec.VerifierCircuit.Sponge → Prop} (tags : ∀ a c, I a → I c → a.pending.map Prod.snd = c.pending.map Prod.snd)
    (keeps : SpongeRuns step I I) (hI : I t.sponge) (hon : Honest s)
    (h : Stage s { t with cursor := { proof := [] }, reads := false } step Bound) : HonestEmpty s t step Bound := by
  obtain ⟨⟨x, v⟩, c, re, hc, e, hv, hx⟩ := h
  exact ⟨x, v, c, re, hc, e.size, fun w hw => e.agrees hw, e.honest hon, hv, hx, tags _ _ (keeps.run re hI) hI⟩

/-- Switched steps whose selectors read `m` ones and then zeros replay `m` runs of the stock program of their step,
and the other steps read as `keep`. Each step keeps the invariant `I` of the sponge, which fixes the pending tags. -/
theorem switchedMasks_forwardU {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {keep : α} {y₀ : β} {step : Walk α}
    {p : VerifierProgram β} {I : Spec.VerifierCircuit.Sponge → Prop} (hkeep : ∀ b, Bound keep b)
    (named : ∀ w, read w keep = y₀)
    (tags : ∀ a c, I a → I c → a.pending.map Prod.snd = c.pending.map Prod.snd)
    (keepsStep : SpongeRuns step I I) (keeps : ∀ sel, SpongeRuns (Transcript.switched sel keep step) I I)
    (forward : ∀ {s : Builder} {t : Transcript}, ForwardU s t step p Bound (fun w x y => read w x = y))
    (empty : ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → Honest s → I t.sponge →
      HonestEmpty s t step Bound)
    (grows : Appends step) :
    ∀ (sels : List Val) (m : Nat) {s : Builder} {t : Transcript}, I t.sponge → ListBound sels s →
      sels.map (eval (hints s)) = ones sels.length m →
      ForwardU s t (sels.mapM fun sel => Transcript.switched sel keep step) (maskStock p y₀ m sels.length)
        (fun xs b => xs.length = sels.length ∧ ∀ x ∈ xs, Bound x b) (fun w xs ys => xs.map (read w) = ys)
  | [], _, _, _, _, _, _ => ForwardU.pure [] [] ⟨rfl, by simp⟩ fun _ _ => rfl
  | sel :: sels, m, s, t, hI, hb, hr => by
    rw [List.mapM_cons]
    simp only [List.map_cons, List.length_cons, ones_succ, List.cons.injEq] at hr
    have hsel : ValBound sel s := hb sel (by simp)
    have bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1 := by
      rw [hr.1]
      split <;> simp
    have same : (if 0 < m then p else Pure.pure y₀) = (if eval (hints s) sel = 1 then p else Pure.pure y₀) := by
      rw [hr.1]
      by_cases h : 0 < m <;> simp [h]
    show ForwardU s t _ (maskStock p y₀ m (sels.length + 1)) _ _
    rw [maskStock, same]
    refine (switchedRun_forwardU checked replay hsel (hkeep s) (fun w _ => named w) bool (fun _ => forward)
      (fun _ _ _ _ re => tags _ _ (keepsStep.run re hI) hI) (fun _ hs ht hon => empty hs ht hon hI)
      grows).bindRun fun x u b y run pre hx rx => ?_
    have hI' : I u.sponge := (keeps sel).run run hI
    have hb' : ListBound sels b := fun v hv => valBound_grow (hb v (by simp [hv])) pre.size
    have hr' : sels.map (eval (hints b)) = ones sels.length (m - 1) := by
      rw [← hr.2]
      exact List.map_congr_left fun v hv => eval_agrees (hb v (by simp [hv])) (pre.agrees _ fun _ _ => rfl)
    refine (switchedMasks_forwardU checked replay hkeep named tags keepsStep keeps forward empty grows sels (m - 1)
      hI' hb' hr').bind fun xs v d ys pre' hxs rxs => ?_
    refine ForwardU.pure (x :: xs) (y :: ys) ⟨by simp [hxs.1], fun z hz => ?_⟩ fun w hw => ?_
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact checked.grow hx pre'.size
      · exact hxs.2 z hz
    · simp only [List.map_cons, List.cons.injEq]
      exact ⟨rx w (pre'.agrees w hw), rxs w hw⟩

/-- A stage of a step that takes the sponge from `P` to `Q` ends with a sponge in `Q`. -/
private theorem Stage.sponge {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {B : α → Builder → Prop}
    {P Q : Spec.VerifierCircuit.Sponge → Prop} (h : Stage s t f B) (keeps : SpongeRuns f P Q) (hI : P t.sponge) :
    Replay s (f.run t) (fun r b => (Ready r.2 b ∧ B r.1 b) ∧ Q r.2.sponge) := by
  obtain ⟨⟨a, u⟩, b, run, hb, e, hu, ha⟩ := h
  exact ⟨(a, u), b, run, hb, e, ⟨hu, ha⟩, keeps.run run hI⟩

/-- `switched_stage` for a step that keeps an invariant `I` of the sponge that fixes the pending tags. -/
theorem switched_stageI {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {I : Spec.VerifierCircuit.Sponge → Prop}
    (tags : ∀ a c, I a → I c → a.pending.map Prod.snd = c.pending.map Prod.snd) {s : Builder} {t : Transcript}
    {sel : Val} {keep : α} {step : Walk α} (keepsStep : SpongeRuns step I I) (hs : Allocated s) (ht : Ready t s)
    (hI : I t.sponge) (hsel : ValBound sel s) (hkeep : Bound keep s) (on : Stage s t step Bound)
    (off : Stage s { t with cursor := { proof := [] }, reads := false } step Bound) :
    Stage s t (Transcript.switched sel keep step) Bound := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact Replay.pure hs ⟨ht, hkeep⟩
  have first : ∃ r c, ((Transcript.readIf sel step).run t).run s = some (r, c) ∧ Allocated c ∧ Extends s c ∧
      Ready r.2 c ∧ Bound r.1 c ∧ r.2.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd := by
    by_cases hint : sel.assigned (s.values[·]!) = 1
    · obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy⟩ := on
      have hIv : I v.sponge := keepsStep.run run hI
      refine ⟨(y, { v with units := v.units.push (t.front.size, v.front.size, sel) }), c, ?_, hc, sc, hv, hy,
        tags _ _ hIv hI⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy⟩ := off
      let v₁ : Transcript :=
        { v with cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size, sel) }
      have hIv : I v.sponge := keepsStep.run run hI
      refine ⟨(y, v₁), c, ?_, hc, sc, hv, hy, tags _ _ hIv hI⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy, drained⟩ := first
  unfold Stage
  rw [switched_run_eq c1 c0]
  refine Replay.bind (P := fun r b => Ready r.2 b ∧ Bound r.1 b ∧
      r.2.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd)
    ⟨(y, v), c, run, hc, sc, hv, hy, drained⟩ fun r c' hc' sc' ⟨hr, hry, tagsR⟩ => ?_
  obtain ⟨sp, d, spRun, hd, cd, hsp⟩ :=
    sponge_replay hc' (valBound_grow hsel sc'.size) hr (Ready.grow ht sc'.size) tagsR
  refine Replay.bind (P := fun sp b => SpongeBound sp b ∧ sp.ground = none)
    ⟨sp, d, spRun, hd, cd, hsp⟩ fun sp d hd cd hsp => ?_
  refine (replay hd (valBound_grow hsel (sc'.size.trans cd.size)) (grow hry cd.size)
    (grow hkeep (sc'.size.trans cd.size))).bind fun x e he de hx => ?_
  exact Replay.pure he ⟨⟨hsp.1.lift de, hsp.2⟩, hx⟩

/-- Switched steps that keep an invariant `I` of the sponge that fixes the pending tags record honestly where their
step records honestly from each transcript whose sponge has `I`. -/
theorem switchedMasks_stage {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {I : Spec.VerifierCircuit.Sponge → Prop}
    (tags : ∀ a c, I a → I c → a.pending.map Prod.snd = c.pending.map Prod.snd) {keep : α} {step : Walk α}
    (hkeep : ∀ b, Bound keep b) (keepsStep : SpongeRuns step I I)
    (keeps : ∀ sel, SpongeRuns (Transcript.switched sel keep step) I I)
    (stage : ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → I t.sponge → Stage s t step Bound) :
    ∀ (sels : List Val) {s : Builder} {t : Transcript}, Allocated s → Ready t s → I t.sponge → ListBound sels s →
      Replay s ((sels.mapM fun sel => Transcript.switched sel keep step).run t)
        (fun r b => (Ready r.2 b ∧ r.1.length = sels.length ∧ ∀ x ∈ r.1, Bound x b) ∧ I r.2.sponge)
  | [], s, t, hs, ht, hI, _ => Replay.pure hs ⟨⟨ht, rfl, fun _ h => nomatch h⟩, hI⟩
  | sel :: sels, s, t, hs, ht, hI, hb => by
    rw [List.mapM_cons, StateT.run_bind]
    refine ((switched_stageI replay grow tags keepsStep hs ht hI (hb sel (by simp)) (hkeep s) (stage hs ht hI)
      (stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht hI)).sponge (keeps sel) hI).bind
      fun ⟨x, u⟩ b hb' e ⟨⟨hu, hx⟩, hIu⟩ => ?_
    rw [StateT.run_bind]
    refine (switchedMasks_stage replay grow tags hkeep keepsStep keeps stage sels hb' hu hIu
      (fun v hv => valBound_grow (hb v (by simp [hv])) e.size)).bind
      fun ⟨xs, v⟩ c hc e' ⟨⟨hv, hl, hxs⟩, hIv⟩ => ?_
    refine Replay.pure hc ⟨⟨hv, by simp [hl], fun z hz => ?_⟩, hIv⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hx e'.size
    · exact hxs z hz

/-- Four scalars record honestly with their count. -/
private theorem nextScalars_four_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t (Transcript.nextScalars 4) (fun xs b => xs.length = 4 ∧ ∀ x ∈ xs, ValBound x b) := by
  obtain ⟨⟨xs, u⟩, b, run, hb, e, hu, hxs⟩ := nextScalars_stage hs ht 4
  exact ⟨(xs, u), b, run, hb, e, hu, by simpa using walkMapM_length _ _ _ _ run, hxs⟩

/-- The blocks of the residual record honestly from a clear sponge where the first block mask is the constant one. They
end with a sponge that retains no challenge. -/
private theorem blocks_stage {s : Builder} {t : Transcript} {blocks : List Val} (hs : Allocated s) (ht : Ready t s)
    (clear : t.sponge.pending = []) (hb : ListBound blocks s) (head : ∀ x ∈ blocks.head?, x = .constant 1) :
    Replay s ((blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)).run t)
      (fun r b => (Ready r.2 b ∧ r.1.length = blocks.length ∧ ∀ x ∈ r.1, x.length = 4 ∧ ∀ y ∈ x, ValBound y b) ∧
        r.2.sponge.ground = none) := by
  have grow {x : List Val} {b c : Builder} (h : x.length = 4 ∧ ∀ y ∈ x, ValBound y b)
      (size : b.values.size ≤ c.values.size) : x.length = 4 ∧ ∀ y ∈ x, ValBound y c :=
    ⟨h.1, fun y hy => valBound_grow (h.2 y hy) size⟩
  cases blocks with
  | nil => exact Replay.pure hs ⟨⟨ht, rfl, fun _ h => nomatch h⟩, ht.2⟩
  | cons first rest =>
    obtain rfl : first = .constant 1 := head first rfl
    rw [List.mapM_cons, switched_one, StateT.run_bind]
    refine ((nextScalars_four_stage hs ht).sponge scalars_four (.inl ⟨by simp [clear], ht.2⟩)).bind
      fun ⟨x, u⟩ b hb' e ⟨⟨hu, hx⟩, hI⟩ => ?_
    rw [StateT.run_bind]
    refine (switchedMasks_stage (Bound := fun xs b => xs.length = 4 ∧ ∀ x ∈ xs, ValBound x b)
      (keep := List.replicate 4 (Val.constant 0))
      (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val 4) grow
      (I := Ones 4) (fun a c ha hc => ha.1.trans hc.1.symm) (fun _ => ⟨by simp, fun y hy => by
        obtain rfl := List.eq_of_mem_replicate hy
        exact constant_bound _ _⟩) (scalars_four.imp (fun _ h => .inr h) fun _ h => h)
      (fun sel => switched_ones sel _ (scalars_four.imp (fun _ h => .inr h) fun _ h => h))
      (fun hs ht _ => nextScalars_four_stage hs ht) rest hb' hu hI
      (fun v hv => valBound_grow (hb v (by simp [hv])) e.size)).bind fun ⟨xs, v⟩ c hc e' ⟨⟨hv, hl, hxs⟩, hIv⟩ => ?_
    refine Replay.pure hc ⟨⟨hv, by simp [hl], fun z hz => ?_⟩, hIv.2⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hx e'.size
    · exact hxs z hz

/-- The residual step records honestly from the empty proof where its selector reads zero, from a clear sponge and with
the first block mask the constant one. -/
theorem residualStep_empty {s : Builder} {t : Transcript} {sel : Val} {blocks : List Val} (hs : Allocated s)
    (ht : Ready t s) (hon : Honest s) (clear : t.sponge.pending = []) (hsel : ValBound sel s)
    (hb : ListBound blocks s) (head : ∀ x ∈ blocks.head?, x = .constant 1) (zero : eval (hints s) sel = 0) :
    HonestEmpty s t (residualStep sel blocks)
      (fun r b => (r.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1, ValBound x b) ∧ ValBound r.2 b) := by
  obtain ⟨⟨res, u₁⟩, b₁, run₁, hb₁, e₁, ⟨hu₁, hl₁, hres⟩, hg₁⟩ :=
    blocks_stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht clear hb head
  obtain ⟨u₂, b₂, run₂, hb₂, sb₂, ab₂, hon₂, sp₂⟩ := grindCheckIf_zero_forward LeanVM.Parameters.Whir.queryGrindingBits
    (by decide) hb₁ hu₁ (e₁.honest hon) (valBound_grow hsel e₁.size)
    ((eval_agrees hsel (e₁.agrees fun _ _ => rfl)).trans zero)
  obtain ⟨⟨x, u₃⟩, b₃, run₃, hb₃, e₃, hu₃, hx₃⟩ := sample_stage hb₂ sp₂
  have tail : ((do Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits; Transcript.sample).run
      u₁).run b₁ = some ((x, u₃), b₃) := by
    simp [StateT.run_bind, run₂, run₃]
  have lengths : res.map List.length = List.replicate blocks.length 4 := by
    rw [List.map_congr_left (g := fun _ => 4) fun x hx => (hres x hx).1, List.map_const', hl₁]
  refine ⟨(res.flatten, x), u₃, b₃, ?_, hb₃, e₁.size.trans (sb₂.trans e₃.size),
    fun w hw => e₁.agrees (ab₂ w (e₃.agrees hw)), e₃.honest hon₂, hu₃,
    ⟨⟨by simp [List.length_flatten, lengths, mul_comm], fun y hy => ?_⟩, hx₃⟩,
    by rw [((grindSample_clear sel _).run tail hg₁).1, clear]⟩
  · unfold residualStep
    simp only [StateT.run_bind]
    rw [run₁]
    simp [run₂, run₃]
  · obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
    exact valBound_grow ((hres xs hxs).2 y hy) (sb₂.trans e₃.size)

/-- The OOD samples of a level from a sponge that may hold pending values, with the first mask the constant one. They
end with no pending value where the level has a sample. -/
private theorem ood_stage {s : Builder} {t : Transcript} {ood : List Val} (hs : Allocated s) (ht : Ready t s)
    (hood : ListBound ood s) (head : ∀ x ∈ ood.head?, x = .constant 1) :
    Replay s ((ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample).run t)
      (fun r b => Ready r.2 b ∧ ListBound r.1 b ∧ r.1.length = ood.length) := by
  cases ood with
  | nil => exact Replay.pure hs ⟨ht, fun _ h => by simp at h, by simp⟩
  | cons first rest =>
    obtain rfl : first = .constant 1 := head first rfl
    exact (firstSamples_stage hs ht rest fun v hv => hood v (by simp [hv])).imp
      fun _ _ _ _ ⟨hu, hz, _⟩ => ⟨hu, hz.1, by simpa using hz.2⟩

/-- The next step records honestly from the empty proof where its selector reads zero, from a clear sponge and with
the first OOD mask the constant one. -/
theorem nextStep_empty {s : Builder} {t : Transcript} {sel : Val} {ood : List Val} (hs : Allocated s)
    (ht : Ready t s) (hon : Honest s) (clear : t.sponge.pending = []) (hsel : ValBound sel s)
    (hood : ListBound ood s) (head : ∀ x ∈ ood.head?, x = .constant 1) (zero : eval (hints s) sel = 0) :
    HonestEmpty s t (nextStep sel ood)
      (fun r b => (Bounded r.1.1 b ∧ (r.1.2.length = ood.length ∧ ∀ x ∈ r.1.2, ValBound x b)) ∧
        (ValBound r.2.1 b ∧ ValBound r.2.2 b)) := by
  obtain ⟨⟨d, u₁⟩, b₁, run₁, hb₁, e₁, hu₁, hd⟩ :=
    frontDigest_stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht
  obtain ⟨⟨oods, u₂⟩, b₂, run₂, hb₂, e₂, hu₂, ho₂, hl₂⟩ :=
    ood_stage hb₁ hu₁ (fun v hv => valBound_grow (hood v hv) e₁.size) head
  obtain ⟨⟨v, u₃⟩, b₃, run₃, hb₃, e₃, hu₃, hv₃⟩ := nextScalar_stage hb₂ hu₂
  have e := e₁.trans (e₂.trans e₃)
  obtain ⟨u₄, b₄, run₄, hb₄, sb₄, ab₄, hon₄, sp₄⟩ := grindCheckIf_zero_forward LeanVM.Parameters.Whir.queryGrindingBits
    (by decide) hb₃ hu₃ (e.honest hon) (valBound_grow hsel e.size)
    ((eval_agrees hsel (e.agrees fun _ _ => rfl)).trans zero)
  obtain ⟨⟨x, u₅⟩, b₅, run₅, hb₅, e₅, hu₅, hx₅⟩ := sample_stage hb₄ sp₄
  have tail : ((do Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits; Transcript.sample).run
      u₃).run b₃ = some ((x, u₅), b₅) := by
    simp [StateT.run_bind, run₄, run₅]
  have grow := sb₄.trans e₅.size
  refine ⟨((d, oods), v, x), u₅, b₅, ?_, hb₅, e.size.trans grow, fun w hw => e.agrees (ab₄ w (e₅.agrees hw)),
    e₅.honest hon₄, hu₅, ⟨⟨fun i hi => Nat.lt_of_lt_of_le (hd i hi) ((e₂.trans e₃).size.trans grow), hl₂,
      fun y hy => valBound_grow (ho₂ y hy) (e₃.size.trans grow)⟩, valBound_grow hv₃ grow, hx₅⟩,
    by rw [((grindSample_clear sel _).run tail hu₃.2).1, clear]⟩
  unfold nextStep
  simp [StateT.run_bind, run₁, run₂, run₃, run₄, run₅]

/-- `n` masked runs of `p` that read `m` ones are `m` runs of `p`, then `n - m` copies of `y₀`. -/
theorem maskStock_eq {β : Type} (p : VerifierProgram β) (y₀ : β) : ∀ (m n : Nat), m ≤ n →
    maskStock p y₀ m n = repeatProgram p m >>= fun ys => Pure.pure (ys ++ List.replicate (n - m) y₀)
  | 0, 0, _ => rfl
  | 0, n + 1, _ => by
    rw [maskStock, ite_eq_right (lt_irrefl 0), maskStock_eq p y₀ 0 n (Nat.zero_le _)]
    rfl
  | m + 1, n + 1, h => by
    rw [maskStock, ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel, maskStock_eq p y₀ m n (by omega),
      Nat.add_sub_add_right]
    simp only [repeatProgram, VerifierProgram.bind_assoc']
    rfl

/-- Changes the stock program of a replay to an equal one. -/
theorem ForwardU.ofStockEq {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p p' : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R) (e : p = p') :
    ForwardU s t f p' B R := e ▸ h

/-- Four scalars replay the stock read of four scalars. -/
theorem nextScalars_four_forward {s : Builder} {t : Transcript} :
    ForwardU s t (Transcript.nextScalars 4) (VerifierProgram.readScalars 4)
      (fun xs b => xs.length = 4 ∧ ∀ x ∈ xs, ValBound x b) (fun w xs ys => xs.map (eval w) = ys) :=
  ((nextScalars_forward s t 4).strengthen fun _ _ _ run h => ⟨by simpa using walkMapM_length _ _ _ _ run, h⟩).toU
    (KeepsUnits.nextScalars 4)

/-- The guarded grind and the first query sample, then a continuation of the sample. -/
theorem grindSample_bind {γ δ : Type} {s : Builder} (t : Transcript) {sel : Val} (hsel : ValBound sel s)
    {k : Val → Walk γ} {p : E → VerifierProgram δ} {C : γ → Builder → Prop} {S : (Word → UInt64) → γ → δ → Prop}
    (h : ∀ x u b y, ForwardPrefixU s t b u → ValBound x b → (∀ w, Agrees w b → eval w x = y) →
      ForwardU b u (k x) (p y) C S) :
    ForwardU s t (do
        Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
        let x ← Transcript.sample
        k x)
      (do
        VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
        let y ← VerifierProgram.sampleChallenge
        p y) C S := by
  have chain := (grindIfSample_forward s t LeanVM.Parameters.Whir.queryGrindingBits (by decide) hsel).bind h
  simpa only [bind_assoc, VerifierProgram.bind_assoc'] using chain

/-- The residual step where the block masks read `m` ones, with the first block mask the constant one: `m` reads of four
scalars, zeros for the other blocks, the grind and the first query sample. -/
theorem residualStep_forward {s : Builder} (t : Transcript) {sel : Val} {blocks : List Val} {m : Nat}
    (hsel : ValBound sel s) (hb : ListBound blocks s) (clear : t.sponge.pending = []) (ground : t.sponge.ground = none)
    (head : ∀ x ∈ blocks.head?, x = .constant 1) (hm : m ≤ blocks.length)
    (reads : blocks.map (eval (hints s)) = ones blocks.length m) :
    ForwardU s t (residualStep sel blocks)
      (do let y ← stockResidual m; Pure.pure (y.1 ++ List.replicate (4 * (blocks.length - m)) 0, y.2))
      (fun r b => (r.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1, ValBound x b) ∧ ValBound r.2 b)
      (fun w r y => (r.1.map (eval w), eval w r.2) = y) := by
  have tail : ∀ (res : List (List Val)) (ys : List (List E)) {b : Builder} {u : Transcript},
      ValBound sel b → res.length = blocks.length → (∀ x ∈ res, x.length = 4 ∧ ∀ y ∈ x, ValBound y b) →
      (∀ w, Agrees w b → res.map (List.map (eval w)) = ys) →
      ForwardU b u (do
          Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
          let x ← Transcript.sample
          Pure.pure (res.flatten, x))
        (do
          VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
          let y ← VerifierProgram.sampleChallenge
          Pure.pure (ys.flatten, y))
        (fun r b => (r.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1, ValBound x b) ∧ ValBound r.2 b)
        (fun w r y => (r.1.map (eval w), eval w r.2) = y) := by
    intro res ys b u hsel' hl hres names
    refine grindSample_bind u hsel' fun x v c y pre hx rx => ForwardU.pure _ _ ⟨⟨?_, fun z hz => ?_⟩, hx⟩
      fun w hw => ?_
    · have lengths : res.map List.length = List.replicate blocks.length 4 := by
        rw [List.map_congr_left (g := fun _ => 4) fun x hx => (hres x hx).1, List.map_const', hl]
      simp [List.length_flatten, lengths, mul_comm]
    · obtain ⟨xs, hxs, hz⟩ := List.mem_flatten.mp hz
      exact valBound_grow ((hres xs hxs).2 z hz) pre.size
    · rw [List.map_flatten, names w (pre.agrees w hw), rx w hw]
  unfold residualStep
  cases blocks with
  | nil =>
    obtain rfl : m = 0 := by simpa using hm
    rw [List.mapM_nil]
    exact (ForwardU.bind (ForwardU.pure ([] : List (List Val)) ([] : List (List E))
      (B := fun res _ => res = []) (R := fun w res ys => res.map (List.map (eval w)) = ys) rfl fun _ _ => rfl)
      fun res u b ys pre hres names => by
        subst hres
        exact tail [] ys (valBound_grow hsel pre.size) rfl (by simp) names).ofStockEq (by
          simp only [stockResidual, VerifierProgram.bind_assoc']
          rfl)
  | cons first rest =>
    obtain rfl : first = .constant 1 := head first rfl
    simp only [List.map_cons, List.length_cons, ones_succ, List.cons.injEq, eval_constant] at reads hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
      by_cases h : 0 < m
      · omega
      · simp [h] at reads⟩
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, true_and] at reads
    have grow {x : List Val} {b c : Builder} (h : x.length = 4 ∧ ∀ y ∈ x, ValBound y b)
        (size : b.values.size ≤ c.values.size) : x.length = 4 ∧ ∀ y ∈ x, ValBound y c :=
      ⟨h.1, fun y hy => valBound_grow (h.2 y hy) size⟩
    have ones4 : SpongeRuns (Transcript.nextScalars 4) (Ones 4) (Ones 4) :=
      scalars_four.imp (fun _ h => .inr h) fun _ h => h
    rw [List.mapM_cons, switched_one]
    refine ((nextScalars_four_forward.bindRun (S := fun w res ys => res.map (List.map (eval w)) = ys)
      (k := fun y => maskStock (VerifierProgram.readScalars 4) (List.replicate 4 0) m' rest.length >>= fun ys =>
        Pure.pure (y :: ys))
      (C := fun res b => res.length = rest.length + 1 ∧ ∀ x ∈ res, x.length = 4 ∧ ∀ y ∈ x, ValBound y b)
      fun x u b y run pre hx rx => ?_).bind
      fun res u b ys pre hres names => tail res ys (valBound_grow hsel pre.size) hres.1 hres.2 names).ofStockEq ?_
    · have hI : Ones 4 u.sponge := scalars_four.run run (.inl ⟨by simp [clear], ground⟩)
      have hrest : ListBound rest b := fun v hv => valBound_grow (hb v (by simp [hv])) pre.size
      have reads' : rest.map (eval (hints b)) = ones rest.length m' := by
        rw [← reads]
        exact List.map_congr_left fun v hv => eval_agrees (hb v (by simp [hv])) (pre.agrees _ fun _ _ => rfl)
      refine (switchedMasks_forwardU (Bound := fun xs b => xs.length = 4 ∧ ∀ x ∈ xs, ValBound x b)
        (MuxChecked.list MuxChecked.val 4) (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val 4)
        (keep := List.replicate 4 (Val.constant 0)) (y₀ := List.replicate 4 0) (I := Ones 4)
        (fun _ => ⟨by simp, fun y hy => by
          obtain rfl := List.eq_of_mem_replicate hy
          exact constant_bound _ _⟩) (fun w => by simp [eval_constant]) (fun a c ha hc => ha.1.trans hc.1.symm)
        ones4 (fun sel => switched_ones sel _ ones4) nextScalars_four_forward
        (fun {s t} hs ht hon hI => Stage.honestEmpty (fun a c ha hc => ha.1.trans hc.1.symm) ones4 hI hon
          (nextScalars_four_stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht))
        (KeepsUnits.nextScalars 4).appends rest m' hI hrest reads').bind
        fun xs v c ys pre' hxs rxs => ForwardU.pure (x :: xs) (y :: ys) ⟨by simp [hxs.1], fun z hz => ?_⟩
          fun w hw => ?_
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact grow hx pre'.size
        · exact hxs.2 z hz
      · simp only [List.map_cons, List.cons.injEq]
        exact ⟨rx w (pre'.agrees w hw), rxs w hw⟩
    · simp only [List.length_cons] at hm ⊢
      rw [maskStock_eq _ _ m' rest.length (by omega)]
      simp only [stockResidual, VerifierProgram.bind_assoc']
      rw [← repeat_readScalars]
      simp only [repeatProgram, VerifierProgram.bind_assoc']
      congr 1
      funext x
      congr 1
      funext xs
      have flat : (x :: (xs ++ List.replicate (rest.length - m') (List.replicate 4 (0 : E)))).flatten =
          (x :: xs).flatten ++ List.replicate (4 * (rest.length + 1 - (m' + 1))) 0 := by
        rw [Nat.add_sub_add_right, ← List.cons_append, List.flatten_append, List.flatten_replicate_replicate,
          Nat.mul_comm]
      calc _ = (do
            VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
            let y ← VerifierProgram.sampleChallenge
            Pure.pure ((x :: (xs ++ List.replicate (rest.length - m') (List.replicate 4 (0 : E)))).flatten, y)) := rfl
        _ = _ := by rw [flat]; rfl

/-- `MuxChecked` with a read that forgets the value. -/
theorem MuxChecked.forget {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (h : MuxChecked α Bound read) : MuxChecked α Bound (fun _ _ => ()) :=
  ⟨h.grow, fun hs hsel hon hkeep => (h.checked hs hsel hon hkeep).imp (fun _ _ _ _ x => x)
    fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- The selectors that read `m` ones of `n`, as booleans. -/
theorem ones_decide : ∀ (n m : Nat), m ≤ n →
    (ones n m).map (fun x => decide (x = 1)) = List.replicate m true ++ List.replicate (n - m) false
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by
    rw [ones_succ, List.map_cons, ones_decide n 0 (Nat.zero_le _)]
    simp [List.replicate_succ]
  | n + 1, m + 1, h => by
    rw [ones_succ, List.map_cons, Nat.add_sub_cancel, ones_decide n m (by omega)]
    simp [List.replicate_succ]

/-- The next step where the OOD masks read `m` ones, with the first OOD mask the constant one: the commitment of the
next tree, `m` OOD samples, zeros for the other masks, the OOD value, the grind and the first query sample. The root
reads as nothing, since the stock reads it as a commitment. -/
theorem nextStep_forward {s : Builder} (t : Transcript) {sel : Val} {ood : List Val} {m height width row : Nat}
    (hsel : ValBound sel s) (hood : ListBound ood s) (clear : t.sponge.pending = []) (ground : t.sponge.ground = none)
    (head : ∀ x ∈ ood.head?, x = .constant 1) (hm : m ≤ ood.length)
    (reads : ood.map (eval (hints s)) = ones ood.length m) :
    ForwardU s t (nextStep sel ood)
      (do
        let y ← stockNext height width row m
        Pure.pure (((), y.1 ++ List.replicate (ood.length - m) 0), y.2.1, y.2.2))
      (fun r b => (Bounded r.1.1 b ∧ (r.1.2.length = ood.length ∧ ∀ x ∈ r.1.2, ValBound x b)) ∧
        (ValBound r.2.1 b ∧ ValBound r.2.2 b))
      (fun w r y => (((), r.1.2.map (eval w)), eval w r.2.1, eval w r.2.2) = y) := by
  have tail : ∀ (root : Digest) (oods : List Val) (zs : List E) {b : Builder} {u : Transcript}, Bounded root b →
      ValBound sel b → oods.length = ood.length → ListBound oods b → (∀ w, Agrees w b → oods.map (eval w) = zs) →
      ForwardU b u (do
          let value ← Transcript.nextScalar
          Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
          let first ← Transcript.sample
          Pure.pure ((root, oods), value, first))
        (do
          let value ← VerifierProgram.readScalar
          VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
          let first ← VerifierProgram.sampleChallenge
          Pure.pure (((), zs), value, first))
        (fun r b => (Bounded r.1.1 b ∧ (r.1.2.length = ood.length ∧ ∀ x ∈ r.1.2, ValBound x b)) ∧
          (ValBound r.2.1 b ∧ ValBound r.2.2 b))
        (fun w r y => (((), r.1.2.map (eval w)), eval w r.2.1, eval w r.2.2) = y) := by
    intro root oods zs b u hroot hsel' hl ho names
    refine ((nextScalar_forward b u).toU KeepsUnits.nextScalar).bind fun v u₁ b₁ y pre hv rv =>
      grindSample_bind u₁ (valBound_grow hsel' pre.size) fun x u₂ b₂ z pre' hx rx => ForwardU.pure _ _
        ⟨⟨hroot.grow (pre.size.trans pre'.size), hl, fun q hq => valBound_grow (ho q hq) (pre.size.trans pre'.size)⟩,
          valBound_grow hv pre'.size, hx⟩ fun w hw => ?_
    rw [names w (pre.agrees w (pre'.agrees w hw)), rv w (pre'.agrees w hw), rx w hw]
  unfold nextStep
  cases ood with
  | nil =>
    obtain rfl : m = 0 := by simpa using hm
    rw [List.mapM_nil]
    refine (((nextDigest_forward s t height width row).toU KeepsUnits.nextDigest).bind
      (k := fun _ => Pure.pure [] >>= fun zs => _) fun root u b _ pre hroot _ =>
        (ForwardU.pure ([] : List Val) ([] : List E) (B := fun oods _ => oods = [])
          (R := fun w oods zs => oods.map (eval w) = zs) rfl fun _ _ => rfl).bind fun oods u₁ b₁ zs pre₁ ho names =>
        by
          subst ho
          exact tail root [] zs (hroot.grow pre₁.size) (valBound_grow hsel (pre.size.trans pre₁.size)) rfl
            (fun _ h => nomatch h) names).ofStockEq ?_
    simp only [stockNext, VerifierProgram.bind_assoc']
    rfl
  | cons first rest =>
    obtain rfl : first = .constant 1 := head first rfl
    simp only [List.map_cons, List.length_cons, ones_succ, List.cons.injEq, eval_constant] at reads hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
      by_cases h : 0 < m
      · omega
      · simp [h] at reads⟩
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, true_and] at reads
    rw [List.mapM_cons, switched_one]
    refine (((nextDigest_forward s t height width row).toU KeepsUnits.nextDigest).bindRun
      (k := fun _ => (do
        let y ← VerifierProgram.sampleChallenge
        let z ← VerifierProgram.sampleChallenges m'
        Pure.pure (y :: (z ++ List.replicate (rest.length - m') 0))) >>= fun zs => _)
      fun root u b _ run₀ pre hroot _ => (((sample_forward b u).toU KeepsUnits.sample).bindRun
        (C := fun oods b => oods.length = rest.length + 1 ∧ ListBound oods b)
        (S := fun w oods zs => oods.map (eval w) = zs) fun x u₁ b₁ y run pre₁ hx rx => ?_).bind
        fun oods u₂ b₂ zs pre₂ ho names => tail root oods zs (hroot.grow pre₂.size)
          (valBound_grow hsel (pre.size.trans pre₂.size)) ho.1 ho.2 names).ofStockEq ?_
    · have clear₁ : u₁.sponge.pending = [] :=
        (sample_clear.run run (.inr (digest_ones.run run₀ ⟨by simp [clear], ground⟩).2)).1
      have size := pre.size.trans pre₁.size
      have hrest : ListBound rest b₁ := fun v hv => valBound_grow (hood v (by simp [hv])) size
      have reads' : rest.map (eval (hints b₁)) = ones rest.length m' := by
        rw [← reads]
        exact List.map_congr_left fun v hv =>
          eval_agrees (hood v (by simp [hv])) (pre.agrees _ (pre₁.agrees _ fun _ _ => rfl))
      have bools : rest.map (fun sel => decide (eval (hints b₁) sel = 1)) =
          List.replicate m' true ++ List.replicate (rest.length - m') false := by
        rw [← ones_decide _ _ (by omega), ← reads', List.map_map]
        rfl
      have zeroOne : ∀ sel ∈ rest, eval (hints b₁) sel = 0 ∨ eval (hints b₁) sel = 1 := by
        intro sel hsel'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsel'
        have e := congrArg (·[j]?) reads'
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, ones, List.getElem?_range,
          hj] at e
        split at e <;> simp_all
      refine ((((switchedSamples_forward u₁ clear₁ rest hrest zeroOne).ofStockEq (by
        rw [bools, switchedChallenges_prefix])).bind fun xs u₂ b₂ ys pre₂ hxs rxs =>
          ForwardU.pure (x :: xs) (y :: ys) (B := fun oods b => oods.length = rest.length + 1 ∧ ListBound oods b)
            (R := fun w oods zs => oods.map (eval w) = zs) ⟨by simp [hxs.2], fun z hz => ?_⟩ fun w hw => ?_).ofStockEq
        (by simp only [VerifierProgram.bind_assoc']; rfl))
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact valBound_grow hx pre₂.size
        · exact hxs.1 z hz
      · simp only [List.map_cons, List.cons.injEq]
        exact ⟨rx w (pre₂.agrees w hw), rxs w hw⟩
    · simp only [stockNext, List.length_cons, Nat.add_sub_add_right, VerifierProgram.sampleChallenges,
        VerifierProgram.bind_assoc']
      rfl

end VerifierCircuit.Proof
