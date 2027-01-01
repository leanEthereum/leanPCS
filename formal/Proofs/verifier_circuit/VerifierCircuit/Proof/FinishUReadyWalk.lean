module

public import VerifierCircuit.Proof.FinishUReadyTable
public import VerifierCircuit.Proof.FinishUReadyAnnounced
public import VerifierCircuit.Proof.FinishUReadyKeccak
public import VerifierCircuit.Proof.FinishURingWeightReady
public import VerifierCircuit.Proof.FinishUPortsGrowth
public import Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.AsmUWalkRecordsSteps

/-! # Readiness of the walk of a range

The walk of a range keeps the builder ready for the finisher, for any hints. It bounds the root, the ladder, the
target and the bytecode claim of its result, and the basis of its opening is a ready step with a bounded value at each
later bounded point. The Keccak reduction needs facts of the runs besides bounds (`KeccakRunsU`). The slots of a ready
builder cover the permutation inputs, so the end of the walk also meets `PermutationsReady`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)
open Spec.VerifierCircuit.Universal (Range Counts Placements)

/-- Facts of the runs of the walk of `r` at the layout `l` that the Keccak reduction needs besides bounds. -/
structure KeccakRunsU (l : Layout) (r : Range) : Prop where
  /-- The Keccak reduction takes the instance from the first four coordinates of its point. -/
  four : 4 ≤ l.tableLogHeights[opKeccak]!
  /-- The one-hot of the Keccak height has an entry, and its top is the Keccak height of `l`. -/
  heights : WalkReturns (Universal.readAnnounced l r) fun x =>
    ∀ o ∈ x.1.heights[opKeccak]?, 0 < o.entries.length ∧ o.high = l.tableLogHeights[opKeccak]!
  /-- The Keccak point of the table sumcheck has one coordinate for each row bit below the top of the one-hot. -/
  points : ∀ counts forms fp point target,
    WalkReturns (Universal.tableSumcheck tables counts forms fp point target) fun ev =>
      ∀ o ∈ counts.heights[opKeccak]?, 0 < o.entries.length → (ev[opKeccak]!).1.length = o.high

private theorem ReadyWalk.withReturns {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α → Builder → Prop} {R : α → Prop} (h : ReadyWalk s t f P) (w : WalkReturns f R) :
    ReadyWalk s t f (fun x b => P x b ∧ R x) :=
  ⟨fun hs ht run => let ⟨a, b, c, d⟩ := h.run hs ht run; ⟨a, b, c, d, w.run run⟩⟩

private theorem ReadyWalk.bindSponge {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} {S R : Sponge → Prop} (a : ReadyWalk s t f P)
    (sr : SpongeRuns f S R) (hS : S t.sponge)
    (b : ∀ x u c, s.values.size ≤ c.values.size → P x c → R u.sponge → ReadyWalk c u (g x) Q) :
    ReadyWalk s t (f >>= g) Q := by
  constructor; intro _ _ _ hs ht run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨x, u⟩, c⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc, sz, hu, hx⟩ := a.run hs ht one
  obtain ⟨hd, more, hv, hy⟩ := (b x u c sz hx (sr.run one hS)).run hc hu two
  exact ⟨hd, sz.trans more, hv, hy⟩

private theorem ReadyWalk.of_recording {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α → Builder → Prop} (h : FinishReady s → SpongeBound t.sponge s → FinishRecordingStage s t f P) :
    ReadyWalk s t f P := by
  constructor; intro x u b hs ht run
  obtain ⟨a, v, c, run', hc, sz, ⟨hv, -⟩, p⟩ := h hs ht
  rw [run] at run'
  cases run'
  exact ⟨hc, sz, hv, p⟩

private theorem ReadyWalk.failure {α : Type} {s : Builder} {t : Transcript} {P : α → Builder → Prop} :
    ReadyWalk s t (failure : Walk α) P :=
  ⟨fun _ _ run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem walkGuard (p : Prop) [Decidable p] (s : Builder) (t : Transcript) :
    ReadyWalk s t (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using ReadyWalk.pure (s := s) (t := t) (a := ()) (P := fun _ _ => True) trivial
  · constructor; intro _ _ _ _ _ run; simp [h, StateT.run_failure, Option.failure_eq_none] at run

private theorem countsGrow {counts : Counts} {s b : Builder} (h : CountsBound counts s)
    (z : s.values.size ≤ b.values.size) : CountsBound counts b :=
  ⟨h.1.grow z, fun o m => (h.2.1 o m).grow z, h.2.2.1.grow z, h.2.2.2.grow z⟩

private theorem ladderGrow {ladder : Universal.Whir.Ladder} {b c : Builder} (h : LadderBound ladder b)
    (z : b.values.size ≤ c.values.size) : LadderBound ladder c := by
  obtain ⟨hs, hr, hl, hv, ho⟩ := h
  refine ⟨hs.grow z, hr.grow z, hl.grow z, fun l m => ?_, listBound_grow ho z⟩
  obtain ⟨a, x, n, t, sm, q, o, bl⟩ := hv l m
  exact ⟨valBound_grow a z, valBound_grow x z, valBound_grow n z, t.grow z, listBound_grow sm z, listBound_grow q z,
    listBound_grow o z, listBound_grow bl z⟩

private theorem rowsIndex {rows : List TableEvaluations} {s : Builder} (h : RowsBound rows s) (i : Nat) :
    ListBound rows[i]!.1 s ∧ ListBound rows[i]!.2 s := by
  by_cases hi : i < rows.length
  · rw [getElem!_pos rows i hi]
    exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg rows i hi]
    exact ⟨(fun _ m => nomatch m), (fun _ m => nomatch m)⟩

private theorem exposeWalk_ready (v : Val) {s : Builder} (t : Transcript) (hv : ValBound v s) :
    ReadyWalk s t (do
      let limbs ← v.limbs
      for w in limbs do Word.expose w
      return limbs : Walk Ext) Bounded := by
  refine (ReadyWalk.liftBuild (readyLimbs v hv)).bind fun limbs u b z bounds => ?_
  change ReadyWalk b u (do
    let _ ← forIn limbs.toArray PUnit.unit (fun i _ => do Word.expose i; return .yield PUnit.unit)
    pure limbs) _
  rw [← Array.forIn_toList]
  refine (ReadyWalk.forList _ _ _ (fun _ _ => True) trivial fun i hit _ c u' zc _ => ?_).bind
    fun _ _ d zd _ => .pure (bounds.grow zd)
  have ex : ReadyStep c (Word.expose i) (fun _ _ => True) := by
    constructor; rintro ⟨⟩ e hc re
    exact ⟨expose_ready hc (hc.allocated.size ▸ (bounds i hit).trans_le zc) re, by cases re; rfl, trivial⟩
  exact (ReadyWalk.liftBuild ex).bind fun _ _ _ _ _ => .pure trivial

/-- The walk of a range keeps the builder ready for the finisher and bounds the root, the ladder, the target and the
bytecode claim. The basis of the opening is a ready step with a bounded value at each later bounded point. -/
theorem walkU_ready (l : Layout) (r : Range) {ws : Digest} (s : Builder) (t : Transcript) (hw : Bounded ws s)
    (runs : KeccakRunsU l r) :
    ReadyWalk s t (Universal.walk l r ws) (fun res b => Bounded res.opening.root b ∧
      LadderBound res.opening.ladder b ∧ ValBound res.opening.target b ∧ (∀ p ∈ res.bytecodePoint, Bounded p b) ∧
      Bounded res.bytecodeValue b ∧
      ∀ pt c, b.values.size ≤ c.values.size → ListBound pt c → ReadyStep c (res.opening.basis pt) ValBound) := by
  unfold Universal.walk
  refine ((readAnnouncedU_ready l r s t).withReturns runs.heights).bind fun x u₁ b₁ z₁ hx => ?_
  obtain ⟨counts, rows⟩ := x
  obtain ⟨⟨hc, hl, hrows⟩, hk⟩ := hx
  dsimp only at hk ⊢
  refine (ReadyWalk.liftBuild (Placements.new_ready hc.2.2.2 l)).bind fun placements u₂ b₂ z₂ hP => ?_
  refine (nextDigest_ready b₂ u₂).bind fun root u₃ b₃ z₃ hroot => ?_
  refine (readOodU_ready b₃ u₃ (hc.2.2.2.1.grow (by omega))).bind fun ood u₄ b₄ z₄ hood => ?_
  obtain ⟨oodWeight, oodValue⟩ := ood
  obtain ⟨⟨zs, hzs, rfl⟩, hov⟩ := hood
  refine (verifyBusBalanceU_ready b₄ u₄ l (countsGrow hc (by omega)) (hP.grow (by omega))
    fun row m => listBound_grow (hrows row m) (by omega)).bind fun bus u₅ b₅ z₅ hbus => ?_
  refine (sample_ready b₅ u₅).bind fun xc u₆ b₆ z₆ hxc => ?_
  refine (ReadyWalk.liftBuild (powers_ready _ hxc)).bind fun xi u₇ b₇ z₇ hxi => ?_
  have takes (n : Nat) : ListBound (xi.take n) b₇ := fun v m => hxi v (List.mem_of_mem_take m)
  have drops (n : Nat) : ListBound (xi.drop n) b₇ := fun v m => hxi v (List.mem_of_mem_drop m)
  simp only [List.splitAt_eq]
  refine (ReadyWalk.liftBuild (dot_ready (drops _) (listBound_grow hbus.totals (by omega)))).bind
    fun target u₈ b₈ z₈ htarget => ?_
  refine ((tableSumcheckU_ready b₈ u₈ tables (fun o m => (hc.2.1 o m).grow (by omega))
    (hbus.forms.grow (by omega)) (listBound_grow (drops _) z₈)
    (listBound_grow hbus.point (by omega)) htarget).withReturns (runs.points _ _ _ _ _)).bind
    fun ev u₉ b₉ z₉ hev => ?_
  refine (sample_ready b₉ u₉).bind fun c u₁₀ b₁₀ z₁₀ hcb => ?_
  have words (k : Nat) (hk : k < 4) : ValBound (ws.map Val.ofWord)[k] b₁₀ := by
    rw [Vector.getElem_map]
    have z : s.values.size ≤ b₁₀.values.size := by omega
    exact valBound_ofWord (Nat.lt_of_lt_of_le (hw _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hk))) z)
  have initial : ∀ x ∈ bus.claims ++ (LeanVM.Protocol.Verifier.globalColumnBases.zip ev).flatMap (fun (base, pt, vs) =>
      vs.zipIdx.map fun (v, k) => (⟨base + k, pt, v⟩ : ColumnClaim)), ListBound x.point b₁₀ ∧ ValBound x.value b₁₀ := by
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact ⟨listBound_grow (hbus.claims x m).1 (by omega), valBound_grow (hbus.claims x m).2 (by omega)⟩
    · obtain ⟨⟨base, pt, vs⟩, mz, mx⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨v, k⟩, mv, rfl⟩ := List.mem_map.mp mx
      have hr := hev.1 _ (List.of_mem_zip mz).2
      exact ⟨listBound_grow hr.1 (by omega), valBound_grow (hr.2 v (List.fst_mem_of_mem_zipIdx mv)) (by omega)⟩
  refine (ReadyWalk.forList _ _ _ (fun claims b => ∀ x ∈ claims, ListBound x.point b ∧ ValBound x.value b) initial
    ?_).bind fun claims u₁₁ b₁₁ z₁₁ hclaims => ?_
  · rintro ⟨⟨a, a'⟩, col⟩ m acc d u zd hacc
    have pair := List.fst_mem_of_mem_zipIdx m
    have ha : ValBound a d ∧ ValBound a' d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨valBound_grow (words 0 (by decide)) zd, valBound_grow (words 2 (by decide)) zd⟩
      · exact ⟨valBound_grow (words 1 (by decide)) zd, valBound_grow (words 3 (by decide)) zd⟩
      · exact ⟨constant_bound _ _, constant_bound _ _⟩
    dsimp only
    refine (ReadyWalk.liftBuild (multilinearEval_ready (xs := [a, a']) (pt := [c]) ?_ ?_)).bind
      fun v u' e ze hv => .pure fun x mx => ?_
    · intro y my
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      exacts [ha.1, ha.2]
    · intro y my
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      exact my ▸ valBound_grow hcb (by omega)
    rcases List.mem_append.mp mx with mx | mx
    · exact ⟨listBound_grow (hacc x mx).1 ze, valBound_grow (hacc x mx).2 ze⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mx
      subst mx
      refine ⟨fun y my => ?_, hv⟩
      simp only [List.mem_cons, List.mem_replicate] at my
      rcases my with rfl | ⟨-, rfl⟩
      · exact valBound_grow hcb (by omega)
      · exact constant_bound _ _
  obtain ⟨hpt, hvs⟩ := rowsIndex (hev.1.grow (by omega) : RowsBound ev b₁₁) opKeccak
  have hout : ListBound ((ev[opKeccak]!.2.drop LeanVM.Protocol.Verifier.keccakOut).take
                          LeanVM.Protocol.Verifier.keccakOutputWords) b₁₁ :=
    fun v m => hvs v (List.mem_of_mem_drop (List.mem_of_mem_take m))
  have hins : ListBound ((ev[opKeccak]!.2.drop LeanVM.Protocol.Verifier.keccakInw).take
                          LeanVM.Protocol.Verifier.keccakInputWords) b₁₁ :=
    fun v m => hvs v (List.mem_of_mem_drop (List.mem_of_mem_take m))
  refine (keccakClaims_ready b₁₁ u₁₁ hout hins).bindSponge (keccakClaims_ground _ _) trivial
    fun kc u₁₂ b₁₂ z₁₂ hkc ground => ?_
  obtain ⟨hko, hkov, hki, hkiv, nko, nki⟩ := hkc
  split
  rotate_left
  · exact ReadyWalk.failure
  rename_i height hheight
  have entry := hk height hheight
  have hh : OneHotBound height b₁ := hc.2.1 height (List.mem_of_getElem? hheight)
  refine (ReadyWalk.of_recording fun hr sp => verifyKeccakU_finishReady hr ⟨sp, ground⟩ height _ _ _ _ _ _
    (fun x m => valBound_grow (hh x m) (by omega)) entry.1 (listBound_grow hpt (by omega)) hko hkov hki hkiv
    ((hev.2 height hheight entry.1).trans entry.2) nko nki runs.four entry.2).bind fun ks u₁₃ b₁₃ z₁₃ hks => ?_
  refine (ringSwitchU_ready b₁₃ u₁₃ ks.1 height hks.2.1).bind fun rs u₁₄ b₁₄ z₁₄ hrs => ?_
  obtain ⟨target', weight⟩ := rs
  obtain ⟨htg, cs, hcs, hweight⟩ := hrs
  dsimp only at hweight htg ⊢
  subst hweight
  refine (ReadyWalk.mapList (P := Bounded) bus.bytecodePoint (fun h z => h.grow z) fun v m d u zd =>
    exposeWalk_ready v u (valBound_grow (hbus.bytecodePoint v m) (by omega))).bind fun bp u₁₅ b₁₅ z₁₅ hbp => ?_
  refine (exposeWalk_ready bus.bytecodeValue u₁₅ (valBound_grow hbus.bytecodeValue (by omega))).bind
    fun bv u₁₆ b₁₆ z₁₆ hbv => ?_
  refine (walkGuard _ b₁₆ u₁₆).bind fun _ u₁₇ b₁₇ z₁₇ _ => ?_
  refine (sample_ready b₁₇ u₁₇).bind fun sc u₁₈ b₁₈ z₁₈ hsc => ?_
  refine (ReadyWalk.liftBuild (powers_ready _ hsc)).bind fun scales u₁₉ b₁₉ z₁₉ hscales => ?_
  have hfiltered : ∀ x ∈ claims.filter (fun x => placements.commits x.column),
      ListBound x.point b₁₉ ∧ ValBound x.value b₁₉ := fun x m =>
    ⟨listBound_grow (hclaims x (List.mem_filter.mp m).1).1 (by omega),
      valBound_grow (hclaims x (List.mem_filter.mp m).1).2 (by omega)⟩
  have hvalues : ListBound ([target'] ++ (claims.filter fun x => placements.commits x.column).map (·.value) ++
      [oodValue]) b₁₉ := fun v m => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at m
    rcases m with (rfl | ⟨x, mx, rfl⟩) | rfl
    · exact valBound_grow htg (by omega)
    · exact (hfiltered x mx).2
    · exact valBound_grow hov (by omega)
  refine (ReadyWalk.liftBuild (dot_ready hscales hvalues)).bind fun target u₂₀ b₂₀ z₂₀ htarget => ?_
  refine .pure ⟨hroot.grow (by omega), ladderGrow hl (by omega), htarget, fun p m => (hbp p m).grow (by omega),
    hbv.grow (by omega), fun pt c zc hpt => ?_⟩
  dsimp only
  refine (Placements.atStack_ready (hP.grow (by omega)) hpt).bind fun shared c₁ _ y₁ hsh => ?_
  refine (Placements.above_ready (hP.grow (by omega)) _ hsh).bind fun ab c₂ _ y₂ hab => ?_
  refine ((window_ready pt height _ (listBound_grow hpt (by omega))
    (fun x m => valBound_grow (hh x m) (by omega))).bind fun win c₃ _ y₃ hwin =>
      ringWeight_ready _ _ _ (listBound_grow hks.1 (by omega)) hwin (listBound_grow hcs (by omega))).bind
    fun wv c₄ _ y₄ hwv => ?_
  refine (readyMul _ _ (valBound_grow hab y₄) hwv).bind fun first c₅ _ y₅ hfirst => ?_
  refine (Placements.onStack_ready (hP.grow (by omega)) (fun x m => listBound_grow (hfiltered x m).1 (by omega))
    (hsh.grow (by omega))).bind fun ons c₆ _ y₆ hons => ?_
  refine (eqEval_ready (listBound_grow hzs (by omega)) (listBound_grow hpt (by omega))).bind
    fun oe c₇ _ y₇ hoe => ?_
  refine dot_ready (listBound_grow hscales (by omega)) fun v m => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (rfl | m) | rfl
  · exact valBound_grow hfirst (by omega)
  · exact valBound_grow (hons v m) y₇
  · exact hoe

end VerifierCircuit.Proof
