module

public import VerifierCircuit.Proof.WhirLevelURecordsSteps

/-! # The records of the next root, the queries and the opening of a level

The step of a level that is not the class's last reads its next root and OOD samples (`next_clean`), the combination
challenge is a switched sample (`lambda_clean`), the query slots record by `QueriesRecords` (`queries_clean`), and the
Merkle opening records by `OpenRecords` and keeps the sponge (`rows_clean`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

section

attribute [local instance] zeroCached

private theorem sampleSwitched_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (clear : Clear t.sponge) :
    ∀ sels : List Val, ListBound sels s →
      RecordingStage s t (sels.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample)
        (fun xs b => xs.length = sels.length ∧ ListBound xs b)
  | [], _ => (Stage.pure hs ht ⟨rfl, fun _ h => nomatch h⟩).recording
  | sel :: rest, hsels => by
    rw [List.mapM_cons]
    have step (u : Transcript) (hu : Ready u s) : RecordingStage s u Transcript.sample ValBound :=
      (sample_records hs hu).strengthen fun _ _ _ _ h => h.1
    refine (switched_clearRecords (Bound := ValBound) (keep := Val.constant 0) MuxReplay.val
      (fun h size => valBound_grow h size) hs ht clear.1
      (hsels sel (by simp)) (fun _ e => nomatch e) (sample_pending.imp (fun _ h => h.2) fun _ h => h) (step t ht)
      (step _ ht)).bindSponge
      (switched_clear sel _ (sample_pending.imp (fun _ h => h.2) fun _ h => h)) clear
      fun x u b hb sb hu hclear hx => ?_
    refine (sampleSwitched_records hb hu hclear rest fun y hy => valBound_grow (hsels y (by simp [hy])) sb).bind
      fun xs v c hc bc hv ⟨hl, hxs⟩ => ?_
    refine (Stage.pure hc hv ⟨by simp [hl], fun y hy => ?_⟩).recording
    rcases List.mem_cons.mp hy with rfl | hy
    · exact valBound_grow hx bc
    · exact hxs y hy

/-- The next root, the OOD samples, the OOD value and the first query sample of a level that is not the class's last,
a switched step from a clear sponge. The first OOD sample is the constant one, so the samples after it select clear
sponges. -/
theorem next_clean (grind : GrindRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {next first : Val}
    {oods : List Val} {root : Digest} (hnext : ValBound next s) (hoods : ListBound oods s) (hroot : Bounded root s)
    (hfirst : ValBound first s) (head : ∀ x ∈ oods.head?, x = .constant 1) (n : Nat) (hn : n ≤ 64) :
    CleanStage s t (Transcript.switched next ((root, List.replicate oods.length (Val.constant 0)),
        (Val.constant 0, first)) (do
        let root ← Transcript.nextDigest
        let ood ← oods.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample
        let value ← Transcript.nextScalar
        Transcript.grindCheckIf next n
        return ((root, ood), (value, ← Transcript.sample))))
      (fun r b => (Bounded r.1.1 b ∧ r.1.2.length = oods.length ∧ ListBound r.1.2 b) ∧
        ValBound r.2.1 b ∧ ValBound r.2.2 b) := by
  let Bound : (Digest × List Val) × (Val × Val) → Builder → Prop := fun r b =>
    (Bounded r.1.1 b ∧ r.1.2.length = oods.length ∧ ListBound r.1.2 b) ∧ ValBound r.2.1 b ∧ ValBound r.2.2 b
  have grow {x : (Digest × List Val) × (Val × Val)} {b c : Builder} (h : Bound x b)
      (size : b.values.size ≤ c.values.size) : Bound x c :=
    ⟨⟨h.1.1.grow size, h.1.2.1, listBound_grow h.1.2.2 size⟩, valBound_grow h.2.1 size, valBound_grow h.2.2 size⟩
  have replay : MuxReplay ((Digest × List Val) × (Val × Val)) Bound :=
    MuxReplay.prod (A := fun (p : Digest × List Val) b => Bounded p.1 b ∧ p.2.length = oods.length ∧ ListBound p.2 b)
      (B := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b)
      (fun h size => ⟨h.1.grow size, h.2.1, listBound_grow h.2.2 size⟩)
      (fun h size => ⟨valBound_grow h.1 size, valBound_grow h.2 size⟩)
      (MuxReplay.prod (A := Bounded) (B := fun (xs : List Val) b => xs.length = oods.length ∧ ListBound xs b)
        (fun h size => h.grow size) (fun h size => ⟨h.1, listBound_grow h.2 size⟩) (MuxReplay.vector 4)
        (MuxReplay.list (Bound := ValBound) (fun h size => valBound_grow h size) MuxReplay.val _))
      (MuxReplay.prod (A := ValBound) (B := ValBound) (fun h size => valBound_grow h size)
        (fun h size => valBound_grow h size) MuxReplay.val MuxReplay.val)
  have keep : Bound ((root, List.replicate oods.length (Val.constant 0)), (Val.constant 0, first)) s :=
    ⟨⟨hroot, by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact fun _ e => nomatch e⟩,
      (fun _ e => nomatch e), hfirst⟩
  have oodsRun (u : Transcript) {q : Builder} (hq : Allocated q) (sq : s.values.size ≤ q.values.size)
      (hu : Ready u q) (two : Ones 2 u.sponge) :
      RecordingStage q u (oods.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample)
        (fun xs b => xs.length = oods.length ∧ ListBound xs b) := by
    cases oods with
    | nil => exact (Stage.pure hq hu ⟨rfl, fun _ h => nomatch h⟩).recording
    | cons first rest =>
      rw [List.mapM_cons, head first rfl, switched_one]
      refine (sample_records hq hu).bindSponge sample_clear (.inr two.2) fun x v b hb qb hv hclear hx => ?_
      refine (sampleSwitched_records hb hv hclear rest
        fun y hy => valBound_grow (hoods y (by simp [hy])) (sq.trans qb)).bind fun xs w c hc bc hw ⟨hl, hxs⟩ => ?_
      refine (Stage.pure hc hw ⟨by simp [hl], fun y hy => ?_⟩).recording
      rcases List.mem_cons.mp hy with rfl | hy
      · exact valBound_grow hx.1 bc
      · exact hxs y hy
  have step (u : Transcript) (hu : Ready u s) (hc : Clear u.sponge) : RecordingStage s u (do
      let root ← Transcript.nextDigest
      let ood ← oods.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample
      let value ← Transcript.nextScalar
      Transcript.grindCheckIf next n
      return ((root, ood), (value, ← Transcript.sample))) Bound := by
    refine (frontDigest_stage hs hu).recording.bindSponge digest_ones ⟨by simp [hc.1], hc.2⟩
      fun d v₁ b₁ hb₁ sb₁ hv₁ two hd => ?_
    refine (oodsRun v₁ hb₁ sb₁ hv₁ two).bind fun xs v₂ b₂ hb₂ sb₂ hv₂ ⟨hl, hxs⟩ => ?_
    refine (nextScalar_stage hb₂ hv₂).recording.bind fun value v₃ b₃ hb₃ sb₃ hv₃ hvalue => ?_
    have h := (grind.records hb₃ hv₃ (valBound_grow hnext (sb₁.trans (sb₂.trans sb₃))) n hn).bind
      (g := fun x => (pure ((d, xs), (value, x)) : Walk _)) fun x v₄ b₄ hb₄ sb₄ hv₄ hx =>
        (Stage.pure hb₄ hv₄ (P := Bound) ⟨⟨hd.grow (sb₂.trans (sb₃.trans sb₄)), hl,
          listBound_grow hxs (sb₃.trans sb₄)⟩, valBound_grow hvalue sb₄, hx.1⟩).recording
    rwa [bind_assoc] at h
  have clear : SpongeRuns (do
      let root ← Transcript.nextDigest
      let ood ← oods.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample
      let value ← Transcript.nextScalar
      Transcript.grindCheckIf next n
      return ((root, ood), (value, ← Transcript.sample))) Clear Clear :=
    (digest_ones.imp (fun _ h => ⟨by simp [h.1], h.2⟩) fun _ h => h.2).bind fun _ =>
      (SpongeRuns.mapM (fun sel => switched_ground sel _ (sample_pending.imp (fun _ h => h) fun _ h => h.2))
        oods).bind fun _ => (nextScalar_ground _).bind fun _ => (grindCheckIf_flushes next n).bind fun _ =>
          sample_clear.bind fun _ => SpongeRuns.pure _ _
  have ports : ZeroWalk (do
      let root ← Transcript.nextDigest
      let ood ← oods.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample
      let value ← Transcript.nextScalar
      Transcript.grindCheckIf next n
      return ((root, ood), (value, ← Transcript.sample))) :=
    PortActions.bind digest_ports fun _ => PortActions.bind (keepPorts_list _ fun sel =>
      switched_ports sel _ sample_ports fun a => Mux.val_ports a sel _) fun _ =>
      PortActions.bind scalar_ports fun _ => PortActions.bind (grindCheckIf_ports _ _) fun _ =>
      PortActions.bind sample_ports fun _ => PortActions.pure _
  exact switched_clean (Bound := Bound) replay grow hs ht empty zero hnext keep clear ports
    (fun a => Mux.prod_ports (fun a b => Mux.prod_ports (fun x y => Mux.vector_ports x next y)
      (fun x y => Mux.list_ports (fun v w => Mux.val_ports v next w) x y) a b)
      (fun a b => Mux.prod_ports (fun x y => Mux.val_ports x next y) (fun x y => Mux.val_ports x next y) a b) a _)
    (step t ht ⟨empty, ht.2⟩) (step _ ht ⟨empty, ht.2⟩)

/-- The combination challenge of a level, a switched sample from a clear sponge. -/
theorem lambda_clean {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {next : Val}
    (hnext : ValBound next s) :
    CleanStage s t (Transcript.switched next (Val.constant 0) Transcript.sample)
      (fun v b => (ValBound v b ∧ v.offset = 0) ∧ (next = .constant 0 → v = .constant 0)) :=
  (switched_clean (Bound := fun v b => ValBound v b ∧ v.offset = 0) (keep := Val.constant 0) MuxReplay.zero
    (fun h size => ⟨valBound_grow h.1 size, h.2⟩) hs ht empty zero hnext
    ⟨(fun _ e => nomatch e), rfl⟩ (sample_pending.imp (fun _ h => h.2) fun _ h => h) sample_ports
    (fun a => Mux.val_ports a next _) (sample_records hs ht) (sample_records hs ht)).withRun
    fun a u b run h => ⟨h, fun e => by
      subst e
      rw [switched_zero] at run
      exact (congrArg (·.1.1) (Option.some.inj run)).symm⟩

private theorem queriesU_zero (first : Val) (slot : Level) : PortsKept (Universal.Whir.queries first slot) := by
  unfold Universal.Whir.queries
  repeat first
    | with_reducible apply switched_ports _ _ sample_ports fun a => Mux.val_ports a _ _
    | port_step
    | with_reducible apply OneHot.select_ports
    | with_reducible apply mux_ports

/-- The query slots of a level from a clear sponge. -/
theorem queries_clean (queries : QueriesRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {first : Val} {slot : Level}
    (hfirst : ValBound first s) (hslot : SlotBound slot s) (heights : slot.height.entries.length = slot.counts.length)
    (some : 0 < slot.counts.length) (single : slot.counts.length = 1 → slot.height.low ≤ 64)
    (hq : 0 < slot.queries.length) :
    CleanStage s t (Universal.Whir.queries first slot)
      (fun r b => ListBound r b ∧ r.length = slot.queries.length) := by
  obtain ⟨positions, u, b, run, hb, sb, hu, eu, hp, hl⟩ := queries.records hs ht empty hfirst hslot.2.2.2.1
    hslot.2.2.2.2.1 hslot.2.2.2.2.2.1 heights some single hq
  exact ⟨positions, u, b, run, hb, sb, hu, eu, KeepsPorts.eq (inv := zeroCached) (queriesU_zero first slot t) run zero,
    hp, hl⟩

/-- The appended records stay bounded in a larger builder. -/
theorem LeafClaims.Appended.grow {before after : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree}
    {rowWords : OneHot} {queries : List Val} {n : Nat} {b c : Builder}
    (h : LeafClaims.Appended before after tree rowWords queries n b) (size : b.values.size ≤ c.values.size) :
    LeafClaims.Appended before after tree rowWords queries n c where
  gives := let ⟨gs, e, l, hg⟩ := h.gives; ⟨gs, e, l, fun g hg' => (hg g hg').grow size⟩
  takes := let ⟨tk, e, ht⟩ := h.takes; ⟨tk, e, ht.grow size⟩
  nodes := h.nodes
  units := h.units
  openings := let ⟨cells, e, l, hc⟩ := h.openings
    ⟨cells, e, l, fun x hx => ⟨(hc x hx).1.trans_le size, fun i hi => ((hc x hx).2.1 i hi).trans_le size,
      valBound_grow (hc x hx).2.2 size⟩⟩

/-- The folded rows of a level, the Merkle opening as a switched step whose selector is not the constant zero. The
opening keeps the sponge, so the step needs no condition on it, and the pool after the step is the pool of the
opening on both branches. -/
theorem rows_clean (merkle : OpenRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {pool : Universal.Merkle.Pool}
    {tree : Universal.Merkle.Tree} {positions : List Val} {rowWords : OneHot}
    {fold : List Word → Build Val} (nonzero : tree.active ≠ .constant 0)
    (hq : ListBound positions s) (hne : positions ≠ []) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s) (kactive : LeafClaims.InK tree.active)
    (kheight : ∀ x ∈ tree.height.entries, LeafClaims.InK x) (hnumber : tree.number < 2 ^ 31)
    (hentries : tree.height.entries ≠ []) (hhigh : tree.height.high < 64) (hvalue64 : tree.height.value ≤ 64)
    (hwords : 0 < rowWords.high)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) → ws.length = rowWords.high →
      Records q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0))
    (foldPorts : ∀ ws, ZeroBuild (fold ws)) :
    CleanStage s t (Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold)
      (fun r b => LeafClaims.Appended { pool with nodes := r.2.nodes } r.2 tree rowWords positions positions.length b ∧
        ListBound r.1 b ∧ ZeroOffsets r.1 ∧ r.1.length = positions.length) := by
  let step : Walk (List Val × Universal.Merkle.openings.Pool) :=
    Universal.Merkle.openings.open pool tree positions rowWords fold
  have opens (u : Transcript) : ∃ r v b, (step.run u).run s = some ((r, v), b) ∧ Allocated b ∧
      s.values.size ≤ b.values.size ∧ v.sponge = u.sponge ∧ b.constants[(0 : UInt64)]? = some 0 ∧
      LeafClaims.Appended { pool with nodes := r.2.nodes } r.2 tree rowWords positions positions.length b ∧
      ListBound r.1 b ∧ ZeroOffsets r.1 ∧ r.1.length = positions.length :=
    merkle.records (t := u) hs zero pool tree positions rowWords fold hq hne hroot hactive hheight hrow
      kactive kheight hnumber hentries hhigh hvalue64 hwords hfold
  unfold Universal.Whir.rows
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one]
    obtain ⟨r, u, b, run, hb, sb, sponge, zb, rest⟩ := opens t
    exact ⟨r, u, b, run, hb, sb, by unfold Ready; rw [sponge]; exact ht.grow sb, by rw [sponge]; exact empty, zb,
      rest⟩
  let keep : List Val × Universal.Merkle.openings.Pool := (positions.map fun _ => Val.constant 0, pool)
  have first : ∃ y v c, ((Transcript.readIf tree.active step).run t).run s = some ((y, v), c) ∧ Allocated c ∧
      s.values.size ≤ c.values.size ∧ v.sponge = t.sponge ∧
      LeafClaims.Appended { pool with nodes := y.2.nodes } y.2 tree rowWords positions positions.length c ∧
      ListBound y.1 c ∧ ZeroOffsets y.1 ∧ y.1.length = positions.length := by
    by_cases hint : tree.active.assigned (s.values[·]!) = 1
    · obtain ⟨r, u, b, run, hb, sb, sponge, -, rest⟩ := opens t
      refine ⟨r, { u with units := u.units.push (t.front.size, u.front.size, tree.active) }, b, ?_, hb, sb, sponge,
        rest⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨r, u, b, run, hb, sb, sponge, -, rest⟩ := opens { t with cursor := { proof := [] }, reads := false }
      let unit := (t.front.size, u.front.size, tree.active)
      refine ⟨r, { u with cursor := t.cursor, reads := t.reads, units := u.units.push unit }, b, ?_, hb, sb, sponge,
        rest⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨y, v, c, run, hc, sc, sponge, app, hy, zy, hly⟩ := first
  have hv : SpongeBound v.sponge c ∧ v.sponge.ground = none := by rw [sponge]; exact Ready.grow ht sc
  obtain ⟨sp, d, spRun, hd, cd, hsp⟩ :=
    sponge_replay hc (valBound_grow hactive sc) hv (Ready.grow ht sc) (by rw [sponge])
  have keepBound : (positions.map fun _ => Val.constant 0).length = positions.length ∧
      ∀ x ∈ positions.map (fun _ => Val.constant 0), ValBound x d ∧ x.offset = 0 :=
    ⟨by simp, fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨(fun _ e => nomatch e), rfl⟩⟩
  obtain ⟨x, e, xRun, he, de, hx⟩ := MuxReplay.list (Bound := fun v b => ValBound v b ∧ v.offset = 0)
    (fun h size => ⟨valBound_grow h.1 size, h.2⟩) MuxReplay.zero positions.length hd
    (valBound_grow hactive (sc.trans cd.size)) ⟨hly, fun z hz => ⟨valBound_grow (hy z hz) cd.size, zy z hz⟩⟩ keepBound
  have pairRun : (Mux.mux y tree.active keep).run d = some ((x, y.2), e) := by
    change (do let a ← Mux.mux y.1 tree.active keep.1; let b ← (pure y.2 : Build _); pure (a, b)).run d = _
    simp only [StateT.run_bind]
    rw [show keep.1 = positions.map fun _ => Val.constant 0 from rfl, xRun]
    rfl
  have whole :
      ((Transcript.switched tree.active keep step).run t).run s = some (((x, y.2), { v with sponge := sp }), e) := by
    rw [switched_run_eq one nonzero]
    simp [StateT.run_bind, run, spRun, pairRun]
  have out (a : List Val × Universal.Merkle.openings.Pool) : PortsKept (Mux.mux a tree.active keep) :=
    Mux.prod_ports (fun a b => Mux.list_ports (fun x y => Mux.val_ports x tree.active y) a b)
      (fun _ _ => PortActions.pure _) a keep
  have stepPorts : ZeroWalk step := open_ports pool tree positions rowWords fold foldPorts
  refine ⟨(x, y.2), { v with sponge := sp }, e, whole, he, sc.trans (cd.size.trans de.size), ⟨hsp.1.lift de, hsp.2⟩,
    (Mux.sponge_run spRun).2.1 empty, KeepsPorts.eq (inv := zeroCached) ((switched_ports tree.active keep stepPorts
      out) t) whole zero,
    app.grow (cd.size.trans de.size), fun z hz => (hx.2 z hz).1, fun z hz => (hx.2 z hz).2, hx.1⟩

end

end VerifierCircuit.Proof
