module

public import VerifierCircuit.Proof.WhirLevelUNaturalWeights
public import VerifierCircuit.Proof.WhirLevelUForwardLevel

public import VerifierCircuit.Proof.WhirLevelURecordsRows
public import VerifierCircuit.Proof.WhirForward

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A lifted option keeps the ports. -/
theorem keepPorts_walkOption {inv : BuilderInvariant} {α : Type} (o : Option α) :
    @PortsKept Walk _ (instPortActionsWalk (inv := inv)) _ (liftM o : Walk α) := by
  cases o with
  | none => exact fun _ => ⟨fun h => nomatch h⟩
  | some a => exact PortActions.pure a

/-- Each run of the walk keeps a clear sponge, where each step is a pure value, a lifted build step, a loop or a map of
such steps. -/
macro "sponge_kept" : tactic => `(tactic| repeat first
  | exact SpongeRuns.pure _ _
  | exact SpongeRuns.lift _ _
  | exact SpongeRuns.option _ _
  | (apply SpongeRuns.forIn; intro _ _)
  | (apply SpongeRuns.mapM; intro _)
  | refine SpongeRuns.bind (Q := Clear) ?_ fun _ => ?_)

private theorem mapM_walk_records {α β : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {f : α → Walk β} {B : β → Builder → Prop} (grow : ∀ {y b c}, B y b → b.values.size ≤ c.values.size → B y c) :
    ∀ xs : List α, (∀ x ∈ xs, ∀ q u, Allocated q → s.values.size ≤ q.values.size → Ready u q →
        RecordingStage q u (f x) B) →
      RecordingStage s t (xs.mapM f) (fun ys b => ys.length = xs.length ∧ ∀ y ∈ ys, B y b)
  | [], _ => (Stage.pure hs ht ⟨rfl, fun _ h => nomatch h⟩).recording
  | x :: xs, each => by
    rw [List.mapM_cons]
    refine (each x (by simp) s t hs le_rfl ht).bind fun y u b hb sb hu hy => ?_
    refine (mapM_walk_records (B := B) hb hu grow xs fun z hz q v hq bq hv =>
      each z (by simp [hz]) q v hq (sb.trans bq) hv).bind fun ys v c hc bc hv ⟨hl, hys⟩ => ?_
    refine (Stage.pure hc hv ⟨by simp [hl], fun z hz => ?_⟩).recording
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy bc
    · exact hys z hz

private theorem zip_drop_length {α β : Type} (l : List α) (m : List β) :
    (l.zip m).length + (l.drop m.length).length = l.length := by
  simp only [List.length_zip, List.length_drop]
  omega

/-- The facts of a level `k` of the ladder that its records read. -/
structure SlotFacts (slot : Level) (k : Nat) : Prop where
  blocks : ∀ x ∈ slot.blocks.head?, x = .constant 1
  ood : ∀ x ∈ slot.ood.head?, x = .constant 1
  queries : slot.queries ≠ []
  counts : slot.counts.length = slot.height.entries.length
  entries : slot.height.entries ≠ []
  deep : slot.height.low + slot.height.entries.length ≤ 64
  hint : slot.height.value ≤ 64
  inK : LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x
  active : slot.active ≠ .constant 0
  number : k < 2 ^ 31

/-- The records of the pool are bounded, it has no unit, and it holds `gives` given and `takes` taken records. -/
def PoolCounts (pool : Universal.Merkle.Pool) (b : Builder) (gives takes : Nat) : Prop :=
  (∀ g ∈ pool.gives, PackedBound g b) ∧ (∀ g ∈ pool.takes, PackedBound g b) ∧ pool.units = #[] ∧
    pool.gives.size = gives ∧ pool.takes.size = takes

theorem CleanStage.loop {α β : Type} (xs : List α) {s : Builder} {t : Transcript} (init : β)
    (body : α → β → Walk (ForInStep β)) (I : List α → β → Builder → Prop) (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) (h0 : I [] init s)
    (step : ∀ pre x rest b q u, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → Ready u q →
      u.sponge.pending = [] → q.constants[(0 : UInt64)]? = some 0 → I pre b q →
      CleanStage q u (body x b) (fun r q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' q')) :
    CleanStage s t (forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b q u, xs = pre ++ ys → Allocated q → s.values.size ≤ q.values.size → Ready u q →
      u.sponge.pending = [] → q.constants[(0 : UInt64)]? = some 0 → I pre b q →
      CleanStage q u (forIn ys b body) (I (pre ++ ys)) by
    simpa using h xs [] init s t rfl hs le_rfl ht empty zero h0
  intro ys
  induction ys with
  | nil => intro pre b q u _ hq _ hu eu zq hb; simpa using CleanStage.pure hq hu eu zq hb
  | cons x ys ih =>
    intro pre b q u hxs hq sq hu eu zq hb
    rw [List.forIn_cons]
    refine (step pre x ys b q u hxs hq sq hu eu zq hb).bind fun r v c hc qc hv ev zc ⟨b', hr, hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' c v (by simp [hxs]) hc (sq.trans qc) hv ev zc hb'

section

attribute [local instance] zeroCached

private theorem PoolCounts.grow {pool : Universal.Merkle.Pool} {b c : Builder} {gives takes : Nat}
    (h : PoolCounts pool b gives takes) (size : b.values.size ≤ c.values.size) : PoolCounts pool c gives takes :=
  ⟨fun g hg => (h.1 g hg).grow size, fun g hg => (h.2.1 g hg).grow size, h.2.2⟩

private theorem PoolCounts.append {pool after : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree}
    {rowWords : OneHot} {queries : List Val} {n gives takes : Nat} {b : Builder} (h : PoolCounts pool b gives takes)
    (app : LeafClaims.Appended { pool with nodes := after.nodes } after tree rowWords queries n b) :
    PoolCounts after b (gives + n) (takes + 1) := by
  obtain ⟨gs, eg, lg, hg⟩ := app.gives
  obtain ⟨tk, et, htk⟩ := app.takes
  refine ⟨fun g mem => ?_, fun g mem => ?_, by rw [app.units]; exact h.2.2.1, by simp [eg, lg, h.2.2.2.1],
    by simp [et, h.2.2.2.2]⟩
  · rw [eg] at mem
    rcases Array.mem_append.mp mem with mem | mem
    · exact h.1 g mem
    · exact hg g (by simpa using mem)
  · rw [et] at mem
    rcases Array.mem_push.mp mem with mem | rfl
    · exact h.2.1 g mem
    · exact htk

private theorem coordinates_zero (mu : Nat) (qs : List Val) : PortsKept (Whir.coordinates mu qs) := by
  unfold Whir.coordinates; repeat port_step

/-- The end of a level: the residual of the class's last level and the values and coordinates of its queries, each
added to the sums over the levels at the last bit of the level. -/
theorem close_clean {α : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (zero : s.constants[(0 : UInt64)]? = some 0) {mu high : Nat} (state : FoldState)
    (hstate : StateRecords mu high state s) {last : Val} (hlast : ValBound last s) {added values : List Val}
    {normalized : List (List Val)} (hres : ListBound added s ∧ ZeroOffsets added)
    (hvalues : ListBound values s ∧ ZeroOffsets values) (hne : values ≠ [])
    (hnorm : normalized.length = values.length ∧ ∀ c ∈ normalized, ListBound c s) (claim : Val) (root : Digest)
    (folds : List Val) (glued : List Whir.Glued) (pool : α) :
    CleanStage s t (do
      let residual ← (state.residual.zip added).mapM fun x => liftM (x.1.add x.2)
      let sums ← forIn (state.values.zip state.normalized).zipIdx #[] fun x acc => do
        let v ← liftM values[if x.2 < values.length then x.2 else 0]?
        let v ← liftM (last.mul v)
        let sum ← liftM (x.1.1.add v)
        let xs ← liftM normalized[if x.2 < values.length then x.2 else 0]?
        let coords ← (x.1.2.zip xs).mapM fun y => do
          let v ← liftM (last.mul y.2)
          liftM (y.1.add v)
        pure (ForInStep.yield (acc.push (sum, coords ++ x.1.2.drop xs.length)))
      pure ((⟨claim, root, folds, glued, residual ++ state.residual.drop added.length, sums.toList.map (·.1),
        sums.toList.map (·.2)⟩ : FoldState), pool))
      (fun r b => r.2 = pool ∧ r.1.claim = claim ∧ r.1.root = root ∧ r.1.folds = folds ∧ r.1.glued = glued ∧
        (ListBound r.1.residual b ∧ r.1.residual.length = 2 ^ mu ∧ ZeroOffsets r.1.residual) ∧
        (ListBound r.1.values b ∧ ZeroOffsets r.1.values) ∧ ∀ c ∈ r.1.normalized, ListBound c b ∧ c.length = mu) := by
  have zeroGrow {v : Val} {b c : Builder} (h : ValBound v b ∧ v.offset = 0) (size : b.values.size ≤ c.values.size) :
      ValBound v c ∧ v.offset = 0 := ⟨valBound_grow h.1 size, h.2⟩
  refine CleanStage.of ?_ (R := Clear) (by sponge_kept) ⟨empty, ht.2⟩
    (by repeat first | exact keepPorts_walkOption _ | port_step) zero
  refine (mapM_walk_records (B := fun v b => ValBound v b ∧ v.offset = 0) hs ht zeroGrow _
    fun x hx q u hq sq hu => ?_).bind fun r u₁ b₁ hb₁ sb₁ hu₁ ⟨hrl, hr⟩ => ?_
  · have mem := List.of_mem_zip hx
    exact (((add_replay hq _ _ (valBound_grow (hstate.residual.1 _ mem.1) sq)
      (valBound_grow (hres.1 _ mem.2) sq)).withResult
      (add_zero_offsets _ _ (hstate.residual.2.2 _ mem.1) (hres.2 _ mem.2))).records.stage hu)
  let I : List ((Val × List Val) × Nat) → Array (Val × List Val) → Builder → Prop := fun pre acc b =>
    acc.size = pre.length ∧ ∀ p ∈ acc.toList, (ValBound p.1 b ∧ p.1.offset = 0) ∧ ListBound p.2 b ∧ p.2.length = mu
  refine (RecordingStage.loop _ _ _ I hb₁ hu₁ ⟨rfl, by simp⟩
    fun pre x rest acc q u hxs hq sq hu ⟨hsize, hacc⟩ => ?_).bind fun sums u₂ b₂ hb₂ sb₂ hu₂ ⟨_, hsums⟩ => ?_
  · have mem : x.1 ∈ state.values.zip state.normalized := by
      have : x ∈ (state.values.zip state.normalized).zipIdx := hxs ▸ List.mem_append_right _ List.mem_cons_self
      exact List.fst_mem_of_mem_zipIdx this
    have hv := List.of_mem_zip mem
    have q₀ := sb₁.trans sq
    have hj : (if x.2 < values.length then x.2 else 0) < values.length := by
      split
      · assumption
      · exact List.length_pos_of_ne_nil hne
    have hjn : (if x.2 < values.length then x.2 else 0) < normalized.length := hnorm.1 ▸ hj
    simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjn, liftM_some, pure_bind]
    have q₀ := sb₁.trans sq
    have value := List.getElem_mem hj
    refine (((mul_replay hq last _ (valBound_grow hlast q₀) (valBound_grow (hvalues.1 _ value) q₀)).withResult
      (mul_offset_zero _ _ (.inr (hvalues.2 _ value)))).records.stage hu).bind
      fun m u₁ c₁ hc₁ sc₁ hu₁ ⟨hm, zm⟩ => ?_
    refine (((add_replay hc₁ _ _ (valBound_grow (hstate.values.1 _ hv.1) (q₀.trans sc₁)) hm).withResult
      (add_zero_offsets _ _ (hstate.values.2 _ hv.1) zm)).records.stage hu₁).bind
      fun sum u₂ c₂ hc₂ sc₂ hu₂ ⟨hsum, zsum⟩ => ?_
    have hrow := hstate.normalized x.1.2 hv.2
    have hxs := hnorm.2 _ (List.getElem_mem hjn)
    refine (mapM_walk_records (B := ValBound) hc₂ hu₂ (fun h size => valBound_grow h size) _
      fun y hy q' u' hq' sq' hu' => ?_).bind fun coords u₃ c₃ hc₃ sc₃ hu₃ ⟨hcl, hcoords⟩ => ?_
    · have my := List.of_mem_zip hy
      have big := q₀.trans (sc₁.trans (sc₂.trans sq'))
      refine ((mul_replay hq' last y.2 (valBound_grow hlast big) (valBound_grow (hxs _ my.2) big)).records.stage
        hu').bind fun m' v c hc qc hv' hm' => ?_
      exact (add_replay hc _ _ (valBound_grow (hrow.1 _ my.1) (big.trans qc)) hm').records.stage hv'
    refine (Stage.pure hc₃ hu₃ ⟨_, rfl, by simp [hsize], fun p hp => ?_⟩).recording
    rcases (by simpa using hp : p ∈ acc ∨ _) with hp | rfl
    · obtain ⟨⟨a, b⟩, c, d⟩ := hacc p (by simpa using hp)
      exact ⟨⟨valBound_grow a (sc₁.trans (sc₂.trans sc₃)), b⟩, listBound_grow c (sc₁.trans (sc₂.trans sc₃)), d⟩
    · refine ⟨⟨valBound_grow hsum sc₃, zsum⟩, fun z hz => ?_, ?_⟩
      · rcases List.mem_append.mp hz with hz | hz
        · exact hcoords z hz
        · exact valBound_grow (hrow.1 _ (List.mem_of_mem_drop hz)) (q₀.trans (sc₁.trans (sc₂.trans sc₃)))
      · rw [List.length_append, hcl, zip_drop_length, hrow.2]
  have total := sb₁.trans sb₂
  refine (Stage.pure hb₂ hu₂ ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩,
    ⟨fun z hz => ?_, fun z hz => ?_⟩, fun c hc => ?_⟩).recording
  · rcases List.mem_append.mp hz with hz | hz
    · exact valBound_grow (hr z hz).1 sb₂
    · exact valBound_grow (hstate.residual.1 _ (List.mem_of_mem_drop hz)) total
  · rw [List.length_append, hrl, zip_drop_length, hstate.residual.2.1]
  · rcases List.mem_append.mp hz with hz | hz
    · exact (hr z hz).2
    · exact hstate.residual.2.2 _ (List.mem_of_mem_drop hz)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact (hsums p hp).1.1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact (hsums p hp).1.2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact (hsums p hp).2
/-- One level of the ladder of the largest stack log records for any hints from a clear sponge. It keeps the bounds of
the state, gives a claim with offset zero, and adds one opening to the pool. -/
theorem levelU_records (queries : QueriesRecords) (merkle : OpenRecords) (grind : GrindRecords) {s : Builder}
    {t : Transcript} (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = [])
    (zero : s.constants[(0 : UInt64)]? = some 0) {ladder : Ladder} {top : Config} {slot : Level} {k count : Nat}
    (htop : ladder.top = some top) (hslot : ladder.levels[k]? = some slot) (hcount : top.folds[k]? = some count)
    (positive : 0 < count) (facts : SlotFacts slot k) (cells : SlotBound slot s)
    (hlanes : OneHotBound ladder.lanes s)
    (fits : k = 0 → 0 < ladder.lanes.high ∧ ladder.lanes.high ≤ 2 ^ count ∧ ladder.lanes.value ≤ 2 ^ count)
    {mu high : Nat} {state : FoldState} (hstate : StateRecords mu high state s)
    (offset : slot.active = .constant 1 ∨ state.claim.offset = 0)
    (oods : slot.next ≠ .constant 0 → slot.ood.length = high - (state.folds.length + count))
    {pool : Universal.Merkle.Pool} {gives takes : Nat}
    (hpool : PoolCounts pool s gives takes) :
    CleanStage s t (state.level Universal.Merkle.openings pool ladder k)
      (fun r b => StateRecords mu high r.1 b ∧ r.1.claim.offset = 0 ∧
        r.1.folds.length = state.folds.length + count ∧
        PoolCounts r.2 b (gives + slot.queries.length) (takes + 1)) := by
  unfold FoldState.level
  simp only [htop, hslot, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [liftM_some, pure_bind, liftM_some, pure_bind, hcount, liftM_some, pure_bind]
  let I : List Nat → Val × List Val → Builder → Prop := fun pre r b =>
    ValBound r.1 b ∧ ListBound r.2 b ∧ r.2.length = state.folds.length + pre.length ∧
      (slot.active = .constant 1 ∨ r.1.offset = 0) ∧ (pre ≠ [] → r.1.offset = 0)
  refine (CleanStage.loop _ _ _ I hs ht empty zero ⟨hstate.claim, hstate.folds, by simp, offset, by simp⟩
    fun pre x rest r q u hxs hq sq hu eu zq ⟨hc, hf, hl, ho, _⟩ => ?_).bind
    fun rounds u₁ b₁ hb₁ sb₁ hu₁ eu₁ zb₁ ⟨hc₁, hf₁, hl₁, _, ho₁⟩ => ?_
  · refine (round_clean hq hu eu zq (valBound_grow cells.1 sq) hc ho).bind
      fun a v c hc' qc hv ev zc ⟨ha₁, ha₂, za⟩ => ?_
    refine CleanStage.pure hc' hv ev zc ⟨_, rfl, ha₂, fun z hz => ?_,
      by simp only [List.length_append, List.length_singleton, hl]; omega, .inr za,
      fun _ => za⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact valBound_grow (hf z hz) qc
    · obtain rfl := List.mem_singleton.mp hz
      exact ha₁
  have claimZero : rounds.1.offset = 0 := ho₁ (by simpa using Nat.pos_iff_ne_zero.mp positive)
  simp only [List.length_range'] at hl₁
  refine (residual_clean grind hb₁ hu₁ eu₁ zb₁ (valBound_grow cells.2.1 sb₁)
    (listBound_grow cells.2.2.2.2.2.2.2 sb₁) facts.blocks _ (by decide)).bind
    fun res u₂ b₂ hb₂ sb₂ hu₂ eu₂ zb₂ ⟨⟨hrl, hres⟩, hfirst⟩ => ?_
  refine (next_clean grind hb₂ hu₂ eu₂ zb₂ (valBound_grow cells.2.2.1 (sb₁.trans sb₂))
    (listBound_grow cells.2.2.2.2.2.2.1 (sb₁.trans sb₂)) (hstate.root.grow (sb₁.trans sb₂)) hfirst facts.ood _
    (by decide)).bind fun nx u₃ b₃ hb₃ sb₃ hu₃ eu₃ zb₃ ⟨⟨hroot, hoodl, hood⟩, hvalue, hfirst'⟩ => ?_
  have s₃ := sb₁.trans (sb₂.trans sb₃)
  have entries := List.length_pos_of_ne_nil facts.entries
  refine (queries_clean queries hb₃ hu₃ eu₃ zb₃ hfirst' (cells.grow s₃) facts.counts.symm
    (by rw [facts.counts]; exact entries) (fun one => by have := facts.deep; rw [facts.counts] at one; omega)
    (List.length_pos_of_ne_nil facts.queries)).bind
    fun positions u₄ b₄ hb₄ sb₄ hu₄ eu₄ zb₄ ⟨hpos, hposl⟩ => ?_
  rw [rows_choice]
  have s₄ := s₃.trans sb₄
  let leafWords := if k = 0 then 2 ^ count else 3 * 2 ^ count
  have rowFacts : OneHotBound (if k = 0 then ladder.lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩) b₄ ∧
      0 < (if k = 0 then ladder.lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ : OneHot).high ∧
      (if k = 0 then ladder.lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ : OneHot).high ≤ leafWords ∧
      (if k = 0 then ladder.lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ : OneHot).entries ≠ [] := by
    by_cases k0 : k = 0
    · simp only [k0, ↓reduceIte, leafWords]
      obtain ⟨pos, cap, value⟩ := fits k0
      refine ⟨fun x hx => valBound_grow (hlanes x hx) s₄, pos, cap, ?_⟩
      intro emptyEntries
      simp only [OneHot.high, emptyEntries, List.length_nil, Nat.add_zero] at pos cap
    · simp only [k0, ↓reduceIte, leafWords, OneHot.high]
      refine ⟨fun x hx => ?_, by simp, by simp, by simp⟩
      obtain rfl := List.mem_singleton.mp hx
      exact fun _ e => nomatch e
  generalize choice : (if k = 0 then ladder.lanes else ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ : OneHot) = rowWords at rowFacts ⊢
  have dropLen : (List.drop state.folds.length rounds.2).length = count := by simp [hl₁]
  refine (CleanStage.lift ((eqKernel_replay hb₄ _ fun x hx => valBound_grow (hf₁ x (List.mem_of_mem_drop hx))
    (sb₂.trans (sb₃.trans sb₄))).records.withRun fun _ _ run => eqKernel_size _ run) (eqKernel_ports _) hu₄ eu₄
    zb₄).bind fun eq u₅ b₅ hb₅ sb₅ hu₅ eu₅ zb₅ ⟨heq, heql⟩ => ?_
  rw [dropLen] at heql
  refine (lambda_clean hb₅ hu₅ eu₅ zb₅ (valBound_grow cells.2.2.1 (s₄.trans sb₅))).bind
    fun lam u₆ b₆ hb₆ sb₆ hu₆ eu₆ zb₆ ⟨⟨hlam, zlam⟩, lamZero⟩ => ?_
  have first (h : k = 0) : rowWords.entries ≠ [] ∧ rowWords.high ≤ eq.length :=
    ⟨rowFacts.2.2.2, by rw [heql]; simpa only [leafWords, h, ↓reduceIte] using rowFacts.2.2.1⟩
  have later (h : k ≠ 0) : rowWords.high = 3 * eq.length := by
    rw [← choice, heql]
    simp [leafWords, h, OneHot.high]
  refine (CleanStage.lift (levelWeights_replay hb₆ k (rowFacts.1.grow (sb₅.trans sb₆))
      (listBound_grow heq sb₆) first later).records (levelWeights_ports ..) hu₆ eu₆ zb₆).bind
    fun factors uw bw hbw sw huw euw zbw ⟨hfac, hlenFac, _⟩ => ?_
  have s₆ := s₄.trans (sb₅.trans sb₆)
  have hne : positions ≠ [] := List.ne_nil_of_length_pos (hposl ▸ List.length_pos_of_ne_nil facts.queries)
  have hhigh : slot.height.high < 64 := by
    have := facts.deep
    have := List.length_pos_of_ne_nil facts.entries
    unfold OneHot.high
    omega
  have s₄w := sb₅.trans (sb₆.trans sw)
  refine (rows_clean (tree := ⟨k, state.root, slot.height, slot.active⟩) merkle hbw huw euw zbw facts.active
    (listBound_grow hpos s₄w) hne (hstate.root.grow (s₆.trans sw)) (valBound_grow cells.1 (s₆.trans sw))
    (fun x hx => valBound_grow (cells.2.2.2.1 x hx) (s₆.trans sw)) (rowFacts.1.grow s₄w)
    facts.inK.1 facts.inK.2 facts.number facts.entries hhigh facts.hint rowFacts.2.1
    (fun ws q hq sq zq hws hlen => (rowFold_replay hq zq k rowWords.high (listBound_grow hfac sq)
      hlenFac ws hws hlen).records.imp fun _ _ _ _ h => ⟨h.1, h.2.1⟩)
    (rowFold_zero k factors)).bind
    fun x2 u₇ b₇ hb₇ sw₇ hu₇ eu₇ zb₇ ⟨app, hvals, zvals, hvl⟩ => ?_
  have sb₇ := sw.trans sw₇
  refine (CleanStage.lift (coordinates_replay hb₇ _ positions
    (listBound_grow hpos (sb₅.trans (sb₆.trans sb₇)))).records (coordinates_zero _ _) hu₇ eu₇ zb₇).bind
    fun normalized u₈ b₈ hb₈ sb₈ hu₈ eu₈ zb₈ ⟨hnl, hnorm⟩ => ?_
  have s₈ := s₆.trans (sb₇.trans sb₈)
  have closeFacts := fun {q : Builder} (sq : b₈.values.size ≤ q.values.size) =>
    (⟨fun z hz => valBound_grow (hres z hz).1 (sb₃.trans (sb₄.trans (sb₅.trans (sb₆.trans (sb₇.trans
      (sb₈.trans sq)))))), fun z hz => (hres z hz).2⟩ : ListBound res.1 q ∧ ZeroOffsets res.1)
  have hne₂ : x2.1 ≠ [] := List.ne_nil_of_length_pos (by rw [hvl]; exact List.length_pos_of_ne_nil hne)
  have post (claim' : Val) (glued' : List Whir.Glued) {q : Builder} (sq : b₈.values.size ≤ q.values.size)
      (hc : ValBound claim' q) (zc : claim'.offset = 0)
      (hg : ∀ g ∈ glued', ValBound g.lam q ∧ ListBound g.ood q ∧ (∀ o ∈ g.what, ListBound o q) ∧
        ListBound g.weights q ∧ g.ood.length = high - g.start) (r : FoldState × Universal.Merkle.openings.Pool)
      (b : Builder) (qb : q.values.size ≤ b.values.size)
      (h : r.2 = x2.2 ∧ r.1.claim = claim' ∧ r.1.root = nx.1.1 ∧ r.1.folds = rounds.2 ∧ r.1.glued = glued' ∧
        (ListBound r.1.residual b ∧ r.1.residual.length = 2 ^ mu ∧ ZeroOffsets r.1.residual) ∧
        (ListBound r.1.values b ∧ ZeroOffsets r.1.values) ∧ ∀ c ∈ r.1.normalized, ListBound c b ∧ c.length = mu) :
      StateRecords mu high r.1 b ∧ r.1.claim.offset = 0 ∧ r.1.folds.length = state.folds.length + count ∧
        PoolCounts r.2 b (gives + slot.queries.length) (takes + 1) := by
    obtain ⟨hp, hcl, hro, hfo, hgl, hres', hval', hnor'⟩ := h
    refine ⟨⟨by rw [hcl]; exact valBound_grow hc qb, by rw [hro]; exact hroot.grow (by omega),
      by rw [hfo]; exact listBound_grow hf₁ (by omega), fun g mem => ?_, hres', hval', hnor'⟩,
      by rw [hcl]; exact zc, by rw [hfo, hl₁], ?_⟩
    · rw [hgl] at mem
      obtain ⟨a, o, w, x, l⟩ := hg g mem
      exact ⟨valBound_grow a qb, listBound_grow o qb, fun v hv => listBound_grow (w v hv) qb, listBound_grow x qb, l⟩
    · rw [hp, ← hposl]
      exact PoolCounts.append (PoolCounts.grow hpool (by omega)) (app.grow (by omega))
  have oldGlued {q : Builder} (sq : s.values.size ≤ q.values.size) (g : Whir.Glued) (mem : g ∈ state.glued) :
      ValBound g.lam q ∧ ListBound g.ood q ∧ (∀ o ∈ g.what, ListBound o q) ∧ ListBound g.weights q ∧
        g.ood.length = high - g.start :=
    let ⟨a, o, w, x, l⟩ := hstate.glued g mem
    ⟨valBound_grow a sq, listBound_grow o sq, fun v hv => listBound_grow (w v hv) sq, listBound_grow x sq, l⟩
  split
  · rename_i lamNe
    have nextNe : slot.next ≠ .constant 0 := fun e => lamNe (lamZero e)
    refine (CleanStage.lift (powers_sized_replay hb₈ lam (valBound_grow hlam (by omega)) positions.length).records
      (powers_ports _ _) hu₈ eu₈ zb₈).bind fun pows u₉ b₉ hb₉ sb₉ hu₉ eu₉ zb₉ ⟨hpw, hpwl⟩ => ?_
    refine (CleanStage.of (R := Clear) (mapM_walk_records (B := ValBound) hb₉ hu₉ (fun h size => valBound_grow h size) _
      fun y hy q u hq sq hu => (mul_replay hq _ _ (valBound_grow (hpw _ (List.of_mem_zip hy).1) sq)
        (valBound_grow (cells.2.2.2.2.2.1 _ (List.of_mem_zip hy).2) (by omega))).records.stage hu)
      (by sponge_kept) ⟨eu₉, hu₉.2⟩ (by repeat port_step) zb₉).bind
      fun weights u₁₀ b₁₀ hb₁₀ sb₁₀ hu₁₀ eu₁₀ zb₁₀ ⟨hwl, hw⟩ => ?_
    have wlen : weights.length = x2.1.length := by
      rw [hwl, List.length_zip, hpwl, hvl, hposl, Nat.min_self]
    refine (CleanStage.lift (dot_replay hb₁₀ weights x2.1 hw (listBound_grow hvals (by omega)) wlen).records
      (dot_ports _ _) hu₁₀ eu₁₀ zb₁₀).bind fun d u₁₁ b₁₁ hb₁₁ sb₁₁ hu₁₁ eu₁₁ zb₁₁ hd => ?_
    refine (CleanStage.lift (mul_replay hb₁₁ lam d (valBound_grow hlam (by omega)) hd).records
      (keepPorts_mul _ _) hu₁₁ eu₁₁ zb₁₁).bind fun e u₁₂ b₁₂ hb₁₂ sb₁₂ hu₁₂ eu₁₂ zb₁₂ he => ?_
    refine (CleanStage.lift (add_replay hb₁₂ _ e (valBound_grow hvalue (by omega)) he).records
      (keepPorts_add _ _) hu₁₂ eu₁₂ zb₁₂).bind fun f u₁₃ b₁₃ hb₁₃ sb₁₃ hu₁₃ eu₁₃ zb₁₃ hf => ?_
    refine (CleanStage.lift ((mul_replay hb₁₃ lam f (valBound_grow hlam (by omega)) hf).withResult
      (mul_offset_zero _ _ (.inl zlam))).records (keepPorts_mul _ _) hu₁₃ eu₁₃ zb₁₃).bind
      fun g u₁₄ b₁₄ hb₁₄ sb₁₄ hu₁₄ eu₁₄ zb₁₄ ⟨hg, zg⟩ => ?_
    refine (CleanStage.lift ((add_replay hb₁₄ _ g (valBound_grow hc₁ (by omega)) hg).withResult
      (add_zero_offsets _ _ claimZero zg)).records (keepPorts_add _ _) hu₁₄ eu₁₄ zb₁₄).bind
      fun claim' u₁₅ b₁₅ hb₁₅ sb₁₅ hu₁₅ eu₁₅ zb₁₅ ⟨hc', zc'⟩ => ?_
    refine (close_clean hb₁₅ hu₁₅ eu₁₅ zb₁₅ state (hstate.grow (by omega)) (valBound_grow cells.2.1 (by omega))
      (closeFacts (by omega)) ⟨listBound_grow hvals (by omega), zvals⟩ hne₂
      ⟨by rw [hnl, hvl], fun c hc => listBound_grow (hnorm c hc) (by omega)⟩ claim' nx.1.1 rounds.2
      (state.glued ++ [⟨rounds.2.length, lam, nx.1.2, normalized, weights⟩]) x2.2).imp
      fun r b _ sb h => post claim' _ (q := b₁₅) (by omega) hc' zc' (fun g mem => ?_) r b sb h
    rcases List.mem_append.mp mem with mem | mem
    · exact oldGlued (by omega) g mem
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨valBound_grow hlam (by omega), listBound_grow hood (by omega),
        fun o ho => listBound_grow (hnorm o ho) (by omega), listBound_grow hw (by omega), ?_⟩
      simp only [hoodl, oods nextNe, hl₁]
  · exact (close_clean hb₈ hu₈ eu₈ zb₈ state (hstate.grow (by omega)) (valBound_grow cells.2.1 (by omega))
      (closeFacts le_rfl) ⟨listBound_grow hvals sb₈, zvals⟩ hne₂ ⟨by rw [hnl, hvl], hnorm⟩ rounds.1 nx.1.1 rounds.2
      state.glued x2.2).imp
      fun r b _ sb h => post rounds.1 _ le_rfl (valBound_grow hc₁ (by omega)) claimZero
        (fun g mem => oldGlued (by omega) g mem) r b sb h

end

end VerifierCircuit.Proof
