module

public import VerifierCircuit.Proof.StackUBatch
public import VerifierCircuit.Proof.StackUBasisReplay
public import VerifierCircuit.Proof.BusSidesUBody
import Batteries.Control.Lemmas

/-! # The extract direction of the stacked batch at the end of the walk of a range

The last part of the walk: the filter of the claims to the committed columns, the exposure of the bytecode claim, the
stacked batch and the basis. At a satisfying assignment that reads a class of the range, it runs as the stock batch of
the stack claims of the stock layout of the class, to a boundary that the opening of the walk reads.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)

/-- The end of the walk of a range after the ring switch, word for word as `Universal.walk` has it. -/
def batchTailU (counts : Universal.Counts) (placements : Universal.Placements) (root : Digest) (bus : BusResult)
    (claims : List ColumnClaim) (ring : Val × Weight) (ood : StackClaim) : Walk Universal.WalkResult := do
  let (target, weight) := ring
  let claims := claims.filter (placements.commits ·.column)
  let (ood, oodValue) := ood
  let values := [target] ++ claims.map (·.value) ++ [oodValue]
  let expose := fun (v : Val) => do
    let limbs ← v.limbs
    for w in limbs do Word.expose w
    return limbs
  let bytecodePoint ← liftM (bus.bytecodePoint.mapM expose)
  let bytecodeValue ← expose bus.bytecodeValue
  guard (values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims)
  let scales ← powers (← Transcript.sample) values.length
  let target ← dot scales values
  let basis := fun x => do
    let shared ← placements.atStack x
    let first ← (← placements.above LeanVM.Protocol.Verifier.qkeccak shared).mul (← weight x)
    dot scales ([first] ++ (← placements.onStack claims shared) ++ [← ood x])
  return ⟨⟨root, counts.ladder, target, basis⟩, bytecodePoint, bytecodeValue⟩

/-- The stock end of `stockFront` after the ring switch, at the stock layout `lc` and the rate `rate`. -/
def stockBatchTail (lc : Layout) (rate : Nat) (stockBus : LeanVM.Protocol.Verifier.BusResult) (claims : List
                                                                                                LeanVM.Protocol.Verifier.ColumnClaim) (stockRing : E × (List E → E)) (ood : LeanVM.Protocol.Verifier.StackClaim) :
    VerifierProgram StockBoundary := do
  let (target, basis) ← stockBatch
    (LeanVM.Protocol.Verifier.ringSwitchClaim lc stockRing.1 stockRing.2 :: claims.filterMap (·.onStack lc) ++ [ood])
  return ⟨lc.stackLog, rate, target, basis, lc.bytecode, ⟨stockBus.bytecodePoint, stockBus.bytecodeValue⟩⟩

/-- `batchTailU` after the monad laws: the exposure of the bytecode claim, then the stacked batch. -/
def tailU (counts : Universal.Counts) (placements : Universal.Placements) (root : Digest) (bus : BusResult)
    (claims : List ColumnClaim) (ring : Val × Weight) (ood : StackClaim) : Walk Universal.WalkResult := do
  let pt ← liftM (bus.bytecodePoint.mapM bytecodeExpose)
  let bv ← liftM (bytecodeExpose bus.bytecodeValue)
  let q ← stackBatchU ([ring.1] ++ (claims.filter (placements.commits ·.column)).map (·.value) ++ [ood.2])
    (basisParts placements ring.2 (claims.filter (placements.commits ·.column)) ood.1)
  return ⟨⟨root, counts.ladder, q.1, q.2⟩, pt, bv⟩

private theorem liftM_forIn {β : Type} (xs : List Word) (init : β) (f : Word → β → Build (ForInStep β)) :
    (liftM (forIn xs init f) : Walk β) = forIn xs init fun a b => liftM (f a b) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forIn_cons, liftM_bind]
    congr 1
    funext r
    cases r <;> simp [ih]

private theorem liftM_forInExt {β : Type} (e : Ext) (init : β) (f : Word → β → Build (ForInStep β)) :
    (liftM (forIn e init f) : Walk β) = forIn e init fun a b => liftM (f a b) := by
  rcases e with ⟨arr, h⟩
  rw [Vector.forIn_mk, Vector.forIn_mk, ← Array.forIn_toList, ← Array.forIn_toList]
  exact liftM_forIn arr.toList init f

private theorem liftM_mapM {α β : Type} (f : α → Build β) (xs : List α) :
    (liftM (xs.mapM f) : Walk (List β)) = xs.mapM fun x => liftM (f x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem batchTailU_eq (counts : Universal.Counts) (placements : Universal.Placements) (root : Digest)
    (bus : BusResult) (claims : List ColumnClaim) (ring : Val × Weight) (ood : StackClaim) :
    batchTailU counts placements root bus claims ring ood = tailU counts placements root bus claims ring ood := by
  obtain ⟨target, weight⟩ := ring
  obtain ⟨ood, oodValue⟩ := ood
  rw [tailU, liftM_mapM]
  simp only [batchTailU, stackBatchU, basisParts, bytecodeExpose, liftM_bind, liftM_pure, liftM_forInExt,
    monadLift_self, bind_assoc, pure_bind]

/-- A front run of a walk whose result reads, followed by a relational walk. -/
private theorem WalkReadsU.bindRel {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {v : α → γ} {R : β → δ → Prop}
    (hf : WalkReadsU w f p v) (hg : ∀ a, WalkRelU w (g a) (k (v a)) R) : WalkRelU w (f >>= g) (p >>= k) R := by
  intro t
  rw [StateT.run_bind]
  apply (hf t).bind (Q := fun au bv => ∃ b, FrontRunU w au.2 bv.2 (k (v au.1)) b ∧ R bv.1 b)
  · rintro ⟨a, u⟩
    exact hg a u
  · rintro ⟨a, u⟩ ⟨c, x⟩ h₁ ⟨b, h₂, r⟩
    exact ⟨b, h₁.bind h₂, r⟩

/-- A relational walk followed by a pure map on both sides. -/
theorem WalkRelU.map {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {p : VerifierProgram β}
    {R : α → β → Prop} {S : γ → δ → Prop} (hf : WalkRelU w f p R) (g : α → γ) (k : β → δ)
    (hg : ∀ a b, R a b → S (g a) (k b)) : WalkRelU w (f >>= fun a => pure (g a)) (p >>= fun b => pure (k b)) S := by
  intro t
  rw [StateT.run_bind]
  apply (hf t).bind (Q := fun au cv => cv = (g au.1, au.2)) (fun au => Reads.pure w _ rfl)
  rintro ⟨a, u⟩ _ ⟨b, front, r⟩ rfl
  exact ⟨k b, front.bind (FrontRunU.pure w u (k b)), hg a b r⟩

private theorem stackBatchU_raw (w : Word → UInt64) (h : BaseWords w) (values : List Val)
    (parts : List Val → Build (List Val)) : WalkRaw w (stackBatchU values parts) := by
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  · simp only [stackBatchU, ok, guard_true, pure_bind]
    exact (sample_stock w h.zero h.one).raw.bind fun r =>
      (WalkReads.lift (powers_reads w h r values.length)).raw.bind fun scales =>
        (WalkReads.lift (dot_reads w h scales values)).raw.bind fun _ => WalkRaw.ret _ _
  · intro t
    constructor
    intro s a b run
    simp [stackBatchU, ok, Option.failure_eq_none] at run

/-- The bounds of the batch, with its basis as the dot product of bounded scales with the parts. -/
private theorem stackBatchU_scales {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (values : List Val) (parts : List Val → Build (List Val)) (hc : ListBound values s) :
    PartialStage s t (stackBatchU values parts) (fun q b =>
      ValBound q.1 b ∧ ∃ scales, ListBound scales b ∧ q.2 = fun x => parts x >>= dot scales) := by
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  · simp only [stackBatchU, ok, guard_true, pure_bind]
    apply PartialStage.bind (sample_stage hs ht.1).partial
    intro r u b hb sb hu hr
    apply PartialStage.bind (Stage.liftBuild hu (powers_replay hb r hr values.length)).partial
    intro scales v d hd bd hv hsc
    apply PartialStage.bind (PartialStage.lift hv (dot_partial hd scales _ hsc (hc.lift (sb.trans bd))))
    exact fun _ _ _ he de hz hy => (Stage.pure (P := fun (q : Val × Weight) b =>
      ValBound q.1 b ∧ ∃ scales, ListBound scales b ∧ q.2 = fun x => parts x >>= dot scales) he hz
        ⟨hy, scales, hsc.lift de, rfl⟩).partial
  · constructor
    intro q d run
    simp [stackBatchU, ok, Option.failure_eq_none] at run

private theorem tailU_partial {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (counts : Universal.Counts) {placements : Universal.Placements} (root : Digest) {bus : BusResult}
    {claims : List ColumnClaim} {ring : Val × Weight} {ood : StackClaim} {z : List Val}
    (hp : PlacementsBound placements s) (hb : BusBound bus s) (hcl : ColumnsBound claims s)
    (hring : ValBound ring.1 s) (basis : BasisChecked ring.2 s) (hood : ValBound ood.2 s)
    (oodPoint : ood.1 = eqEval z) (hz : ListBound z s) :
    PartialStage s t (tailU counts placements root bus claims ring ood) fun res b =>
      ValBound res.opening.target b ∧ (∀ p ∈ res.bytecodePoint, Bounded p b) ∧ Bounded res.bytecodeValue b ∧
        BasisChecked res.opening.basis b ∧ res.opening.root = root ∧ res.opening.ladder = counts.ladder := by
  have kept : ∀ c ∈ claims.filter (placements.commits ·.column), ListBound c.point s ∧ ValBound c.value s :=
    fun c m => hcl c (List.mem_of_mem_filter m)
  have values : ListBound ([ring.1] ++ (claims.filter (placements.commits ·.column)).map (·.value) ++ [ood.2]) s := by
    intro v m
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at m
    rcases m with (rfl | ⟨c, mc, rfl⟩) | rfl
    exacts [hring, (kept c mc).2, hood]
  have expose := Replay.listMap bus.bytecodePoint hs (fun h e => h.lift e) (P := Bounded)
    (fun v hit d hd sd => (bytecodeExpose_replay hd v (valBound_grow (hb.bytecodePoint v hit) sd)).imp
      (fun _ _ _ _ h => h.1))
  unfold tailU
  apply PartialStage.bind (Stage.liftBuild ht expose).partialStage
  intro pt v d hd sd hv hpt
  apply PartialStage.bind (Stage.liftBuild hv (bytecodeExpose_replay hd bus.bytecodeValue
    (hb.bytecodeValue.lift sd))).partialStage
  intro bv x e he de hx hbv
  apply (stackBatchU_scales he hx _ _ (values.lift (sd.trans de))).bind
  rintro q y f hf ef hy ⟨hq, scales, hscales, form⟩
  have sf : s.values.size ≤ f.values.size := (sd.trans (de.trans ef)).size
  have hbasis : q.2 = stackBasis placements ring.2 scales (claims.filter (placements.commits ·.column)) (eqEval z) := by
    rw [form, stackBasis_parts, ← oodPoint]
  refine (Stage.pure (P := fun (res : Universal.WalkResult) b =>
      ValBound res.opening.target b ∧ (∀ p ∈ res.bytecodePoint, Bounded p b) ∧ Bounded res.bytecodeValue b ∧
        BasisChecked res.opening.basis b ∧ res.opening.root = root ∧ res.opening.ladder = counts.ladder) hf hy
    ⟨hq, fun p m => (hpt p m).lift (de.trans ef), hbv.1.lift ef, ?_, rfl, rfl⟩).partial
  change BasisChecked q.2 f
  rw [hbasis]
  exact stackBasis_checked (hp.grow sf) (fun q pt hq fq hpt => basis q pt hq (sf.trans fq) hpt) hscales
    (fun c m => listBound_grow (kept c m).1 sf) (listBound_grow hz sf)

private theorem tailU_raw (w : Word → UInt64) (h : BaseWords w) (counts : Universal.Counts)
    (placements : Universal.Placements) (root : Digest) (bus : BusResult) (claims : List ColumnClaim)
    (ring : Val × Weight) (ood : StackClaim) : WalkRaw w (tailU counts placements root bus claims ring ood) := by
  unfold tailU
  exact (WalkReads.lift (Reads.mapList (eval w) (readExt w) (bytecodeExpose_reads w h) bus.bytecodePoint)).raw.bind
    fun _ => (WalkReads.lift (bytecodeExpose_reads w h bus.bytecodeValue)).raw.bind
      fun _ => (stackBatchU_raw w h _ _).bind fun _ => WalkRaw.ret _ _

private theorem values_read {w : Word → UInt64} {cs : List ColumnClaim} {ds : List LeanVM.Protocol.Verifier.ColumnClaim}
    (rel : List.Forall₂ (ClaimReads w) cs ds) : cs.map (fun c => eval w c.value) = ds.map (·.value) := by
  induction rel with
  | nil => rfl
  | cons r _ ih => simp only [List.map_cons, r.2.2, ih]

/-- The bounds of a run of `batchTailU`, and at a satisfying assignment where the placements, the claims, the ring
weight and the out-of-domain claim read as those of the stock layout `lc` of a class, the stock batch of the stack
claims, to a boundary whose basis the basis of the walk reads at points of `N` coordinates. -/
theorem batchTailU_stock {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    {counts : Universal.Counts} {placements : Universal.Placements} {root : Digest} {bus : BusResult}
    {claims : List ColumnClaim} {ring : Val × Weight} {ood : StackClaim} {z : List Val}
    (hp : PlacementsBound placements s) (hb : BusBound bus s) (hcl : ColumnsBound claims s)
    (hring : ValBound ring.1 s) (basis : BasisChecked ring.2 s) (hood : ValBound ood.2 s)
    (oodPoint : ood.1 = eqEval z) (hz : ListBound z s) {res : Universal.WalkResult}
    (run : ((batchTailU counts placements root bus claims ring ood).run t).run s = some ((res, u), b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ ValBound res.opening.target b ∧
      (∀ p ∈ res.bytecodePoint, Bounded p b) ∧ Bounded res.bytecodeValue b ∧ BasisChecked res.opening.basis b ∧
      res.opening.root = root ∧ res.opening.ladder = counts.ladder ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧
        ∀ (code : List K) (m : Nat) (ns : List Nat) (lc : Layout) (rate : Nat) (value : Universal.Source → Nat)
          (stockBus : LeanVM.Protocol.Verifier.BusResult) (stockClaims : List LeanVM.Protocol.Verifier.ColumnClaim)
          (stockRing : E × (List E → E)) (length N : Nat) (oodStock : LeanVM.Protocol.Verifier.StackClaim),
          LeanVM.Protocol.Verifier.buildLayout code m ns = some lc → PlacementsReads w value placements lc →
          BusMatchesU w bus stockBus →
          List.Forall₂ (ClaimReads w) claims stockClaims →
          (∀ d ∈ stockClaims, ∀ p, lc.placements[d.column]? = some (some p) → d.point.length = p.variableCount) →
          RingReadsFrom w length ring stockRing → length ≤ N →
          (∀ x, stockRing.2 (x.take (lc.placement LeanVM.Protocol.Verifier.qkeccak).variableCount) = stockRing.2 x) →
          WeightReadsU w lc.stackLog ood.1 oodStock.1 → eval w ood.2 = oodStock.2 →
          ∃ cut : StockBoundary,
            cut.logN = lc.stackLog ∧ cut.rate = rate ∧ cut.target = eval w res.opening.target ∧
            WeightReadsAtU w N cut.logN res.opening.basis cut.basis ∧
            cut.claim = ⟨res.bytecodePoint.map (readExt w), readExt w res.bytecodeValue⟩ ∧
            FrontRunU w t u (stockBatchTail lc rate stockBus stockClaims stockRing oodStock) cut := by
  rw [batchTailU_eq] at run
  obtain ⟨hb', sb, hu, htarget, hpoint, hvalue, hbasis, hroot, hladder⟩ :=
    (tailU_partial hs ht counts root hp hb hcl hring basis hood oodPoint hz).run run
  refine ⟨hb', sb.size, hu, htarget, hpoint, hvalue, hbasis, hroot, hladder, fun w base holds => ?_⟩
  refine ⟨⟨((tailU_raw w base counts placements root bus claims ring ood t).read run holds.1).1,
    (sb.copies w).mp holds.2⟩, ?_⟩
  intro code m ns lc rate value stockBus stockClaims stockRing length N oodStock built reads busReads rel lengths
    ringReads fits ringTake oodReads oodValue
  obtain ⟨kept, onStack⟩ := commits_filter reads rel
  have hv : ([ring.1] ++ (claims.filter (placements.commits ·.column)).map (·.value) ++ [ood.2]).map (eval w) =
      (LeanVM.Protocol.Verifier.ringSwitchClaim lc stockRing.1 stockRing.2 :: stockClaims.filterMap (·.onStack lc) ++
        [oodStock]).map Prod.snd := by
    rw [onStack]
    simp [Function.comp_def, values_read kept, ringReads.1, oodValue, LeanVM.Protocol.Verifier.ringSwitchClaim]
  have batch := stackBatchU_stockAt w base N lc.stackLog _ _ _ hv
    (basisParts_readsAt w base built reads ringReads fits ringTake rel lengths oodReads)
  have program : stockBatchTail lc rate stockBus stockClaims stockRing oodStock =
      Pure.pure (bus.bytecodePoint.map (eval w)) >>= fun pt => Pure.pure (eval w bus.bytecodeValue) >>= fun bv =>
        stockBatch (LeanVM.Protocol.Verifier.ringSwitchClaim lc stockRing.1 stockRing.2 ::
          stockClaims.filterMap (·.onStack lc) ++ [oodStock]) >>= fun d =>
            Pure.pure (⟨lc.stackLog, rate, d.1, d.2, lc.bytecode, ⟨pt, bv⟩⟩ : StockBoundary) := by
    simp only [stockBatchTail, busReads.bytecodePoint, busReads.bytecodeValue]
    rfl
  have walk : WalkRelU w (tailU counts placements root bus claims ring ood)
      (stockBatchTail lc rate stockBus stockClaims stockRing oodStock) fun res cut =>
        cut.logN = lc.stackLog ∧ cut.rate = rate ∧ cut.target = eval w res.opening.target ∧
          WeightReadsAtU w N cut.logN res.opening.basis cut.basis ∧
          cut.claim = ⟨res.bytecodePoint.map (readExt w), readExt w res.bytecodeValue⟩ := by
    rw [program]
    unfold tailU
    exact WalkReadsU.bindRel (WalkReadsU.lift (Reads.mapList (eval w) (readExt w) (bytecodeExpose_reads w base)
      bus.bytecodePoint)) fun pt => WalkReadsU.bindRel (WalkReadsU.lift (bytecodeExpose_reads w base
        bus.bytecodeValue)) fun bv => batch.map _ _ fun q d r => ⟨rfl, rfl, r.1.symm, r.2, rfl⟩
  obtain ⟨-, cut, front, logN, rateEq, target, weight, claim⟩ := (walk t).read run holds.1
  exact ⟨cut, logN, rateEq, target, weight, claim, front⟩

end VerifierCircuit.Proof
