module

public import VerifierCircuit.Proof.BusGkrU
public import VerifierCircuit.Proof.BusSidesUWalk
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.WalkSwitchAt
public import VerifierCircuit.Proof.BusGeometry
public import VerifierCircuit.Proof.BusOffsets

open LeanPCS

/-! # The front of the bus balance of a range at each satisfying assignment

At the one-hots of the bus depth and of the memory height of the class, the front of the universal bus balance reads
as the stock front of the class (`busFrontU_at`). The GKR point reads as the stock point continued by zeros up to the
largest bus depth of the range, the masked memory point as its first `logMemory` coordinates continued by zeros, and
the front after the GKR as the stock front at the point of the class (`busFrontTail_at`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout busLayout)
open LeanPCS.Spec.VerifierCircuit.Universal (Counts GkrSlots Bus.masked)

/-- The depth of the bus GKR of the class `l`. -/
def busDepth (l : Layout) : Nat := (busLayout [0, l.logMemory, l.logBytecode] l.push).depth

/-- The values of a front with its point cut to the first `d` coordinates. -/
def BusFront.classValues (v : BusFront Val) (w : Word → UInt64) (d : Nat) : BusFront E :=
  { v.values w with point := (v.point.map (eval w)).take d }

/-- The stock front after the GKR. -/
def stockFrontTail (l : Layout) (ws : List E) (beta count : E) (point trees : List E) :
    VerifierProgram (BusFront E) := do
  VerifierProgram.require (count ≠ 0)
  let mem ← VerifierProgram.readScalars 3
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let (share, pt, v) ← Spec.Verifier.bytecodeShare ws (point.take l.logBytecode)
  return ⟨ws, beta, point, trees, mem, mf, bf, Spec.Verifier.indexMle (point.take l.logMemory),
    Spec.Verifier.indexMle (point.take l.logBytecode), share, pt, v⟩

theorem stockBusFront_tail (l : Layout) : stockBusFront l = (do
    let ws ← VerifierProgram.sampleChallenges (2 ^ Spec.Verifier.busBits)
    let beta ← VerifierProgram.sampleChallenge
    let (count, point, trees) ← Spec.Verifier.verifyGkrGrandProducts (busDepth l)
    stockFrontTail l ws beta count point trees) := rfl

/-- The bus depth of a class has a coordinate and covers the memory and the bytecode. -/
theorem busDepth_bounds (l : Layout) : 1 ≤ busDepth l ∧ l.logMemory ≤ busDepth l ∧ l.logBytecode ≤ busDepth l := by
  let sizes := [0, l.logMemory, l.logBytecode] ++ l.push.map (·.logRows)
  have each := (stackOffsets_dimensions sizes).2
  have total : (sizes.map (2 ^ ·)).sum ≤ 2 ^ busDepth l := (stackOffsets_log sizes).2
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, each _ (by simp [sizes]), each _ (by simp [sizes])⟩
  simp only [sizes, zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.pow_zero] at total
  have := Nat.one_le_two_pow (n := l.logMemory)
  have := Nat.one_le_two_pow (n := l.logBytecode)
  omega

/-- A point times the mask of the height `k` up to `high` keeps its first `k` coordinates and reads as zero after
them. -/
theorem zipWith_maskValues (p : List E) (high k : Nat) (le : k ≤ high) (long : k ≤ p.length) :
    List.zipWith (· * ·) p (maskValues high k) = p.take k ++ List.replicate (min p.length high - k) 0 := by
  apply List.ext_getElem (by simp [maskValues]; omega)
  intro j hj _
  simp only [List.length_zipWith, maskValues, List.length_map, List.length_range] at hj
  simp only [List.getElem_zipWith, maskValues, List.getElem_map, List.getElem_range, List.getElem_append,
    List.length_take, Nat.min_eq_left long, List.getElem_take, List.getElem_replicate]
  split_ifs <;> simp

/-- A step with no stock program before the rest, with its postcondition kept for the rest. -/
theorem CheckedAtU.andThen {α β δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64} {f : Walk α}
    {g : α → Walk β} {q : VerifierProgram δ} {v : α → Unit} {out : β → δ} {pre : Prop} {mid : α → Prop}
    {post : β → Prop} {B : α → Builder → Prop} {C : β → Builder → Prop}
    (hf : CheckedAtU w s t f (Pure.pure ()) v B pre mid)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAtU w b u (g a) q out C (pre ∧ mid a) post) :
    CheckedAtU w s t (f >>= g) q out C pre post :=
  hf.bind (k := fun _ => q) hg

/-- A checked Build step lifted to the walk reads no proof word. -/
theorem Checked.atU {α : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) (ht : Ready t s)
    (base : BaseWords w) (pre : Prop) :
    CheckedAtU w s t (liftM f) (Pure.pure ()) (fun _ => ()) B pre (P w) := by
  constructor
  intro a u d run
  change (f.run s).bind (fun (x, b) => some ((x, t), b)) = _ at run
  obtain ⟨⟨x, e⟩, he, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  obtain ⟨hd, sd, ha, law⟩ := h.check he
  exact ⟨hd, sd, ht.grow sd, ha, fun sat => ⟨(law w base sat).1, fun _ => ⟨(law w base sat).2, FrontRunU.pure w t ()⟩⟩⟩

theorem KeepsUnits.bytecodeShare (ws low : List Val) : KeepsUnits (bytecodeShare ws low) := by
  unfold VerifierCircuit.Proof.bytecodeShare
  refine KeepsUnits.nextScalar.bind fun share => (KeepsUnits.sumcheck share 3 _).bind fun ⟨slots, target⟩ =>
    KeepsUnits.nextScalar.bind fun v => ?_
  repeat' first
    | exact KeepsUnits.pure _
    | apply KeepsUnits.bind (KeepsUnits.lift _)
    | intro _

/-- The front after the GKR at a point that reads as zero after the bus depth `d` of the class. -/
theorem busFrontTail_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (l lc : Layout) (counts : Counts) (ws : List Val) (beta count : Val) (point trees : List Val)
    (hw : ListBound ws s) (hb : ValBound beta s) (hc : ValBound count s) (hp : ListBound point s)
    (htr : ListBound trees s) (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (bytecode : l.logBytecode = lc.logBytecode) {d : Nat} (memoryLe : lc.logMemory ≤ d)
    (bytecodeLe : lc.logBytecode ≤ d) {pre : Prop}
    (reads : pre → OneHotAt w counts.memory lc.logMemory ∧ lc.logMemory ≤ point.length) :
    CheckedAtU w s t (busFrontTail l counts ws beta count point trees)
      (stockFrontTail lc (ws.map (eval w)) (eval w beta) (eval w count) ((point.map (eval w)).take d)
        (trees.map (eval w)))
      (fun r => r.1.classValues w d) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.point = point) pre
      (fun r => r.2.map (eval w) = (point.map (eval w)).take lc.logMemory ++
        List.replicate (r.2.length - lc.logMemory) 0) := by
  have cutMemory : ((point.map (eval w)).take d).take lc.logMemory = (point.map (eval w)).take lc.logMemory := by
    rw [List.take_take, Nat.min_eq_left memoryLe]
  have cutBytecode : ((point.map (eval w)).take d).take lc.logBytecode = (point.take l.logBytecode).map (eval w) := by
    rw [List.take_take, Nat.min_eq_left bytecodeLe, ← bytecode, List.map_take]
  unfold busFrontTail stockFrontTail
  rw [cutMemory, cutBytecode]
  refine ((assertNonzero_stock hs ht count hc).atU (KeepsUnits.lift _) w base pre).plainBind
    fun _ t₁ s₁ h₁ e₁ r₁ _ => ?_
  refine CheckedAtU.andThen ((mask_checked h₁ counts.memory fun x hx =>
    valBound_grow (memoryBound x hx) e₁).atU r₁ base pre) fun mask t₂ s₂ h₂ e₂ r₂ hmask => ?_
  have pointBound : ListBound point s₂ := listBound_grow hp (e₁.trans e₂)
  have masked := CheckedAt.lift (v := fun _ => ()) (b := ()) (pre := pre ∧ mask.map (eval w) =
      List.replicate counts.memory.low 1 ++ suffixSums ((counts.memory.entries.map (eval w)).drop 1))
    (post := fun m => m.map (eval w) = (point.map (eval w)).take lc.logMemory ++
      List.replicate (m.length - lc.logMemory) 0) r₂
    (masked_replay h₂ point mask pointBound hmask).partial (masked_reads w base point mask).raw fun ok =>
      (masked_reads w base point mask).imp fun m hm => ⟨by
        have value : m.map (eval w) = (point.map (eval w)).take lc.logMemory ++
            List.replicate (min point.length counts.memory.high - lc.logMemory) 0 := by
          rw [hm, ok.2, (reads ok.1).1.mask, zipWith_maskValues _ _ _ (reads ok.1).1.high
            (by simpa using (reads ok.1).2), List.length_map]
        have len := congrArg List.length value
        simp only [List.length_map, List.length_append, List.length_take, List.length_replicate] at len
        have := (reads ok.1).2
        rw [value, show m.length - lc.logMemory = min point.length counts.memory.high - lc.logMemory by omega],
        rfl⟩
  refine CheckedAtU.andThen (masked.toU (KeepsUnits.lift _)) fun m t₃ s₃ h₃ e₃ r₃ hm => ?_
  have reads₃ := Stage.mapList_length (List.range 3) h₃ r₃ fun _ _ _ _ hb _ hu => nextScalar_stage hb hu
  have alloc : Stage s₃ t₃ (Transcript.nextScalars 3) (fun vs b => ListBound vs b ∧ vs.length = 3) :=
    reads₃.imp fun _ _ _ _ h => ⟨h.1, h.2.1, by simpa using h.2.2⟩
  refine ((CheckedWalk.ofStage alloc fun w h => nextScalars_stock w h 3).atU (KeepsUnits.nextScalars 3) w base
    _).plainBind fun mem t₄ s₄ h₄ e₄ r₄ ⟨hmem, three⟩ => ?_
  have scalar {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (pre : Prop) :=
    (CheckedWalk.ofStage (nextScalar_stage hs ht) fun w h => nextScalar_stock w h.zero h.oneExt).atU
      KeepsUnits.nextScalar w base pre
  refine (scalar h₄ r₄ _).plainBind fun mf t₅ s₅ h₅ e₅ r₅ hmf => ?_
  refine (scalar h₅ r₅ _).plainBind fun bf t₆ s₆ h₆ e₆ r₆ hbf => ?_
  let tail := fun (mi bi : E) => do
    let (share, pt, v) ← Spec.Verifier.bytecodeShare (ws.map (eval w)) ((point.take l.logBytecode).map (eval w))
    Pure.pure (⟨ws.map (eval w), eval w beta, (point.map (eval w)).take d, trees.map (eval w), mem.map (eval w),
      eval w mf, eval w bf, mi, bi, share, pt, v⟩ : BusFront E)
  have to₆ : s₃.values.size ≤ s₆.values.size := e₄.trans (e₅.trans e₆)
  have code : ListBound (point.take l.logBytecode) s₆ := fun x hx =>
    valBound_grow (pointBound x (List.mem_of_mem_take hx)) (e₃.trans to₆)
  refine CheckedAtU.letValue (fun mi => tail mi (Spec.Verifier.indexMle ((point.take l.logBytecode).map (eval w))))
    ((CheckedAt.lift r₆ (indexMle_replay h₆ m (listBound_grow hm.2 to₆)).partial (indexMle_reads w base m).raw
      fun ok => (indexMle_reads w base m).imp fun x hx => ⟨trivial, hx.trans (by rw [ok.2, indexMle_zeros])⟩).toU
        (KeepsUnits.lift _)) fun mi t₇ s₇ h₇ e₇ r₇ hmi => ?_
  refine CheckedAtU.letValue (fun bi => tail (eval w mi) bi)
    ((CheckedAt.lift r₇ (indexMle_replay h₇ _ (listBound_grow code e₇)).partial (indexMle_reads w base _).raw
      fun _ => (indexMle_reads w base _).imp fun x hx => ⟨trivial, hx⟩).toU (KeepsUnits.lift _))
    fun bi t₈ s₈ h₈ e₈ r₈ hbi => ?_
  have to₈ : s₆.values.size ≤ s₈.values.size := e₇.trans e₈
  refine ((bytecodeShare_stock h₈ r₈ ws _ (listBound_grow hw (e₁.trans (e₂.trans (e₃.trans (to₆.trans to₈)))))
    (listBound_grow code to₈)).atU (KeepsUnits.bytecodeShare _ _) w base _).plainBind
      fun r t₉ s₉ h₉ e₉ r₉ ⟨hshare, hpt, hv⟩ => ?_
  obtain ⟨share, pt, v⟩ := r
  have to₉ : s₂.values.size ≤ s₉.values.size := e₃.trans (to₆.trans (to₈.trans e₉))
  have from₀ : s.values.size ≤ s₉.values.size := e₁.trans (e₂.trans to₉)
  exact CheckedAtU.pure h₉ r₉ ⟨⟨listBound_grow hw from₀, valBound_grow hb from₀, listBound_grow hp from₀,
    listBound_grow htr from₀, listBound_grow hmem (e₅.trans (e₆.trans (to₈.trans e₉))), three,
    valBound_grow hmf (e₆.trans (to₈.trans e₉)), valBound_grow hbf (to₈.trans e₉), valBound_grow hmi (e₈.trans e₉),
    valBound_grow hbi e₉, hshare, hpt, hv⟩, listBound_grow hm.2 (to₆.trans (to₈.trans e₉)), rfl⟩
    fun ok => ⟨ok.2, rfl⟩

/-- At a one-hot that reads as `d`, the slots read as those of the depth `d`. -/
theorem slots_of_oneHot {w : Word → UInt64} {o : OneHot} {slots : GkrSlots} {d : Nat} (h : OneHotAt w o d)
    (reads : ∀ k ≤ o.high - o.low, o.entries.map (eval w) = indicator (o.high - o.low + 1) k →
      SlotsAt w slots (o.low + k)) : SlotsAt w slots d := by
  obtain ⟨low, below, values⟩ := h
  have len : o.high - o.low + 1 = o.entries.length := by unfold OneHot.high; omega
  have := reads (d - o.low) (by unfold OneHot.high; omega) (by rw [len]; exact values)
  rwa [Nat.add_sub_cancel' low] at this

/-- At the one-hots of the bus depth and of the memory height of the class `lc`, the front reads as the stock front of
the class. Its point is zero after the bus depth of the class, and the masked memory point is the first `logMemory`
coordinates of the point, then zeros. -/
theorem busFrontU_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (l lc : Layout) (counts : Counts)
    (depthBound : ∀ x ∈ counts.stacking.depth.entries, ValBound x s)
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s) (bytecode : l.logBytecode = lc.logBytecode) :
    CheckedAtU w s t (busFrontU l counts) (stockBusFront lc) (fun r => r.1.classValues w (busDepth lc))
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.point.length = counts.stacking.depth.high)
      (OneHotAt w counts.stacking.depth (busDepth lc) ∧ OneHotAt w counts.memory lc.logMemory)
      (fun r => (r.1.point.map (eval w)).drop (busDepth lc) =
          List.replicate (counts.stacking.depth.high - busDepth lc) 0 ∧
        r.2.map (eval w) = (r.1.point.map (eval w)).take lc.logMemory ++
          List.replicate (r.2.length - lc.logMemory) 0) := by
  obtain ⟨pos, memoryLe, bytecodeLe⟩ := busDepth_bounds lc
  rw [stockBusFront_tail]
  unfold busFrontU
  refine ((CheckedWalk.ofStage (samples_stage hs ht _) fun w h => samples_stock w h _).atU (KeepsUnits.samples _) w
    base _).plainBind fun ws t₁ s₁ h₁ e₁ r₁ hw => ?_
  refine ((CheckedWalk.ofStage (sample_stage h₁ r₁.1) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w
    base _).plainBind fun beta t₂ s₂ h₂ e₂ r₂ hb => ?_
  refine CheckedAtU.andThen ((gkrSlots_checked h₂ counts.stacking.depth fun x hx =>
    valBound_grow (depthBound x hx) (e₁.trans e₂)).atU r₂ base _) fun slots t₃ s₃ h₃ e₃ r₃ ⟨depth, shape, he, ha⟩ => ?_
  refine ((verifyGkrGrandProductsU_at base h₃ r₃ he ha (by rw [depth]; exact shape) pos).imp (fun _ _ h => h)
    (fun ok => ⟨slots_of_oneHot ok.1.1 ok.2, depth ▸ ok.1.1.high⟩) fun _ _ h => h).bind
      fun r t₄ s₄ h₄ e₄ r₄ ⟨hc, hp, htr, plen, _⟩ => ?_
  obtain ⟨count, point, trees⟩ := r
  have to₄ : s₂.values.size ≤ s₄.values.size := e₃.trans e₄
  refine ((busFrontTail_at base h₄ r₄ l lc counts ws beta count point trees (listBound_grow hw (e₂.trans to₄))
    (valBound_grow hb to₄) hc hp htr (fun x hx => valBound_grow (memoryBound x hx)
      (e₁.trans (e₂.trans to₄))) bytecode memoryLe bytecodeLe
    (pre := _ ∧ _) fun ok => ⟨ok.1.1.2, memoryLe.trans (by rw [plen, depth]; exact ok.1.1.1.high)⟩).boundPost.imp
    (fun _ _ h => ⟨h.1, h.2.1, by rw [h.2.2, plen, depth]⟩) id fun _ ok ⟨hm, _, _, _, hpt⟩ =>
      ⟨by rw [hpt, ← depth]; exact ok.2, by rw [hpt]; exact hm⟩)

end VerifierCircuit.Proof
