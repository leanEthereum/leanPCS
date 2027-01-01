module

public import VerifierCircuit.Proof.BusGkrU
public import VerifierCircuit.Proof.BusSidesUWalk
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.WalkSwitchAt
public import VerifierCircuit.Proof.BusGeometry
public import VerifierCircuit.Proof.BusOffsets

/-! # The front of the bus balance of a range at each satisfying assignment

At the one-hots of the bus depth and of the memory height of the class, the front of the universal bus balance reads
as the stock front of the class (`busFrontU_at`). The GKR point reads as the stock point continued by zeros up to the
largest bus depth of the range, the masked memory point as its first `logMemory` coordinates continued by zeros, and
the front after the GKR as the stock front at the point of the class (`busFrontTail_at`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busLayout)
open Spec.VerifierCircuit.Universal (Counts GkrSlots Bus.masked)

/-- The depth of the bus GKR of the class `l`. -/
def busDepth (l : Layout) : Nat := (busLayout [0, 1, l.logMemory, l.logBytecode] l.push).depth

/-- The values of a front with its point cut to the first `d` coordinates. -/
def BusFront.classValues (v : BusFront Val) (w : Word → UInt64) (d : Nat) : BusFront E :=
  { v.values w with point := (v.point.map (eval w)).take d }

/-- The stock front after the GKR. -/
def stockFrontTail (l : Layout) (slotPoint : List E) (beta count : E) (point trees : List E)
    (input : LeanVM.Protocol.Digest256) :
    VerifierProgram (BusFront E) := do
  VerifierProgram.require (count ≠ 0)
  let mem ← VerifierProgram.readScalars 3
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let value ← VerifierProgram.readScalar
  let halves := digestHalves input
  let z := point.headD 0
  let inputs := ([0,1,2] : List (Fin 3)).map fun limb =>
    (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
  return ⟨slotPoint, LeanVM.Protocol.Verifier.eqKernel slotPoint, beta, point, trees, mem, mf, bf,
    LeanVM.Protocol.Verifier.indexMle (point.take l.logMemory), LeanVM.Protocol.Verifier.indexMle
      (point.take l.logBytecode), value, LeanVM.Protocol.Verifier.indexMle (point.take 1), inputs⟩

theorem stockBusFront_tail (l : Layout) (input : LeanVM.Protocol.Digest256) : stockBusFront l input = (do
    let slotPoint ← VerifierProgram.sampleChallenges LeanVM.Protocol.Verifier.busBits
    let beta ← VerifierProgram.sampleChallenge
    let (count, point, trees) ← LeanVM.Protocol.Verifier.verifyGkrGrandProducts (busDepth l)
    stockFrontTail l slotPoint beta count point trees input) := rfl

/-- The bus depth of a class has a coordinate and covers the memory and the bytecode. -/
theorem busDepth_bounds (l : Layout) : 1 ≤ busDepth l ∧ l.logMemory ≤ busDepth l ∧ l.logBytecode ≤ busDepth l := by
  let sizes := [0, 1, l.logMemory, l.logBytecode] ++ l.push.map (·.logRows)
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

/-- The first coordinate of a bounded point is bounded. -/
theorem ListBound.first {xs : List Val} {s : Builder} (h : ListBound xs s) : ValBound xs[0]! s := by
  cases xs with
  | nil =>
    rw [getElem!_neg ([] : List Val) 0 (by simp)]
    exact fun _ e => nomatch e
  | cons x _ => simpa using h x (by simp)

/-- A word of a bounded digest is a bounded value. -/
theorem digestWord_bound {s : Builder} (hs : Allocated s) {input : Digest} (hi : Bounded input s) (i : Nat)
    (lt : i < 4) : ValBound (input.map Val.ofWord)[i] s := by
  rw [Vector.getElem_map]
  exact ofWord_bound hs (hi _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem ..)))

/-- The input terms at a bounded `z` and the words of a bounded digest replay. -/
theorem inputTerms_replay {s : Builder} (hs : Allocated s) {z : Val} (hz : ValBound z s) {input : Digest}
    (hi : Bounded input s) {f : Val × Val → Build Val}
    (hf : ∀ low high, f (low, high) = (do (← (← (Val.constant 1).add z).mul low).add (← z.mul high))) :
    Replay s ([((input.map Val.ofWord)[0], (input.map Val.ofWord)[2]),
      ((input.map Val.ofWord)[1], (input.map Val.ofWord)[3])].mapM f)
      (fun ys t => ListBound ys t ∧ ys.length = 2) := by
  have term {t : Builder} (ht : Allocated t) (e : s.values.size ≤ t.values.size) (i j : Nat) (hi' : i < 4)
      (hj : j < 4) : Replay t (f ((input.map Val.ofWord)[i], (input.map Val.ofWord)[j])) ValBound := by
    rw [hf]
    refine (add_replay ht _ _ (constant_bound _ _) (valBound_grow hz e)).bind fun x t₁ h₁ e₁ hx => ?_
    refine (mul_replay h₁ _ _ hx (digestWord_bound h₁ (hi.grow (e.trans e₁.size)) i hi')).bind
      fun y t₂ h₂ e₂ hy => ?_
    have to₂ : s.values.size ≤ t₂.values.size := e.trans (e₁.trans e₂).size
    refine (mul_replay h₂ _ _ (valBound_grow hz to₂) (digestWord_bound h₂ (hi.grow to₂) j hj)).bind
      fun u t₃ h₃ e₃ hu => ?_
    exact add_replay h₃ _ _ (valBound_grow hy e₃.size) hu
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine (term hs le_rfl 0 2 (by decide) (by decide)).bind fun y₀ t₀ h₀ e₀ hy₀ => ?_
  refine (term h₀ e₀.size 1 3 (by decide) (by decide)).bind fun y₁ t₁ h₁ e₁ hy₁ => ?_
  refine Replay.pure h₁ ⟨fun v hv => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact valBound_grow hy₀ e₁.size
  · exact hy₁

/-- The input terms read as `(1 + z) * low + z * high` at the words of the digest. -/
theorem inputTerms_reads {w : Word → UInt64} (base : BaseWords w) (z : Val) (input : Digest)
    {f : Val × Val → Build Val}
    (hf : ∀ low high, f (low, high) = (do (← (← (Val.constant 1).add z).mul low).add (← z.mul high))) :
    Reads w ([((input.map Val.ofWord)[0], (input.map Val.ofWord)[2]),
      ((input.map Val.ofWord)[1], (input.map Val.ofWord)[3])].mapM f) (fun ys => ys.map (eval w) =
      [(1 + eval w z) * eval w (input.map Val.ofWord)[0] + eval w z * eval w (input.map Val.ofWord)[2],
        (1 + eval w z) * eval w (input.map Val.ofWord)[1] + eval w z * eval w (input.map Val.ofWord)[3]]) := by
  refine (Reads.mapList (fun p => (1 + eval w z) * eval w p.1 + eval w z * eval w p.2) (eval w) (fun p => ?_)
    _).imp fun ys h => h.trans rfl
  obtain ⟨low, high⟩ := p
  show Reads w (f (low, high)) fun y => eval w y = (1 + eval w z) * eval w low + eval w z * eval w high
  rw [hf]
  refine (Emits.reads (add_emits w base.oneExt (Val.constant 1) z)).bind (fun x => ?_)
    (Q := fun x y => eval w y = eval w x * eval w low + eval w z * eval w high) fun x y hx hy => by
      rw [hy, hx, eval_constant]
  refine (mul_reads w base.oneExt base.zeroExt x low).bind (fun m => ?_)
    (Q := fun m y => eval w y = eval w m + eval w z * eval w high) fun m y hm hy => by rw [hy, hm]
  exact (mul_reads w base.oneExt base.zeroExt z high).bind (fun n => Emits.reads (add_emits w base.oneExt m n))
    fun n y hn hy => by rw [hy, hn]

/-- The two input terms at `z`, then a zero, are the three input limbs of the stock verifier. -/
theorem inputTerms_values {w : Word → UInt64} (base : BaseWords w) (input : Digest) (z : E) :
    [(1 + z) * eval w (input.map Val.ofWord)[0] + z * eval w (input.map Val.ofWord)[2],
      (1 + z) * eval w (input.map Val.ofWord)[1] + z * eval w (input.map Val.ofWord)[3]] ++ [0] =
    ([0, 1, 2] : List (Fin 3)).map fun limb =>
      (1 + z) * ofK ((digestHalves (input.map w)).1.limb limb) +
        z * ofK ((digestHalves (input.map w)).2.limb limb) := by
  have zero : ofK 0 = 0 := rfl
  simp [digestHalves, E.limb, ofWord_eval w base.zero, zero]

/-- The first coordinate of a point with at least `d ≥ 1` coordinates is the head of its first `d`. -/
theorem eval_head {w : Word → UInt64} {point : List Val} {d : Nat} (one : 1 ≤ d) (long : d ≤ point.length) :
    eval w point[0]! = ((point.map (eval w)).take d).headD 0 := by
  obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_length_pos (show 0 < point.length by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' one
  simp

/-- The front after the GKR at a point that reads as zero after the bus depth `d` of the class. The reason for `one`
and for `d ≤ point.length` in `reads` is the input terms, which read the first coordinate of the point. -/
theorem busFrontTail_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (l lc : Layout) (counts : Counts) (slotPoint ws : List Val) (beta count : Val)
    (point trees : List Val) (hsp : ListBound slotPoint s) (hw : ListBound ws s) (hb : ValBound beta s)
    (hc : ValBound count s) (hp : ListBound point s)
    (htr : ListBound trees s) (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (bytecode : l.logBytecode = lc.logBytecode) {d : Nat} (one : 1 ≤ d) (memoryLe : lc.logMemory ≤ d)
    (bytecodeLe : lc.logBytecode ≤ d) {pre : Prop}
    (reads : pre → OneHotAt w counts.memory lc.logMemory ∧ d ≤ point.length)
    (kernel : pre → ws.map (eval w) = LeanVM.Protocol.Verifier.eqKernel (slotPoint.map (eval w))) (input : Digest)
    (hi : Bounded input s) (digest : LeanVM.Protocol.Digest256) (named : input.map w = digest) :
    CheckedAtU w s t (busFrontTail l counts slotPoint ws beta count point trees input)
      (stockFrontTail lc (slotPoint.map (eval w)) (eval w beta) (eval w count) ((point.map (eval w)).take d)
        (trees.map (eval w)) digest)
      (fun r => r.1.classValues w d) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.point = point) pre
      (fun r => r.2.map (eval w) = (point.map (eval w)).take lc.logMemory ++
        List.replicate (r.2.length - lc.logMemory) 0) := by
  subst named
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
            (by simpa using memoryLe.trans (reads ok.1).2), List.length_map]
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
    let value ← VerifierProgram.readScalar
    let halves := digestHalves (input.map w)
    let z := ((point.map (eval w)).take d).headD 0
    let inputs := ([0, 1, 2] : List (Fin 3)).map fun limb =>
      (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
    Pure.pure (⟨slotPoint.map (eval w), LeanVM.Protocol.Verifier.eqKernel (slotPoint.map (eval w)), eval w beta,
      (point.map (eval w)).take d, trees.map (eval w), mem.map (eval w), eval w mf, eval w bf, mi, bi, value,
      LeanVM.Protocol.Verifier.indexMle (((point.map (eval w)).take d).take 1), inputs⟩ : BusFront E)
  have to₆ : s₃.values.size ≤ s₆.values.size := e₄.trans (e₅.trans e₆)
  have code : ListBound (point.take l.logBytecode) s₆ := fun x hx =>
    valBound_grow (pointBound x (List.mem_of_mem_take hx)) (e₃.trans to₆)
  refine CheckedAtU.letValue
    (fun mi => tail mi (LeanVM.Protocol.Verifier.indexMle ((point.take l.logBytecode).map (eval w))))
    ((CheckedAt.lift r₆ (indexMle_replay h₆ m (listBound_grow hm.2 to₆)).partial (indexMle_reads w base m).raw
      fun ok => (indexMle_reads w base m).imp fun x hx => ⟨trivial, hx.trans (by rw [ok.2, indexMle_zeros])⟩).toU
        (KeepsUnits.lift _)) fun mi t₇ s₇ h₇ e₇ r₇ hmi => ?_
  refine CheckedAtU.letValue (fun bi => tail (eval w mi) bi)
    ((CheckedAt.lift r₇ (indexMle_replay h₇ _ (listBound_grow code e₇)).partial (indexMle_reads w base _).raw
      fun _ => (indexMle_reads w base _).imp fun x hx => ⟨trivial, hx⟩).toU (KeepsUnits.lift _))
    fun bi t₈ s₈ h₈ e₈ r₈ hbi => ?_
  refine (scalar h₈ r₈ _).plainBind fun value t₉ s₉ h₉ e₉ r₉ hvalue => ?_
  have from₉ : s.values.size ≤ s₉.values.size := by omega
  refine CheckedAtU.andThen (Checked.atU (Checked.ofReplay (inputTerms_replay h₉
    (ListBound.first (listBound_grow hp from₉)) (hi.grow from₉) (by intros; rfl))
      fun w base => inputTerms_reads base point[0]! input (by intros; rfl)) r₉ base _)
    fun inputs t₁₀ s₁₀ h₁₀ e₁₀ r₁₀ hinputs => ?_
  have pointOne : ListBound (point.take 1) s₁₀ := fun x hx =>
    valBound_grow (hp x (List.mem_of_mem_take hx)) (from₉.trans e₁₀)
  refine CheckedAtU.andThen (Checked.atU (Checked.ofReplay (indexMle_replay h₁₀ _ pointOne)
    fun w base => indexMle_reads w base _) r₁₀ base _) fun ii t₁₁ s₁₁ h₁₁ e₁₁ r₁₁ hii => ?_
  exact CheckedAtU.pure h₁₁ r₁₁ ⟨⟨listBound_grow hsp (by omega), listBound_grow hw (by omega),
    valBound_grow hb (by omega), listBound_grow hp (by omega), listBound_grow htr (by omega),
    listBound_grow hmem (by omega), three, valBound_grow hmf (by omega), valBound_grow hbf (by omega),
    valBound_grow hmi (by omega), valBound_grow hbi (by omega), valBound_grow hvalue (by omega), hii,
    listBound_grow hinputs.1 e₁₁, hinputs.2⟩, listBound_grow hm.2 (by omega), rfl⟩ fun ok => ⟨ok.1.1.2, by
      obtain ⟨⟨⟨⟨p₀, -⟩, -⟩, inputsRead⟩, iiRead⟩ := ok
      have cutOne : ((point.map (eval w)).take d).take 1 = (point.take 1).map (eval w) := by
        rw [List.take_take, Nat.min_eq_left one, List.map_take]
      simp only [BusFront.classValues, BusFront.values, kernel p₀, iiRead, cutOne, inputsRead,
        eval_head one (reads p₀).2, inputTerms_values base input]⟩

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
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s) (bytecode : l.logBytecode = lc.logBytecode)
    (input : Digest) (hi : Bounded input s) (digest : LeanVM.Protocol.Digest256) (named : input.map w = digest) :
    CheckedAtU w s t (busFrontU l counts input) (stockBusFront lc digest) (fun r => r.1.classValues w (busDepth lc))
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
    base _).plainBind fun slotPoint t₁ s₁ h₁ e₁ r₁ hsp => ?_
  refine CheckedAtU.andThen (Checked.atU (Checked.ofReplay (eqKernel_replay h₁ slotPoint hsp)
    fun w base => eqKernel_reads w base slotPoint) r₁ base _) fun ws t₂ s₂ h₂ e₂ r₂ hw => ?_
  refine ((CheckedWalk.ofStage (sample_stage h₂ r₂.1) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w
    base _).plainBind fun beta t₃ s₃ h₃ e₃ r₃ hb => ?_
  refine CheckedAtU.andThen ((gkrSlots_checked h₃ counts.stacking.depth fun x hx =>
    valBound_grow (depthBound x hx) (e₁.trans (e₂.trans e₃))).atU r₃ base _)
      fun slots t₄ s₄ h₄ e₄ r₄ ⟨depth, shape, he, ha⟩ => ?_
  refine ((verifyGkrGrandProductsU_at base h₄ r₄ he ha (by rw [depth]; exact shape) pos).imp (fun _ _ h => h)
    (fun ok => ⟨slots_of_oneHot ok.1.1.1 ok.2, depth ▸ ok.1.1.1.high⟩) fun _ _ h => h).bind
      fun r t₅ s₅ h₅ e₅ r₅ ⟨hc, hp, htr, plen, _⟩ => ?_
  obtain ⟨count, point, trees⟩ := r
  have to₅ : s₃.values.size ≤ s₅.values.size := e₄.trans e₅
  have from₅ : s.values.size ≤ s₅.values.size := e₁.trans (e₂.trans (e₃.trans to₅))
  refine ((busFrontTail_at base h₅ r₅ l lc counts slotPoint ws beta count point trees
    (listBound_grow hsp (e₂.trans (e₃.trans to₅))) (listBound_grow hw (e₃.trans to₅)) (valBound_grow hb to₅) hc hp htr
    (fun x hx => valBound_grow (memoryBound x hx) from₅) bytecode pos memoryLe bytecodeLe
    (pre := _ ∧ _) (fun ok => ⟨ok.1.1.1.2, by rw [plen, depth]; exact ok.1.1.1.1.high⟩) (fun ok => ok.1.1.2) input
    (hi.grow from₅) digest named).boundPost.imp
    (fun _ _ h => ⟨h.1, h.2.1, by rw [h.2.2, plen, depth]⟩) id fun _ ok ⟨hm, _, _, _, hpt⟩ =>
      ⟨by rw [hpt, ← depth]; exact ok.2, by rw [hpt]; exact hm⟩)

end VerifierCircuit.Proof
