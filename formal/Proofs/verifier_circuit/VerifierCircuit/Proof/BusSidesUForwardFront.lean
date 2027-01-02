module

public import VerifierCircuit.Proof.BusSidesUFront
public import VerifierCircuit.Proof.BusForwardFront
public import VerifierCircuit.Proof.BusGkrUForward

/-! # The front of the bus balance of a range from an accepting stock run

At hints that read the one-hots of the bus depth and of the memory height as those of the class `lc`, the front of the
universal bus balance replays the stock front of the class (`busFrontU_forward`). The slots of the bus depth come
first and have no stock step. The GKR at these slots replays the stock GKR of the class
(`verifyGkrGrandProductsU_forward`), and the front after the GKR replays the stock front after the GKR at the point of
the class (`busFrontTail_forward`). A lifted step that only an extract lemma reads replays with
`ForwardU.liftChecked`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busBits)
open Spec.VerifierCircuit.Universal (Counts GkrSlots Bus.masked)

/-- A lifted recorder step that records for any hints replays a pure stock program. Its result reads as its extract
lemma says at each assignment that agrees with the end. -/
theorem ForwardU.liftChecked {α β : Type} {s : Builder} {t : Transcript} (f : Build α) (y : β)
    {B C : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} {R : (Word → UInt64) → α → β → Prop}
    (recd : Allocated s → Replay s f B) (check : Allocated s → Checked s f C P)
    (read : ∀ w a, Agrees w s → P w a → R w a y) : ForwardU s t (liftM f) (Pure.pure y) B R := by
  constructor
  intro q q' z sync run
  cases run
  obtain ⟨a, b, re, hb, e, ha⟩ := recd sync.allocated
  have honest := e.honest sync.honest
  refine ⟨a, t, b, by simp [re], ForwardPrefixU.same e t, ⟨hb, sync.ready.lift e, honest, sync.proof, sync.live,
    fun w hw => sync.sponge w (e.agrees hw)⟩, ha, fun w hw => read w a (e.agrees hw) ?_⟩
  exact (((check sync.allocated).check re).2.2.2 w ⟨(base_reads hb hw).2, (base_reads hb hw).1⟩ (honest w hw)).2

/-- A lifted recorder step with no stock program, then a continuation that has the readings of the step. -/
theorem ForwardU.liftThen {α β δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop} (P : (Word → UInt64) → α → Prop)
    {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardU s t (liftM f) (Pure.pure ()) B fun w a _ => P w a)
    (hg : ∀ a u b, ForwardPrefixU s t b u → B a b → (∀ w, Agrees w b → P w a) → ForwardU b u (g a) p C S) :
    ForwardU s t (liftM f >>= g) p C S :=
  hf.bind (k := fun _ => p) fun a u b _ pre hb hp => hg a u b pre hb hp

/-- The front after the GKR replays the stock front after the GKR at the point of the class, the first `d`
coordinates of the point. The point stays zero after `d`, and the masked memory point reads as its first `logMemory`
coordinates, then zeros. The reason for `one` is the input terms, which read the first coordinate of the point. -/
theorem busFrontTail_forward {s : Builder} (t : Transcript) (l lc : Layout) (counts : Counts)
    (slotPoint ws : List Val) (beta count : Val) (point trees : List Val) (sp' : List E) (beta' count' : E)
    (pt' trees' : List E) (hsp : ListBound slotPoint s) (hw : ListBound ws s) (hb : ValBound beta s)
    (hc : ValBound count s)
    (hp : ListBound point s) (htr : ListBound trees s) (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (bytecode : l.logBytecode = lc.logBytecode) {d : Nat} (one : 1 ≤ d) (memoryLe : lc.logMemory ≤ d)
    (bytecodeLe : lc.logBytecode ≤ d) (long : d ≤ point.length)
    (memory : ∀ w, Agrees w s → OneHotAt w counts.memory lc.logMemory)
    (values : ∀ w, Agrees w s → slotPoint.map (eval w) = sp' ∧
      ws.map (eval w) = LeanVM.Protocol.Verifier.eqKernel sp' ∧ eval w beta = beta' ∧ eval w count = count' ∧
      (point.map (eval w)).take d = pt' ∧ trees.map (eval w) = trees')
    (zeros : ∀ w, Agrees w s → (point.map (eval w)).drop d = List.replicate (point.length - d) 0)
    (input : Digest) (digest : LeanVM.Protocol.Digest256) (hi : Bounded input s)
    (named : ∀ w, Agrees w s → input.map w = digest) :
    ForwardU s t (busFrontTail l counts slotPoint ws beta count point trees input)
      (stockFrontTail lc sp' beta' count' pt' trees' digest)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights = ws ∧ r.1.point = point)
      (fun w r v => r.1.classValues w d = v ∧ (point.map (eval w)).drop d = List.replicate (point.length - d) 0 ∧
        r.2.map (eval w) = (point.map (eval w)).take lc.logMemory ++ List.replicate (r.2.length - lc.logMemory) 0) := by
  have cut (w : Word → UInt64) (hw : Agrees w s) (k : Nat) (le : k ≤ d) :
      (point.map (eval w)).take k = pt'.take k := by
    rw [← (values w hw).2.2.2.2.1, List.take_take, Nat.min_eq_left le]
  have code : ∀ {b : Builder}, s.values.size ≤ b.values.size → ListBound (point.take l.logBytecode) b :=
    fun sb x hx => valBound_grow (hp x (List.mem_of_mem_take hx)) sb
  unfold busFrontTail stockFrontTail
  refine ((assertNonzero_forward t hc fun w hw => (values w hw).2.2.2.1).toU (KeepsUnits.lift _)).bind
    fun _ u₁ b₁ _ p₁ _ _ => ?_
  have e₁ := p₁.size
  refine ForwardU.liftThen (fun w mask => mask.map (eval w) = maskValues counts.memory.high lc.logMemory)
    (ForwardU.lift _ () (fun h => mask_replay h _ fun x hx => valBound_grow (memoryBound x hx) e₁)
      fun w base hw => (mask_reads w base _).imp fun _ hm => hm.trans (memory w (p₁.agrees w hw)).mask)
    fun mask u₂ b₂ p₂ hmask nmask => ?_
  have e₂ := p₂.size
  refine ForwardU.liftThen (fun w m => m.map (eval w) = (point.map (eval w)).take lc.logMemory ++
      List.replicate (m.length - lc.logMemory) 0)
    (ForwardU.lift _ () (fun h => masked_replay h point mask (listBound_grow hp (by omega)) hmask)
      fun w base hw => (masked_reads w base point mask).imp fun m hm => ?_) fun m u₃ b₃ p₃ ⟨_, hm⟩ nm => ?_
  · have high := (memory w (p₁.agrees w (p₂.agrees w hw))).high
    have value : m.map (eval w) = (point.map (eval w)).take lc.logMemory ++
        List.replicate (min point.length counts.memory.high - lc.logMemory) 0 := by
      rw [hm, nmask w hw, zipWith_maskValues _ _ _ high (by simp; omega), List.length_map]
    have len := congrArg List.length value
    simp only [List.length_map, List.length_append, List.length_take, List.length_replicate] at len
    rw [value, show m.length - lc.logMemory = min point.length counts.memory.high - lc.logMemory by omega]
  have e₃ := p₃.size
  refine ((scalarList_forward b₃ u₃ 3).toU (KeepsUnits.nextScalars 3)).bind
    fun mem u₄ b₄ mem' p₄ ⟨hmem, three⟩ nmem => ?_
  have e₄ := p₄.size
  refine ((nextScalar_forward b₄ u₄).toU KeepsUnits.nextScalar).bind fun mf u₅ b₅ mf' p₅ hmf nmf => ?_
  have e₅ := p₅.size
  refine ((nextScalar_forward b₅ u₅).toU KeepsUnits.nextScalar).bind fun bf u₆ b₆ bf' p₆ hbf nbf => ?_
  have e₆ := p₆.size
  have back₆ (w : Word → UInt64) (hw : Agrees w b₆) : Agrees w b₃ := p₄.agrees w (p₅.agrees w (p₆.agrees w hw))
  have back₃ (w : Word → UInt64) (hw : Agrees w b₃) : Agrees w s := p₁.agrees w (p₂.agrees w (p₃.agrees w hw))
  refine (ForwardU.lift (indexMle m) (LeanVM.Protocol.Verifier.indexMle (pt'.take lc.logMemory))
    (R := fun w a y => eval w a = y) (fun h => indexMle_replay h m (listBound_grow hm (by omega)))
      fun w base hw => (indexMle_reads w base m).imp fun x hx => by
        rw [hx, nm w (back₆ w hw), indexMle_zeros, cut w (back₃ w (back₆ w hw)) _ memoryLe]).recordValue
    fun mi u₇ b₇ p₇ hmi nmi => ?_
  have e₇ := p₇.size
  refine ((indexMle_forward u₇ (xs := pt'.take lc.logBytecode) (code (by omega)) fun w hw => ?_).toU
    (KeepsUnits.lift _)).recordValue fun bi u₈ b₈ p₈ hbi nbi => ?_
  · change (point.take l.logBytecode).map (eval w) = _
    rw [List.map_take, bytecode, cut w (back₃ w (back₆ w (p₇.agrees w hw))) _ bytecodeLe]
  have e₈ := p₈.size
  have back₈ (w : Word → UInt64) (hw : Agrees w b₈) : Agrees w s := back₃ w (back₆ w (p₇.agrees w (p₈.agrees w hw)))
  refine ((nextScalar_forward b₈ u₈).toU KeepsUnits.nextScalar).bind fun value u₉ b₉ value' p₉ hvalue nvalue => ?_
  have e₉ := p₉.size
  have back₉ (w : Word → UInt64) (hw : Agrees w b₉) : Agrees w s := back₈ w (p₉.agrees w hw)
  refine (ForwardU.lift _ (([0, 1, 2] : List (Fin 3)).map fun limb =>
      (1 + pt'.headD 0) * ofK ((digestHalves digest).1.limb limb) +
        pt'.headD 0 * ofK ((digestHalves digest).2.limb limb)) (R := fun w ys y => ys.map (eval w) ++ [0] = y)
    (fun h => inputTerms_replay h (ListBound.get (listBound_grow hp (by omega)) 0)
      (fun k h => Nat.lt_of_lt_of_le (hi k h) (by omega)) (by intros; rfl))
    fun w base hw => (inputTerms_reads base point[0]! input (by intros; rfl)).imp fun ys h => by
      show ys.map (eval w) ++ [0] = _
      rw [h, eval_head one long, (values w (back₉ w hw)).2.2.2.2.1, inputTerms_values base input,
        named w (back₉ w hw)]).recordValue fun inputs u₁₀ b₁₀ p₁₀ ⟨hin, two⟩ nin => ?_
  have e₁₀ := p₁₀.size
  refine ((indexMle_forward u₁₀ (xs := pt'.take 1) (fun x hx => valBound_grow (hp x (List.mem_of_mem_take hx))
    (by omega)) fun w hw => ?_).toU (KeepsUnits.lift _)).recordValue fun ii u₁₁ b₁₁ p₁₁ hii nii => ?_
  · change (point.take 1).map (eval w) = _
    rw [List.map_take, cut w (back₉ w (p₁₀.agrees w hw)) 1 one]
  have e₁₁ := p₁₁.size
  refine ForwardU.pure _ _ ⟨⟨listBound_grow hsp (by omega), listBound_grow hw (by omega),
    valBound_grow hb (by omega), listBound_grow hp (by omega), listBound_grow htr (by omega),
    listBound_grow hmem (by omega), three, valBound_grow hmf (by omega), valBound_grow hbf (by omega),
    valBound_grow hmi (by omega), valBound_grow hbi (by omega), valBound_grow hvalue (by omega), hii,
    listBound_grow hin e₁₁, two⟩, listBound_grow hm (by omega), rfl, rfl⟩ fun w hw => ?_
  have w₁₀ := p₁₁.agrees w hw
  have w₉ := p₁₀.agrees w w₁₀
  have w₈ := p₉.agrees w w₉
  have w₆ := p₇.agrees w (p₈.agrees w w₈)
  refine ⟨?_, zeros w (back₈ w w₈), nm w (back₆ w w₆)⟩
  obtain ⟨sp_, ws_, beta_, _, point_, trees_⟩ := values w (back₈ w w₈)
  simp only [BusFront.classValues, BusFront.values, sp_, ws_, beta_, point_, trees_,
    nmem w (p₅.agrees w (p₆.agrees w w₆)), nmf w (p₆.agrees w w₆), nbf w w₆, nmi w (p₈.agrees w w₈), nbi w w₈,
    nvalue w w₉, nin w w₁₀, nii w hw]

/-- Where the transcript reads proof bytes, at hints that read the one-hots of the bus depth and of the memory height
as those of the class `lc`, the front replays the stock front of the class. Its point is zero after the bus depth of
the class, and the masked memory point is the first `logMemory` coordinates of the point, then zeros. -/
theorem busFrontU_forward {s : Builder} (t : Transcript) (reads : t.reads = true) (l lc : Layout) (counts : Counts)
    (depthBound : ∀ x ∈ counts.stacking.depth.entries, ValBound x s)
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s) (bytecode : l.logBytecode = lc.logBytecode)
    (classes : ∀ w, Agrees w s → OneHotAt w counts.stacking.depth (busDepth lc) ∧
      OneHotAt w counts.memory lc.logMemory) (input : Digest) (digest : LeanVM.Protocol.Digest256)
    (hi : Bounded input s) (named : ∀ w, Agrees w s → input.map w = digest) :
    ForwardU s t (busFrontU l counts input) (stockBusFront lc digest)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights.length = 2 ^ busBits ∧
        r.1.point.length = counts.stacking.depth.high)
      (fun w r v => r.1.classValues w (busDepth lc) = v ∧
        (r.1.point.map (eval w)).drop (busDepth lc) = List.replicate (counts.stacking.depth.high - busDepth lc) 0 ∧
        r.2.map (eval w) = (r.1.point.map (eval w)).take lc.logMemory ++
          List.replicate (r.2.length - lc.logMemory) 0) := by
  obtain ⟨pos, memoryLe, bytecodeLe⟩ := busDepth_bounds lc
  have entry : counts.stacking.depth.entries ≠ [] :=
    List.ne_nil_of_length_pos (by have := (classes _ fun _ _ => rfl).1.2.1; omega)
  rw [stockBusFront_tail]
  unfold busFrontU
  refine ((challengeList_forward s t _).toU (KeepsUnits.samples _)).bind
    fun slotPoint u₁ b₁ sp' p₁ ⟨hsp, nsp⟩ nsps => ?_
  refine ForwardU.liftThen (fun w ws => ws.map (eval w) = LeanVM.Protocol.Verifier.eqKernel (slotPoint.map (eval w)))
    (ForwardU.liftChecked _ () (fun h => (eqKernel_replay h slotPoint hsp).withResult ⟨fun run => eqKernel_size _ run⟩)
      (fun h => Checked.ofReplay (eqKernel_replay h slotPoint hsp) fun w base => eqKernel_reads w base slotPoint)
      fun _ _ _ h => h) fun ws u₂ b₂ p₂ ⟨hw, nw⟩ kernel => ?_
  have wsLength : ws.length = 2 ^ busBits := by rw [nw, nsp]
  refine ((sample_forward b₂ u₂).toU KeepsUnits.sample).bind fun beta u₃ b₃ beta' p₃ hb nbeta => ?_
  have p₁₃ := (p₁.trans p₂).trans p₃
  refine ForwardU.liftThen (fun w slots => ∀ k ≤ counts.stacking.depth.high - counts.stacking.depth.low,
      counts.stacking.depth.entries.map (eval w) =
        indicator (counts.stacking.depth.high - counts.stacking.depth.low + 1) k →
      SlotsAt w slots (counts.stacking.depth.low + k))
    (ForwardU.liftChecked _ () (fun h => gkrSlots_replay h _ (fun x hx => valBound_grow (depthBound x hx) p₁₃.size)
      entry) (fun h => gkrSlots_checked h _ fun x hx => valBound_grow (depthBound x hx) p₁₃.size) fun _ _ _ h => h)
    fun slots u₄ b₄ p₄ ⟨depth, shape, he, ha⟩ readSlots => ?_
  have p₁₄ := p₁₃.trans p₄
  have oneHot := (classes _ (p₁₄.agrees _ fun _ _ => rfl)).1
  refine (verifyGkrGrandProductsU_forward b₄ u₄ (p₁₄.reads.trans reads) he ha (by rw [depth]; exact shape) pos
    (depth ▸ oneHot.high) (slots_of_oneHot oneHot (readSlots _ fun _ _ => rfl))).bind
      fun r u₅ b₅ z p₅ ⟨hc, hp, htr, plen, _⟩ gkrValues => ?_
  obtain ⟨count, point, trees⟩ := r
  obtain ⟨count', pt', trees'⟩ := z
  have p₁₅ := p₁₄.trans p₅
  have p₃₅ := p₄.trans p₅
  have p₂₅ := p₃.trans p₃₅
  refine (busFrontTail_forward u₅ l lc counts slotPoint ws beta count point trees sp' beta' count' pt' trees'
    (listBound_grow hsp (p₂.trans p₂₅).size) (listBound_grow hw p₂₅.size) (valBound_grow hb p₃₅.size) hc hp htr
    (fun x hx => valBound_grow (memoryBound x hx) p₁₅.size) bytecode pos memoryLe bytecodeLe
    (plen ▸ depth ▸ oneHot.high) (fun w hw => (classes w (p₁₅.agrees w hw)).2) (fun w hw => ?_)
    (fun w hw => by rw [plen]; exact (gkrValues w hw).2) input digest (fun k h => Nat.lt_of_lt_of_le (hi k h) p₁₅.size)
    fun w hw => named w (p₁₅.agrees w hw)).imp (fun r b v ⟨_, _, _, hpt⟩ hr w hw => ?_) |>.mono
      fun r b ⟨bound, hm, hws, hpt⟩ => ⟨bound, hm, hws ▸ wsLength, hpt ▸ plen.trans depth⟩
  · obtain ⟨gkrEq, -⟩ := gkrValues w hw
    simp only [Prod.mk.injEq] at gkrEq
    have spEq := nsps w ((p₂.trans p₂₅).agrees w hw)
    exact ⟨spEq, by rw [kernel w (p₂₅.agrees w hw), spEq], nbeta w (p₃₅.agrees w hw), gkrEq.1, gkrEq.2.1,
      gkrEq.2.2⟩
  · obtain ⟨vals, zeros, masked⟩ := hr w hw
    rw [hpt]
    exact ⟨vals, by rw [zeros, plen, depth], masked⟩

end VerifierCircuit.Proof
