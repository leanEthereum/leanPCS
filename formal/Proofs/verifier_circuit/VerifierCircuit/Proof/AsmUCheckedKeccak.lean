module

public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.KeccakUFamilies
public import VerifierCircuit.Proof.AsmUPublic
public import VerifierCircuit.Proof.FinishUReadyRuns
public import VerifierCircuit.Proof.KeccakUWalk

/-! # The extract direction of the Keccak reduction and the ring switch of the walk of a range

The second part of the walk after the out-of-domain sample: the claims on the Keccak output and input words, the
Keccak reduction at the height one-hot of the table, and the ring switch. At a satisfying assignment that reads a
class of the range, it runs as the stock Keccak phase and ring switch of the stock layout of the class.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak qkeccakSlotBits)

/-- The Keccak reduction and the ring switch of the walk of a range, word for word as `Universal.walk` has them. -/
def keccakRingU (l : Layout) (counts : Universal.Counts) (ev : List TableEvaluations) : Walk (Val × Weight) := do
  let (point, vs) := ev[opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop LeanVM.Protocol.Verifier.keccakOut).take
                                            LeanVM.Protocol.Verifier.keccakOutputWords)
    ((vs.drop LeanVM.Protocol.Verifier.keccakInw).take LeanVM.Protocol.Verifier.keccakInputWords)
  let some height := counts.heights[opKeccak]? | failure
  let (kpt, slices) ← Universal.KeccakGkr.verifyKeccak height l.tableLogHeights[opKeccak]! point out ov ins iv
  Universal.ringSwitch kpt slices height

/-- The Keccak claims on the output and input words and the Keccak reduction at the height `n = k + d`. Under an
assignment whose one-hot reads `k` and whose instance is `xs` followed by `d` zeros, they run the stock claims and the
stock reduction at `k`. -/
private theorem keccakU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (height : OneHot) (k d n : Nat) (sum : k + d = n) (pt outWords inWords : List Val)
    (xs : List E) (hp : ListBound pt s) (ho : ListBound outWords s) (hi : ListBound inWords s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (no : outWords.length = LeanVM.Protocol.Verifier.keccakOutputWords) (ni : inWords.length =
                                                                          LeanVM.Protocol.Verifier.keccakInputWords) :
    CheckedAtU w s t
      (keccakClaims outWords inWords >>= fun q => Universal.KeccakGkr.verifyKeccak height n pt q.1.1 q.1.2 q.2.1 q.2.2)
      (LeanVM.Protocol.Verifier.keccakClaims (outWords.map (eval w)) (inWords.map (eval w)) >>= fun q =>
        LeanVM.Protocol.Verifier.verifyKeccak k xs q.1 q.2)
      (fun r => (removeZeros k d (r.1.map (eval w)), r.2.map (eval w))) (SliceBound n)
      (OneHotAt w height k ∧ pt.map (eval w) = xs ++ List.replicate d 0) (fun r => ZerosAt k d (r.1.map (eval w))) := by
  subst sum
  have keeps : KeepsUnits (keccakClaims outWords inWords) := by
    unfold keccakClaims
    exact (KeepsUnits.samples _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _
  refine ((keccakWords_checked hs ht outWords inWords ho hi no ni).atU keeps w base _).plainBind ?_
  rintro ⟨⟨out, ov⟩, ins, iv⟩ u b hb sb hu ⟨bout, bov, bins, biv, -, nins⟩
  exact verifyKeccakU_at switchedExtract hb hu w base height k d pt out ov ins iv xs (listBound_grow hp sb) bout bov
    bins biv (fun x hx => valBound_grow (hh x hx) sb) entries four nins

/-- Each run of the stock ring switch returns the ring weight at its point for some coefficients. -/
private theorem ringSwitch_weight {w : Word → UInt64} {t u : Transcript} {p cs : List E} {b : E × (List E → E)}
    (h : FrontRun w t u (LeanVM.Protocol.Verifier.ringSwitch p cs) b) :
    ∃ coefficients, b.2 = fun x => LeanVM.Protocol.Verifier.ringWeight p x coefficients := by
  obtain ⟨_, _, -, run⟩ := h
  have run := run [] [] {}
  unfold LeanVM.Protocol.Verifier.ringSwitch at run
  rw [stockRun_bind] at run
  obtain ⟨⟨_, _⟩, -, last⟩ := Option.bind_eq_some_iff.mp run
  injection last with last
  injection last with last
  subst last
  exact ⟨_, rfl⟩

/-- The bounds of a run of `keccakRingU`, and at a satisfying assignment that reads the class `c` of the range, the
stock Keccak phase and ring switch of the stock layout `withRows lc ns`, with a ring weight that reads at points of
at most the top of the stack one-hot. -/
theorem keccakRingU_stock {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    {r : Universal.Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {counts : Universal.Counts} {ev : List TableEvaluations} (hc : CountsBound counts s) (he : RowsBound ev s)
    (widths : ev.map (·.2.length) = LeanVM.Protocol.Verifier.tableWidths)
    (keccak : ∃ o, counts.heights[opKeccak]? = some o ∧ o.high = l.tableLogHeights[opKeccak]! ∧ 0 < o.entries.length)
    (keccakFits : ∀ o ∈ counts.heights[opKeccak]?, o.high + qkeccakSlotBits ≤ counts.stacking.stack.high)
    {ring : Val × Weight} (run : ((keccakRingU l counts ev).run t).run s = some ((ring, u), b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ ValBound ring.1 b ∧ BasisChecked ring.2 b ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧
        ∀ (c : Shape) (lc : Layout) (ns : List Nat),
          r.has c = true → c.layout code = some lc → ns.length = tables.length → rowHeights ns = c.tableLogHeights →
          CountsRead w counts c lc → PaddedRows w counts.heights c.tableLogHeights ev →
          ∃ (stockRing : E × (List E → E)) (length : Nat),
            RingReadsFrom w length ring stockRing ∧ length ≤ counts.stacking.stack.high ∧
            (∀ x, stockRing.2 (x.take ((withRows lc ns).placement LeanVM.Protocol.Verifier.qkeccak).variableCount) =
              stockRing.2 x) ∧
            FrontRunU w t u (do
                let (o, slices) ← LeanVM.Protocol.Verifier.keccakPhase (withRows lc ns) (rowsAt w c.tableLogHeights ev)
                LeanVM.Protocol.Verifier.ringSwitch o slices) stockRing := by
  obtain ⟨o, ho, top, entries⟩ := keccak
  have four : 4 ≤ l.tableLogHeights[opKeccak]! := (keccakRunsU_of_layout hr).four
  generalize hn : l.tableLogHeights[opKeccak]! = n at four top
  have hh : ∀ x ∈ o.entries, ValBound x s := hc.2.1 o (List.mem_of_getElem? ho)
  -- The row of the Keccak table, its bounds and its output and input words.
  have hlen : opKeccak < ev.length := by
    have := congrArg List.length widths
    simp only [List.length_map] at this
    rw [this]; decide +kernel
  obtain ⟨⟨pt, vs⟩, hget⟩ : ∃ x, ev[opKeccak]? = some x := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hrow : ev[opKeccak]! = (pt, vs) := by
    rw [getElem!_pos ev opKeccak hlen]
    exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans hget)
  have bound := he _ (List.mem_of_getElem? hget)
  have width : LeanVM.Protocol.Verifier.tableWidths[opKeccak]? = some vs.length := by
    simp only [← widths, List.getElem?_map, hget, Option.map_some]
  have fits : ∀ x ∈ LeanVM.Protocol.Verifier.tableWidths[opKeccak]?, LeanVM.Protocol.Verifier.keccakOut +
      LeanVM.Protocol.Verifier.keccakOutputWords ≤ x ∧ LeanVM.Protocol.Verifier.keccakInw +
          LeanVM.Protocol.Verifier.keccakInputWords ≤ x := by decide +kernel
  obtain ⟨wo, wi⟩ := fits _ width
  let outWords := (vs.drop LeanVM.Protocol.Verifier.keccakOut).take LeanVM.Protocol.Verifier.keccakOutputWords
  let inWords := (vs.drop LeanVM.Protocol.Verifier.keccakInw).take LeanVM.Protocol.Verifier.keccakInputWords
  have no : outWords.length = LeanVM.Protocol.Verifier.keccakOutputWords := by simp [outWords]; omega
  have ni : inWords.length = LeanVM.Protocol.Verifier.keccakInputWords := by simp [inWords]; omega
  have hout : ListBound outWords s := fun x hx => bound.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hin : ListBound inWords s := fun x hx => bound.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have kat := fun (w : Word → UInt64) (base : BaseWords w) (k d : Nat) (sum : k + d = n) (xs : List E)
      (four : 4 ≤ k) =>
    keccakU_at hs ht w base o k d n sum pt outWords inWords xs bound.1 hout hin hh entries four no ni
  -- The runs of the Keccak part and of the ring switch, and their bounds.
  have split : keccakRingU l counts ev = (keccakClaims outWords inWords >>= fun q =>
      Universal.KeccakGkr.verifyKeccak o n pt q.1.1 q.1.2 q.2.1 q.2.2) >>= fun r => Universal.ringSwitch r.1 r.2 o := by
    simp only [keccakRingU, hrow, ho, hn, bind_assoc]
    rfl
  rw [split] at run
  obtain ⟨kr, u₂, b₂, keccakRun, ringRun⟩ := splitRecordedWalk _ _ run
  have base₀ : BaseWords (fun j : Word => j.toUInt64) := ⟨rfl, rfl⟩
  obtain ⟨hb₂, sb₂, hu₂, slice, -⟩ := (kat _ base₀ n 0 rfl [] four).check keccakRun
  obtain ⟨⟨ring', u'⟩, b', ringEq, hb, ext, hu, hv, hbasis, -⟩ :=
    ringSwitchU_basis_stage hb₂ hu₂ kr.1 kr.2 o slice.1 slice.2.1 (fun e he => valBound_grow (hh e he) sb₂)
  have same := ringEq.symm.trans ringRun
  cases same
  refine ⟨hb, sb₂.trans ext.size, hu, hv, hbasis, fun w base holds => ?_⟩
  have ringKeeps : KeepsUnits (Universal.ringSwitch kr.1 kr.2 o) := by
    unfold Universal.ringSwitch
    exact (KeepsUnits.samples _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _
  have ringRaw : WalkRaw w (Universal.ringSwitch kr.1 kr.2 o) := by
    rw [ringSwitchU_eq]
    exact WalkRaw.bind (fun t => (ringSwitch_stock w base _ _ t).raw) fun _ => WalkRaw.ret _ _
  have holds₂ : Holds w b₂ := ⟨((ringRaw u₂).read ringRun holds.1).1, (ext.copies w).mp holds.2⟩
  refine ⟨(((kat w base n 0 rfl [] four).check keccakRun).2.2.2.2 holds₂).1, ?_⟩
  intro c lc ns has fixed len classes read padded
  -- The class height `k` of the Keccak table and the instance of the class with zeros past it.
  obtain ⟨k, hk, reads⟩ := forall₂_getElem? read.2.1 ho
  have onehot : OneHotAt w o k := ⟨reads.1, by have := reads.2.1; omega, reads.2.2⟩
  have kle : k ≤ n := top ▸ onehot.high
  have fourK : 4 ≤ k := by
    obtain ⟨f, hf, fk, -⟩ := forall₂_getElem? (fixed_rows_valid fixed).2.2.1 hk
    have floor : LeanVM.Protocol.Verifier.tableLogFloors[opKeccak]? = some 9 := rfl
    rw [floor] at hf
    cases hf
    omega
  obtain ⟨y, hz, -, pzeros⟩ := forall₂_getElem? padded hget
  obtain ⟨hy₁, hy₂⟩ := List.getElem?_zip_eq_some.mp hz
  have tail : (pt.drop k).map (eval w) = List.replicate (n - k) 0 := by
    rw [← top, Option.some.inj (ho.symm.trans hy₁), Option.some.inj (hk.symm.trans hy₂)]
    exact pzeros
  have pre : OneHotAt w o k ∧ pt.map (eval w) = (pt.map (eval w)).take k ++ List.replicate (n - k) 0 := by
    refine ⟨onehot, ?_⟩
    rw [← tail, List.map_drop, List.take_append_drop]
  obtain ⟨zeros, frontK⟩ :=
    (((kat w base k (n - k) (Nat.add_sub_cancel' kle) _ fourK).check keccakRun).2.2.2.2 holds₂).2 pre
  -- The ring switch at the Keccak point without its zeros.
  let p := removeZeros k (n - k) (kr.1.map (eval w))
  have plength : p.length = k + qkeccakSlotBits := by
    have := zeros.1
    simp only [p, removeZeros, List.length_append, List.length_take, List.length_drop, List.length_map,
      slice.2.2.1] at this ⊢
    omega
  have point : kr.1.map (eval w) = insertZeros k (o.high - k) p := by
    rw [top]; exact (insertZeros_removeZeros _ _ _ zeros).symm
  obtain ⟨-, stockRing, frontR, ringReads⟩ :=
    (ringSwitchU_stock w base kr.1 kr.2 o p k onehot point (by omega) u₂).read ringRun holds.1
  obtain ⟨coefficients, weight⟩ := ringSwitch_weight frontR
  have count : ((withRows lc ns).placement LeanVM.Protocol.Verifier.qkeccak).variableCount = p.length := by
    have hk5 : c.tableLogHeights[5]? = some k := hk
    change (lc.placement LeanVM.Protocol.Verifier.qkeccak).variableCount = _
    rw [plength, (fixed_ring fixed).1, (fixed_facts fixed).2.1, List.getD_eq_getElem?_getD, hk5]
    rfl
  have phase : LeanVM.Protocol.Verifier.keccakPhase (withRows lc ns) (rowsAt w c.tableLogHeights ev) =
      LeanVM.Protocol.Verifier.keccakClaims (outWords.map (eval w)) (inWords.map (eval w)) >>= fun q =>
                                                                                                    LeanVM.Protocol.Verifier.verifyKeccak k ((pt.map (eval w)).take k) q.1 q.2 := by
    have pick : (rowsAt w c.tableLogHeights ev).getD opKeccak ([], []) =
        ((pt.map (eval w)).take k, vs.map (eval w)) := by
      simp [rowsAt, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hget, hk]
    have height : (withRows lc ns).tableLogHeights.getD opKeccak 0 = k := by
      change lc.tableLogHeights.getD opKeccak 0 = k
      simp [(fixed_facts fixed).2.1, List.getD_eq_getElem?_getD, hk]
    have winO : outWords.map (eval w) = (List.range LeanVM.Protocol.Verifier.keccakOutputWords).map fun j => (vs.map
                                                                                                               (eval
                                                                                                                   w)).getD (LeanVM.Protocol.Verifier.keccakOut + j) 0 := by
      rw [← columnWindow _ _ _ (by simpa using wo)]; simp [outWords]
    have winI : inWords.map (eval w) = (List.range LeanVM.Protocol.Verifier.keccakInputWords).map fun j => (vs.map
                                                                                                             (eval
                                                                                                                 w)).getD (LeanVM.Protocol.Verifier.keccakInw + j) 0 := by
      rw [← columnWindow _ _ _ (by simpa using wi)]; simp [inWords]
    simp only [LeanVM.Protocol.Verifier.keccakPhase, pick, height, ← winO, ← winI]
  refine ⟨stockRing, kr.1.length, ringReads, ?_, fun x => ?_, ?_⟩
  · have := keccakFits o ho
    rw [slice.2.2.1]; omega
  · simp only [weight, count, ringWeight_take]
  · rw [phase]
    exact frontK.bind (frontR.toU (ringKeeps.run ringRun).1)

end VerifierCircuit.Proof
