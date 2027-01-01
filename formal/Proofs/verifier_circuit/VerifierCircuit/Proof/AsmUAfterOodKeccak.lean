module

public import VerifierCircuit.Proof.KeccakUForward
public import VerifierCircuit.Proof.KeccakForwardPhase
public import VerifierCircuit.Proof.RingSwitchUWeightReplay
public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.BusGkrUForwardLayer

/-! # The honest Keccak reduction and ring switch of the walk of a range

Where the hints read the height of the `KECCAK` table as the height `k` of the class and its rows as the stock rows of
the class, the Keccak claims, the Keccak reduction at the height one-hot and the ring switch of the walk of a range
replay the stock Keccak phase and ring switch of the class (`keccakRingU_forwardOn`). The point of the table has the
`d` coordinates past `k` zero, so the reduction runs at `k + d` with the stock point followed by `d` zeros.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak keccakOutputWords keccakInputWords keccakInw keccakOut)

/-- The claims on the Keccak words keep the units. -/
theorem KeepsUnits.keccakClaims (out ins : List Val) : KeepsUnits (Spec.VerifierCircuit.keccakClaims out ins) := by
  unfold Spec.VerifierCircuit.keccakClaims
  exact KeepsUnits.sample.bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

/-- The ring switch of a range keeps the units. -/
theorem KeepsUnits.ringSwitchU (pt xs : List Val) (height : OneHot) :
    KeepsUnits (Universal.ringSwitch pt xs height) := by
  unfold Universal.ringSwitch
  exact (KeepsUnits.samples _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    KeepsUnits.pure _

private theorem ForwardOnU.ofReady {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop}
    (h : Ready t s → ForwardOnU s t f p B R) : ForwardOnU s t f p B R :=
  ⟨fun run _ _ _ sync stock => (h sync.ready).replay run sync stock⟩

/-- Where the hints read the height one-hots as the heights of the class and the rows `ev` of the walk as the stock rows
`z` of the class, the Keccak claims, the Keccak reduction and the ring switch of the walk of a range (the text of
`keccakRingU`) replay the stock Keccak phase and ring switch of the class. -/
theorem keccakRingU_forwardOn {s : Builder} (t : Transcript) (l lc : Layout) (counts : Universal.Counts)
    (ev : List TableEvaluations) (z : StockRows) (o : OneHot) (ho : counts.heights[opKeccak]? = some o)
    (top : o.high = l.tableLogHeights[opKeccak]!) (entries : 0 < o.entries.length)
    (bound : ∀ x ∈ o.entries, ValBound x s) (four : 4 ≤ lc.tableLogHeights[opKeccak]!) (he : RowsBound ev s)
    (widths : ev.map (·.2.length) = LeanVM.Protocol.Verifier.tableWidths)
    (named : ∀ w, Agrees w s → List.Forall₂ (OneHotAt w) counts.heights lc.tableLogHeights ∧
      rowsAt w lc.tableLogHeights ev = z ∧ PaddedRows w counts.heights lc.tableLogHeights ev) :
    ForwardOnU s t (do
        let (point, vs) := ev[opKeccak]!
        let ((out, ov), ins, iv) ← keccakClaims ((vs.drop keccakOut).take keccakOutputWords)
          ((vs.drop keccakInw).take keccakInputWords)
        let some height := counts.heights[opKeccak]? | failure
        let (kpt, slices) ← Universal.KeccakGkr.verifyKeccak height l.tableLogHeights[opKeccak]! point out ov ins iv
        Universal.ringSwitch kpt slices height)
      (do let (o, slices) ← LeanVM.Protocol.Verifier.keccakPhase lc z; LeanVM.Protocol.Verifier.ringSwitch o slices)
      (fun ring b => ValBound ring.1 b) (fun w ring y => eval w ring.1 = y.1) := by
  have j : opKeccak < tables.length := by decide
  have jr : opKeccak < ev.length := by
    have := congrArg List.length widths
    simp only [List.length_map, LeanVM.Protocol.Verifier.tableWidths] at this
    omega
  let k := lc.tableLogHeights[opKeccak]!
  let d := o.high - k
  let pt := ev[opKeccak].1
  let vs := ev[opKeccak].2
  have width : vs.length = tables[opKeccak].width := by
    have e := congrArg (·[opKeccak]?) widths
    simp only [List.getElem?_map, List.getElem?_eq_getElem jr, Option.map_some, LeanVM.Protocol.Verifier.tableWidths,
      List.getElem?_eq_getElem j, Option.some.injEq] at e
    exact e
  change vs.length = LeanVM.Protocol.Verifier.keccakColumns.length at width
  simp only [LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.laneNames, List.length_append,
              List.length_map,
    List.length_range] at width
  have wo : keccakOut + keccakOutputWords ≤ vs.length := by unfold keccakOut LeanVM.Protocol.Verifier.keccakIn; omega
  have wi : keccakInw + keccakInputWords ≤ vs.length := by unfold keccakInw keccakOut
                                                            LeanVM.Protocol.Verifier.keccakIn; omega
  have hl : opKeccak < lc.tableLogHeights.length := by
    have := (named (hints s) fun _ _ => rfl).2.2.length_eq
    simp only [List.length_zip] at this
    omega
  have hk : lc.tableLogHeights[opKeccak]? = some k := by
    show _ = some lc.tableLogHeights[opKeccak]!
    rw [List.getElem?_eq_getElem hl, getElem!_pos lc.tableLogHeights opKeccak hl]
  have onehot (w : Word → UInt64) (hw : Agrees w s) : OneHotAt w o k := by
    obtain ⟨_, hy, r⟩ := forall₂_getElem? (named w hw).1 ho
    cases hy.symm.trans hk
    exact r
  have kle : k ≤ o.high := by
    obtain ⟨lo, lt, -⟩ := onehot (hints s) fun _ _ => rfl
    unfold OneHot.high
    omega
  have padded (w : Word → UInt64) (hw : Agrees w s) :
      pt.length = o.high ∧ (pt.drop k).map (eval w) = List.replicate (o.high - k) 0 :=
    by
      obtain ⟨_, hy, r⟩ := forall₂_getElem? (named w hw).2.2 (List.getElem?_eq_getElem jr)
      cases hy.symm.trans (List.getElem?_zip_eq_some.mpr ⟨ho, hk⟩ : _ = some (o, k))
      exact r
  have ptLen : pt.length = o.high := (padded (hints s) fun _ _ => rfl).1
  have padAt (w : Word → UInt64) (hw : Agrees w s) : pt.map (eval w) = (pt.map (eval w)).take k ++ List.replicate d 0 :=
    by rw [show List.replicate d (0 : E) = (pt.map (eval w)).drop k by rw [← List.map_drop, (padded w hw).2],
      List.take_append_drop]
  have zAt (w : Word → UInt64) (hw : Agrees w s) :
      z.getD opKeccak ([], []) = ((pt.map (eval w)).take k, vs.map (eval w)) := by
    rw [← (named w hw).2.1]
    simp [rowsAt, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem jr, hk, pt, vs]
  have kEq : lc.tableLogHeights.getD opKeccak 0 = k := by simp [List.getD_eq_getElem?_getD, hk]
  have lEq : l.tableLogHeights[opKeccak]! = k + d := by omega
  have bn := he _ (List.getElem_mem jr)
  simp only [getElem!_pos ev opKeccak jr, ho, lEq]
  unfold LeanVM.Protocol.Verifier.keccakPhase
  rw [kEq]
  generalize hz : z.getD opKeccak ([], []) = zk at zAt
  obtain ⟨xs, values⟩ := zk
  have zRead (w : Word → UInt64) (hw : Agrees w s) := Prod.mk.inj (zAt w hw)
  have window (start n : Nat) (fit : start + n ≤ vs.length) (w : Word → UInt64) (hw : Agrees w s) :
      ((vs.drop start).take n).map (eval w) = (List.range n).map (fun j => values.getD (start + j) 0) := by
    rw [List.map_take, List.map_drop, (zRead w hw).2]
    exact columnWindow _ _ _ (by simpa using fit)
  simp only [program_bind_assoc]
  refine ((keccakClaims_forward t ((vs.drop keccakOut).take keccakOutputWords)
    ((vs.drop keccakInw).take keccakInputWords) _ _
    (fun x hx => bn.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun x hx => bn.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (by simp only [List.length_take, List.length_drop]; omega)
    (by simp only [List.length_take, List.length_drop]; omega)
    (window _ _ wo) (window _ _ wi)).toU (KeepsUnits.keccakClaims _ _)).onRecording.bindRun ?_
  rintro ⟨⟨out, ov⟩, ins, iv⟩ u b ⟨⟨out', ov'⟩, ins', iv'⟩ - pre ⟨bo, bov, bi, biv, nout, nins⟩ vals
  refine ForwardOnU.ofReady fun ready => ?_
  refine (verifyKeccakU_forward switchedHonest (s := b) u ready.2 o k d pt out ov ins iv xs out' ov' ins' iv'
    (listBound_grow bn.1 pre.size) bo bov bi biv (fun x hx => valBound_grow (bound x hx) pre.size) entries four
    (by omega) nout nins (by omega)
    (fun w hw => show pt.map (eval w) = _ by rw [padAt w (pre.agrees w hw), ← (zRead w (pre.agrees w hw)).1])
    (fun w hw => congrArg (·.1.1) (vals w hw)) (fun w hw => congrArg (·.1.2) (vals w hw))
    (fun w hw => congrArg (·.2.1) (vals w hw)) (fun w hw => congrArg (·.2.2) (vals w hw))
    (fun w hw => onehot w (pre.agrees w hw))).bindRun ?_
  rintro ⟨kpt, slices⟩ v e ⟨q, sl⟩ - pre' ⟨hk, hs, nk, -⟩ names
  have back := pre.trans pre'
  have qEq : removeZeros k d (kpt.map (eval (hints e))) = q := (Prod.mk.inj (names (hints e) fun _ _ => rfl).1).1
  have ring := ringSwitchU_weightForward (n := o.high) v kpt slices o q sl k hs
    (fun w hw => onehot w (back.agrees w hw))
    (fun w hw => by
      obtain ⟨eq, zeros⟩ := names w hw
      rw [← (Prod.mk.inj eq).1]
      exact (insertZeros_removeZeros k d _ zeros).symm)
    (fun w hw => (Prod.mk.inj (names w hw).1).2)
    (by rw [← qEq]; simp only [removeZeros, List.length_append, List.length_take, List.length_drop, List.length_map, nk]
        omega) hk
    (fun x hx => valBound_grow (bound x hx) back.size) (List.ne_nil_of_length_pos entries) (by rw [nk]; omega) le_rfl
  exact (((ring.toU (KeepsUnits.ringSwitchU kpt slices o)).imp fun _ _ _ _ reads w hw => (reads w hw).1).mono
    fun _ _ h => h.1).onRecording

end VerifierCircuit.Proof
