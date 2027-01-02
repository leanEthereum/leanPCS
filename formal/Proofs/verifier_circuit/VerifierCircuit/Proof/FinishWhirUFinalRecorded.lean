module

public import VerifierCircuit.Proof.FinishWhirUFinal
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.FinishWhirUResidualRecorded
public import VerifierCircuit.Proof.FinishWhirUWeightWalk
import VerifierCircuit.Proof.FinishWhirUProduct

/-! # The unit selectors of a complete recording keep compact addresses

At the range of a capacity the selector of the last final round is not the constant 0 (`readAnnouncedU_ladderPins`).
So at the end of each complete recording two gates read each cell of a unit selector, and their first output limbs reach
covered words or kept classes (`verifyWhirU_read`). Both gates are live, so the cell has at least three uses after
`live`, it is no two-use product output, and it keeps a compact address (`recordedU_unitCells`). The levels leave a
residual with cells of different first limbs (`recordedU_residualCells`), and the basis gives a new gate at fresh
points, so the weight of the terminal check is not the constant 0 (`recordedU_basisNew`, `terminalWeight_nonzero`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (FoldState Config)
open Security.Pi1 (Input)

/-- A word that two different gates of the recording read as an operand keeps a compact address, where the first
output limb of each gate reaches a kept class. It has at least three uses after `live`, so it is no two-use product. -/
private theorem Reaches.address_of_two_kept {b : Builder} (hb : ForestReady b) {g g' : Gate}
    (emitted : g ∈ b.circuit.gates) (emitted' : g' ∈ b.circuit.gates) (other : g ≠ g')
    (out : Reaches b (KeptClass b) g.d[0]) (out' : Reaches b (KeptClass b) g'.d[0]) {j : Word}
    (read : j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList)
    (read' : j ∈ g'.a.toList ∨ j ∈ g'.b.toList ∨ j ∈ g'.c.toList) (bound : j < b.parent.size) : Addressable b j := by
  have ready : AllocationForest b := hb.toFinishReady
  obtain ⟨i, hg⟩ := Array.mem_iff_getElem?.mp emitted
  obtain ⟨i', hg'⟩ := Array.mem_iff_getElem?.mp emitted'
  have ne : i ≠ i' := fun e => other (Option.some.inj (hg.symm.trans (e ▸ hg')))
  have slot : j ∈ gateSlots g := by simp only [gateSlots, List.mem_append]; tauto
  rcases ((Reaches.gate emitted out slot).liveRoot hb).address_or_product hb bound with address | product
  · exact address
  exfalso
  let rep := copyRepresentative b
  let c := copyCircuit b
  let p := pinFlags b
  let L := (live c p).toList
  let r := root b.parent j
  let map (x : Gate) : Gate := ⟨x.a.map rep, x.b.map rep, x.c.map rep, x.d.map rep⟩
  have copied (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) : c.gates.toList[n]? = some (map x) := by
    simp [c, copyCircuit, renumber, h, map, rep]
  have kept (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) (o : Reaches b (KeptClass b) x.d[0]) :
      c.gates.toList.count (map x) ≤ L.count (map x) := by
    have e : (map x).d[(0 : Fin 3)] = root b.parent x.d[0] := by simp [map, rep, copyRepresentative_root ready]
    exact live_count_of_needed c p (copied_slots_bounded ready) 0 (.inl rfl) (by rw [e]; exact o.liveRoot hb)
  have present (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) (o : Reaches b (KeptClass b) x.d[0]) :
      map x ∈ L :=
    List.count_pos_iff.mp ((List.count_pos_iff.mpr (List.mem_of_getElem? (copied n x h))).trans_le (kept n x h o))
  have same : rep j = r := root_parent ready.downward j bound
  have reads (x : Gate) (h : j ∈ x.a.toList ∨ j ∈ x.b.toList ∨ j ∈ x.c.toList) :
      r ∈ (map x).a.toList ∨ r ∈ (map x).b.toList ∨ r ∈ (map x).c.toList := by
    rw [← same]
    simp only [map, Vector.toList_map]
    rcases h with h | h | h
    · exact .inl (List.mem_map_of_mem h)
    · exact .inr (.inl (List.mem_map_of_mem h))
    · exact .inr (.inr (List.mem_map_of_mem h))
  have once (x : Gate) (h : r ∈ (map x).a.toList ∨ r ∈ (map x).b.toList ∨ r ∈ (map x).c.toList) :
      1 ≤ (gateSlots (map x)).count r :=
    List.count_pos_iff.mpr (by simp only [gateSlots, List.mem_append]; tauto)
  obtain ⟨two, d, defined, _, output⟩ := product
  have dL : d ∈ L := Array.mem_toList_iff.mpr defined
  have cd : 1 ≤ (gateSlots d).count r :=
    List.count_pos_iff.mpr (by simp only [gateSlots, List.mem_append]; exact .inr output)
  have cm := once g (reads g read)
  have cm' := once g' (reads g' read')
  have three : 3 ≤ (L.flatMap gateSlots).count r := by
    by_cases mm : map g = map g'
    · have copies : 2 ≤ L.count (map g) :=
        (count_two_of_getElem ne (copied i g hg) (mm ▸ copied i' g' hg')).trans (kept i g hg out)
      have e₁ := count_erase (present i g hg out) r
      have e₂ := count_erase (List.count_pos_iff.mp (by rw [List.count_erase_self]; omega) :
        map g ∈ L.erase (map g)) r
      by_cases dm : d = map g
      · subst dm; have := count_both (reads g read) output; omega
      · have e₃ := count_erase ((List.mem_erase_of_ne dm).mpr ((List.mem_erase_of_ne dm).mpr dL)) r
        omega
    · have e₁ := count_erase (present i g hg out) r
      have e₂ := count_erase ((List.mem_erase_of_ne (Ne.symm mm)).mpr (present i' g' hg' out')) r
      by_cases dm : d = map g
      · subst dm; have := count_both (reads g read) output; omega
      by_cases dm' : d = map g'
      · subst dm'; have := count_both (reads g' read') output; omega
      have e₃ := count_erase ((List.mem_erase_of_ne dm').mpr ((List.mem_erase_of_ne dm).mpr dL)) r
      omega
  have size : r < p.size := by
    rw [pinFlags_size, ← ready.allocated.size]; exact (root_le b.parent j).trans_lt bound
  have slots : (L.flatMap gateSlots).count r ≤ ({c with gates := live c p} : Circuit).slots.count r := by
    change _ ≤ ((L.flatMap gateSlots) ++ _ ++ _ ++ _).count r
    simp only [List.count_append]; omega
  have := uses_eq_count ({c with gates := live c p} : Circuit) size
  change (uses ({c with gates := live c p} : Circuit) p.size)[r]! = 2 at two
  omega

/-- Each cell of a unit selector of a complete recording of the range of a capacity is in range and has a compact
address (the field `unitAddresses` of `PendingRecords`). -/
theorem recordedU_unitCells : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ x ∈ o.transcript.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList,
      j < o.builder.parent.size ∧ Addressable o.builder j := by
  intro code cap r l hc hr i u f o front opening x hx c hc' j hj
  obtain ⟨ws, b, t, a, pub, seed, walk⟩ := frontU_parts front
  have forest : ForestReady b := (KeepsPorts.eq (inv := growthInvariant) (public_growth i) pub).forest initial_forest
  have calm := ((walkU_flushed 0 l r ws).run (seed_units forest.toFinishReady
    (fun _ _ loaded k => public_lane_uncached pub loaded k) seed) walk).1
  have seedReady : FinishReady a ∧ SpongeBound t.sponge a := recorded_seed_ready pub seed
  obtain ⟨alloc, readyA, inputs, -⟩ := initial_prefix pub seed rfl
  obtain ⟨readyF, -, spongeF, root, ladder, target, -⟩ :=
    (walkU_ready l r a t inputs (keccakRunsU_of_layout hr)).run seedReady.1 seedReady.2 walk
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨final, -⟩ := readAnnouncedU_ladderPins hr alloc readyA sizes ((readAnnouncedU_constantStack l r).run sizes)
  rw [← ladderEq] at final
  have read := verifyWhirU_read poolOpeningsUnits poolOpeningsReady (front_folds hr front)
    (walkU_basis_keeps (inv := unitsInvariant) walk) final (recordedU_residualCells hc hr front)
    (terminalWeight_nonzero (recordedU_basisNew hc hr front)) calm readyF spongeF target root ladder le_rfl opening
  have ready := recordedU_ready hr front opening
  have kept (w : Word) (h : CoveredWord o.builder w ∨ KeptClass o.builder w) :
      Reaches o.builder (KeptClass o.builder) w :=
    .here (h.elim (fun word => .inl ⟨(word.address ready).1, w, (word.address ready).1, word, rfl⟩) id)
  obtain ⟨g, hg, g', hg', lt, rd, rd', out, out'⟩ := read.1 x hx c hc' j hj
  have bound : j < o.builder.parent.size := ready.slots j (by
    have slot : j ∈ o.builder.circuit.gates.toList.flatMap gateSlots :=
      List.mem_flatMap.mpr ⟨g, Array.mem_toList_iff.mpr hg, by simp only [gateSlots, List.mem_append]; tauto⟩
    simp only [Circuit.slots, List.mem_append]
    exact .inl (.inl (.inl slot)))
  exact ⟨bound, Reaches.address_of_two_kept (recordedU_forest front opening) hg hg'
    (fun e => absurd (e ▸ lt) (Nat.lt_irrefl _)) (out.move (fun _ => id) kept) (out'.move (fun _ => id) kept) rd rd'
    bound⟩

end VerifierCircuit.Proof
