module

public import VerifierCircuit.Proof.WhirLevelU
import VerifierCircuit.Proof.WhirQueriesUAt
import VerifierCircuit.Proof.WhirLevelUKeptOpen

/-! # The query slots of a level of the ladder at a class of the range

The facts of the ladder (`LadderShape`) give the shape of the queries of each class of the range at each level that
the class has (`QueriesShape`). So the query slots of a level read as the stock positions of each such class, and they
read no proof word for a class that does not have the level (`queries_keptU`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)

private theorem sampleCount_le {depth : Nat} (hw : 0 < 192 / depth) (count : Nat) :
    sampleCount depth count ≤ count := by
  rcases count with _ | count
  · rw [sampleCount_zero depth hw]
  · unfold sampleCount
    refine Nat.div_le_of_le_mul ?_
    have := Nat.le_mul_of_pos_left count hw
    rw [Nat.mul_succ]
    omega

/-- The two forms of the stock positions after the first sample agree where a sample holds a window. -/
theorem sampleQueriesFrom_eq {height : Nat} (hw : 0 < 192 / height) (count : Nat) (first : E) :
    sampleQueriesFrom height count first = sampleQueriesAfter height count first := by
  have sub : sampleCount height (count - min (192 / height) count) = sampleCount height count - 1 := by
    rcases Nat.eq_zero_or_pos count with rfl | pos
    · simp [sampleCount_zero height hw]
    · have := sampleCount_sub hw pos
      omega
  have le : sampleCount height (count - min (192 / height) count) ≤ count - 1 := by
    have := sampleCount_le hw count
    omega
  rw [sampleQueriesFrom, sampleQueriesAux_closed hw _ _ le, sampleQueriesAfter, sub, program_bind_assoc]
  congr 1
  funext rest
  show VerifierProgram.ret _ = VerifierProgram.ret _
  rw [List.map_cons, stockIndices_cons hw]

/-- The query slots of level `k` of a ladder. Where the selectors of the level read as a class `c` of the range, the
slots read the stock positions of `c` after the first sample `first` if `c` has the level, and the slots past the
count of `c` read as slot 0. If `c` does not have the level, the slots read no proof word. -/
theorem queries_keptU {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {ladder : Ladder}
    (shape : LadderShape ladder) {k : Nat} {slot : Level} (hslot : ladder.levels[k]? = some slot) {first : Val}
    (hfirst : ValBound first s) (hbound : SlotBound slot s) :
    Checked s ((Universal.Whir.queries first slot).run t)
      (fun r b => Ready r.2 b ∧ ListBound r.1 b ∧ r.1.length = slot.queries.length)
      (fun w r => ∀ c ∈ ladder.configs.flatten, LevelReads w c k slot →
        (c.folds.length ≤ k → FrontRunU w t r.2 (Pure.pure ()) ()) ∧
        (k < c.folds.length → ∃ xs, FrontRunU w t r.2 (sampleQueriesFrom (classHeight c k) c.queries[k]! (eval w first))
          xs ∧ xs.length = c.queries[k]! ∧ (∀ x ∈ xs, x < 2 ^ classHeight c k) ∧
          r.1.map (eval w) = (xs ++ List.replicate (slot.queries.length - c.queries[k]!) xs[0]!).map eOfNat)) := by
  have hmem : slot ∈ ladder.levels := List.mem_of_getElem? hslot
  have hq : 0 < slot.queries.length := List.length_pos_iff.mpr (shape.slots slot hmem).1
  obtain ⟨-, -, -, hheight, hsamples, hqueries, -, -⟩ := hbound
  have hlevel : QueriesBound slot s := ⟨hheight, hsamples, hqueries⟩
  have off := fun w (base : BaseWords w) => queriesU_at_off hs ht base hfirst hlevel hq ()
  have base₀ : BaseWords (fun x : Word => if x = 1 then 1 else 0) := ⟨by simp, by simp⟩
  constructor
  intro ⟨positions, u⟩ b run
  obtain ⟨hb, sb, hu, ⟨hposb, hposl⟩, -⟩ := (off _ base₀).check run
  refine ⟨hb, sb, ⟨hu, hposb, hposl⟩, fun w base holds => ?_⟩
  obtain ⟨holdsS, offLaw⟩ := ((off w base).check run).2.2.2.2 holds
  refine ⟨holdsS, fun c hc hl => ⟨fun hkL => ?_, fun hkL => ?_⟩⟩
  · have zero : ∀ sel ∈ slot.samples, eval w sel = 0 := by
      have e := hl.samples
      simp only [show ¬ k < c.folds.length by omega, ↓reduceIte] at e
      intro sel hsel
      have m := List.mem_map_of_mem (f := eval w) hsel
      rw [e] at m
      obtain ⟨j, -, hj⟩ := List.mem_map.mp m
      simpa using hj.symm
    exact (offLaw zero).2
  have hcsum := config_sum_le shape hc
  obtain ⟨q₁, q₂, q₃, q₄, q₅, -, -⟩ := shape.levels k slot hslot c hc hkL
  have hkl : k < c.levels.length := by simpa [Config.folds] using hkL
  have hpos : 0 < c.queries[k]! := by
    obtain ⟨r, -, hlad⟩ := shape.stock c hc
    have := (ladder_levels hlad).2 _ (List.getElem_mem hkl)
    simpa [Config.queries, List.getElem!_eq_getElem?_getD, hkl] using this
  have hmu : 2 ≤ classMu c k := by
    have := congrArg List.sum (List.take_append_drop (k + 1) c.folds)
    rw [List.sum_append] at this
    unfold classMu
    omega
  have hdeep : classHeight c k ≤ 64 := by
    have := shape.heights slot hmem
    omega
  have hheight0 : 0 < classHeight c k := by
    unfold classHeight
    omega
  have queriesShape : QueriesShape slot (classHeight c k) c.queries[k]! :=
    ⟨hpos, ⟨hheight0, hdeep⟩, q₅, q₂, q₁⟩
  have read : QueriesRead w slot (classHeight c k) (sampleCount (classHeight c k) c.queries[k]!) c.queries[k]! := by
    refine ⟨hl.height hkL, ?_, ?_⟩
    · rw [hl.samples]
      simp [ones, hkL]
    · rw [hl.queries]
      simp [ones, hkL]
  obtain ⟨-, onLaw⟩ := ((queriesU_at hs ht base hfirst hlevel queriesShape).check run).2.2.2.2 holds
  obtain ⟨⟨hposEq, hlt⟩, front⟩ := onLaw read
  have hw : 0 < 192 / classHeight c k := Nat.div_pos (by omega) hheight0
  have hlen : (readIndices w c.queries[k]! positions).length = c.queries[k]! := by
    rw [readIndices, List.length_map, List.length_take, hposl]
    omega
  refine ⟨readIndices w c.queries[k]! positions, sampleQueriesFrom_eq hw _ _ ▸ front, hlen, hlt, ?_⟩
  rw [hposEq, slotIndices, hlen]
  congr 3
  cases readIndices w c.queries[k]! positions <;> rfl

end VerifierCircuit.Proof
