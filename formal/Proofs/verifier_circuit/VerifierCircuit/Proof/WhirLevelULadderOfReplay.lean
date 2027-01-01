module

public import VerifierCircuit.Proof.WhirLevelULadderOf
public import VerifierCircuit.Proof.WhirLevelULadderReplay
public import VerifierCircuit.Proof.SizesUAnnouncedReplay

/-! # The recording of the ladder of the counts

Where each stack log and rate of the one-hots has a stock ladder, the recording of `ladderOf` succeeds for any hints,
keeps the cells of the builder and bounds the ladder (`ladderOf_replay`). From an honest builder it is honest and reads
as the stock ladder of the class, which proves the hypothesis `LadderReplay` of the size gadget
(`ladderOf_ladderReplay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

theorem ladderOf_replay {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot} (hst : OneHotBound stack s)
    (hra : OneHotBound rate s) (hla : OneHotBound lanes s) (hne : stack.entries ≠ [] ∧ rate.entries ≠ [])
    (stock : ∀ k, stack.low ≤ k → k ≤ stack.high → ∀ r, rate.low ≤ r → r ≤ rate.high →
      (LeanVM.Parameters.Whir.ladder k r).isSome) :
    Replay s (ladderOf stack rate lanes) LadderOfBound := by
  have run : Replay s (ladderOf stack rate lanes) (fun _ _ => True) := by
    have es : stack.high + 1 - stack.low = stack.entries.length := by
      unfold OneHot.high; have := List.length_pos_of_ne_nil hne.1; omega
    have er : rate.high + 1 - rate.low = rate.entries.length := by
      unfold OneHot.high; have := List.length_pos_of_ne_nil hne.2; omega
    unfold ladderOf
    refine (Replay.mapM₂ _ hs (P := fun k row _ => List.Forall₂ (fun r (c : Config) =>
        c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels) (List.range' rate.low rate.entries.length) row)
      (fun h _ => h) fun k hk t ht _ => ?_).bind fun configs t ht e grid => ?_
    · rw [er]
      refine Replay.mapM₂ _ ht (P := fun r (c : Config) _ => c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some
                                                              c.levels)
        (fun h _ => h) fun r hr u hu _ => ?_
      obtain ⟨hk₁, hk₂⟩ := List.mem_range'_1.mp hk
      obtain ⟨hr₁, hr₂⟩ := List.mem_range'_1.mp hr
      obtain ⟨levels, hl⟩ := Option.isSome_iff_exists.mp (stock k hk₁ (by omega) r hr₁
        (by unfold OneHot.high at *; omega))
      exact Replay.option hl (Replay.pure hu ⟨rfl, hl⟩)
    · rw [es] at grid
      exact Ladder.new_replay ht (hst.grow e.size) (hra.grow e.size) grid hne
  obtain ⟨x, t, r, ht, e, -⟩ := run
  exact ⟨x, t, r, ht, e, ((ladderOf_checked hs hst hra hla).check r).2.2.1⟩

/-- The ladder of the counts has an honest run that reads as the stock ladder of the class. -/
theorem ladderOf_ladderReplay : LadderReplay LadderOfBound LadderOfReads := by
  refine ⟨@fun s hs h stack rate lanes hst hra hla k ρ _ hk hρ _ stock => ?_⟩
  have a := hk (fun i => s.values[i]!) fun _ _ => rfl
  have b := hρ (fun i => s.values[i]!) fun _ _ => rfl
  have hne : stack.entries ≠ [] ∧ rate.entries ≠ [] :=
    ⟨List.ne_nil_of_length_pos (by have := a.1; have := a.2.1; omega),
      List.ne_nil_of_length_pos (by have := b.1; have := b.2.1; omega)⟩
  exact ((HonestBuild.ofReplay h (ladderOf_replay hs hst hra hla hne stock)).extract
    (ladderOf_checked hs hst hra hla)).imp fun _ _ ⟨bound, _, reads⟩ => ⟨bound, reads⟩

end VerifierCircuit.Proof
