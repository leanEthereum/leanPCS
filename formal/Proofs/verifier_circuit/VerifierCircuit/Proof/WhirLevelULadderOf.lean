module

public import VerifierCircuit.Proof.WhirLevelULadderNew
public import VerifierCircuit.Proof.SizesUAnnounced

/-! # The ladder of the counts

`ladderOf` takes the configs of `Ladder.new` from the stock ladders of each stack log and rate of the one-hots. Its
recording keeps the facts of `LadderShape`, and a satisfying assignment reads the ladder as the stock ladder of the
stack log and the rate that the one-hots read (`ladderOf_checked`). This proves the hypothesis `LadderChecked` of the
size gadget (`ladderOf_ladderChecked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

/-- The ladder of the counts is bounded and keeps the facts of `LadderShape`. -/
def LadderOfBound (ladder : Ladder) (b : Builder) : Prop := LadderCells ladder b ∧ LadderShape ladder

/-- The ladder of the counts has the given one-hots, and at each stack log `k` and rate `r` that the one-hots read, it
reads as the stock ladder of `k` and `r`. -/
def LadderOfReads (w : Word → UInt64) (stack rate lanes : OneHot) (ladder : Ladder) : Prop :=
  ladder.stack = stack ∧ ladder.rate = rate ∧ ladder.lanes = lanes ∧
    ∀ k r, OneHotReads w stack k → OneHotReads w rate r → ∃ levels, LeanVM.Parameters.Whir.ladder k r = some levels ∧
      configAt ladder k r = some ⟨k, levels⟩ ∧ LadderReads w ladder ⟨k, levels⟩

/-- The configs of `ladderOf`: row `k - stack.low` holds the stock ladder at stack log `k` and each rate of the rate
one-hot. -/
private theorem configs_checked {s : Builder} (hs : Allocated s) (stack rate : OneHot) :
    Checked s ((List.range' stack.low (stack.high + 1 - stack.low)).mapM fun stackLog =>
        (List.range' rate.low (rate.high + 1 - rate.low)).mapM fun logInvRate => do
          return (⟨stackLog, ← liftM (LeanVM.Parameters.Whir.ladder stackLog logInvRate)⟩ : Config))
      (fun configs _ => List.Forall₂ (fun k row => List.Forall₂ (fun r (c : Config) =>
          c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels) (List.range' rate.low (rate.high + 1 -
                                                                                                  rate.low))
          row) (List.range' stack.low (stack.high + 1 - stack.low)) configs)
      (fun _ _ => True) := by
  refine (Checked.mapM₂ _ _ (fun _ _ _ => True) (fun _ _ _ _ h _ => h) _ hs fun k _ t ht _ =>
    (Checked.mapM₂ _ _ (fun _ _ _ => True) (fun _ _ _ _ h _ => h) _ ht fun r _ u hu _ =>
      Checked.seq (Checked.option hu _) fun levels v hv _ hl =>
        Checked.pure hv (B := fun (c : Config) _ => c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels)
          ⟨rfl, hl⟩ fun _ _ _ => trivial).imp (fun _ _ _ _ h => h) fun _ _ _ _ => trivial).imp
    (fun _ _ _ _ h => h) fun _ _ _ _ => trivial

theorem ladderOf_checked {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot} (hst : OneHotBound stack s)
    (hra : OneHotBound rate s) (hla : OneHotBound lanes s) :
    Checked s (ladderOf stack rate lanes) LadderOfBound (fun w ladder => LadderOfReads w stack rate lanes ladder) := by
  unfold ladderOf
  refine Checked.seq (configs_checked hs stack rate) fun configs t ht st grid => ?_
  have stock : ∀ c ∈ configs.flatten, ∃ r, c.logInvRates.head? = some r ∧
      LeanVM.Parameters.Whir.ladder c.logN r = some c.levels := by
    intro c hc
    obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨k, -, hk⟩ := forall₂_mem grid hrow
    obtain ⟨r, -, hlogN, hl⟩ := forall₂_mem hk hc
    exact ⟨r, (ladder_stock hl).1, hlogN ▸ hl⟩
  refine ((Ladder.new_checked ht (hst.grow st) (hra.grow st) (hla.grow st) stock).impBound
    fun w ladder _ ⟨_, _, hstack, hrate, hlanes, hconfigs⟩ _ reads _ => ?_).imp
    (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) fun _ _ _ h => h
  refine ⟨hstack, hrate, hlanes, fun k r hk hr => ?_⟩
  have hk' : k - stack.low < stack.high + 1 - stack.low := by have := hk.1; have := hk.2.1; unfold OneHot.high; omega
  have hr' : r - rate.low < rate.high + 1 - rate.low := by have := hr.1; have := hr.2.1; unfold OneHot.high; omega
  obtain ⟨row, hrow, cells⟩ := forall₂_getElem? grid (List.getElem?_range' hk')
  obtain ⟨c, hc, hlogN, hl⟩ := forall₂_getElem? cells (List.getElem?_range' hr')
  have ek : stack.low + 1 * (k - stack.low) = k := by have := hk.1; omega
  have er : rate.low + 1 * (r - rate.low) = r := by have := hr.1; omega
  rw [ek] at hlogN hl
  rw [er] at hl
  have at' : configAt ladder k r = some c := by
    unfold configAt
    rw [hconfigs, hstack, hrate, hrow]
    exact hc
  obtain ⟨logN, levels⟩ := c
  simp only at hlogN
  subst hlogN
  exact ⟨levels, hl, at', reads _ r _ hk hr at'⟩

/-- The ladder of the counts keeps the allocation and its bound, and reads as the stock ladder of the class. -/
theorem ladderOf_ladderChecked : LadderChecked LadderOfBound LadderOfReads :=
  ⟨@fun _ hs _ _ _ hst hra hla => ladderOf_checked hs hst hra hla⟩

end VerifierCircuit.Proof
