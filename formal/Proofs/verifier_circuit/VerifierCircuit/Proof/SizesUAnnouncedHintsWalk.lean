module

public import VerifierCircuit.Proof.SizesUAnnouncedHints
public import VerifierCircuit.Proof.PoolEmptyWhir
import VerifierCircuit.Proof.SizesUAnnouncedReplay
import VerifierCircuit.Proof.FinishUPortsWalk

/-! # The one-hots of the ladder at the hints of each run of the walk

Each run of the walk of a range, from an allocated builder with a ready transcript, ends with hints that read the
one-hot of the level-0 lanes and the tree height one-hot of each level at their own values (`walkU_hintValues`), and
the ladder as the class of the stack log and the rate hints (`walkU_hintsRead`). The run need not be honest, so this
holds at the recording of the empty proof too. The size gadget gives the readings (`readAnnouncedU_hints`), and the
rest of the walk keeps the values of the builder.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

private theorem walkLift_run {α : Type} {f : Build α} {s b : Builder} {t u : Transcript} {a : α}
    (run : ((liftM f : Walk α).run t).run s = some ((a, u), b)) : f.run s = some (a, b) := by
  obtain ⟨⟨x, d⟩, run, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact run

/-- A class that `Range.find` gives lies in the range and the stock verifier admits it within the capacity. -/
private theorem find_admitted (r : Range) (announced : List Val) (code : List K) :
    BuildReturns (r.find announced code) fun x => ∀ c, x = some c → r.has c = true ∧
      ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
  unfold Range.find
  refine BuildReturns.skip _ fun _ => ?_
  split
  · refine BuildReturns.pure fun c found => ?_
    split at found
    · rename_i admitted
      cases found
      simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at admitted
      exact admitted
    · cases found
  · exact BuildReturns.pure fun _ found => by cases found

/-- The class step keeps the builder and gives a class of the range that the stock verifier admits within the
capacity. -/
private theorem chooseClass_class {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {announced : List Val} {tr u : Transcript} {s t : Builder} {c : Shape}
    (run : ((chooseClass r announced l.bytecode).run tr).run s = some ((c, u), t)) :
    t = s ∧ r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
  rw [layout_bytecode hr] at run
  unfold chooseClass at run
  rw [StateT.run_bind] at run
  change ((((r.find announced code) >>= fun x => pure (x, tr)) >>= _).run s) = _ at run
  rw [bind_assoc, StateT.run_bind] at run
  obtain ⟨⟨x, b⟩, found, run⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := rangeFind_run found
  simp only [pure_bind] at run
  cases x with
  | some c' =>
    cases run
    exact ⟨rfl, (find_admitted r announced code).run found c rfl⟩
  | none =>
    cases run
    obtain ⟨has, low, -⟩ := range_layout_facts hr
    exact ⟨rfl, has, low⟩

/-- Each run of the size gadget reads the one-hots of the stack log, the rate, the level-0 lanes and the tree height
of each level at their values, and the ladder as the stock ladder of the stack log and the rate, at each assignment
that agrees with its end values. -/
theorem readAnnouncedU_hints {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) {s b : Builder}
    {t u : Transcript} (hs : Allocated s) (ht : Ready t s) {counts : Universal.Counts} {rows : List (List Val)}
    (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b)) :
    ∀ w, Agrees w b → OneHotReads w counts.stacking.stack counts.stacking.stack.value ∧
      OneHotReads w counts.rate counts.rate.value ∧
      OneHotReads w counts.stacking.lanes counts.stacking.lanes.value ∧
      (∀ slot ∈ counts.ladder.levels, OneHotReads w slot.height slot.height.value) ∧
      ∃ levels, LeanVM.Parameters.Whir.ladder counts.stacking.stack.value counts.rate.value = some levels ∧
        configAt counts.ladder counts.stacking.stack.value counts.rate.value =
          some ⟨counts.stacking.stack.value, levels⟩ ∧
        LadderReads w counts.ladder ⟨counts.stacking.stack.value, levels⟩ := by
  rw [readAnnouncedU_form] at run
  obtain ⟨announced, t₁, s₁, scalars, run₁⟩ := Pins.Front.walk_bind run
  have h₁ : Allocated s₁ := Replay.allocated (nextScalars_stage hs ht _) scalars
  obtain ⟨c, t₂, s₂, choose, run₂⟩ := Pins.Front.walk_bind run₁
  obtain ⟨same, has, lc, fixed, fits⟩ := chooseClass_class hr choose
  rw [same] at run₂
  exact sizesOf_hints hr has fixed fits announced h₁ (walkLift_run run₂)

section
attribute [local instance 2000] valuesKept

/-- Each run of the walk runs the size gadget first, returns its ladder and keeps the values after it. -/
private theorem walkU_sizes {l : Layout} {r : Range} {input : Digest} {s b : Builder} {t u : Transcript}
    {res : Universal.WalkResult} (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    ∃ counts rows t₁ b₁, ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), t₁), b₁) ∧
      res.opening.ladder = counts.ladder ∧ Keeps b₁ b := by
  unfold Universal.walk at run
  obtain ⟨⟨counts, rows⟩, t₁, b₁, sizes, rest⟩ := Pins.Front.walk_bind run
  refine ⟨counts, rows, t₁, b₁, sizes,
    (?_ : WalkReturns _ fun res : Universal.WalkResult => res.opening.ladder = counts.ladder).run rest,
    ((show PortsKept (m := Walk) _ from ?_) t₁).eq rest⟩
  · repeat first | refine WalkReturns.skip _ fun _ => ?_ | split
    all_goals first
      | exact WalkReturns.pure rfl
      | exact ⟨fun run => by simp [Option.failure_eq_none] at run⟩
  · dsimp only
    repeat first | with_reducible apply exposeWalk Word.expose_keeps
                 | with_reducible apply walkLift | with_reducible apply Placements.new_ports
                 | with_reducible apply digestU | with_reducible apply readOodU_ports
                 | with_reducible apply busBalanceU_ports | with_reducible apply sampleU
                 | with_reducible apply tableSumcheckU_ports | with_reducible apply keccakClaims_ports
                 | with_reducible apply keccakReductionU_ports | with_reducible apply ringSwitchU_ports
                 | with_reducible apply powers_ports | with_reducible apply dot_ports
                 | with_reducible apply mle_ports | with_reducible apply transcript_lift | transcript_step
end

/-- At the end of each run of the walk of a range, the hints read the one-hot of the level-0 lanes and the
tree height one-hot of each level at their own values. -/
theorem walkU_hintValues {code : List K} {cap : Nat} {r : Universal.Range} {l : Layout}
    (_ : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {s b : Builder}
    {t u : Transcript} {input : Digest} {res : Universal.WalkResult} (hs : Allocated s) (ht : Ready t s)
    (_ : s.constants[(0 : UInt64)]? = some 0) (_ : Bounded input s)
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    OneHotReads (hints b) res.opening.ladder.lanes res.opening.ladder.lanes.value ∧
      ∀ slot ∈ res.opening.ladder.levels, OneHotReads (hints b) slot.height slot.height.value := by
  obtain ⟨counts, rows, t₁, b₁, sizes, ladder, keeps⟩ := walkU_sizes run
  obtain ⟨-, -, lanes, heights, -⟩ := readAnnouncedU_hints hr hs ht sizes (hints b) keeps.hints
  rw [ladder, ((readAnnouncedU_ladder l r).run sizes).lanes]
  exact ⟨lanes, heights⟩

/-- At the end of each run of the walk, the ladder reads as the class of the stack log and rate hints,
and the level-0 lanes read at their own value (`HintsRead`). -/
theorem walkU_hintsRead {code : List K} {cap : Nat} {r : Universal.Range} {l : Layout}
    (_ : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {s b : Builder}
    {t u : Transcript} {input : Digest} {res : Universal.WalkResult} (hs : Allocated s) (ht : Ready t s)
    (_ : s.constants[(0 : UInt64)]? = some 0) (_ : Bounded input s)
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    ∃ c, HintsRead res.opening.ladder b c := by
  obtain ⟨counts, rows, t₁, b₁, sizes, ladder, keeps⟩ := walkU_sizes run
  obtain ⟨stack, -, lanes, -, levels, stock, at', reads⟩ := readAnnouncedU_hints hr hs ht sizes (hints b) keeps.hints
  have facts := (readAnnouncedU_ladder l r).run sizes
  have row : OneHotReads (hints b) counts.ladder.lanes counts.ladder.lanes.value := by
    rw [facts.lanes]
    exact lanes
  rw [ladder]
  exact ⟨_, configAt_mem at', reads, row, fun i slot hslot hi =>
    facts.heights stack.1 levels stock i slot hslot (by simpa [Config.folds] using hi)⟩

end VerifierCircuit.Proof
