module

public import VerifierCircuit.Proof.WhirQueriesUStage
public import VerifierCircuit.Proof.WhirQueriesUAt
public import VerifierCircuit.Proof.WalkSwitchForward

/-! # The query slots of a WHIR level from an accepting stock run

The query slots read no front word and keep the cursor, so a stock run of their program from the synchronized state
reads no proof byte. The run of the slots exists for any hints, and its end state holds where its start state holds,
so it ends at an honest builder. At each assignment that agrees with this builder the extract theorems read the run as
the stock program. Where the class has the level, the slots replay the stock query indices after the first sample
(`queriesU_forward`). Where it does not, they replay a pure stock program (`queriesU_forward_off`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A walk that reads no front word replays `p` where it records for any hints and its end state holds where its
start state holds, and where it reads as `p` at each assignment that agrees with its end. -/
private theorem ReadsNoWord.forwardU {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (keeps : ReadsNoWord f)
    (stage : Allocated s → Ready t s → ∃ a u b, (f.run t).run s = some ((a, u), b) ∧ Allocated b ∧
      s.values.size ≤ b.values.size ∧ Ready u b ∧ u.sponge.pending = [] ∧ B a b ∧ (∀ w, Agrees w b → Agrees w s) ∧
      ∀ w, Agrees w b → Holds w s → Holds w b)
    (reads : ∀ {a u b}, Allocated s → Ready t s → (f.run t).run s = some ((a, u), b) →
      ∀ w, Agrees w b → Agrees w s → Holds w b → ∃ y, FrontRunU w t u p y ∧ R w a y) :
    ForwardU s t f p B R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, re, hb, sb, hu, -, hB, ab, holds⟩ := stage sync.allocated sync.ready
  have honest : Honest b := fun w hw => holds w hw (sync.honest w (ab w hw))
  obtain ⟨cursor, flag, front, units, hus, rus⟩ := keeps.run re
  have step (w : Word → UInt64) (hw : Agrees w b) : R w a y ∧
      ∃ scalars, q' = stockState w u q.proof q.roots {q.read with scalars := q.read.scalars ++ scalars} := by
    obtain ⟨z, ⟨cells, us, scalars, hfront, -, -, frun⟩, hz⟩ :=
      reads sync.allocated sync.ready re w hw (ab w hw) (honest w hw)
    obtain rfl : cells = [] := by simpa [front] using hfront
    have input : stockState w t (frontBytes w (activeWords w us t.front.size []) ++ q.proof) q.roots q.read = q := by
      have sp := sync.sponge w (ab w hw)
      cases q
      simp [stockState, activeWords, frontBytes, ← sp]
    have ok := frun q.proof q.roots q.read
    rw [input, run] at ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨hz, scalars, rfl⟩
  obtain ⟨-, scalars, e⟩ := step (hints b) fun _ _ => rfl
  refine ⟨a, u, b, re, ⟨sb, ab, flag, [], units, by simp [front], hus, fun x hx => ?_, fun w _ => ?_⟩,
    ⟨hb, hu, honest, ?_, ?_, fun w hw => ?_⟩, hB, fun w hw => (step w hw).1⟩
  · rw [(rus x hx).1, (rus x hx).2, front]
    exact ⟨le_rfl, le_rfl⟩
  · rw [cursor]
    rfl
  · rw [e, cursor]
    exact sync.proof
  · rw [cursor]
    exact sync.live
  · obtain ⟨-, _, e'⟩ := step w hw
    rw [e']
    rfl

/-- The readings of a level at an assignment that agrees with a start state that bounds the level. -/
private theorem QueriesRead.agrees {s : Builder} {level : Universal.Whir.Level} (hlevel : QueriesBound level s)
    {w : Word → UInt64} (hw : Agrees w s) {height samples count : Nat}
    (h : QueriesRead (hints s) level height samples count) : QueriesRead w level height samples count := by
  have same {xs : List Val} (hx : ListBound xs s) : xs.map (eval w) = xs.map (eval (hints s)) :=
    List.map_congr_left fun x hx' => eval_agrees (hx x hx') hw
  exact ⟨⟨h.height.1, h.height.2.1, (same hlevel.1).trans h.height.2.2⟩, (same hlevel.2.1).trans h.samples,
    (same hlevel.2.2).trans h.queries⟩

/-- At a level that the class has, from the readings of its hints, the query slots replay the stock query indices
after the first sample. -/
theorem queriesU_forward {s : Builder} {t : Transcript} (empty : t.sponge.pending = []) {first : Val}
    (hfirst : ValBound first s) {level : Universal.Whir.Level} (hlevel : QueriesBound level s)
    (heights : level.height.entries.length = level.counts.length) {height count : Nat}
    (shape : QueriesShape level height count)
    (reads : QueriesRead (hints s) level height (sampleCount height count) count) :
    ForwardU s t (Universal.Whir.queries first level) (sampleQueriesAfter height count (eval (hints s) first))
      (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
      (fun w positions xs => positions.map (eval w) = (slotIndices level.queries.length xs).map eOfNat ∧
        ∀ x ∈ xs, x < 2 ^ height) := by
  have some : 0 < level.counts.length := by
    have counts := shape.counts
    have positive := shape.positive
    cases h : level.counts with
    | nil => simp [h] at counts; omega
    | cons _ _ => simp
  have single (one : level.counts.length = 1) : level.height.low ≤ 64 := by
    have := reads.height.1
    have := reads.height.2.1
    have := shape.fits.2
    omega
  refine (queriesU_keeps first level).forwardU (fun hs ht => queriesU_stage hs ht empty hfirst hlevel heights some
    single (shape.positive.trans_le shape.queries)) fun hs ht run w hw ws holds => ?_
  obtain ⟨-, -, -, -, law⟩ := (queriesU_at hs ht (baseWords_of_agrees hs ws) hfirst hlevel shape).check run
  obtain ⟨post, front⟩ := (law holds).2 (reads.agrees hlevel ws)
  rw [eval_agrees hfirst ws] at front
  exact ⟨_, front, post⟩

/-- At a level that the class does not have, where each sample mask reads zero, the query slots replay a pure stock
program. -/
theorem queriesU_forward_off {s : Builder} {t : Transcript} (empty : t.sponge.pending = []) {first : Val}
    (hfirst : ValBound first s) {level : Universal.Whir.Level} (hlevel : QueriesBound level s)
    (heights : level.height.entries.length = level.counts.length) (some : 0 < level.counts.length)
    (single : level.counts.length = 1 → level.height.low ≤ 64) (hq : 0 < level.queries.length)
    (off : ∀ sel ∈ level.samples, eval (hints s) sel = 0) {β : Type} (y : β) :
    ForwardU s t (Universal.Whir.queries first level) (pure y)
      (fun positions b => ListBound positions b ∧ positions.length = level.queries.length) (fun _ _ z => z = y) := by
  refine (queriesU_keeps first level).forwardU (fun hs ht => queriesU_stage hs ht empty hfirst hlevel heights some
    single hq) fun hs ht run w hw ws holds => ?_
  obtain ⟨-, -, -, -, law⟩ := (queriesU_at_off hs ht (baseWords_of_agrees hs ws) hfirst hlevel hq y).check run
  exact ⟨y, ((law holds).2 fun sel hsel => (eval_agrees (hlevel.2.1 sel hsel) ws).trans (off sel hsel)).2, rfl⟩

/-- A level with one height of 20 and 21 queries in 3 samples meets the shape. -/
theorem queriesShape_witness : QueriesShape
    ⟨.constant 1, .constant 0, .constant 1, ⟨20, 20, [.constant 1]⟩, [21], List.replicate 3 (.constant 1),
      List.replicate 21 (.constant 1), [], []⟩ 20 21 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end VerifierCircuit.Proof
