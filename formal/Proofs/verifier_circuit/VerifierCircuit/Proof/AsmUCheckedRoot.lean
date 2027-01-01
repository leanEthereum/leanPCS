module

public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.WalkRunU

/-! # The root step of the extract direction of the walk of a range

The size gadget keeps the units, the first level of a stock ladder folds `initialFold` variables, and the stock front
runs over the active front words of the sizes, the root and the rest of the walk with the root appended to the roots.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

/-- The size gadget keeps the units, since its rejection changes only the cursor. -/
theorem KeepsUnits.readAnnounced (l : Layout) (r : Universal.Range) : KeepsUnits (Universal.readAnnounced l r) := by
  have reject : KeepsUnits Transcript.reject := ⟨fun run => by
    simp only [Transcript.reject, StateT.run_modify] at run; cases run; exact ⟨rfl, rfl, List.prefix_refl _⟩⟩
  rw [readAnnouncedU_form]
  refine (KeepsUnits.nextScalars _).bind fun announced => KeepsUnits.bind ?_ fun _ => KeepsUnits.lift _
  unfold chooseClass
  refine (KeepsUnits.lift _).bind fun found => ?_
  split
  · exact KeepsUnits.pure _
  · exact reject.bind fun _ => KeepsUnits.pure _

/-- The first level of a stock ladder folds `initialFold` variables. -/
theorem ladder_head_fold {k r : Nat} {a : LeanVM.Parameters.Whir.Level} {as : List LeanVM.Parameters.Whir.Level} (h :
                                                                                                                   LeanVM.Parameters.Whir.ladder k r = some (a :: as)) : a.fold = LeanVM.Parameters.Whir.initialFold := by
  unfold LeanVM.Parameters.Whir.ladder at h
  split_ifs at h
  dsimp only at h
  split_ifs at h with equal
  have levels := Option.some.inj h
  revert equal levels
  generalize (LeanVM.Parameters.Whir.queryTable.getD (r - 1) []).getD (k - LeanVM.Parameters.Whir.minLogStack) [] =
      queries
  intro equal levels
  cases queries with
  | nil => simp [LeanVM.Parameters.Whir.ladderShape] at equal
  | cons q qs =>
    simp only [LeanVM.Parameters.Whir.ladderShape, List.zipWith_cons_cons, List.cons.injEq] at levels
    rw [← levels.1]

/-- The stock front runs over the active front words from the sizes, the read of the root with no unit and the rest
from the out-of-domain sample on. The root joins the roots. -/
theorem stockFront_root {β : Type} {w : Word → UInt64} {t u v x : Transcript} {code : List K} {lc : Layout}
    {rate : Nat} {ds : List Word} {e : Digest256 × Nat × Nat × Nat} {hs : List E}
    {tail : Layout → Nat → LeanVM.Protocol.Verifier.StackClaim → VerifierProgram β} {b : β}
    (sizes : FrontRun w t u (LeanVM.Protocol.Verifier.readAnnouncedSizes code) (lc, rate)) (units : v.units = t.units)
    (front : v.front.toList = u.front.toList ++ ds)
    (root : ∀ rest roots log, stockRun (LeanVM.Protocol.Verifier.commitStack lc.stackLog rate lc.stackLanes)
      (stockState w u (frontBytes w ds ++ rest) roots log) =
        some ((), stockState w v rest (roots ++ [e]) {log with scalars := log.scalars ++ hs}))
    (last : FrontRunU w v x (LeanVM.Protocol.Verifier.readOod lc.stackLog >>= tail lc rate) b) :
    ∃ cells units scalars, x.front.toList = t.front.toList ++ cells ∧ x.units.toList = t.units.toList ++ units ∧
      (∀ y ∈ units, t.front.size ≤ y.1 ∧ y.2.1 ≤ x.front.size) ∧ ∀ rest roots log,
        stockRun (do
            let (layout, rate) ← LeanVM.Protocol.Verifier.readAnnouncedSizes code
            LeanVM.Protocol.Verifier.commitStack layout.stackLog rate layout.stackLanes
            tail layout rate (← LeanVM.Protocol.Verifier.readOod layout.stackLog))
          (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
        some (b, stockState w x rest (roots ++ [e]) {log with scalars := log.scalars ++ scalars}) := by
  obtain ⟨xs, as, hu, hp⟩ := sizes
  obtain ⟨ys, vs, bs, hx, hvs, rvs, hk⟩ := last
  have sv : v.front.size = t.front.size + (xs ++ ds).length :=
    front_size_append (by rw [front, hu, List.append_assoc])
  refine ⟨xs ++ ds ++ ys, vs, as ++ hs ++ bs, by rw [hx, front, hu]; simp, by rw [hvs, units], fun y hy =>
    ⟨by have := (rvs y hy).1; omega, (rvs y hy).2⟩, fun rest roots log => ?_⟩
  have active := activeWords_append w (us := []) (start := t.front.size) (xs := xs ++ ds) (ys := ys) (by simp)
    (fun y hy => sv ▸ (rvs y hy).1)
  rw [List.nil_append, activeWords_nil, ← sv] at active
  rw [active, stockRun_bind]
  simp only [frontBytes, List.flatMap_append, List.append_assoc] at hp root hk ⊢
  rw [hp, Option.bind_some]
  dsimp only
  rw [stockRun_bind, root, Option.bind_some]
  simpa only [List.append_assoc] using hk rest (roots ++ [e]) {log with scalars := (log.scalars ++ as) ++ hs}

end VerifierCircuit.Proof
