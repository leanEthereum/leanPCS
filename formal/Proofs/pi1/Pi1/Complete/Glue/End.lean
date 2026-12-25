-- New here: π1-rec4's deterministic core from its pieces.
module

public import Pi1.Complete.Glue.Verify
import Pi1.Complete.Glue.Prover
import Pi1.Complete.Glue.Back
import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Glue.Main
import Pi1.Complete.Core.Batch.Good.Sizes
public import Pi1.Complete.Core.Batch.Inner.Finish
import Pi1.Complete.TraceShape
public import Pi1.Complete.Core
import Pi1.Bytes
import LeanVM.Pcs.OpenPruned

/-!
# The deterministic core

The verifier's claims on the honest proof are the openings' (`claims_eq`): each a commitment's claim at the batch's
point cut to its stack's variables, its value the committed words' multilinear extension there, on the root and
out-of-domain answer the stream carries (`claimOf_eq`). With the honest prover at `g` (`proveAt_eq`) and the verifier
at `g` (`verifyWith_honest`): **`coreFacts_of_pieces`**, `CorePieces → CoreFacts Bad`.
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## A claim's bytes -/

theorem toList_pointVector (point : List E) {n : Nat} (h : n ≤ point.length) :
    (pointVector point n).toList = point.take n := by
  apply List.ext_getElem
  · simp [pointVector, h]
  · intro i h1 h2
    have hi : i < point.length := by simp at h2; omega
    simp [pointVector, List.getElem?_eq_getElem hi]

/-- **An opening's claim**: the claim of the committed words at the point. -/
theorem openingWith_fst {sh : LeanPcs.Shape} (c : LeanPcs.Prover.Committed sh) (point : List E) {a : Bytes × Bytes}
    (h : Id.run (openingWith (permOf g) c point) = some a) :
    a.1 = LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)) := by
  unfold openingWith at h
  dsimp only at h
  generalize LeanPcs.Prover.prove (permOf g) c (pointVector point sh.n) = pr at h
  rcases pr with _ | pr
  · have e : (none : Option (Bytes × Bytes)) = some a := h
    cases e
  · have e : some (LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)), pr) = some a := h
    rw [← Option.some.inj e]

/-- **The verifier's claim on a commitment is the opening's**, its root bytes `rb` naming the commitment's root. -/
theorem claimOf_eq {sh : LeanPcs.Shape} (hr : sh.logInvRate = 1) (c : LeanPcs.Prover.Committed sh) (point : List E)
    (hlen : sh.n ≤ point.length) (rb : Bytes) (hrb : LeanPcs.digestOfBytes rb = c.commitment.root) :
    claimOf rb c.commitment.oodValue (point.take sh.n)
        (LeanVM.Protocol.Verifier.multilinearEval (c.words.toArray.toList.map ofK) (point.take sh.n)) =
      LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)) := by
  obtain ⟨n, r⟩ := sh
  simp only at hr hlen
  subst hr
  have hp := toList_pointVector point hlen
  have hc : (⟨LeanPcs.digestOfBytes rb, c.commitment.oodValue⟩ : LeanPcs.Commitment) = c.commitment := by
    rw [hrb]
  unfold claimOf LeanPcs.claimBytes LeanPcs.Prover.Committed.claimAt
  rw [hc]
  simp only [hp, List.length_take, Nat.min_eq_left hlen, Vector.toList_mk, Vector.toList_toArray]

theorem rootBytes_rootScalarsOf (d : LeanPcs.Digest320) :
    rootBytes (rootScalarsOf (LeanPcs.digestBytes d)).1 (rootScalarsOf (LeanPcs.digestBytes d)).2 =
      LeanPcs.digestBytes d := by
  have hl := Pi1.Bytes.length_digestBytes d
  unfold rootScalarsOf
  rw [Pi1.Bytes.rootBytes_of_bytes (by simp [hl]) (by simp [hl]), List.take_append_drop]

/-! ## `C2`'s words -/

/-- **A commitment holds its words.** -/
theorem commit_words {sh : LeanPcs.Shape} {w : Vector K (2 ^ sh.n)} {c : LeanPcs.Prover.Committed sh}
    (h : LeanPcs.Prover.commit (permOf g) sh w = pure (some c)) : c.words = w := by
  unfold LeanPcs.Prover.commit at h
  revert h
  generalize LeanPcs.ladder sh.n sh.logInvRate = l
  rcases l with _ | ⟨_ | ⟨first, tail⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    injection h with e
    subst e
    rfl

theorem c2c_words (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) :
    s.c2c.words.toArray.toList = (s.stacks .c2).toList := by
  rw [commit_words s.hc2c]
  have hsz := P.sizes g deployment hD choice hV s .c2
  obtain ⟨hlm, hlb, hh⟩ := traceOf_shape s.htrace
  have hn : (c2Shape deployment.shape s.c2).n = (Pi1.Complete.layoutOf (layoutsOf deployment.shape) .c2).vars := by
    rw [layoutOf_c2, c2_layout_vars P hD s.hc2 hlm hlb hh]
    rfl
  apply List.ext_getElem
  · simp [c2Vector, hsz, hn]
  · intro i h1 h2
    have hi : i < s.c2.words.size := by simpa [Stages.stacks, stacksOf] using h2
    simp [c2Vector, Stages.stacks, stacksOf, Array.getElem?_eq_getElem hi]

/-! ## The claims -/

/-- **The verifier's claims on the honest proof are the openings'.** -/
theorem claims_eq (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) {point : List E} (hlen : point.length = batchVarsOf s.out.layouts)
    {a1 a2 a3 : Bytes × Bytes} (h1 : Id.run (openingWith (permOf g) s.c1 point) = some a1)
    (h2 : Id.run (openingWith (permOf g) s.c2c point) = some a2)
    (h3 : Id.run (openingWith (permOf g) s.f point) = some a3) :
    claims s.f.commitment ⟨s.out.roots, s.out.oods, honestOpenings s.out s.stacks point, s.out.relations,
        s.out.layouts.map fun (c, l) ↦ (c, l.vars)⟩ = [a1.1, a2.1, a3.1] := by
  obtain ⟨hlm, hlb, hh⟩ := traceOf_shape s.htrace
  have hord := P.order g deployment hD choice hV s
  have ho : honestOpenings s.out s.stacks point = [.c1, .c2, .setup].map fun c ↦
      (c, point.take (Pi1.Complete.layoutOf s.out.layouts c).vars,
        LeanVM.Protocol.Verifier.multilinearEval ((s.stacks c).toList.map ofK)
          (point.take (Pi1.Complete.layoutOf s.out.layouts c).vars)) := by
    rw [← hord, List.map_map]
    rfl
  have hle : ∀ c, (Pi1.Complete.layoutOf s.out.layouts c).vars ≤ point.length := fun c ↦ by
    rw [hlen]; exact layoutOf_le _ c
  have v1 : (Pi1.Complete.layoutOf s.out.layouts .c1).vars = (c1Shape s.trace.shape).n := by
    show (Pi1.Complete.layoutOf (layoutsOf deployment.shape) .c1).vars = _
    rw [Pi1.Complete.Good.layoutOf_layoutsOf_c1, c1Shape_traceOf s.htrace]
    rfl
  have v2 : (Pi1.Complete.layoutOf s.out.layouts .c2).vars = (c2Shape deployment.shape s.c2).n := by
    show (Pi1.Complete.layoutOf (layoutsOf deployment.shape) .c2).vars = _
    rw [layoutOf_c2, c2_layout_vars P hD s.hc2 hlm hlb hh]
    rfl
  have v3 : (Pi1.Complete.layoutOf s.out.layouts .setup).vars = (setupShape deployment.shape).n := by
    show (Pi1.Complete.layoutOf (layoutsOf deployment.shape) .setup).vars = _
    rw [Pi1.Complete.Good.layoutOf_layoutsOf_setup]
    rfl
  have l1 := hle .c1
  have l2 := hle .c2
  have l3 := hle .setup
  rw [v1] at l1
  rw [v2] at l2
  rw [v3] at l3
  rw [ho]
  simp only [claims, List.map_cons, List.map_nil, v1, v2, v3]
  rw [openingWith_fst s.c1 point h1, openingWith_fst s.c2c point h2, openingWith_fst s.f point h3]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
  · exact claimOf_eq rfl s.c1 point l1 _ (by
      show LeanPcs.digestOfBytes (rootBytes (rootScalarsOf (LeanPcs.digestBytes s.c1.commitment.root)).1
        (rootScalarsOf (LeanPcs.digestBytes s.c1.commitment.root)).2) = _
      rw [rootBytes_rootScalarsOf, LeanPcs.digestOfBytes_digestBytes])
  · rw [show (s.stacks .c2).toList = s.c2c.words.toArray.toList from (c2c_words P hD hV s).symm]
    exact claimOf_eq rfl s.c2c point l2 _ (by
      show LeanPcs.digestOfBytes (rootBytes (rootScalarsOf (LeanPcs.digestBytes s.c2c.commitment.root)).1
        (rootScalarsOf (LeanPcs.digestBytes s.c2c.commitment.root)).2) = _
      rw [rootBytes_rootScalarsOf, LeanPcs.digestOfBytes_digestBytes])
  · exact claimOf_eq rfl s.f point l3 _ (LeanPcs.digestOfBytes_digestBytes _)

/-! ## The core -/

/-- **The deterministic core from its pieces.** -/
theorem coreFacts_of_pieces (P : CorePieces) : CoreFacts Bad := by
  intro deployment hD g choice hV hbad
  obtain ⟨a⟩ := stagesA_of (g := g) hD hV
  have hb : ¬ BadBeta a.trace deployment.program (busSquares (a.bus.getD 0 0) 4) (a.bus.getD 1 0) :=
    fun h ↦ hbad (Or.inl ⟨a, h⟩)
  obtain ⟨s, hs⟩ := stages_of P hD hV a hb
  subst hs
  have hy : ¬ s.BadY := fun h ↦ hbad (Or.inr ⟨s, h⟩)
  obtain ⟨point, values, c', B, hbatch, hw, hstream, hlen, hfin⟩ := batch_of P hD hV s hb hy
  have hp := proveAt_eq P hD hV s hbatch
  rcases h1 : Id.run (openingWith (permOf g) s.c1 point) with _ | a1 <;>
    rcases h2 : Id.run (openingWith (permOf g) s.c2c point) with _ | a2 <;>
    rcases h3 : Id.run (openingWith (permOf g) s.f point) with _ | a3 <;>
    rw [h1, h2, h3] at hp <;> simp only at hp <;> rw [hp] <;>
    refine ⟨fun e he ↦ ?_, fun proof hpr ↦ ?_⟩ <;>
    first
    | (cases he; exact ⟨_, _, _, rfl⟩)
    | cases hpr
    | cases he
  refine ⟨s.f, s.hf, ?_, ?_⟩
  · rw [verifyWith_honest P hD hV s hw hstream hfin, claims_eq P hD hV s hlen h1 h2 h3]
    rfl
  · obtain ⟨hlm, hlb, hh⟩ := traceOf_shape s.htrace
    have v1 : (c1Shape s.trace.shape).Valid := by rw [c1Shape_traceOf s.htrace]; exact c1Shape_valid hD
    have v2 : (c2Shape deployment.shape s.c2).Valid := by
      rw [c2_layout_vars P hD s.hc2 hlm hlb hh]; exact c2Vars_valid hD
    have v3 := setupShape_valid hD
    simp only [List.map_cons, List.map_nil]
    rw [openingWith_fst s.c1 point h1, openingWith_fst s.c2c point h2, openingWith_fst s.f point h3]
    simp [PcsUse.Honest.wellFormed_claimBytes v1, PcsUse.Honest.wellFormed_claimBytes v2,
      PcsUse.Honest.wellFormed_claimBytes v3]

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.coreFacts_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_pieces

/-- info: 'Pi1.Complete.Glue.claims_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.claims_eq
