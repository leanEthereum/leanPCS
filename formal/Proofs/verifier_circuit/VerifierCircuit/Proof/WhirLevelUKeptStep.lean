module

public import VerifierCircuit.Proof.WhirLevelUKeptEnd
public import VerifierCircuit.Proof.WhirLevelUKeptSteps
import VerifierCircuit.Proof.WhirLevel
import VerifierCircuit.Proof.WhirPad
import Mathlib.Tactic.Ring

/-! # A level before the last level of the class against the stock step -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A run that adds roots and reads no back bytes, then the rest. -/
private theorem BackRunU.bindRoots {α β : Type} {w : Word → UInt64} {t u v : Transcript} {roots added : Roots}
    {back : Bytes} {p : VerifierProgram α} {k : α → VerifierProgram β} {x : α} {y : β}
    (hp : BackRunU w t u roots added [] p x) (hk : BackRunU w u v (roots ++ added) [] back (k x) y) :
    BackRunU w t v roots added back (p >>= k) y := by
  simpa using hp.bind hk

/-- The stock step from the next commitment to the query positions, as `stockNext` and the positions after the
first sample. -/
private theorem stockNext_bind {β : Type} (height width row mu depth count : Nat) (positive : 0 < count)
    (rest : List E → E → List Nat → VerifierProgram β) :
    (do
      VerifierProgram.readCommitment height width
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← sampleQueries depth count
      rest oodPoint oodValue queries : VerifierProgram β) =
      stockNext height width row mu >>= fun next =>
        sampleQueriesFrom depth count next.2.2 >>= rest next.1 next.2.1 := by
  rw [sampleQueries_first depth positive]
  simp only [stockNext, VerifierProgram.bind_assoc']
  rfl

/-- The powers of `b` under a mask of `m` ones, then `e` zeros. -/
private theorem powers_ones (b : E) (m e : Nat) :
    List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers b (m + e)) (ones (m + e) m) =
      LeanVM.Protocol.Verifier.powers b m ++ List.replicate e 0 := by
  have mask : ones (m + e) m = List.replicate m 1 ++ List.replicate e 0 := by
    simp only [ones, List.range_add, List.map_append, List.map_map]
    congr 1
    · exact List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        simp [List.mem_range.mp hj]⟩
    · exact List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        simp⟩
  rw [mask, List.zipWith_comm_of_comm mul_comm, powers_mask]

/-- Glued claims with scalar zero add nothing to the glued sum. -/
private theorem GluedReadsU.zeros {w : Word → UInt64} {n : Nat} {gs : List Whir.Glued} {cs : List GluedClaim}
    (h : GluedReadsU w n gs cs) (extra : List GluedClaim) (zero : ∀ g ∈ extra, g.scalar = 0) :
    GluedReadsU w n gs (cs ++ extra) := by
  intro point y hp hy
  refine (h point y hp hy).imp fun v hv => ?_
  have sum : (extra.map fun g => g.scalar * g.weightAt (y.drop g.foldStart)).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      rw [zero g hg, zero_mul]
  rw [hv, List.map_append, List.sum_append, sum, add_zero]

/-- Level `k` of the class `c` before its last level. The runs of the units of the level, the fold rounds `pt`, the
residual (which reads zero), the next tree with its OOD samples, the query positions `xs`, `λ`, the rows and the
openings of the leaves `leaf`, read as the stock step from the stock state `ss`. The state `st'` after the level
reads as the stock state after the step. -/
theorem levelRuns_step {w : Word → UInt64} (base : BaseWords w) {c : Config} {lanes k muTop : Nat}
    {st st' : FoldState} {slot : Level} {t u₁ u₂ u₃ u₄ u v : Transcript} {ss : WhirState} {roots : Roots}
    {l next : LeanVM.Parameters.Whir.Level} {back : Bytes} {claim₁ value₁ first lambda : Val} {root₁ : Digest}
    {pt res ood₁ positions values : List Val} {xs extra : List Nat} {leaf : Nat → List K}
    (hl : c.levels[k]? = some l) (hn : c.levels[k + 1]? = some next)
    (hm : LevelMatchU w c lanes k st ss roots)
    (hstart : (st.folds ++ pt).length + classMu c k = c.logN) (hmuTop : classMu c k ≤ muTop)
    (fold : BackRunU w t u₁ roots [] [] (sumcheck (eval w st.claim) 3 (List.replicate l.fold none))
      (pt.map (eval w), eval w claim₁))
    (residual : BackRunU w u₁ u₂ roots [] [] (Pure.pure ()) ()) (hres : ∀ x ∈ res, eval w x = 0)
    (nextRun : BackRunU w u₂ u₃ roots
      [(root₁.map w, classHeight c (k + 1), classLeaf c (k + 1), classLeaf c (k + 1))] []
      (stockNext (classHeight c (k + 1)) (classLeaf c (k + 1)) (classLeaf c (k + 1)) (classMu c k))
      ((ood₁.map (eval w)).take (classMu c k), eval w value₁, eval w first))
    (hoodLength : ood₁.length = muTop)
    (hoodZero : (ood₁.map (eval w)).drop (classMu c k) = List.replicate (muTop - classMu c k) 0)
    (queries : FrontRunU w u₃ u₄ (sampleQueriesFrom (classHeight c k) l.queries (eval w first)) xs)
    (hcount : 0 < l.queries)
    (hpos : positions.map (eval w) = (xs ++ extra).map eOfNat) (hslots : positions.length = slot.queries.length)
    (hmask : slot.queries.map (eval w) = ones slot.queries.length xs.length)
    (lam : ∀ roots, BackRunU w u₄ u roots [] [] VerifierProgram.sampleChallenge (eval w lambda))
    (rows : ∀ roots, BackRunU w u v roots [] [] (Pure.pure ()) ())
    (opens : ∀ roots', roots'[k]? = roots[k]? →
      BackRunU w v v roots' [] back (VerifierProgram.queryOpenings k xs) (xs.map leaf))
    (hvals : values.map (eval w) = (xs ++ extra).map fun q =>
      foldRow (if k = 0 then (leaf q).reverse.map ofK else extRow (leaf q)) (pt.map (eval w)))
    (claim : eval w st'.claim = eval w claim₁ + eval w lambda * (eval w value₁ + eval w lambda *
      LeanVM.Protocol.Verifier.dot (List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda)
                                                           positions.length)
        (slot.queries.map (eval w))) (values.map (eval w))))
    (glued₀ : lambda = .constant 0 → st'.glued = st.glued)
    (glued : lambda ≠ .constant 0 → ∃ normalized weights,
      st'.glued = st.glued ++ [⟨(st.folds ++ pt).length, lambda, ood₁, normalized, weights⟩] ∧
      SlotCoords w muTop positions normalized ∧ weights.length = min positions.length slot.queries.length ∧
      weights.map (eval w) = List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda) positions.length)
        (slot.queries.map (eval w)))
    (folds : st'.folds = st.folds ++ pt) (root : st'.root = root₁)
    (residualSum : st'.residual.map (eval w) = List.zipWith (· + ·) (st.residual.map (eval w))
      (res.map (eval w)) ++ (st.residual.drop res.length).map (eval w))
    (values' : ∀ x ∈ st'.values, eval w x = 0) (normalized' : ∀ cs ∈ st'.normalized, ∀ x ∈ cs, eval w x = 0) :
    ∃ ss' added, BackRunU w t v roots added back (stockStep c.logN k l next ss) ss' ∧
      LevelMatchU w c lanes (k + 1) st' ss' (roots ++ added) := by
  have hlen : (ss.alphas ++ pt.map (eval w)).length = (st.folds ++ pt).length := by
    rw [hm.alphas, ← List.map_append, List.length_map]
  have hmu : c.logN - (ss.alphas ++ pt.map (eval w)).length = classMu c k := by omega
  have hrate : ∀ (i : Nat) (level : LeanVM.Parameters.Whir.Level), c.levels[i]? = some level →
      c.logInvRates[i]! = level.logInvRate := fun i level h => by
    rw [Config.logInvRates, List.getElem!_eq_getElem?_getD, List.getElem?_map, h]
    rfl
  have hfold : c.folds[k + 1]? = some next.fold := by simp [Config.folds, hn]
  have hdepth : classMu c k + l.logInvRate = classHeight c k := by rw [classHeight, hrate k l hl]
  have hheight : levelHeight (classMu c k) next = classHeight c (k + 1) := by
    have take : (c.folds.take (k + 1 + 1)).sum = (c.folds.take (k + 1)).sum + next.fold := by
      rw [List.take_add_one, hfold]
      simp
    rw [levelHeight, classHeight, classMu, classMu, take, hrate _ _ hn]
    omega
  have hleaf : 3 * 2 ^ next.fold = classLeaf c (k + 1) := by
    simp [classLeaf, List.getElem!_eq_getElem?_getD, hfold]
  refine ⟨?ss, [(root₁.map w, classHeight c (k + 1), classLeaf c (k + 1), classLeaf c (k + 1))], ?run, ?mt⟩
  case run =>
    rw [stockStep, hm.claim]
    refine fold.then ?_
    dsimp only
    rw [hmu, hheight, hleaf, hdepth, stockNext_bind _ _ _ _ _ _ hcount]
    refine BackRunU.skip residual ?_
    refine nextRun.bindRoots ?_
    dsimp only
    refine BackRunU.front queries ?_
    refine (lam _).then ?_
    refine BackRunU.skip (rows _) ?_
    refine (opens _ (List.getElem?_append_left (by simp [hm.count]))).bind (a₂ := []) (back₂ := []) ?_
    exact BackRunU.pure w v _ _
  case mt =>
    have hextra : positions.length = xs.length + extra.length := by
      simpa using congrArg List.length hpos
    have hweights : List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda) positions.length)
        (slot.queries.map (eval w)) =
        LeanVM.Protocol.Verifier.powers (eval w lambda) xs.length ++ List.replicate extra.length 0 := by
      rw [hmask, ← hslots, hextra, powers_ones]
    have hbatch : LeanVM.Protocol.Verifier.dot (List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda)
                                                                       positions.length)
        (slot.queries.map (eval w))) (values.map (eval w)) =
        sumE (List.zipWith (fun row queryWeight => queryWeight *
          foldRow (if k = 0 then row.reverse.map ofK else extRow row) (pt.map (eval w)))
          (xs.map leaf) (LeanVM.Protocol.Verifier.powers (eval w lambda) xs.length)) := by
      rw [hweights, hvals, List.map_append, dot_append_zeros _ _ _ _ (by simp [powers_length]), ← dot_map,
        List.map_map]
      rfl
    refine ⟨?_, ?_, ?_, by simp [hm.count], ?_, ?_, values', normalized'⟩
    · simp only [glueLevel]
      rw [claim, hbatch]
      ring
    · rw [folds, List.map_append, ← hm.alphas]
      rfl
    · simp only [glueLevel, hlen]
      by_cases h0 : lambda = .constant 0
      · rw [glued₀ h0]
        exact hm.glued.zeros _ (by simp [h0])
      · obtain ⟨normalized, weights, hgl, hcoords, -, hwv⟩ := glued h0
        rw [hgl]
        exact GluedReadsU.step base hm.glued _ (classMu c k) muTop xs extra _ hstart hmuTop
          (by rw [List.length_take, List.length_map, hoodLength]; omega) hoodLength
          (by rw [← hoodZero, List.take_append_drop]) (hcoords _ hpos) (hwv.trans hweights)
    · rw [root, List.getElem?_append_right (by simp [hm.count]), hm.count, Nat.sub_self]
      simp [classRow]
    · have zeros : ∀ {vs : List Val}, (∀ x ∈ vs, eval w x = 0) → vs.map (eval w) = List.replicate vs.length 0 :=
        fun h => List.eq_replicate_iff.mpr ⟨by simp, fun a ha => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact h x hx⟩
      intro x hx
      have hx' := List.mem_map_of_mem (f := eval w) hx
      rw [residualSum, zeros hm.residual, zeros hres, List.zipWith_replicate, List.mem_append,
        List.mem_replicate] at hx'
      rcases hx' with ⟨-, h⟩ | h
      · rw [h, add_zero]
      · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
        rw [← hxy]
        exact hm.residual y (List.mem_of_mem_drop hy)

end VerifierCircuit.Proof
