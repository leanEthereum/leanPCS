module

public import VerifierCircuit.Proof.WhirLevelUKept
import VerifierCircuit.Proof.WhirLast
import VerifierCircuit.Proof.WhirPad
import VerifierCircuit.Proof.SizesUOrderStep
import Batteries.Control.Lemmas

/-! # The part of a level after its opening

`levelEnd` is the text of `FoldState.level` after the rows of the level's tree: the coordinates of the slots, the
glued claim, and the sums of the last level's residual, values and coordinates. `levelEnd_kept` reads it, and
`GluedReadsU.zero` and `GluedReadsU.step` read the new glued claim.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- `FoldState.level` after the rows of the tree, with the folds `folds` and the claim `claim` after the fold rounds,
the residual `residual` of the last level's branch, the root `root`, the OOD samples `ood` and the value `value` of
the other branch, `lambda`, the query slots `positions`, and the rows `values` and the pool `pool` of the opening. -/
def levelEnd (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val) (root : Digest)
    (ood : List Val) (value lambda : Val) (positions values : List Val) (pool : Universal.Merkle.Pool) :
    Walk (FoldState × Universal.Merkle.Pool) := do
  let mut claim := claim
  let normalized ← Spec.VerifierCircuit.Whir.coordinates (logN - folds.length) positions
  let mut glued := state.glued
  if lambda ≠ .constant 0 then
    let weights ← ((← Spec.VerifierCircuit.powers lambda positions.length).zip slot.queries).mapM
      fun (weight, mask) => weight.mul mask
    claim ← claim.add (← lambda.mul (← value.add (← lambda.mul (← Spec.VerifierCircuit.dot weights values))))
    glued := glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩]
  let residual := (← (state.residual.zip residual).mapM fun (sum, r) => sum.add r) ++
    state.residual.drop residual.length
  let mut sums := #[]
  for ((sum, coords), j) in (state.values.zip state.normalized).zipIdx do
    let j := if j < values.length then j else 0
    let sum ← sum.add (← slot.last.mul (← liftM values[j]?))
    let xs ← liftM normalized[j]?
    let coords := (← (coords.zip xs).mapM fun (sum, x) => do sum.add (← slot.last.mul x)) ++ coords.drop xs.length
    sums := sums.push (sum, coords)
  return (⟨claim, root, folds, glued, residual, sums.toList.map (·.1), sums.toList.map (·.2)⟩, pool)

/-- The coordinates of the query slots at `mu` variables, where the slots read as the positions `xs`. -/
def SlotCoords (w : Word → UInt64) (mu : Nat) (positions : List Val) (normalized : List (List Val)) : Prop :=
  ∀ xs : List Nat, positions.map (eval w) = xs.map eOfNat →
    normalized.map (List.map (eval w)) = xs.map fun x => ((subspaceAt mu (K.ofBits x)).take mu).map ofK

/-- The results of a map over the pairs of `xs` and `ys` read as `f` of the readings of each pair. -/
private theorem zipWith_of_forall₂ {w : Word → UInt64} (f : E → E → E) :
    ∀ {xs ys zs : List Val}, List.Forall₂ (fun p z => eval w z = f (eval w p.1) (eval w p.2)) (xs.zip ys) zs →
      zs.map (eval w) = List.zipWith f (xs.map (eval w)) (ys.map (eval w))
  | [], _, _, h | _ :: _, [], _, h => by cases h; rfl
  | _ :: _, _ :: _, _, .cons h rest => by
    rw [List.map_cons, h, zipWith_of_forall₂ f rest]
    rfl

/-- The part after the rows keeps the transcript, the pool and the bounds. At each assignment the claim adds the
glued value with the masked powers of `lambda` as weights, the glued claim is new where `lambda` is not the constant
zero, the residual adds the branch's residual, and slot `j` of the values and coordinates adds those of slot `j` (or
slot 0 past the rows) times the last bit. -/
theorem levelEnd_kept {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {logN rounds slots : Nat}
    (state : FoldState) (slot : Level) (claim : Val) (folds residual : List Val) (root : Digest) (ood : List Val)
    (value lambda : Val) (positions values : List Val) (pool : Universal.Merkle.Pool)
    (hb : FoldShapeBound logN rounds slots state s) (hclaim : ValBound claim s) (hfolds : ListBound folds s)
    (hres : ListBound residual s) (hresLength : residual.length ≤ 2 ^ rounds) (hroot : Bounded root s)
    (hood : ListBound ood s) (hoodLength : lambda ≠ .constant 0 → folds.length + ood.length = logN)
    (hvalue : ValBound value s) (hlam : ValBound lambda s) (hpos : ListBound positions s)
    (hvals : ListBound values s) (hlast : ValBound slot.last s) (hqueries : ListBound slot.queries s) :
    Checked s ((levelEnd state slot logN claim folds residual root ood value lambda positions values pool).run t)
      (fun r b => r.2 = t ∧ r.1.2 = pool ∧ FoldShapeBound logN rounds slots r.1.1 b ∧ r.1.1.folds = folds ∧
        r.1.1.root = root)
      (fun w r =>
        eval w r.1.1.claim = eval w claim + eval w lambda * (eval w value + eval w lambda *
          LeanVM.Protocol.Verifier.dot (List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda)
                                                               positions.length)
            (slot.queries.map (eval w))) (values.map (eval w))) ∧
        (lambda = .constant 0 → r.1.1.glued = state.glued) ∧
        (lambda ≠ .constant 0 → ∃ normalized weights,
          r.1.1.glued = state.glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩] ∧
          SlotCoords w (logN - folds.length) positions normalized ∧
          weights.length = min positions.length slot.queries.length ∧
          weights.map (eval w) = List.zipWith (· * ·) (LeanVM.Protocol.Verifier.powers (eval w lambda) positions.length)
            (slot.queries.map (eval w))) ∧
        r.1.1.residual.map (eval w) = List.zipWith (· + ·) (state.residual.map (eval w)) (residual.map (eval w)) ++
          (state.residual.drop residual.length).map (eval w) ∧
        ∃ normalized, SlotCoords w (logN - folds.length) positions normalized ∧
          normalized.length = positions.length ∧
          ∀ j v₀ cs₀, state.values[j]? = some v₀ → state.normalized[j]? = some cs₀ →
            ∀ y ys, values[if j < values.length then j else 0]? = some y →
              normalized[if j < values.length then j else 0]? = some ys →
            ∃ v cs, r.1.1.values[j]? = some v ∧ r.1.1.normalized[j]? = some cs ∧
              eval w v = eval w v₀ + eval w slot.last * eval w y ∧
              cs.map (eval w) = List.zipWith (fun a b => a + eval w slot.last * b) (cs₀.map (eval w))
                (ys.map (eval w)) ++ (cs₀.drop ys.length).map (eval w)) := by
  unfold levelEnd
  refine Walked.seq (Walked.lift t (Checked.ofReplay (coordinates_replay hs _ positions hpos)
    fun w base => coordinates_reads w base _ positions)) fun normalized u b₁ hb₁ sb₁ ⟨rfl, hnl, hnb⟩ => ?_
  extract_lets glued sums jp
  have hjp : ∀ (v : Transcript) (c : Val) (gl : List Whir.Glued) (b : Builder), Allocated b →
      b₁.values.size ≤ b.values.size →
      FoldShapeBound logN rounds slots { state with claim := c, root := root, folds := folds, glued := gl } b →
      Walked b v (jp () c gl)
        (fun r b => r.2 = v ∧ r.1.2 = pool ∧ FoldShapeBound logN rounds slots r.1.1 b ∧ r.1.1.folds = folds ∧
          r.1.1.root = root)
        (fun w r => r.1.1.claim = c ∧ r.1.1.glued = gl ∧
          r.1.1.residual.map (eval w) = List.zipWith (· + ·) (state.residual.map (eval w)) (residual.map (eval w)) ++
            (state.residual.drop residual.length).map (eval w) ∧
          ∀ j v₀ cs₀, state.values[j]? = some v₀ → state.normalized[j]? = some cs₀ →
            ∀ y ys, values[if j < values.length then j else 0]? = some y →
              normalized[if j < values.length then j else 0]? = some ys →
            ∃ v cs, r.1.1.values[j]? = some v ∧ r.1.1.normalized[j]? = some cs ∧
              eval w v = eval w v₀ + eval w slot.last * eval w y ∧
              cs.map (eval w) = List.zipWith (fun a b => a + eval w slot.last * b) (cs₀.map (eval w))
                (ys.map (eval w)) ++ (cs₀.drop ys.length).map (eval w)) := by
    intro v c gl b hb' sb hst
    dsimp only [jp, sums]
    have hsums := Walked.lift v (Checked.mapM (fun p : Val × Val => p.1.add p.2) ValBound
      (fun w p y => eval w y = eval w p.1 + eval w p.2) (fun _ _ _ h e => valBound_grow h e)
      (state.residual.zip residual) hb' fun p hp q hq sq => Checked.ofReplay
        (add_replay hq _ _ (valBound_grow (hst.residual.1 _ (List.of_mem_zip hp).1) sq)
          (valBound_grow (hres _ (List.of_mem_zip hp).2) (by omega)))
        fun w base => Emits.reads (add_emits w base.oneExt _ _))
    rw [lift_mapM] at hsums
    refine Walked.seq hsums fun rs v b₂ hb₂ sb₂ ⟨rfl, hrl, hrb⟩ => ?_
    have hloop := Walked.lift v (Checked.loop ((state.values.zip state.normalized).zipIdx) #[]
      (fun x arr => do
        let y ← liftM values[if x.2 < values.length then x.2 else 0]?
        let m ← slot.last.mul y
        let sum ← x.1.1.add m
        let xs ← liftM normalized[if x.2 < values.length then x.2 else 0]?
        let cs ← (x.1.2.zip xs).mapM fun p => do p.1.add (← slot.last.mul p.2)
        pure (ForInStep.yield (arr.push (sum, cs ++ x.1.2.drop xs.length))))
      (fun pre arr q => b₂.values.size ≤ q.values.size ∧ arr.size = pre.length ∧
        ∀ p ∈ arr.toList, ValBound p.1 q ∧ ListBound p.2 q ∧ p.2.length = rounds)
      (fun w pre arr => ∀ (k : Nat) (x : (Val × List Val) × Nat), pre[k]? = some x →
        ∃ (v : Val) (cs : List Val), arr.toList[k]? = some (v, cs) ∧
        ∀ (y : Val) (ys : List Val), values[if x.2 < values.length then x.2 else 0]? = some y →
          normalized[if x.2 < values.length then x.2 else 0]? = some ys →
          eval w v = eval w x.1.1 + eval w slot.last * eval w y ∧
          cs.map (eval w) = List.zipWith (fun a b => a + eval w slot.last * b) (x.1.2.map (eval w))
            (ys.map (eval w)) ++ (x.1.2.drop ys.length).map (eval w))
      hb₂ ⟨le_rfl, rfl, by simp⟩ (fun _ _ _ _ h => by simp at h) ?step)
    case step =>
      rintro pre x rest arr q hxs hq ⟨sq, hsize, harr⟩
      have hx : x.1 ∈ state.values.zip state.normalized :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (by simp [hxs]))
      have hcoords := hst.normalized.1 _ (List.of_mem_zip hx).2
      refine (Checked.option hq _).seq fun y q₁ hq₁ sq₁ hy => ?_
      refine (Checked.ofReplay (mul_replay hq₁ slot.last y (valBound_grow hlast (by omega))
        (valBound_grow (hvals y (List.mem_of_getElem? hy)) (by omega)))
        fun w base => mul_reads w base.oneExt base.zeroExt _ _).seq fun m q₂ hq₂ sq₂ hm => ?_
      refine (Checked.ofReplay (add_replay hq₂ x.1.1 m
        (valBound_grow (hst.values.1 _ (List.of_mem_zip hx).1) (by omega)) hm)
        fun w base => Emits.reads (add_emits w base.oneExt _ _)).seq fun sum q₃ hq₃ sq₃ hsum => ?_
      refine (Checked.option hq₃ _).seq fun xs q₄ hq₄ sq₄ hxs' => ?_
      refine (Checked.mapM (fun p : Val × Val => do p.1.add (← slot.last.mul p.2)) ValBound
        (fun w p r => eval w r = eval w p.1 + eval w slot.last * eval w p.2) (fun _ _ _ h e => valBound_grow h e)
        (x.1.2.zip xs) hq₄ fun p hp q₅ hq₅ sq₅ => ?_).seq fun cs q₆ hq₆ sq₆ ⟨hcl, hcb⟩ => ?_
      · refine (Checked.ofReplay (mul_replay hq₅ slot.last p.2 (valBound_grow hlast (by omega))
          (valBound_grow (hnb _ (List.mem_of_getElem? hxs') _ (List.of_mem_zip hp).2) (by omega)))
          fun w base => mul_reads w base.oneExt base.zeroExt _ _).seq fun m' q₇ hq₇ sq₇ hm' => ?_
        exact (Checked.ofReplay (add_replay hq₇ p.1 m' (valBound_grow (hcoords.1 _ (List.of_mem_zip hp).1)
          (by omega)) hm') fun w base => Emits.reads (add_emits w base.oneExt _ _)).imp (fun _ _ _ _ h => h)
          fun w r _ h hm'' => by rw [h, hm'']
      refine Checked.pure hq₆ ⟨_, rfl, by omega, by simp [hsize], fun p hp => ?_⟩
        fun w base hcs _ hsumv hmv _ hpre => ⟨_, rfl, fun k z hk => ?_⟩
      · rcases List.mem_append.mp (Array.toList_push ▸ hp) with hp | hp
        · obtain ⟨h₁, h₂, h₃⟩ := harr p hp
          exact ⟨valBound_grow h₁ (by omega), listBound_grow h₂ (by omega), h₃⟩
        · obtain rfl := List.mem_singleton.mp hp
          refine ⟨valBound_grow hsum (by omega), fun v hv => ?_, ?_⟩
          · rcases List.mem_append.mp hv with hv | hv
            · exact hcb v hv
            · exact valBound_grow (hcoords.1 v (List.mem_of_mem_drop hv)) (by omega)
          · simp only [List.length_append, hcl, List.length_zip, List.length_drop, hcoords.2]
            omega
      · rcases Nat.lt_or_ge k pre.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hk
          obtain ⟨v, cs', h₁, h₂⟩ := hpre k z hk
          refine ⟨v, cs', ?_, h₂⟩
          rw [Array.toList_push, List.getElem?_append_left (by simpa [hsize] using hlt), h₁]
        · have hk' : k = pre.length := by
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at this
            omega
          subst hk'
          rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hk
          obtain rfl : x = z := by simpa using hk
          refine ⟨sum, cs ++ x.1.2.drop xs.length, by simp [hsize], fun y' ys' hy' hys' => ?_⟩
          obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
          obtain rfl : ys' = xs := Option.some.inj (hys'.symm.trans hxs')
          refine ⟨by rw [hsumv, hmv], ?_⟩
          rw [List.map_append, zipWith_of_forall₂ (fun a b => a + eval w slot.last * b) hcs]
    simp only [lift_forIn, liftM_bind, liftM_pure, lift_mapM] at hloop
    refine Walked.seq hloop fun arr v b₃ hb₃ sb₃ ⟨rfl, _, hsize, harr⟩ => ?_
    have hst' := hst.grow (t := b₃) (by omega)
    have hlength : (state.values.zip state.normalized).zipIdx.length = slots := by
      simp [hst.values.2, hst.normalized.2]
    refine Walked.pure hb₃ v ⟨rfl, rfl, ⟨hst'.claim, hst'.root, hst'.folds, hst'.glued, ⟨fun v hv => ?_, ?_⟩,
      ⟨fun v hv => ?_, by simp [hsize, hlength]⟩, ⟨fun cs hcs => ?_, by simp [hsize, hlength]⟩⟩, rfl, rfl⟩
      fun w base hloopv hsumsv => ⟨rfl, rfl, ?_, fun j v₀ cs₀ h₁ h₂ y ys hy hys => ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact valBound_grow (hrb v hv) (by omega)
      · exact hst'.residual.1 v (List.mem_of_mem_drop hv)
    · simp only [List.length_append, hrl, List.length_zip, List.length_drop, hst.residual.2]
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact (harr p hp).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcs
      exact ⟨(harr p hp).2.1, (harr p hp).2.2⟩
    · rw [List.map_append, zipWith_of_forall₂ (· + ·) hsumsv]
    · obtain ⟨v, cs, hk, hrel⟩ := hloopv j ((v₀, cs₀), j) (by
        simp [List.getElem?_zipIdx, List.getElem?_zip_eq_some, h₁, h₂])
      exact ⟨v, cs, by simp [hk], by simp [hk], hrel y ys hy hys⟩
  split
  · rename_i hne
    refine Walked.seq (Walked.lift u (Checked.ofReplay (powers_sized_replay hb₁ lambda (valBound_grow hlam sb₁) _)
      fun w base => powers_reads w base lambda _)) fun pw u b₂ hb₂ sb₂ ⟨rfl, hpwb, hpwl⟩ => ?_
    have hweights := Walked.lift u (Checked.mapM (fun p : Val × Val => p.1.mul p.2) ValBound
      (fun w p y => eval w y = eval w p.1 * eval w p.2) (fun _ _ _ h e => valBound_grow h e)
      (pw.zip slot.queries) hb₂ fun p hp q hq sq => Checked.ofReplay
        (mul_replay hq _ _ (valBound_grow (hpwb _ (List.of_mem_zip hp).1) sq)
          (valBound_grow (hqueries _ (List.of_mem_zip hp).2) (by omega)))
        fun w base => mul_reads w base.oneExt base.zeroExt _ _)
    rw [lift_mapM] at hweights
    refine Walked.seq hweights fun weights u b₃ hb₃ sb₃ ⟨rfl, hwl, hwb⟩ => ?_
    refine Walked.seq (Walked.lift u (dotValue_checked hb₃ weights values hwb (listBound_grow hvals (by omega))))
      fun d u b₄ hb₄ sb₄ ⟨rfl, hd⟩ => ?_
    refine Walked.seq (Walked.lift u (Checked.ofReplay (mul_replay hb₄ lambda d (valBound_grow hlam (by omega)) hd)
      fun w base => mul_reads w base.oneExt base.zeroExt _ _)) fun e u b₅ hb₅ sb₅ ⟨rfl, he⟩ => ?_
    refine Walked.seq (Walked.lift u (Checked.ofReplay (add_replay hb₅ value e (valBound_grow hvalue (by omega)) he)
      fun w base => Emits.reads (add_emits w base.oneExt _ _))) fun f u b₆ hb₆ sb₆ ⟨rfl, hf⟩ => ?_
    refine Walked.seq (Walked.lift u (Checked.ofReplay (mul_replay hb₆ lambda f (valBound_grow hlam (by omega)) hf)
      fun w base => mul_reads w base.oneExt base.zeroExt _ _)) fun g u b₇ hb₇ sb₇ ⟨rfl, hg⟩ => ?_
    refine Walked.seq (Walked.lift u (Checked.ofReplay (add_replay hb₇ claim g (valBound_grow hclaim (by omega)) hg)
      fun w base => Emits.reads (add_emits w base.oneExt _ _))) fun c u b₈ hb₈ sb₈ ⟨rfl, hc⟩ => ?_
    have hgrow := hb.grow (t := b₈) (by omega)
    have hgl : ∀ gl ∈ glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩], ValBound gl.lam b₈ ∧
        ListBound gl.ood b₈ ∧ (∀ c ∈ gl.what, ListBound c b₈) ∧ ListBound gl.weights b₈ ∧
        gl.start + gl.ood.length = logN := by
      intro gl hgl
      rcases List.mem_append.mp hgl with hgl | hgl
      · exact hgrow.glued gl hgl
      · obtain rfl := List.mem_singleton.mp hgl
        exact ⟨valBound_grow hlam (by omega), listBound_grow hood (by omega),
          fun c hc => listBound_grow (hnb c hc) (by omega), listBound_grow hwb (by omega), hoodLength hne⟩
    refine (hjp u c _ b₈ hb₈ (by omega) ⟨hc, hroot.grow (by omega), listBound_grow hfolds (by omega), hgl,
      hgrow.residual, hgrow.values, hgrow.normalized⟩).imp (fun _ _ _ _ h => h) ?_
    rintro w r base ⟨hcr, hgr, hresr, hslots⟩ hcv hgv hfv hev hdv hwv hpwv hcoords
    refine ⟨?_, fun h => absurd h hne, fun _ => ⟨normalized, weights, hgr, hcoords, ?_, ?_⟩, hresr, normalized, hcoords,
      hnl, hslots⟩
    · rw [hcr, hcv, hgv, hfv, hev, hdv, zipWith_of_forall₂ (· * ·) hwv, hpwv]
    · simp [hwl, hpwl]
    · rw [zipWith_of_forall₂ (· * ·) hwv, hpwv]
  · obtain rfl : lambda = .constant 0 := not_not.mp ‹_›
    have hgrow := hb.grow sb₁
    refine (hjp _ claim glued b₁ hb₁ le_rfl ⟨valBound_grow hclaim sb₁, hroot.grow sb₁, listBound_grow hfolds sb₁,
      hgrow.glued, hgrow.residual, hgrow.values, hgrow.normalized⟩).imp (fun _ _ _ _ h => h) ?_
    rintro w r base ⟨hcr, hgr, hresr, hslots⟩ hcoords
    exact ⟨by simp [hcr], fun _ => hgr, fun h => absurd rfl h, hresr, normalized, hcoords, hnl, hslots⟩

/-- A run of `eqEval` has points of the same length. -/
private theorem eqEval_length (w : Word → UInt64) (base : BaseWords w) (left right : List Val) :
    Reads w (Spec.VerifierCircuit.eqEval left right) (fun _ => left.length = right.length) :=
  ⟨fun run raw => ⟨((eqEval_reads w base left right).read run raw).1, by
    by_contra h
    simp [Spec.VerifierCircuit.eqEval, h, StateT.run_failure, Option.failure_eq_none] at run⟩⟩

/-- A run of `atPoint` has a point of the length of the OOD samples after the start, and its value is `λ` times a
value. -/
private theorem atPoint_scaled (w : Word → UInt64) (base : BaseWords w) (g : Whir.Glued) (point : List Val) :
    Reads w (g.atPoint point)
      (fun v => g.ood.length = (point.drop g.start).length ∧ ∃ x, eval w v = eval w g.lam * x) := by
  unfold Whir.Glued.atPoint
  refine Reads.bind (RawAction.forIn (fun cw induced => ?_) _ _) (fun induced => ?_) fun _ _ _ h => h
  · refine (RawAction.forIn (fun rx acc => ?_) _ _).bind fun x => ?_
    all_goals repeat first
      | exact Reads.pure w _ trivial
      | apply (mul_reads w base.oneExt base.zeroExt _ _).raw.bind
      | apply (Emits.reads (add_emits w base.oneExt _ _)).raw.bind
      | intro _
  refine (eqEval_length w base _ _).bind (fun e => ?_) fun _ _ length h => ⟨length, h⟩
  refine Reads.bind (mul_reads w base.oneExt base.zeroExt _ _).raw (fun li => ?_) fun _ _ _ h => h
  refine Reads.bind (Emits.reads (add_emits w base.oneExt _ _)).raw (fun a => ?_) fun _ _ _ h => h
  exact (mul_reads w base.oneExt base.zeroExt g.lam a).imp fun _ h => ⟨_, h⟩

/-- A glued claim whose value at each point reads as the sum of the claims `extra` adds them to the glued sum. -/
private theorem GluedReadsU.append {w : Word → UInt64} {n : Nat} {gs : List Whir.Glued} {cs : List GluedClaim}
    (base : BaseWords w) (h : GluedReadsU w n gs cs) (g : Whir.Glued) (extra : List GluedClaim)
    (value : ∀ point y, PointReads w point y → y.length = n → Reads w (g.atPoint point)
      (fun v => eval w v = (extra.map fun c => c.scalar * c.weightAt (y.drop c.foldStart)).sum)) :
    GluedReadsU w n (gs ++ [g]) (cs ++ extra) := by
  intro point y hp hy
  simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
  refine (h point y hp hy).bind (fun acc => (value point y hp hy).bind
    (fun v => Emits.reads (add_emits w base.oneExt acc v)) fun v r hv hr => hv ▸ hr) fun acc r hacc hr => ?_
  rw [hr, hacc, List.map_append, List.sum_append]

/-- A glued claim whose `λ` reads zero adds nothing to the glued sum. -/
theorem GluedReadsU.zero {w : Word → UInt64} {n : Nat} {gs : List Spec.VerifierCircuit.Whir.Glued}
    {cs : List GluedClaim} (base : BaseWords w) (h : GluedReadsU w n gs cs) (g : Spec.VerifierCircuit.Whir.Glued)
    (zero : eval w g.lam = 0) : GluedReadsU w n (gs ++ [g]) cs := by
  simpa using GluedReadsU.append base h g [] fun point _ _ _ =>
    (atPoint_scaled w base g point).imp fun _ ⟨_, _, hv⟩ => by simp [hv, zero]

/-- The glued claim of a level of the class: its OOD samples read as `oodPoint` of `mu` coordinates followed by zeros
up to the top config's `muTop`, its coordinates as those of the positions `xs ++ extra` at `muTop`, and its weights
as the powers of `λ` for `xs` followed by zeros. It reads as the stock's two glued claims of the level. -/
theorem GluedReadsU.step {w : Word → UInt64} {n : Nat} {gs : List Spec.VerifierCircuit.Whir.Glued}
    {cs : List GluedClaim} (base : BaseWords w) (h : GluedReadsU w n gs cs) (g : Spec.VerifierCircuit.Whir.Glued)
    (mu muTop : Nat) (xs extra : List Nat) (oodPoint : List E) (start : g.start + mu = n) (le : mu ≤ muTop)
    (oodLength : oodPoint.length = mu) (slotLength : g.ood.length = muTop)
    (ood : g.ood.map (eval w) = oodPoint ++ List.replicate (muTop - mu) 0)
    (what : g.what.map (List.map (eval w)) =
      (xs ++ extra).map fun x => ((subspaceAt muTop (K.ofBits x)).take muTop).map ofK)
    (weights : g.weights.map (eval w) =
      LeanVM.Protocol.Verifier.powers (eval w g.lam) xs.length ++ List.replicate extra.length 0) :
    GluedReadsU w n (gs ++ [g]) (cs ++ [⟨eval w g.lam, g.start, fun x => eqEval oodPoint x⟩,
      ⟨eval w g.lam * eval w g.lam, g.start,
        inducedWeight mu xs (LeanVM.Protocol.Verifier.powers (eval w g.lam) xs.length)⟩]) := by
  refine GluedReadsU.append base h g _ fun point y hp hy => ?_
  by_cases length : (point.drop g.start).length = muTop
  swap
  · exact (atPoint_scaled w base g point).imp fun _ ⟨hl, _⟩ => absurd (hl ▸ slotLength) length
  have hl : g.weights.length = (xs ++ extra).length := by
    simpa [powers_length] using congrArg List.length weights
  have hpoint : (point.drop g.start).map (eval w) = y.drop g.start ++ List.replicate (muTop - mu) 0 := by
    rw [List.map_drop, hp.2, List.drop_append_of_le_length (by omega)]
    congr 2
    simp only [List.length_drop] at length
    omega
  refine (atPoint_reads w base g point muTop (xs ++ extra) what hl length).imp fun v hv => ?_
  rw [hpoint, ood, weights, eqEval_append_zeros _ _ _ (by simp [oodLength]; omega),
    inducedWeight_append_zero_weights _ _ _ _ _ _ (powers_length _ _),
    inducedWeight_append_zeros _ _ _ _ le (by simp; omega)] at hv
  simp [hv]

end VerifierCircuit.Proof
