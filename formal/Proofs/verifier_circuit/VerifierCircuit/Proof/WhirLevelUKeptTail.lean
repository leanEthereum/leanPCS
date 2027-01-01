module

public import VerifierCircuit.Proof.WhirLevelUNatural
public import VerifierCircuit.Proof.WhirLevelUNaturalWeights
public import VerifierCircuit.Proof.WalkFolds

public import VerifierCircuit.Proof.WhirLevelUKeptEnd
public import VerifierCircuit.Proof.WhirLevelUKeptRows
public import VerifierCircuit.Proof.WhirLevelUKeptSteps
public import VerifierCircuit.Proof.WhirLevel

/-! # The part of a level after its query slots

`levelTail` is the text of `FoldState.level` after the query slots: the equality table of the folds, `λ`, the masked
weights, the rows of the level's tree and `levelEnd`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- `FoldState.level` after the query slots, with `rowWords` the one-hot of the row length. -/
def levelTail (state : FoldState) (pool : Universal.Merkle.Pool) (k _count logN : Nat) (slot : Level) (claim : Val)
    (folds residual : List Val) (root : Digest) (ood : List Val) (value : Val) (positions : List Val)
    (rowWords : OneHot) : Walk (FoldState × Universal.Merkle.Pool) := do
  let eq ← Spec.VerifierCircuit.eqKernel (folds.drop state.folds.length)
  let lambda ← Transcript.switched slot.next (Val.constant 0) Transcript.sample
  let factors ← liftM (levelWeights k rowWords eq)
  let tree : Universal.Merkle.Tree := ⟨k, state.root, slot.height, slot.active⟩
  let (values, pool) ← Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords (rowFold k factors)
  levelEnd state slot logN claim folds residual root ood value lambda positions values pool

/-- The part of a level after its query slots: the equality table of the level's folds, `λ`, the switched opening of
the tree and `levelEnd`. -/
theorem levelTail_kept (merkle : OpenKept) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {logN rounds slots : Nat} (state : FoldState) (pool : Universal.Merkle.Pool) (k count : Nat) (slot : Level)
    (claim : Val) (folds residual : List Val) (root : Digest) (ood : List Val) (value : Val) (positions : List Val)
    (rowWords : OneHot) (hb : FoldShapeBound logN rounds slots state s) (hclaim : ValBound claim s)
    (hfolds : ListBound folds s) (hres : ListBound residual s) (hresLength : residual.length ≤ 2 ^ rounds)
    (hroot : Bounded root s) (hood : ListBound ood s)
    (hoodLength : slot.next ≠ .constant 0 → folds.length + ood.length = logN) (hvalue : ValBound value s)
    (hpos : ListBound positions s) (hslot : SlotBound slot s) (hrow : OneHotBound rowWords s)
    (hpool : PoolBoundU pool s) :
    Checked s ((levelTail state pool k count logN slot claim folds residual root ood value positions rowWords).run t)
      (fun r b => Ready r.2 b ∧ FoldShapeBound logN rounds slots r.1.1 b ∧ r.1.1.folds = folds ∧ r.1.1.root = root ∧
        PoolBoundU r.1.2 b ∧ pool.openings.toList <+: r.1.2.openings.toList ∧
        r.1.2.openings.size ≤ pool.openings.size + 1 ∧ (slot.active = .constant 0 → r.1.2 = pool) ∧
        (slot.active ≠ .constant 0 → ∃ cells, r.1.2.openings =
          pool.openings.push ⟨⟨k, state.root, slot.height, slot.active⟩, rowWords, positions, cells⟩))
      (fun w r => ∃ (lambda : Val) (values : List Val) (u : Transcript), values.length = positions.length ∧
        ((eval w slot.next = 0 ∨ eval w slot.next = 1) → (eval w slot.next = 0 → eval w lambda = 0) ∧
          ∀ roots, BackRunU w t u roots [] []
            (if eval w slot.next = 1 then VerifierProgram.sampleChallenge else Pure.pure 0) (eval w lambda)) ∧
        ((eval w slot.active = 0 ∨ eval w slot.active = 1) →
          (∀ roots, BackRunU w u r.2 roots [] [] (Pure.pure ()) ()) ∧
          (eval w slot.active = 0 → values.map (eval w) = List.replicate positions.length 0) ∧
          (slot.active ≠ .constant 0 → ∀ (active : Bool) (height row : Nat),
            eval w slot.active = (if active then 1 else 0) → OneHotReads w slot.height height →
            OneHotReads w rowWords row →
            (k = 0 → rowWords.high ≤ 2 ^ (folds.drop state.folds.length).length) ∧
            LeafClaims.Opens w pool r.1.2 values active height row rowWords.high
              (fun l => LeanVM.Protocol.Verifier.dot (coeffs k rowWords.high row
                (LeanVM.Protocol.Verifier.eqKernel ((folds.drop state.folds.length).map (eval w))))
                (rowLanes k (l.map K.lane))))) ∧
        eval w r.1.1.claim = eval w claim + eval w lambda * (eval w value + eval w lambda *
          LeanVM.Protocol.Verifier.dot (List.zipWith (· * ·)
            (LeanVM.Protocol.Verifier.powers (eval w lambda) positions.length)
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
  obtain ⟨hact, hlast, hnext, hheight, hsamples, hqueries, hoods, hblocks⟩ := hslot
  unfold levelTail
  rw [StateT.run_bind]
  refine Checked.seq (Checked.liftWalk t (Checked.withFact (Checked.ofReplay (eqKernel_replay hs _
    fun x hx => hfolds x (List.mem_of_mem_drop hx)) fun w base => eqKernel_reads w base _)
    (F := fun eq _ => eq.length = 2 ^ (folds.drop state.folds.length).length) (eqKernel_size _)))
    fun ⟨eq, u₀⟩ b₀ hb₀ sb₀ ⟨hu₀, heq, eqSize⟩ => ?_
  simp only at hu₀
  subst u₀
  rw [StateT.run_bind]
  refine Checked.seq (Checked.withFact (switched_back MuxChecked.val (ι := Unit) (value := fun _ => id)
    (pre := fun _ _ => True) (post := fun _ _ _ => True) (p := fun _ _ => VerifierProgram.sampleChallenge)
    (added := fun _ _ _ => []) hb₀ (ht.grow sb₀) (valBound_grow hnext sb₀) (constant_bound _ _)
    KeepsUnits.sample.appends
    ((sample_back hb₀ (ht.grow sb₀).1).imp (fun _ _ _ _ h => h) fun _ _ _ h _ _ _ => ⟨trivial, h⟩)
    ((sample_back (t := { t with cursor := { proof := [] }, reads := false }) hb₀ (ht.grow sb₀).1).imp
      (fun _ _ _ _ h => h) fun _ _ _ h _ _ _ => ⟨trivial, h⟩))
    (F := fun r _ => slot.next = .constant 0 → r.1 = .constant 0) fun {a _} run zero => by
      obtain ⟨y, u⟩ := a
      rw [zero, switched_zero] at run
      cases run
      rfl) fun ⟨lambda, u₁⟩ b₁ hb₁ sb₁ ⟨⟨hlam, hu₁⟩, hlamZero⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (Checked.liftWalk u₁ (Checked.withFact (levelWeights_checked hb₁ k
    (hrow.grow (sb₀.trans sb₁)) (listBound_grow heq sb₁))
    (F := fun ys _ => k = 0 → ys.length ≤ eq.length) fun run h => by
      subst k
      exact weights_length_le run)) fun ⟨factors, uw⟩ bw hbw sw ⟨huw, hfac, lim⟩ => ?_
  simp only at huw
  subst uw
  have sw₀ := sb₀.trans (sb₁.trans sw)
  rw [StateT.run_bind]
  refine Checked.seq (Checked.withFact (rows_kept merkle hbw (hu₁.grow sw) pool
    ⟨k, state.root, slot.height, slot.active⟩ positions rowWords
    _
    (fun w ws => LeanVM.Protocol.Verifier.dot (factors.map (eval w)) (rowLanes k ws))
    (listBound_grow hpos sw₀) (fun i hi => Nat.lt_of_lt_of_le (hb.root i hi) sw₀)
    (valBound_grow hact sw₀) (hheight.grow sw₀) (hrow.grow sw₀)
    (fun ws q hq sq hws => rowFold_checked hq k factors (listBound_grow hfac (by omega)) ws hws)
    (hpool.grow sw₀))
    (F := fun _ _ => k = 0 → slot.active ≠ .constant 0 → rowWords.high = factors.length)
    fun {a _} run h ne => by
      subst k
      obtain ⟨_, _⟩ := a
      exact rows_width (tree := ⟨0, state.root, slot.height, slot.active⟩) ne run)
    fun ⟨⟨values, pool'⟩, u₂⟩ b₂ hb₂ sb₂ ⟨⟨hu₂, ⟨hvl, hvb⟩, hpb, hpre, hsize, hzero,
      hpush⟩, width⟩ => ?_
  have s₂ : s.values.size ≤ b₂.values.size := sw₀.trans sb₂
  refine Checked.imp (Checked.impBound (levelEnd_kept hb₂ hu₂ state slot claim folds residual root ood value lambda
    positions values pool' (hb.grow s₂) (valBound_grow hclaim s₂) (listBound_grow hfolds s₂)
    (listBound_grow hres s₂) hresLength
    (fun i hi => Nat.lt_of_lt_of_le (hroot i hi) s₂) (listBound_grow hood s₂)
    (fun ne => hoodLength fun e => ne (hlamZero e)) (valBound_grow hvalue s₂) (valBound_grow hlam (sw.trans sb₂))
    (listBound_grow hpos s₂) hvb (valBound_grow hlast s₂) (listBound_grow hqueries s₂))
    fun w r b ⟨hr, hp, _⟩ _ hend hrows hweights hlamw heqw => ?_)
    (fun r b _ _ ⟨hr, hp, fb, hf, hroot'⟩ => ?_) fun _ _ _ h => h
  · subst hr hp
    exact ⟨hu₂.grow (by omega), fb, hf, hroot', hpb.grow (by omega), hpre, hsize, hzero, hpush⟩
  · obtain ⟨⟨st', pl⟩, u⟩ := r
    simp only at hr hp
    subst hr hp
    refine ⟨lambda, values, u₁, hvl, fun bool => ?_, fun bool => ?_, hend⟩
    · obtain ⟨zero, run⟩ := hlamw bool
      exact ⟨fun z => by simpa using zero z, fun roots => by simpa using (run () trivial).2 roots⟩
    · obtain ⟨run, zero, opens⟩ := hrows bool
      refine ⟨run, zero, fun ne active height row ha hh hr => ?_⟩
      have := opens ne active height row ha hh hr
      dsimp only at this
      rw [hweights row hr, heqw] at this
      exact ⟨fun h => (width h ne).le.trans ((lim h).trans_eq eqSize), this⟩

end VerifierCircuit.Proof
