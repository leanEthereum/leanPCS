-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Pure
public import Pi1.Sound.Code.Chain

/-!
# `Spec.Pi1`'s computations on `E` are their pure transcriptions

On `ChannelM m` (any lawful monad `m`) each of `Spec.Pi1`'s functions that only computes is `pure` of its
transcription in `Pure.lean`: `squares_eq`, `pow_eq`, `digits_eq`, `coordinatesAt_eq`, `activeVanishingFromBits_eq`,
`vanishingRatio_eq`, `quotientTerms_eq`, `linearise_eq`, `combine_eq`, `weightAt_eq`, `target_eq`,
`constraintRelation_eq`.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Flock

variable {m : Type → Type} [Monad m] [LawfulMonad m]

omit [LawfulMonad m] in
@[simp] theorem bits_eq (x : E) (s w : Nat) : (Channel.bits x s w : ChannelM m E) = pure (eBits x s w) := rfl

omit [LawfulMonad m] in
@[simp] theorem ringWeight_eq (p o f : List E) :
    (Channel.ringWeight p o f : ChannelM m E) = pure (Tower.ringWeightE p o f) := rfl

theorem squareN_eq (a : E) : ∀ k, (squareN a k : ChannelM m E) = pure (squareNE a k)
  | 0 => rfl
  | k + 1 => by simp only [squareN, square_eq, pure_bind, squareNE]; exact squareN_eq _ k

theorem powLoop_eq : ∀ (fuel : Nat) (base out : E) (n : Nat),
    (powLoop fuel base out n : ChannelM m E) = pure (powLoopE fuel base out n)
  | 0, _, _, _ => rfl
  | fuel + 1, base, out, n => by
    unfold powLoop powLoopE
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n % 2 = 1 <;> simp [h0, h1, powLoop_eq fuel]

/-- `pow` is `pure` of `powE`. -/
theorem pow_eq (a : E) (n : Nat) : (pow a n : ChannelM m E) = pure (powE a n) := by
  simp only [pow, one_eq, pure_bind, powE]; exact powLoop_eq _ _ _ _

/-- `squares` is `pure` of `squaresE`. -/
theorem squares_eq (first : E) : ∀ n, (squares first n : ChannelM m (List E)) = pure (squaresE first n)
  | 0 => rfl
  | n + 1 => by
    simp only [squares, squaresE]
    rw [foldlM_congr_pure _ (fun (acc : Array E × E) _ ↦ (acc.1.push (acc.2 * acc.2), acc.2 * acc.2))
      (fun b _ ↦ by obtain ⟨o, l⟩ := b; simp)]
    simp

theorem successorsTake_eq (first : E) (next : E → ChannelM m E) (g : E → E) (h : ∀ x, next x = pure (g x))
    (count : Nat) : (successorsTake first next count : ChannelM m (List E)) = pure (successorsTakeE first g count) := by
  unfold successorsTake successorsTakeE
  split_ifs
  · rfl
  · rw [foldlM_congr_pure _ (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, g acc.2))
      (fun b _ ↦ by obtain ⟨o, l⟩ := b; simp [h])]
    simp

/-- `digits` is `pure` of `digitsE`. -/
theorem digits_eq (t : E) (count : Nat) : (digits t count : ChannelM m (List E)) = pure (digitsE t count) :=
  successorsTake_eq _ _ _ (fun _ ↦ by simp) _

/-- `activeVanishingFromBits` is `pure` of `activeVanishingFromBitsE`. -/
theorem activeVanishingFromBits_eq (w bits : List E) (r : Nat) :
    (activeVanishingFromBits w bits r : ChannelM m E) = pure (activeVanishingFromBitsE w bits r) := by
  simp only [activeVanishingFromBits, one_eq, add_eq, mul_eq, const_eq, pure_bind, activeVanishingFromBitsE]
  exact foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ _

theorem vanishingRatio_eq (w : List E) (r m' : Nat) :
    (vanishingRatio w r m' : ChannelM m E) = pure (vanishingRatioE w r m') := by
  simp only [vanishingRatio, one_eq, add_eq, mul_eq, pure_bind, vanishingRatioE]
  exact foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ _

theorem coordinatesAt_eq (t : E) (functionals : Array (Array K)) :
    (coordinatesAt t functionals : ChannelM m (List E)) = pure (coordinatesAtE t functionals) := by
  unfold coordinatesAt coordinatesAtE
  rw [successorsTake_eq _ _ (fun x ↦ x * x) (fun _ ↦ by simp), pure_bind]
  exact mapM_congr_pure _ _ (fun _ ↦ sumMap_eq _ _ _ fun _ ↦ by simp) _

/-- `quotientTerms` is `pure` of `quotientTermsE`. -/
theorem quotientTerms_eq (column : Nat → Column) (sizes : List Nat) (w : List E) (scale : E) :
    (quotientTerms column sizes w scale : ChannelM m (List (Term E))) =
      pure (quotientTermsE column sizes w scale) := by
  unfold quotientTerms quotientTermsE
  rw [foldlM_congr_pure _ (fun (acc : Array (Term E) × E) (p : Nat × Nat) ↦
      (acc.1.push (term (column p.2) (w.take p.1) acc.2), acc.2 * w[p.1]!))
    (fun b p ↦ by obtain ⟨o, f⟩ := b; obtain ⟨e, c⟩ := p; simp)]
  simp

/-- `linearise` is `pure` of `lineariseE`. -/
theorem linearise_eq (tuple : List KeccakVm.Form) (weights : List E) (sent : Array (Option E)) :
    (linearise tuple weights sent : ChannelM m (E × List (Nat × E))) = pure (lineariseE tuple weights sent) := by
  unfold linearise lineariseE
  simp only [zero_eq, pure_bind]
  rw [foldlM_congr_pure _ (fun (acc : E × Array (Nat × E)) (p : KeccakVm.Form × E) ↦
      p.1.terms.foldl (lineariseStepE sent p.2) acc) fun acc p ↦ ?_]
  · simp only [pure_bind]
  · obtain ⟨form, weight⟩ := p
    refine foldlM_congr_pure _ _ (fun acc mc ↦ ?_) _ _
    obtain ⟨known, terms⟩ := acc
    obtain ⟨monomial, coefficient⟩ := mc
    unfold lineariseStepE
    by_cases hc : coefficient = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, const_eq, mul_eq, pure_bind]
      rcases monomial with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
      · simp
      · rcases h1 : sent[i]?.join with _ | a
        · simp only [h1]; simp only [addTermE]; split <;> (rename_i hf; simp [hf])
        · simp [h1]
      · rcases h1 : sent[i]?.join with _ | a <;> rcases h2 : sent[j]?.join with _ | b <;> simp only [h1, h2] <;>
          simp only [add_eq, Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, addTermE] <;>
          split <;> rename_i hf <;> simp [hf]
      · simp

theorem arrayFoldlM_congr_pure {α β : Type} (f : β → α → ChannelM m β) (g : β → α → β)
    (h : ∀ b a, f b a = pure (g b a)) (l : Array α) (b : β) : l.foldlM f b = pure (l.foldl g b) := by
  rw [← Array.foldlM_toList, foldlM_congr_pure f g h, Array.foldl_toList]

omit [LawfulMonad m] in
theorem samePoint_eq (p q : List E) : samePoint (M := ChannelM m) p q = samePointE p q := rfl

theorem mergeTerm_eq (terms : Array (Column × Nat × Nat × E)) (column : Column) (p twist : Nat) (c : E) :
    (mergeTerm terms column p twist c : ChannelM m _) = pure (mergeTermE terms column p twist c) := by
  unfold mergeTerm mergeTermE
  split
  · rename_i i hi
    have h' : terms.findIdx? (fun x ↦ x.1 == column && x.2.1 == p && x.2.2.1 == twist) = some i := hi
    simp [h']
  · rename_i hi
    have h' : terms.findIdx? (fun x ↦ x.1 == column && x.2.1 == p && x.2.2.1 == twist) = none := hi
    simp [h']

/-- `combine` is `pure` of `combineE`. -/
theorem combine_eq (relations : List (Relation E)) (commitment : Commitment) (rho : E) :
    (combine relations commitment rho : ChannelM m (Option (Combined E))) =
      pure (combineE relations commitment rho) := by
  unfold combine combineE
  dsimp only
  split_ifs with h
  · rfl
  · simp only [zero_eq, one_eq, pure_bind, samePoint_eq]
    rw [foldlM_congr_pure _ (fun (acc : Array (List E) × Array (Column × Nat × Nat × E) × E × E) relation ↦
        let (points, terms, value, scale) := acc
        let value := value + scale * relation.value
        let (points, terms) := relation.terms.foldl (fun (pt : Array (List E) × Array (Column × Nat × Nat × E)) t ↦
          let (points, p) := match pt.1.findIdx? (samePointE · t.point) with
            | some p => (pt.1, p)
            | none => (pt.1.push t.point, pt.1.size)
          (points, mergeTermE pt.2 t.column p t.twist (scale * t.coefficient))) (points, terms)
        (points, terms, value, scale * rho)) fun acc relation ↦ ?_]
    · simp only [pure_bind]
      rw [arrayFoldlM_congr_pure _ _ (fun b a ↦ mergeTerm_eq _ _ _ _ _)]
      simp only [pure_bind]
      rfl
    · obtain ⟨points, terms, value, scale⟩ := acc
      simp only [mul_eq, add_eq, pure_bind]
      rw [foldlM_congr_pure _ (fun (pt : Array (List E) × Array (Column × Nat × Nat × E)) t ↦
          let (points, p) := match pt.1.findIdx? (samePointE · t.point) with
            | some p => (pt.1, p)
            | none => (pt.1.push t.point, pt.1.size)
          (points, mergeTermE pt.2 t.column p t.twist (scale * t.coefficient))) fun pt t ↦ ?_]
      · simp
      · obtain ⟨pts, tms⟩ := pt
        simp only [pure_bind, mergeTerm_eq]
        split <;> rename_i hf <;> simp [hf]

/-! ## The batch's eq products -/

theorem cacheNew_eq (r : List E) : (EqCache.new r : ChannelM m (EqCache E)) = pure (cacheNewE r) := by
  unfold EqCache.new cacheNewE
  rw [mapM_congr_pure _ (fun x ↦ 1 + x) (fun _ ↦ by simp)]
  simp

theorem twistedPoint_eq (c : EqCache E) (id : Nat) (point : List E) : ∀ twist,
    (c.twistedPoint id point twist : ChannelM m (List E × EqCache E)) = pure (twistedPointE c id point twist)
  | 0 => rfl
  | twist + 1 => by
    unfold EqCache.twistedPoint twistedPointE
    rcases hl : c.twisted.lookup (id, twist + 1) with _ | v
    · rw [twistedPoint_eq c id point twist, pure_bind]
      simp only
      rw [mapM_congr_pure _ (fun x ↦ x * x) (fun _ ↦ by simp)]
      simp
    · rfl

theorem cacheRow_eq (c : EqCache E) (id : Nat) (point : List E) (len twist : Nat) :
    (c.row id point len twist : ChannelM m (E × EqCache E)) = pure (cacheRowE c id point len twist) := by
  unfold EqCache.row cacheRowE
  rcases hl : c.rows.lookup (id, len, twist) with _ | v
  · rw [twistedPoint_eq, pure_bind]
    simp only [one_eq, pure_bind]
    rw [foldlM_congr_pure _ (fun (product : E) k ↦ product * ((twistedPointE c id point twist).2.onePlusR[k]! +
      (twistedPointE c id point twist).1[k]!)) (fun _ _ ↦ by simp)]
    simp
  · rfl

theorem cacheRowFrom_eq (c : EqCache E) (id : Nat) (point : List E) (fr : Nat) :
    (c.rowFrom id point fr : ChannelM m (E × EqCache E)) = pure (cacheRowFromE c id point fr) := by
  unfold EqCache.rowFrom cacheRowFromE
  simp only
  rcases hl : c.rows.lookup (id, 2 ^ 64 - 1 - fr, 0) with _ | v
  · simp only [one_eq, pure_bind]
    rw [foldlM_congr_pure _ (fun (acc : E) (pa : E × E) ↦ acc * (pa.2 + pa.1)) (fun _ _ ↦ by simp)]
    simp
  · rfl

theorem selector_eq (c : EqCache E) (fr offset : Nat) : ∀ fuel,
    (c.selector fr offset fuel : ChannelM m (E × EqCache E)) = pure (selectorE c fr offset fuel)
  | 0 => by simp [EqCache.selector, selectorE]
  | fuel + 1 => by
    unfold EqCache.selector selectorE
    by_cases h : fr ≥ c.r.length
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases hl : c.selectors.lookup (fr, offset >>> fr) with _ | v
      · simp only [selector_eq _ (fr + 1) offset fuel, pure_bind]
        by_cases hb : offset.testBit fr <;> simp [hb]
      · simp

theorem limbBasis_eq : (limbBasis : ChannelM m (List E)) = pure limbBasisE := by
  simp [limbBasis, limbBasisE]

theorem weightPart_eq (layout : StackLayout) (basis : List E) (parts : List (Column × Nat × E)) (cache : EqCache E)
    (column : Column) :
    (weightPart layout basis parts cache column : ChannelM m _) = pure (weightPartE layout basis parts cache column) := by
  unfold weightPart weightPartE
  rcases hf : parts.find? (·.1 == column) with _ | ⟨c, vars, sum⟩
  swap
  · simp only [hf]
  · simp only [hf, zero_eq, pure_bind]
    rw [foldlM_congr_pure _ (fun (acc : E × EqCache E) (l : Nat × Nat × Nat) ↦
        ((acc.1 + if l.1 = 0 then (selectorE acc.2 ((layout.limbs column).head?.map (·.2.1) |>.getD 0) l.2.2 64).1
          else basis[l.1]! * (selectorE acc.2 ((layout.limbs column).head?.map (·.2.1) |>.getD 0) l.2.2 64).1),
          (selectorE acc.2 ((layout.limbs column).head?.map (·.2.1) |>.getD 0) l.2.2 64).2)) fun acc l ↦ ?_]
    · simp only [pure_bind]
    · obtain ⟨sum, c⟩ := acc
      obtain ⟨limb, v, offset⟩ := l
      simp only [selector_eq, pure_bind]
      split_ifs <;> simp
theorem targetPairs_eq (j : Nat) (f t : E) : ∀ nodes : List E,
    (Tower.targetLevel.pairs (M := ChannelM m) j f t nodes) = pure (targetPairsE t f j nodes)
  | a :: b :: rest => by
    unfold Tower.targetLevel.pairs targetPairsE
    simp only [add_eq, mul_eq, squareN_eq, pure_bind, targetPairs_eq j f t rest]
  | [] => by unfold Tower.targetLevel.pairs targetPairsE; rfl
  | [_] => by unfold Tower.targetLevel.pairs targetPairsE; rfl

theorem targetLevel_eq (nodes : List E) (j : Nat) (f : E) :
    (Tower.targetLevel nodes j f : ChannelM m (List E)) = pure (targetLevelE nodes j f) := by
  unfold Tower.targetLevel targetLevelE
  simp only [const_eq, pure_bind, targetPairs_eq]

/-- `Tower.target` is `pure` of `targetE`. -/
theorem target_eq (slices map : List E) : (Tower.target slices map : ChannelM m E) = pure (targetE slices map) := by
  unfold Tower.target targetE
  simp only
  rw [arrayFoldlM_congr_pure _ (fun (vars : Array E) (ab : Nat × Nat) ↦ vars.push (vars[ab.1]! + vars[ab.2]!))
    (fun _ _ ↦ by simp), pure_bind]
  generalize Array.foldl _ slices.toArray Tower.xorNetwork.1 = vars
  rw [mapM_congr_pure _ (fun sum ↦ sum.foldl (fun (acc : E) v ↦ acc + vars[v]!) 0) (fun sum ↦ by
    simp only [zero_eq, pure_bind]
    exact foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ _), pure_bind]
  rw [foldlM_congr_pure _ (fun (nodes : List E) (fj : E × Nat) ↦ targetLevelE nodes fj.2 fj.1)
    (fun _ fj ↦ by obtain ⟨f, j⟩ := fj; exact targetLevel_eq _ _ _), pure_bind]
  generalize List.foldl _ _ _ = nodes
  cases nodes <;> rfl

/-- `weightAt` is `pure` of `weightAtE`. -/
theorem weightAt_eq (claim : Combined E) (layout : StackLayout) (r : List E) (baseId : Nat) (ringMap : List E) :
    (weightAt claim layout r baseId ringMap : ChannelM m E) = pure (weightAtE claim layout r baseId ringMap) := by
  unfold weightAt weightAtE
  simp only [cacheNew_eq, limbBasis_eq, pure_bind]
  rw [foldlM_congr_pure _ (weightTermStepE claim layout r ((layout.limbs .qflock).head?.map (·.2.1) |>.getD 0))
    (fun acc t ↦ ?_)]
  · simp only [pure_bind, zero_eq]
    generalize List.foldl (weightTermStepE claim layout r _) _ claim.terms = acc
    obtain ⟨rows, slots, slotBitsOf, parts, cache⟩ := acc
    rw [arrayFoldlM_congr_pure _ (weightRowStepE claim baseId ringMap) (fun acc x ↦ ?_)]
    · simp only [pure_bind]
      generalize Array.foldl (weightRowStepE claim baseId ringMap) _ rows = rd
      obtain ⟨total, cache'⟩ := rd
      rw [arrayFoldlM_congr_pure _ (weightSlotStepE claim layout baseId slotBitsOf) (fun acc x ↦ ?_)]
      · simp only [pure_bind]
      · obtain ⟨total, parts, cache⟩ := acc
        obtain ⟨p, sum⟩ := x
        unfold weightSlotStepE
        simp only [weightPart_eq, cacheRowFrom_eq, mul_eq, add_eq, pure_bind]
    · obtain ⟨total, cache⟩ := acc
      obtain ⟨⟨p, len, twist⟩, sum⟩ := x
      unfold weightRowStepE
      by_cases h : twist = ringTwist <;> simp [h, cacheRow_eq]
  · obtain ⟨rows, slots, slotBitsOf, parts, cache⟩ := acc
    obtain ⟨column, p, twist, coefficient⟩ := t
    unfold weightTermStepE
    cases column
    case qflockSlot j =>
      simp only [one_eq, pure_bind]
      rw [foldlM_congr_pure _ (fun (acc : E) b ↦ acc * (if j.testBit b then r[b]! else cache.onePlusR[b]!))
        (fun _ _ ↦ by simp)]
      simp only [mul_eq, pure_bind]
      split <;> rename_i hf <;> simp [hf]
    all_goals
      simp only [weightPart_eq, mul_eq, pure_bind]
      split <;> rename_i hf <;> simp [hf]

/-- `constraintRelation` is `pure` of `constraintRelationE`. -/
theorem constraintRelation_eq (shape : Shape) (parts : List (TablePart E)) (publicWords : List E) (gamma t : E)
    (w : List E) (constraintValue : E) :
    (constraintRelation shape parts publicWords gamma t w constraintValue : ChannelM m (Relation E)) =
      pure (constraintRelationE shape parts publicWords gamma t w constraintValue) := by
  unfold constraintRelation constraintRelationE
  simp only [one_eq, zero_eq, pure_bind]
  rw [foldlM_congr_pure _ (constraintTableStepE shape gamma t w) (fun acc tp ↦ ?_)]
  · simp only [pure_bind, vanishingRatio_eq]
    rw [foldlM_congr_pure _ (constraintLineStepE shape.logMemory w (vanishingRatioE w 1 shape.constraintVars) gamma t)
      (fun acc l ↦ ?_)]
    · simp
    · obtain ⟨known, terms, power⟩ := acc
      obtain ⟨⟨low, high⟩, k⟩ := l
      unfold constraintLineStepE
      simp
  · obtain ⟨known, terms, power⟩ := acc
    obtain ⟨table, part⟩ := tp
    unfold constraintTableStepE
    simp only [vanishingRatio_eq, pure_bind]
    rw [foldlM_congr_pure _ (fun (acc : E) c ↦ acc * (part.sent.getD c none).getD default) (fun _ _ ↦ by simp)]
    by_cases hj : table.opcode = KeccakVm.opJump
    · have hs : ¬ table.opcode = KeccakVm.opSha3 := by rw [hj]; decide
      simp [hj, KeccakVm.opJump, KeccakVm.opSha3]
    · by_cases hs : table.opcode = KeccakVm.opSha3
      · simp only [hs, ↓reduceIte, pure_bind, mul_eq, add_eq, coordinatesAt_eq]
        refine foldlM_congr_pure _ _ (fun acc nc ↦ ?_) _ _
        obtain ⟨known, terms, power⟩ := acc
        obtain ⟨name, column⟩ := nc
        unfold constraintSlotStepE
        rcases hk : KeccakVm.keccakSlot name with _ | slot
        · simp [hk]
        · by_cases ho : KeccakVm.keccakSlotOffset name ≠ 0 <;> simp [hk, ho, hs]
      · simp [hj, hs]

end Pi1.Sound.Code

end
