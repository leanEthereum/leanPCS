module

public import VerifierCircuit.Proof.StackUWeight
public import VerifierCircuit.Proof.BusOffsetsStack
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.ReduceOption
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-! # The stacked claims on the committed columns

At a point of the stack the weight above the window of a column reads as `eqAbove` of its stock placement
(`above_reads`), and the claims on committed columns read as their stock stacked weights (`onStack_reads`), each at the
whole point.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout buildLayout)

/-- Each placement of a stock layout is aligned to its size and lies inside the stack. -/
theorem buildLayout_aligned {code : List K} {m : Nat} {rows : List Nat} {l : Layout}
    (built : buildLayout code m rows = some l) {c : Nat} {p : Placement} (placed : l.placements[c]? = some (some p)) :
    2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ l.stackLog := by
  unfold buildLayout at built
  split at built
  · contradiction
  · split at built
    · cases built
      exact placementsOf_aligned _ _ _ c p placed
    · contradiction

/-- A column with a place in the stack has a stock placement that the place reads as. -/
theorem column_place {w : Word → UInt64} {value : Source → Nat} {P : Placements} {l : Layout}
    (reads : PlacementsReads w value P l) {c : Nat} {place : Place} (found : P.columns[c]?.join = some place) :
    ∃ p, l.placements[c]? = some (some p) ∧ l.placement c = p ∧ PlaceReads w value P.groups[0] place p ∧
      place ∈ cubePlaces P 0 := by
  have inside : P.columns[c]? = some (some place) := Option.join_eq_some_iff.mp found
  obtain ⟨o, placed, rel⟩ := forall₂_lookup reads.columns inside
  cases rel with
  | some r =>
    refine ⟨_, placed, by simp [Layout.placement, List.getD_eq_getElem?_getD, placed], r, ?_⟩
    simpa [cubePlaces] using List.reduceOption_mem_iff.mpr (List.mem_of_getElem? inside)

/-- The values that the places of the stack share read at the whole point. -/
theorem atStack_reads (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements} {l : Layout}
    (reads : PlacementsReads w value P l) (x : List Val) :
    Reads w (P.atStack x) (fun shared => AtReads w value P.groups[0] (cubePlaces P 0) shared (x.map (eval w))) :=
  (atCube_reads w base reads 0 x).imp fun _ h => by simpa using h

/-- The weight above the window of a column reads as `eqAbove` of its stock placement at the whole point, where the
shared values read at `xs`. -/
theorem above_value (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements} {l : Layout}
    {code : List K} {m : Nat} {rows : List Nat} (built : buildLayout code m rows = some l)
    (reads : PlacementsReads w value P l) (shared : At) (xs : List E) (column : Nat) :
    Reads w (P.above column shared) (fun v => AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
      ∃ p, l.placements[column]? = some (some p) ∧ eval w v = p.eqAbove xs) := by
  unfold Placements.above
  refine (Reads.option w _).bind (fun place => (weight_value w base P P.groups[0] (cubePlaces P 0) shared xs
    place).imp fun _ h => h value l reads) ?_
  intro place v found h sharedReads
  obtain ⟨p, placed, -, placeReads, member⟩ := column_place reads found
  exact ⟨p, placed, h sharedReads p placeReads member (buildLayout_aligned built placed).1⟩

private theorem window_fold (w : Word → UInt64) (point above x : List Val) (c : E) :
    ((point.zip above).zip x).foldl (fun a t => a * (1 + eval w t.1.1 + (1 + eval w t.1.2) * eval w t.2)) c =
      c * LeanVM.Protocol.Verifier.eqEval (point.map (eval w))
        (List.zipWith (fun a y => (1 + a) * y) (above.map (eval w)) (x.map (eval w))) := by
  induction point generalizing above x c with
  | nil => simp [LeanVM.Protocol.Verifier.eqEval]
  | cons q point ih =>
    cases above with
    | nil => simp [LeanVM.Protocol.Verifier.eqEval]
    | cons a above =>
      cases x with
      | nil => simp [LeanVM.Protocol.Verifier.eqEval]
      | cons y x =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.zipWith_cons_cons, eqEval_cons_cons, ih]
        ring

/-- The window of a grouped claim reads as `eqEval` of the claim's point and the coordinates of `x` below the window
above. -/
theorem windowFold_reads (w : Word → UInt64) (base : BaseWords w) (f : Val → (Val × Val) × Val → Build Val)
    (hf : ∀ acc p a y, f acc ((p, a), y) = do
      let below ← (Val.constant 1).add a
      acc.mul (← (← (Val.constant 1).add p).add (← below.mul y))) (point above x : List Val) :
    Reads w (((point.zip above).zip x).foldlM f (.constant 1)) (fun v => eval w v = LeanVM.Protocol.Verifier.eqEval
      (point.map (eval w)) (List.zipWith (fun a y => (1 + a) * y) (above.map (eval w)) (x.map (eval w)))) := by
  refine (Reads.fold w f (eval w) (fun a t => a * (1 + eval w t.1.1 + (1 + eval w t.1.2) * eval w t.2))
    (fun acc t => ?_) _ _).imp fun v hv => by rw [hv, window_fold, eval_constant, one_mul]
  obtain ⟨⟨p, a⟩, y⟩ := t
  rw [hf]
  refine Reads.calc (v := eval w) (fun b => eval w acc * (1 + eval w p + b * eval w y))
    ((Emits.reads (add_emits w base.oneExt (.constant 1) a)).imp fun b h => h.trans (by rw [eval_constant])) fun b => ?_
  refine Reads.calc (v := eval w) (fun c => eval w acc * (c + eval w b * eval w y))
    ((Emits.reads (add_emits w base.oneExt (.constant 1) p)).imp fun c h => h.trans (by rw [eval_constant])) fun c => ?_
  refine Reads.calc (v := eval w) (fun d => eval w acc * (eval w c + d)) (mul_reads w base.oneExt base.zeroExt b y)
    fun d => ?_
  refine Reads.calc (v := eval w) (fun e => eval w acc * e) (Emits.reads (add_emits w base.oneExt c d)) fun e => ?_
  exact mul_reads w base.oneExt base.zeroExt acc e

/-- The stacked weight of a claim at the whole point is the equality weight of the claim's point and the coordinates
below the size, times `eqAbove`. -/
theorem stackPoint_split (p : Placement) (point xs : List E) (length : point.length = p.variableCount) :
    LeanVM.Protocol.Verifier.eqEval (p.stackPoint point xs.length) xs =
      LeanVM.Protocol.Verifier.eqEval point (xs.take p.variableCount) * p.eqAbove xs := by
  unfold Placement.stackPoint Placement.eqAbove
  rcases le_total p.variableCount xs.length with le | le
  · conv_lhs => rw [← List.take_append_drop p.variableCount xs]
    rw [eqEval_append _ _ _ _ (by simp [length]; omega), List.take_append_drop]
  · rw [Nat.sub_eq_zero_of_le le, List.drop_eq_nil_of_le le, List.take_of_length_le le]
    simp [LeanVM.Protocol.Verifier.selectorPoint, LeanVM.Protocol.Verifier.eqEval]

/-- The window above a kappa `v` keeps the coordinates of `x` below `v`. -/
private theorem below_window (v : Nat) (above xs : List E)
    (values : above = (List.range above.length).map fun j => if v ≤ j then 1 else 0) (fits : v ≤ above.length) :
    List.zipWith (fun a y => (1 + a) * y) above xs =
      xs.take v ++ List.replicate (min above.length xs.length - v) 0 := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  simp only [List.length_zipWith] at hj
  rw [List.getElem_zipWith, List.getElem_of_eq values (by omega : j < above.length)]
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_replicate]
  by_cases below : j < v
  · simp [show ¬ v ≤ j by omega, show j < min v xs.length by omega]
  · simp [show v ≤ j by omega, show ¬ j < min v xs.length by omega, CharTwo.add_self_eq_zero]

/-- The window of a grouped claim reads as `eqEval` of the claim's stock point and the coordinates below the size. -/
private theorem claimWindow (v k : Nat) (point above xs : List E)
    (values : above = (List.range above.length).map fun j => if v ≤ j then 1 else 0) (fits : v ≤ above.length)
    (length : point.length = v) :
    LeanVM.Protocol.Verifier.eqEval (point ++ List.replicate k 0) (List.zipWith (fun a y => (1 + a) * y) above xs) =
      LeanVM.Protocol.Verifier.eqEval point (xs.take v) := by
  rw [below_window v above xs values fits]
  rcases le_total v xs.length with le | le
  · rw [eqEval_append _ _ _ _ (by simp [length]; omega), eqEval_replicate_zeros, mul_one]
  · rw [List.take_of_length_le le, show min above.length xs.length - v = 0 by omega, List.replicate_zero,
      List.append_nil, ← eqEval_take_left _ xs xs.length le_rfl, List.take_append_of_le_length (by omega),
      eqEval_take_left _ xs xs.length le_rfl]

/-- The point of a claim on a fixed place plus its index bits is the stacked point of the claim. -/
private theorem stackPoint_fixed (p : Placement) (point : List E) (n : Nat) (aligned : 2 ^ p.variableCount ∣ p.index)
    (length : point.length = p.variableCount) (le : p.variableCount ≤ n) :
    List.zipWith (· + ·) (point ++ List.replicate (n - p.variableCount) 0) (LeanVM.Protocol.Verifier.selectorPoint
                                                                             p.index n) =
      p.stackPoint point n := by
  have split := selectorPoint_append p.index p.variableCount (n - p.variableCount)
  rw [Nat.add_sub_cancel' le, selectorPoint_low _ _ _ aligned le_rfl] at split
  have zeros : List.zipWith (· + ·) point (List.replicate p.variableCount (0 : E)) = point := by
    rw [← length]
    clear length
    induction point with
    | nil => rfl
    | cons a point ih => simp [List.replicate_succ, ih]
  have high := zipWith_zeros (LeanVM.Protocol.Verifier.selectorPoint (p.index >>> p.variableCount) (n -
                                                                                                     p.variableCount))
  rw [show (LeanVM.Protocol.Verifier.selectorPoint (p.index >>> p.variableCount) (n - p.variableCount)).length =
    n - p.variableCount by simp [LeanVM.Protocol.Verifier.selectorPoint]] at high
  rw [split, List.zipWith_append (by simp [length]), zeros, high, Placement.stackPoint]

/-- The window of a grouped claim times `eqAbove` is the stacked weight of the claim. -/
private theorem groupedClaim_value {w : Word → UInt64} {claim : ColumnClaim} {d : LeanVM.Protocol.Verifier.ColumnClaim}
    {p : Placement} {above : List Val} {xs : List E} {v : Nat} (pointReads : PointReads w claim.point d.point)
    (length : d.point.length = p.variableCount) (size : v = p.variableCount)
    (aboveRead : above.map (eval w) = (List.range above.length).map fun j => if v ≤ j then 1 else 0)
    (fits : v ≤ above.length) :
    LeanVM.Protocol.Verifier.eqEval (claim.point.map (eval w)) (List.zipWith (fun a y => (1 + a) * y) (above.map (eval
                                                                                                                   w))
                                                                                                                       xs) *
      p.eqAbove xs = LeanVM.Protocol.Verifier.eqEval (p.stackPoint d.point xs.length) xs := by
  rw [pointReads.2, claimWindow v _ d.point _ xs (by rw [aboveRead]; simp) (by simpa using fits) (by omega),
    stackPoint_split p d.point xs length, size]

private theorem Reads.foldStock {α β γ : Type} {w : Word → UInt64} (f : β → α → Build β)
    (Inv : β → List γ → Prop) (R : α → γ → Prop)
    (step : ∀ b acc x y, R x y → Reads w (f b x) (fun b' => Inv b acc → Inv b' (acc ++ [y]))) :
    ∀ {xs : List α} {ys : List γ}, List.Forall₂ R xs ys → ∀ b acc,
      Reads w (xs.foldlM f b) (fun b' => Inv b acc → Inv b' (acc ++ ys))
  | _, _, .nil, b, acc => Reads.pure w b fun h => by simpa using h
  | _, _, .cons r rest, b, acc => by
    rw [List.foldlM_cons]
    exact (step b acc _ _ r).bind (fun b' => Reads.foldStock f Inv R step rest b' _)
      fun _ _ first next inv => by simpa using next (first inv)

private theorem forall₂_and {α β : Type} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ y ∈ ys, Q y) → List.Forall₂ (fun x y => R x y ∧ Q y) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons r rest, h =>
    .cons ⟨r, h _ List.mem_cons_self⟩ (forall₂_and rest fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Each window that the claims share reads as `eqEval` of its point and the coordinates below its kappa. -/
private def WindowsRead (w : Word → UInt64) (P : Placements) (x : List Val) (windows : List (List Val × Source × Val)) :
    Prop :=
  ∀ e ∈ windows, ∃ above, P.aboveWindow[e.2.1]? = some above ∧ eval w e.2.2 = LeanVM.Protocol.Verifier.eqEval
    (e.1.map (eval w)) (List.zipWith (fun a y => (1 + a) * y) (above.map (eval w)) (x.map (eval w)))

/-- The weights of the claims on committed columns read as their stock stacked weights at the whole point, where the
shared values read at `xs`. -/
theorem onStack_value (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements} {l : Layout}
    {code : List K} {m : Nat} {rows : List Nat} (built : buildLayout code m rows = some l)
    (reads : PlacementsReads w value P l)
    (shared : At) (xs : List E)
    {claims : List ColumnClaim} {ds : List LeanVM.Protocol.Verifier.ColumnClaim} (rel : List.Forall₂ (ClaimReads w)
                                                                                   claims ds)
    (lengths : ∀ d ∈ ds, ∀ p, l.placements[d.column]? = some (some p) → d.point.length = p.variableCount) :
    Reads w (P.onStack claims shared) (fun weights => AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
      weights.map (eval w) = ds.map fun d => LeanVM.Protocol.Verifier.eqEval ((l.placement d.column).stackPoint d.point
                                                                               xs.length)
        xs) := by
  let stock := fun d : LeanVM.Protocol.Verifier.ColumnClaim =>
    LeanVM.Protocol.Verifier.eqEval ((l.placement d.column).stackPoint d.point xs.length) xs
  unfold Placements.onStack
  dsimp only
  refine (Reads.foldStock _ (fun (b : List Val × List (List Val × Source × Val)) acc =>
      AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
        b.1.map (eval w) = acc.map stock ∧ WindowsRead w P shared.point b.2)
    (fun c d => ClaimReads w c d ∧ ∀ p, l.placements[d.column]? = some (some p) → d.point.length = p.variableCount)
    ?_ (forall₂_and rel lengths) ([], []) []).bind (fun r => ?_)
    (Q := fun r weights => weights = r.1) ?_
  · rintro ⟨weights, windows⟩ acc claim d ⟨⟨column, pointReads, -⟩, length⟩
    dsimp only
    refine (Reads.option w P.columns[claim.column]?.join).bind (fun place => ?_)
      (Q := fun place b' => AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
        ∀ p, l.placements[d.column]? = some (some p) → l.placement d.column = p →
        PlaceReads w value P.groups[0] place p → place ∈ cubePlaces P 0 →
        (weights.map (eval w) = acc.map stock ∧ WindowsRead w P shared.point windows) →
          b'.1.map (eval w) = (acc ++ [d]).map stock ∧ WindowsRead w P shared.point b'.2) ?_
    · cases place with
      | fixed bits kappa =>
        refine (stackedWeight_reads w base bits _ shared.point).bind
          (fun sw => Reads.pure w _ (P := (· = (weights ++ [sw], windows)))  rfl) ?_
        rintro sw b' ⟨bitsLength, pointLength, e⟩ rfl sharedReads p placed placement ⟨-, bitsRead⟩ -
          ⟨before, windowsRead⟩
        have point := sharedReads.point
        refine ⟨?_, windowsRead⟩
        have aligned := (buildLayout_aligned built placed).1
        have dLength := length p placed
        simp only [List.length_append, List.length_replicate] at bitsLength pointLength
        have claimPoint := pointReads.2
        have short := pointReads.1
        have n : bits.length = xs.length := by rw [← point, List.length_map]; omega
        simp only [List.map_append, List.map_cons, List.map_nil, before, stock, placement]
        congr 2
        rw [e, List.map_append, claimPoint, List.map_replicate, eval_constant, List.append_assoc,
          List.replicate_append_replicate, bitsRead, point, n,
          show claim.point.length - d.point.length + (xs.length - claim.point.length) = xs.length - p.variableCount by
            omega, stackPoint_fixed p d.point xs.length aligned dLength (by omega)]
      | grouped g kappa window carry =>
        dsimp only
        split
        · rename_i first second cached found
          rw [pure_bind]
          refine ((weight_value w base P P.groups[0] (cubePlaces P 0) shared xs _).imp
            fun _ h => h value l reads).bind (fun wt =>
            (mul_reads w base.oneExt base.zeroExt cached wt).bind (fun pr =>
              Reads.pure w (weights ++ [pr], windows) (P := (· = (weights ++ [pr], windows))) rfl)
            (R := fun b' => ∃ pr, b' = (weights ++ [pr], windows) ∧ eval w pr = eval w cached * eval w wt)
            fun pr b' hp e => ⟨pr, e, hp⟩) ?_
          rintro wt b' weightRead ⟨pr, rfl, product⟩ sharedReads p placed placement placeReads member
            ⟨before, windowsRead⟩
          have point := sharedReads.point
          refine ⟨?_, windowsRead⟩
          obtain ⟨member', hit⟩ := List.mem_of_find?_eq_some found, List.find?_some found
          simp only [decide_eq_true_eq] at hit
          obtain ⟨above, aboveFound, cachedRead⟩ := windowsRead _ member'
          simp only [hit.1, hit.2] at aboveFound cachedRead
          have size := placeReads.1
          simp only [List.map_append, List.map_cons, List.map_nil, before, stock, placement, product, cachedRead,
            weightRead sharedReads p placeReads member (buildLayout_aligned built placed).1, point]
          rw [groupedClaim_value pointReads (length p placed) size (reads.above _ _ aboveFound)
            (reads.aboveLength _ _ aboveFound)]
        · rename_i missing
          refine (Reads.option w P.aboveWindow[kappa]?).bind (fun above => ?_)
            (Q := fun above b' => ∃ fresh pr, b' = (weights ++ [pr], windows ++ [(claim.point, kappa, fresh)]) ∧
              eval w fresh = LeanVM.Protocol.Verifier.eqEval (claim.point.map (eval w)) (List.zipWith (fun a y => (1 +
                                                                                                                    a)
                                                                                                                        * y)
                (above.map (eval w)) (shared.point.map (eval w))) ∧
              (AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
                ∀ p, PlaceReads w value P.groups[0] (.grouped g kappa window carry) p →
                  .grouped g kappa window carry ∈ cubePlaces P 0 → 2 ^ p.variableCount ∣ p.index →
                    eval w pr = eval w fresh * p.eqAbove xs)) ?_
          · refine (windowFold_reads w base _ (fun _ _ _ _ => rfl) claim.point above shared.point).bind
              (fun fresh => ?_) (Q := fun fresh b' => ∃ pr,
                b' = (weights ++ [pr], windows ++ [(claim.point, kappa, fresh)]) ∧
                (AtReads w value P.groups[0] (cubePlaces P 0) shared xs →
                  ∀ p, PlaceReads w value P.groups[0] (.grouped g kappa window carry) p →
                    .grouped g kappa window carry ∈ cubePlaces P 0 → 2 ^ p.variableCount ∣ p.index →
                      eval w pr = eval w fresh * p.eqAbove xs))
              fun fresh b' freshRead ⟨pr, e, h⟩ => ⟨fresh, pr, e, freshRead, h⟩
            rw [pure_bind]
            refine ((weight_value w base P P.groups[0] (cubePlaces P 0) shared xs _).imp
            fun _ h => h value l reads).bind (fun wt =>
              (mul_reads w base.oneExt base.zeroExt fresh wt).bind (fun pr =>
                Reads.pure w _ (P := (· = (weights ++ [pr], windows ++ [(claim.point, kappa, fresh)]))) rfl)
              (R := fun b' => ∃ pr, b' = (weights ++ [pr], windows ++ [(claim.point, kappa, fresh)]) ∧
                eval w pr = eval w fresh * eval w wt) fun pr b' hp e => ⟨pr, e, hp⟩) ?_
            rintro wt b' weightRead ⟨pr, e, product⟩
            exact ⟨pr, e, fun sharedReads p placeReads member aligned => by
              rw [product, weightRead sharedReads p placeReads member aligned]⟩
          · rintro above b' aboveFound ⟨fresh, pr, rfl, freshRead, product⟩ sharedReads p placed placement placeReads
              member ⟨before, windowsRead⟩
            have point := sharedReads.point
            refine ⟨?_, fun e member' => ?_⟩
            · have size := placeReads.1
              simp only [List.map_append, List.map_cons, List.map_nil, before, stock, placement,
                product sharedReads p placeReads member (buildLayout_aligned built placed).1, freshRead, point]
              rw [groupedClaim_value pointReads (length p placed) size (reads.above _ _ aboveFound)
                (reads.aboveLength _ _ aboveFound)]
            · rcases List.mem_append.mp member' with old | new
              · exact windowsRead e old
              · obtain rfl := List.mem_singleton.mp new
                exact ⟨above, aboveFound, freshRead⟩
    · intro place b' found h inv sharedReads
      obtain ⟨p, placed, placement, placeReads, member⟩ := column_place reads found
      rw [column] at placed placement
      exact h sharedReads p placed placement placeReads member (inv sharedReads)
  · obtain ⟨weights, windows⟩ := r
    exact Reads.pure w weights rfl
  · intro r weights inv e sharedReads
    rw [e]
    exact (inv (fun _ => ⟨rfl, fun _ h => by cases h⟩) sharedReads).1

end VerifierCircuit.Proof
