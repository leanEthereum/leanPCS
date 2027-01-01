module

public import VerifierCircuit.Proof.StackUClaims
public import VerifierCircuit.Proof.RingSwitchU

/-! # The parts of the stacked basis

The commits of the placements keep the claims that the stock layout places (`commits_filter`). At a point that reads as
the stack point of the class followed by zeros, the parts of the stacked basis read as the stock weights of the stacked
claims (`basisParts_reads`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout buildLayout)

private theorem rel_isSome {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List (Option α)} {ys : List (Option β)}, List.Forall₂ (Option.Rel R) xs ys → ∀ i,
      (xs[i]?.join).isSome = (ys.getD i none).isSome
  | _, _, .nil, _ => rfl
  | _, _, .cons r _, 0 => by cases r <;> rfl
  | _, _, .cons _ rest, i + 1 => by simpa using rel_isSome rest i

/-- The claims that the placements commit read as the stock claims that the stock layout places, and their stock
stacked claims are those of the stock verifier. -/
theorem commits_filter {w : Word → UInt64} {value : Source → Nat} {P : Placements} {l : Layout}
    (reads : PlacementsReads w value P l) {claims : List ColumnClaim} {ds : List LeanVM.Protocol.Verifier.ColumnClaim}
    (rel : List.Forall₂ (ClaimReads w) claims ds) :
    List.Forall₂ (ClaimReads w) (claims.filter (P.commits ·.column))
        (ds.filter fun d => (l.placements.getD d.column none).isSome) ∧
      ds.filterMap (·.onStack l) = (ds.filter fun d => (l.placements.getD d.column none).isSome).map fun d =>
        (fun x => LeanVM.Protocol.Verifier.eqEval ((l.placement d.column).stackPoint d.point l.stackLog) x, d.value) :=
                   by
  have commits : ∀ column, P.commits column = (l.placements.getD column none).isSome :=
    rel_isSome reads.columns
  refine ⟨?_, ?_⟩
  · induction rel with
    | nil => exact .nil
    | @cons c d _ _ r _ ih =>
      rw [List.filter_cons, List.filter_cons, commits, r.1]
      split
      · exact .cons r ih
      · exact ih
  · clear rel
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      unfold LeanVM.Protocol.Verifier.ColumnClaim.onStack
      cases h : l.placements.getD d.column none with
      | none => rfl
      | some p =>
        have placement : l.placement d.column = p := by rw [Layout.placement, h]; rfl
        simp [placement]

/-- The weights of the stacked claims of the walk at the stack point `x`. These are the ring-switched claim on
`q_keccak`, the claims on committed columns and the out-of-domain claim, in the order of the stacked basis. -/
def basisParts (placements : Placements) (weight : Weight) (claims : List ColumnClaim) (ood : Weight)
    (x : List Val) : Build (List Val) := do
  let shared ← placements.atStack x
  let first ← (← placements.above LeanVM.Protocol.Verifier.qkeccak shared).mul (← weight x)
  pure ([first] ++ (← placements.onStack claims shared) ++ [← ood x])

/-- The parts of the stacked basis at one point `xs` that reads as the stack point `y` of the class followed by zeros,
where the ring weight reads. -/
private theorem basisParts_reads_at (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements}
    {l : Layout} {code : List K} {m : Nat} {rows : List Nat} (built : buildLayout code m rows = some l)
    (reads : PlacementsReads w value P l)
    {ring : Val × Weight} {stockRing : E × (List E → E)} {length : Nat}
    (ringReads : RingReadsFrom w length ring stockRing)
    (ringTake : ∀ x, stockRing.2 (x.take (l.placement LeanVM.Protocol.Verifier.qkeccak).variableCount) = stockRing.2 x)
    {claims : List ColumnClaim} {ds : List LeanVM.Protocol.Verifier.ColumnClaim} (rel : List.Forall₂ (ClaimReads w)
                                                                                   claims ds)
    (lengths : ∀ d ∈ ds, ∀ p, l.placements[d.column]? = some (some p) → d.point.length = p.variableCount)
    {ood : Weight} {oodClaim : LeanVM.Protocol.Verifier.StackClaim} (oodReads : WeightReadsU w l.stackLog ood
                                                                      oodClaim.1)
    (xs : List Val) (y : List E) (pointReads : PointReads w xs y) (ylen : y.length = l.stackLog)
    (long : length ≤ xs.length) :
    Reads w (basisParts P ring.2 (claims.filter (P.commits ·.column)) ood xs) (fun vs => vs.map (eval w) =
      (LeanVM.Protocol.Verifier.ringSwitchClaim l stockRing.1 stockRing.2 :: ds.filterMap (·.onStack l) ++
          [oodClaim]).map
        (·.1 y)) := by
  obtain ⟨filtered, stock⟩ := commits_filter reads rel
  have tail := pointReads.2
  have xlen : xs.length = y.length + (xs.length - y.length) := by have := pointReads.1; omega
  let T := fun vs : List Val => vs.map (eval w) =
    (LeanVM.Protocol.Verifier.ringSwitchClaim l stockRing.1 stockRing.2 :: ds.filterMap (·.onStack l) ++
        [oodClaim]).map (·.1 y)
  let atReads := fun shared => AtReads w value P.groups[0] (cubePlaces P 0) shared (xs.map (eval w))
  let dsF := ds.filter fun d => (l.placements.getD d.column none).isSome
  let stockWeight := fun d : LeanVM.Protocol.Verifier.ColumnClaim =>
    LeanVM.Protocol.Verifier.eqEval ((l.placement d.column).stackPoint d.point (xs.map (eval w)).length) (xs.map (eval
                                                                                                                   w))
  unfold basisParts
  refine (atStack_reads w base reads xs).bind (fun shared => ?_) (Q := fun shared vs => atReads shared → T vs)
    fun shared vs h k => k h
  refine (above_value w base built reads shared (xs.map (eval w)) LeanVM.Protocol.Verifier.qkeccak).bind (fun a => ?_)
    (Q := fun a vs => ∀ p, l.placements[LeanVM.Protocol.Verifier.qkeccak]? = some (some p) →
      eval w a = p.eqAbove (xs.map (eval w)) → atReads shared → T vs)
    fun a vs ha k sharedReads => by obtain ⟨p, placed, e⟩ := ha sharedReads; exact k p placed e sharedReads
  refine (ringReads.2 xs long).bind (fun r => ?_)
    (Q := fun r vs => eval w r = stockRing.2 (xs.map (eval w)) →
      ∀ p, l.placements[LeanVM.Protocol.Verifier.qkeccak]? = some (some p) →
      eval w a = p.eqAbove (xs.map (eval w)) → atReads shared → T vs) fun r vs hr k => k hr
  refine (mul_reads w base.oneExt base.zeroExt a r).bind (fun first => ?_)
    (Q := fun first vs => eval w first = eval w a * eval w r → eval w r = stockRing.2 (xs.map (eval w)) →
      ∀ p, l.placements[LeanVM.Protocol.Verifier.qkeccak]? = some (some p) → eval w a = p.eqAbove (xs.map (eval w)) →
        atReads shared → T vs) fun first vs hf k => k hf
  refine (onStack_value w base built reads shared (xs.map (eval w)) filtered
    fun d hd => lengths d (List.mem_of_mem_filter hd)).bind (fun ws => ?_)
    (Q := fun ws vs => (atReads shared → ws.map (eval w) = dsF.map stockWeight) →
      eval w first = eval w a * eval w r → eval w r = stockRing.2 (xs.map (eval w)) →
        ∀ p, l.placements[LeanVM.Protocol.Verifier.qkeccak]? = some (some p) → eval w a = p.eqAbove (xs.map (eval w)) →
          atReads shared → T vs) fun ws vs hw k => k hw
  refine (oodReads xs y pointReads ylen).bind (fun o => Reads.pure w ([first] ++ ws ++ [o])
    (P := (· = [first] ++ ws ++ [o])) rfl) ?_
  rintro o vs oodValue rfl onStackValues firstValue ringValue p placed aboveValue sharedReads
  have qkFits := (buildLayout_aligned built placed).2
  rw [← ylen] at qkFits
  have qkInside : p.index < 2 ^ y.length := by have := Nat.two_pow_pos p.variableCount; omega
  have qkSize : p.variableCount ≤ y.length :=
    (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by have := Nat.two_pow_pos p.variableCount; omega)
  have qkPlacement : l.placement LeanVM.Protocol.Verifier.qkeccak = p := by
    simp [Layout.placement, List.getD_eq_getElem?_getD, placed]
  have ringWeight : eval w first = (LeanVM.Protocol.Verifier.ringSwitchClaim l stockRing.1 stockRing.2).1 y := by
    rw [firstValue, ringValue, aboveValue, tail, eqAbove_append_zeros p y _ qkInside,
      ← ringTake (y ++ _), qkPlacement, List.take_append_of_le_length qkSize]
    simp [LeanVM.Protocol.Verifier.ringSwitchClaim, qkPlacement]
  have columnWeights : ws.map (eval w) = (ds.filterMap (·.onStack l)).map (·.1 y) := by
    rw [onStackValues sharedReads, stock, List.map_map]
    refine List.map_congr_left fun d hd => ?_
    obtain ⟨member, committed⟩ := List.mem_filter.mp hd
    obtain ⟨q, placedQ⟩ : ∃ q, l.placements[d.column]? = some (some q) := by
      revert committed
      rw [List.getD_eq_getElem?_getD]
      cases h : l.placements[d.column]? with
      | none => simp
      | some o =>
        cases o with
        | none => simp
        | some q => exact fun _ => ⟨q, rfl⟩
    have placementQ : l.placement d.column = q := by simp [Layout.placement, List.getD_eq_getElem?_getD, placedQ]
    have fitsQ := (buildLayout_aligned built placedQ).2
    rw [← ylen] at fitsQ
    have sizeQ : q.variableCount ≤ y.length :=
      (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by have := Nat.two_pow_pos q.variableCount; omega)
    have insideQ : q.index < 2 ^ y.length := by have := Nat.two_pow_pos q.variableCount; omega
    simp only [stockWeight, Function.comp_apply, placementQ, tail, List.length_append, List.length_replicate, ← ylen]
    exact stackPoint_append_zeros q d.point y _ (lengths d member q placedQ) sizeQ insideQ
  simp only [T, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ringWeight,
    columnWeights, oodValue]

/-- At each point of `N` coordinates that reads as the stack point `y` of the class followed by zeros, the parts of the
stacked basis read as the stock weights of the stacked claims at `y`. The ring weight reads at each point of at least
`length ≤ N` coordinates. This is the form at the point length at which the opening calls the basis. -/
theorem basisParts_readsAt (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements}
    {l : Layout} {code : List K} {m : Nat} {rows : List Nat} (built : buildLayout code m rows = some l)
    (reads : PlacementsReads w value P l)
    {ring : Val × Weight} {stockRing : E × (List E → E)} {length N : Nat}
    (ringReads : RingReadsFrom w length ring stockRing)
    (fits : length ≤ N)
    (ringTake : ∀ x, stockRing.2 (x.take (l.placement LeanVM.Protocol.Verifier.qkeccak).variableCount) = stockRing.2 x)
    {claims : List ColumnClaim} {ds : List LeanVM.Protocol.Verifier.ColumnClaim} (rel : List.Forall₂ (ClaimReads w)
                                                                                   claims ds)
    (lengths : ∀ d ∈ ds, ∀ p, l.placements[d.column]? = some (some p) → d.point.length = p.variableCount)
    {ood : Weight} {oodClaim : LeanVM.Protocol.Verifier.StackClaim} (oodReads : WeightReadsU w l.stackLog ood
                                                                      oodClaim.1) :
    ∀ xs y, PointReads w xs y → y.length = l.stackLog → xs.length = N →
      Reads w (basisParts P ring.2 (claims.filter (P.commits ·.column)) ood xs) (fun vs => vs.map (eval w) =
        (LeanVM.Protocol.Verifier.ringSwitchClaim l stockRing.1 stockRing.2 :: ds.filterMap (·.onStack l) ++
            [oodClaim]).map
          (·.1 y)) :=
  fun xs y pointReads ylen xlen => basisParts_reads_at w base built reads ringReads ringTake rel lengths oodReads xs y
    pointReads ylen (xlen ▸ fits)

end VerifierCircuit.Proof
