module

public import Spec.Verifier.Whir
import LeanPcs.Field

/-!
# Zero padding of the stock WHIR evaluations

A circuit for a range of classes runs each WHIR vector at the largest length of the range, with
zeros past the length of the class. These identities give the class values of the stock functions
from the padded vectors. `eqEval` takes both points padded, and `multilinearEval` takes the table and
the point padded at the high variables. `novelEval` ignores zero coefficients and the coordinates
past the class's count. `inducedWeight` takes the point padded and zero weights for the queries past
the class's count, and so do a batched sum and `dot`. A thermometer mask on the powers gives the
class's powers and zeros. `subspaceAt_take` gives the coordinates of a smaller `mu` as a prefix of
those of a larger one.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (eqEval multilinearEval foldPairs novelEval novelBasis subspaceRoots
  subspaceRootsAux subspaceAt subspaceAtAux inducedWeight sumE powers powersFrom dot)

private theorem sumE_eq_sum (values : List E) : sumE values = values.sum := by
  rw [sumE, List.sum_eq_foldl]

/-- Both points padded with zeros keep the value, because each zero pair is the factor `1`. -/
theorem eqEval_append_zeros (left right : List E) (k : Nat) (h : left.length = right.length) :
    eqEval (left ++ List.replicate k 0) (right ++ List.replicate k 0) = eqEval left right := by
  have ones : ∀ (n : Nat) (a : E), (List.replicate n (1 : E)).foldl (· * ·) a = a := by
    intro n; induction n with
    | zero => intro; rfl
    | succ n ih => intro a; simp [List.replicate_succ, ih]
  simp only [eqEval, List.zipWith_append h, List.foldl_append, List.zipWith_replicate, add_zero, ones]

private theorem length_foldPairs (r : E) : ∀ xs : List E, (foldPairs r xs).length = xs.length / 2
  | _ :: _ :: rest => by simp [foldPairs, length_foldPairs r rest]; omega
  | [] => rfl
  | [_] => by simp [foldPairs]

private theorem foldPairs_append (r : E) : ∀ (xs ys : List E), 2 ∣ xs.length →
    foldPairs r (xs ++ ys) = foldPairs r xs ++ foldPairs r ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, ys, h => by
    simp only [List.cons_append, foldPairs, List.cons.injEq, true_and]
    exact foldPairs_append r rest ys (by simpa [Nat.dvd_add_self_right] using h)

private theorem foldPairs_zeros (r : E) : ∀ n : Nat, foldPairs r (List.replicate (2 * n) 0) = List.replicate n 0
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp [List.replicate_succ, foldPairs, foldPairs_zeros r n]

/-- Folding a table with zeros past its `2 ^ |point|` entries keeps the zeros at the end. -/
private theorem fold_append_zeros : ∀ (point table : List E) (c : Nat), table.length = 2 ^ point.length →
    point.foldl (fun cur r ↦ foldPairs r cur) (table ++ List.replicate (2 ^ point.length * c) 0) =
      point.foldl (fun cur r ↦ foldPairs r cur) table ++ List.replicate c 0
  | [], _, c, _ => by simp
  | r :: point, table, c, h => by
    rw [List.length_cons, pow_succ] at h
    have zeros : List.replicate (2 ^ (point.length + 1) * c) (0 : E) =
        List.replicate (2 * (2 ^ point.length * c)) 0 := by
      rw [pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
    rw [List.foldl_cons, List.foldl_cons, List.length_cons, zeros,
      foldPairs_append r _ _ (by rw [h]; exact Dvd.intro_left _ rfl), foldPairs_zeros]
    exact fold_append_zeros point _ c (by rw [length_foldPairs, h]; omega)

/-- Folds by zeros keep the first entry. -/
private theorem fold_zeros : ∀ (k : Nat) (table : List E), table.length = 2 ^ k →
    (List.replicate k (0 : E)).foldl (fun cur r ↦ foldPairs r cur) table = [table.headD 0]
  | 0, [a], _ => rfl
  | 0, [], h | 0, _ :: _ :: _, h => by simp at h
  | k + 1, a :: b :: rest, h => by
    rw [List.replicate_succ, List.foldl_cons]
    have hl : (foldPairs 0 (a :: b :: rest)).length = 2 ^ k := by rw [length_foldPairs, h, pow_succ]; omega
    rw [fold_zeros k _ hl]
    simp [foldPairs]
  | k + 1, [], h | k + 1, [_], h => by
    have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    simp at h; omega

/-- A table of `2 ^ |point|` entries padded with zeros to `2 ^ (|point| + k)` entries, at the point
padded with `k` zero coordinates, the high variables. -/
theorem multilinearEval_append_zeros (table point : List E) (k : Nat) (h : table.length = 2 ^ point.length) :
    multilinearEval (table ++ List.replicate (2 ^ (point.length + k) - 2 ^ point.length) 0)
      (point ++ List.replicate k 0) = multilinearEval table point := by
  have zeros : 2 ^ (point.length + k) - 2 ^ point.length = 2 ^ point.length * (2 ^ k - 1) := by
    rw [pow_add, Nat.mul_sub, Nat.mul_one]
  have one : (point.foldl (fun cur r ↦ foldPairs r cur) table).length = 1 := by
    have : ∀ (point table : List E), table.length = 2 ^ point.length →
        (point.foldl (fun cur r ↦ foldPairs r cur) table).length = 1 := by
      intro point; induction point with
      | nil => intro _ h; simpa using h
      | cons r point ih =>
        intro table h
        exact ih _ (by rw [length_foldPairs, h, List.length_cons, pow_succ]; omega)
    exact this point table h
  obtain ⟨v, hv⟩ : ∃ v, point.foldl (fun cur r ↦ foldPairs r cur) table = [v] := List.length_eq_one_iff.mp one
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [multilinearEval, multilinearEval, List.foldl_append, zeros, fold_append_zeros point table _ h, hv,
    fold_zeros k _ (by simp; omega)]
  rfl

private theorem subspaceRootsAux_take : ∀ (n m : Nat) (last : K) (layer : List K), m ≤ n →
    (subspaceRootsAux n last layer).take m = subspaceRootsAux m last (layer.take m)
  | _, 0, _, _, _ => by simp [subspaceRootsAux]
  | 0, _ + 1, _, _, h => by omega
  | n + 1, m + 1, last, layer, h => by
    rw [subspaceRootsAux, subspaceRootsAux, List.map_take]
    generalize layer.map (fun value ↦ value * value + last * value) = L
    cases L with
    | nil => rfl
    | cons root rest => simp [subspaceRootsAux_take n m root rest (by omega)]

/-- The roots of a smaller count are a prefix of those of a larger count. -/
theorem subspaceRoots_take {m n : Nat} (h : m ≤ n) : (subspaceRoots n).take (m + 1) = subspaceRoots m := by
  rw [subspaceRoots, subspaceRoots, List.take_succ_cons, subspaceRootsAux_take n m _ _ h, ← List.map_take,
    List.take_range, Nat.min_eq_left h]

/-- The normalized subspace polynomials of a smaller count are a prefix of those of a larger count.
So the coordinates of a query at `mu` are the first ones at a larger `mu`. -/
theorem subspaceAt_take {m n : Nat} (h : m ≤ n) (x : K) : (subspaceAt n x).take (m + 1) = subspaceAt m x := by
  have take : ∀ (j : Nat) (L : List (K × K)) (b : K), (subspaceAtAux L b).take j = subspaceAtAux (L.take j) b := by
    intro j L; induction L generalizing j with
    | nil => intro; simp [subspaceAtAux]
    | cons p L ih => intro b; cases j <;> simp [subspaceAtAux, ih]
  rw [subspaceAt, subspaceAt, take, ← List.map_take, subspaceRoots_take h]

private theorem length_subspaceRootsAux : ∀ (n : Nat) (last : K) (layer : List K), layer.length = n →
    (subspaceRootsAux n last layer).length = n
  | 0, _, _, _ => rfl
  | n + 1, last, layer, h => by
    rw [subspaceRootsAux]
    have hl : (layer.map fun value ↦ value * value + last * value).length = n + 1 := by simp [h]
    generalize layer.map (fun value ↦ value * value + last * value) = L at hl
    cases L with
    | nil => simp at hl
    | cons root rest => simp [length_subspaceRootsAux n root rest (by simpa using hl)]

private theorem length_subspaceAt (n : Nat) (x : K) : (subspaceAt n x).length = n + 1 := by
  have aux : ∀ (L : List (K × K)) (b : K), (subspaceAtAux L b).length = L.length := by
    intro L; induction L with
    | nil => intro; rfl
    | cons p L ih => intro b; simp [subspaceAtAux, ih]
  simp [subspaceAt, aux, subspaceRoots, length_subspaceRootsAux]

/-- The doubling step of `novelBasis` up to `count` elements. -/
private def basisStep (count : Nat) (basis : List K) (value : K) : List K :=
  if count ≤ basis.length then basis else basis ++ basis.map (· * value)

private theorem novelBasis_eq (what : List K) (count : Nat) :
    novelBasis what count = (what.foldl (basisStep count) [1]).take count := rfl

private theorem basis_stays {count : Nat} : ∀ (what basis : List K), count ≤ basis.length →
    what.foldl (basisStep count) basis = basis
  | [], _, _ => rfl
  | v :: what, basis, h => by
    rw [List.foldl_cons]
    simp only [basisStep, h, ↓reduceIte]
    exact basis_stays what basis h

private theorem basis_prefix {count : Nat} : ∀ (what basis : List K), basis <+: what.foldl (basisStep count) basis
  | [], _ => List.prefix_refl _
  | v :: what, basis => by
    refine List.IsPrefix.trans ?_ (basis_prefix what _)
    unfold basisStep; split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

private theorem basis_long {count : Nat} : ∀ (what basis : List K), 0 < basis.length →
    count ≤ basis.length * 2 ^ what.length → count ≤ (what.foldl (basisStep count) basis).length
  | [], _, _, h => by simpa using h
  | v :: what, basis, h0, h => by
    rw [List.foldl_cons, basisStep]
    split
    · rwa [basis_stays what basis ‹_›]
    · refine basis_long what _ (by simp; omega) ?_
      rw [List.length_cons, pow_succ] at h
      simpa [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.two_mul] using h

/-- The basis of at most `2 ^ |what|` elements reads only `what`. -/
theorem novelBasis_append {what extra : List K} {count : Nat} (h : count ≤ 2 ^ what.length) :
    novelBasis (what ++ extra) count = novelBasis what count := by
  rw [novelBasis_eq, novelBasis_eq, List.foldl_append,
    basis_stays extra _ (basis_long what [1] (by simp) (by simpa using h))]

/-- The basis of fewer elements is a prefix of the basis of more elements. -/
theorem novelBasis_take (what : List K) {count more : Nat} (h : count ≤ more) :
    (novelBasis what more).take count = novelBasis what count := by
  have key : ∀ (what basis : List K), what.foldl (basisStep count) basis <+: what.foldl (basisStep more) basis ∧
      (count ≤ (what.foldl (basisStep count) basis).length ∨
        what.foldl (basisStep count) basis = what.foldl (basisStep more) basis) := by
    intro what; induction what with
    | nil => intro basis; exact ⟨List.prefix_refl _, .inr rfl⟩
    | cons v what ih =>
      intro basis
      by_cases hb : count ≤ basis.length
      · have hs : basisStep count basis v = basis := by simp only [basisStep, hb, ↓reduceIte]
        rw [List.foldl_cons, List.foldl_cons, hs, basis_stays what basis hb]
        exact ⟨(basis_prefix (count := more) [v] basis).trans (basis_prefix what _), .inl hb⟩
      · have hm : ¬ more ≤ basis.length := by omega
        simp only [List.foldl_cons, basisStep, hb, hm, ↓reduceIte]
        exact ih _
  obtain ⟨hp, hl⟩ := key what [1]
  rw [novelBasis_eq, novelBasis_eq, List.take_take, Nat.min_eq_left h]
  rcases hl with hl | he
  · obtain ⟨t, ht⟩ := hp
    rw [← ht, List.take_append_of_le_length hl]
  · rw [he]

private theorem sum_zipWith_zeros {α : Type} (f : E → α → E) (hf : ∀ b, f 0 b = 0) :
    ∀ (k : Nat) (bs : List α), (List.zipWith f (List.replicate k 0) bs).sum = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: bs => by simp [List.replicate_succ, hf, sum_zipWith_zeros f hf k bs]

private theorem sum_zipWith_append_zeros {α : Type} (f : E → α → E) (hf : ∀ b, f 0 b = 0) :
    ∀ (as : List E) (bs : List α) (k : Nat),
      (List.zipWith f (as ++ List.replicate k 0) bs).sum = (List.zipWith f as bs).sum
  | [], bs, k => by simpa using sum_zipWith_zeros f hf k bs
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, k => by simp [sum_zipWith_append_zeros f hf as bs k]

private theorem zipWith_take_length {α β γ : Type} (f : α → β → γ) :
    ∀ (as : List α) (bs : List β), List.zipWith f as (bs.take as.length) = List.zipWith f as bs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by simp [zipWith_take_length f as bs]

/-- Zero coefficients past the class's count add nothing. -/
theorem novelEval_append_zeros (coefficients : List E) (what : List K) (k : Nat) :
    novelEval (coefficients ++ List.replicate k 0) what = novelEval coefficients what := by
  rw [novelEval, novelEval, sumE_eq_sum, sumE_eq_sum,
    sum_zipWith_append_zeros (fun (p : E) (b : K) ↦ p * ofK b) (fun _ ↦ zero_mul _),
    ← zipWith_take_length, List.length_append, novelBasis_take what (Nat.le_add_right _ _)]

/-- At most `2 ^ |what|` coefficients read only `what`. -/
theorem novelEval_append {coefficients : List E} {what extra : List K} (h : coefficients.length ≤ 2 ^ what.length) :
    novelEval coefficients (what ++ extra) = novelEval coefficients what := by
  rw [novelEval, novelEval, novelBasis_append h]

/-- The final residual check of a class at `mu = m` inside a slot of `mu = n`. The residual has
zeros past its `2 ^ m` coefficients, and any coordinates (masked or not) follow the first `m`
coordinates of the query at `n`. -/
theorem novelEval_pad {m n : Nat} (h : m ≤ n) (residual : List E) (x : K) (k : Nat) (extra : List K)
    (hr : residual.length = 2 ^ m) :
    novelEval (residual ++ List.replicate k 0) ((subspaceAt n x).take m ++ extra) =
      novelEval residual (subspaceAt m x) := by
  have hw : (subspaceAt n x).take m = (subspaceAt m x).take m := by
    rw [← subspaceAt_take h x, List.take_take, Nat.min_eq_left (Nat.le_succ m)]
  have hm : ((subspaceAt m x).take m).length = m := by
    rw [List.length_take, length_subspaceAt]; omega
  rw [novelEval_append_zeros, hw, novelEval_append (by rw [hm, hr]),
    ← novelEval_append (extra := (subspaceAt m x).drop m) (by rw [hm, hr]), List.take_append_drop]

/-- The product of the weight factors of a query along `point`. -/
private def factors (point : List E) (what : List K) (weight : E) : E :=
  (List.zip point what).foldl (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value))) weight

private theorem factors_append_zeros : ∀ (point : List E) (what : List K) (k : Nat) (weight : E),
    factors (point ++ List.replicate k 0) what weight = factors point what weight
  | [], what, k, weight => by
    induction k generalizing what with
    | zero => rfl
    | succ k ih =>
      cases what with
      | nil => simp [factors]
      | cons v what => simpa [factors, List.replicate_succ] using ih what
  | _ :: _, [], _, _ => by simp [factors]
  | c :: point, v :: what, k, weight => by
    simpa [factors] using factors_append_zeros point what k _

private theorem factors_take : ∀ (point : List E) (what : List K) (j : Nat) (weight : E), point.length ≤ j →
    factors point (what.take j) weight = factors point what weight
  | [], _, _, _, _ => by simp [factors]
  | _ :: _, _, 0, _, h => by simp at h
  | _ :: _, [], _ + 1, _, _ => rfl
  | c :: point, v :: what, j + 1, weight, h => by
    simpa [factors] using factors_take point what j _ (by simpa using h)

private theorem factors_zero : ∀ (point : List E) (what : List K), factors point what 0 = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: point, v :: what => by simpa [factors] using factors_zero point what

private theorem inducedWeight_eq (messageLog : Nat) (queries : List Nat) (weights point : List E) :
    inducedWeight messageLog queries weights point = (List.zip weights queries).foldl
      (fun total wq ↦ total + factors point (subspaceAt messageLog (K.ofBits wq.2)) wq.1) 0 := rfl

/-- The point padded with zeros to a larger `mu` keeps the value. Each zero coordinate is the factor
`1`, and the coordinates below `mu` agree. -/
theorem inducedWeight_append_zeros {m n : Nat} (queries : List Nat) (weights point : List E) (k : Nat)
    (hmn : m ≤ n) (hp : point.length ≤ m + 1) :
    inducedWeight n queries weights (point ++ List.replicate k 0) = inducedWeight m queries weights point := by
  simp only [inducedWeight_eq, factors_append_zeros, ← subspaceAt_take hmn, factors_take _ _ _ _ hp]

/-- Zero weights for the queries past the class's count add nothing. -/
theorem inducedWeight_append_zero_weights (messageLog : Nat) (queries extra : List Nat) (weights point : List E)
    (k : Nat) (h : weights.length = queries.length) :
    inducedWeight messageLog (queries ++ extra) (weights ++ List.replicate k 0) point =
      inducedWeight messageLog queries weights point := by
  have tail : ∀ (k : Nat) (extra : List Nat) (total : E), (List.zip (List.replicate k 0) extra).foldl
      (fun total wq ↦ total + factors point (subspaceAt messageLog (K.ofBits wq.2)) wq.1) total = total := by
    intro k; induction k with
    | zero => intros; rfl
    | succ k ih => intro extra total; cases extra <;> simp [List.replicate_succ, factors_zero, ih]
  rw [inducedWeight_eq, inducedWeight_eq, List.zip_append h, List.foldl_append, tail]

/-- `dot` with zero weights past the class's count. -/
theorem dot_append_zeros (weights values extra : List E) (k : Nat) (h : weights.length = values.length) :
    dot (weights ++ List.replicate k 0) (values ++ extra) = dot weights values := by
  have sum : ∀ left right : List E, dot left right = (List.zipWith (· * ·) left right).sum := fun _ _ ↦ by
    rw [dot, List.sum_eq_foldl]
  rw [sum, sum, List.zipWith_append h, List.sum_append, sum_zipWith_zeros _ (fun _ ↦ zero_mul _), add_zero]

private theorem powersFrom_add (base : E) : ∀ (m k : Nat) (acc : E),
    powersFrom acc base (m + k) = powersFrom acc base m ++ powersFrom (acc * base ^ m) base k
  | 0, k, acc => by simp [powersFrom]
  | m + 1, k, acc => by
    rw [Nat.add_right_comm, powersFrom, powersFrom, powersFrom_add base m k, pow_succ', mul_assoc]
    rfl

private theorem length_powersFrom (base : E) : ∀ (count : Nat) (acc : E), (powersFrom acc base count).length = count
  | 0, _ => rfl
  | count + 1, acc => by simp [powersFrom, length_powersFrom base count]

/-- The powers under a thermometer mask, `1` on the class's count and `0` past it. -/
theorem powers_mask (base : E) (m k : Nat) :
    List.zipWith (· * ·) (List.replicate m 1 ++ List.replicate k 0) (powers base (m + k)) =
      powers base m ++ List.replicate k 0 := by
  have ones : ∀ xs : List E, List.zipWith (· * ·) (List.replicate xs.length 1) xs = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  have zeros : ∀ xs : List E, List.zipWith (· * ·) (List.replicate xs.length 0) xs = List.replicate xs.length 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  have hm := length_powersFrom base m 1
  have hk := length_powersFrom base k (1 * base ^ m)
  have h1 := ones (powersFrom 1 base m)
  have h2 := zeros (powersFrom (1 * base ^ m) base k)
  rw [hm] at h1
  rw [hk] at h2
  rw [powers, powersFrom_add, List.zipWith_append (by simp [hm]), h1, h2, powers]

end VerifierCircuit.Proof
