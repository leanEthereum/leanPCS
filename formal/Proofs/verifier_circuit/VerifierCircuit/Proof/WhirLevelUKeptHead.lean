module

public import VerifierCircuit.Proof.WhirLevelUKeptEnd
public import VerifierCircuit.Proof.WhirLevelUKeptSteps
import LeanPcs.Field

/-! # The last level of the class against the stock's last level up to its openings -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A run, then a pure result. -/
private theorem BackRunU.bindPure {α β : Type} {w : Word → UInt64} {t u : Transcript} {roots : Roots}
    {back : Bytes} {p : VerifierProgram α} {x : α} (f : α → β) (hp : BackRunU w t u roots [] back p x) :
    BackRunU w t u roots [] back (p >>= fun a => Pure.pure (f a)) (f x) :=
  hp.bind (k := fun a => Pure.pure (f a)) (BackRunU.pure w u (roots ++ []) (f x))

/-- The stock's last level after its fold rounds is the residual step, then the queries after the first sample and
the openings. -/
private theorem residual_then {β : Type} {m n : Nat} (four : 4 * m = n) (height : Nat) {count : Nat}
    (positive : 0 < count) (index : Nat) (f : List E → List Nat → List (List K) → β) :
    (VerifierProgram.readScalars n >>= fun folded =>
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits >>= fun _ =>
      sampleQueries height count >>= fun queries =>
      VerifierProgram.queryOpenings index queries >>= fun words => Pure.pure (f folded queries words)) =
    (stockResidual m >>= fun r => sampleQueriesFrom height count r.2 >>= fun queries =>
      VerifierProgram.queryOpenings index queries >>= fun words => Pure.pure (f r.1 queries words)) := by
  subst four
  rw [sampleQueries_first height positive]
  simp only [stockResidual, VerifierProgram.bind_assoc']
  rfl

/-- A sum with a list of zeros keeps the other list up to the length of the zeros. -/
private theorem zipWith_zeros {f : E → E → E} (hf : ∀ b, f 0 b = b) :
    ∀ {zs ys : List E}, (∀ z ∈ zs, z = 0) → List.zipWith f zs ys = ys.take zs.length
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | z :: zs, y :: ys, h => by
    rw [List.zipWith_cons_cons, h z (by simp), hf, zipWith_zeros hf fun x hx => h x (by simp [hx])]
    simp

/-- The residual sum over a zero residual is the new residual, zero padded. -/
private theorem residual_pad {zs rs : List E} {n m : Nat} (zeros : ∀ z ∈ zs, z = 0) (fits : rs.length ≤ zs.length)
    (tail : ∀ x ∈ rs.drop n, x = 0) :
    ∃ k, List.zipWith (· + ·) zs rs ++ zs.drop m = rs.take n ++ List.replicate k 0 := by
  have hr : rs.drop n = List.replicate (rs.drop n).length 0 := List.eq_replicate_iff.mpr ⟨rfl, tail⟩
  have hz : zs.drop m = List.replicate (zs.drop m).length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun z hz => zeros z (List.mem_of_mem_drop hz)⟩
  rw [zipWith_zeros zero_add zeros, List.take_of_length_le fits]
  refine ⟨(rs.drop n).length + (zs.drop m).length, ?_⟩
  conv_lhs => rw [← List.take_append_drop n rs]
  rw [List.replicate_add, List.append_assoc, ← hr, ← hz]

/-- The coordinate sum over zero coordinates is a prefix of the subspace values `S`, then some values. -/
private theorem coords_prefix {S : List K} {zs ys : List E} {n mu muTop : Nat} (zeros : ∀ z ∈ zs, z = 0)
    (hmu : mu ≤ muTop) (hlen : mu ≤ zs.length) (hys : ys = (S.take muTop).map ofK) :
    ∃ extra, List.zipWith (fun a b => a + 1 * b) zs ys ++ zs.drop n = (S.take mu ++ extra).map ofK := by
  have hz : zs.drop n = List.replicate (zs.drop n).length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun z hz => zeros z (List.mem_of_mem_drop hz)⟩
  rw [zipWith_zeros (fun b => by rw [zero_add, one_mul]) zeros, hys, ← List.map_take, List.take_take]
  obtain ⟨d, hd⟩ : ∃ d, min zs.length muTop = mu + d := ⟨_, (Nat.add_sub_cancel' (le_min hlen hmu)).symm⟩
  refine ⟨(S.drop mu).take d ++ List.replicate (zs.drop n).length 0, ?_⟩
  rw [hd, List.take_add, List.map_append, List.map_append, List.map_append, List.map_replicate,
    LeanVM.Parameters.ofK_zero, List.append_assoc, ← hz]

/-- Level `k`, the last level of the class `c`. The runs of the units of the level, the fold rounds `pt`, the
residual with its first `2 ^ mu` scalars, the query positions `xs` and the openings of the leaves `leaf`, read as the
stock's last level up to its openings from the stock state `ss`. The other units read nothing, `λ` reads zero, and the
state `st'` after the level reads as what the stock's last level reads. -/
theorem levelRuns_head {w : Word → UInt64} (base : BaseWords w) {c : Config} {lanes k muTop rounds : Nat}
    {st st' : FoldState} {slot : Level} {t u₁ u₂ u₃ u₄ u v : Transcript} {ss : WhirState} {roots : Roots}
    {l : LeanVM.Parameters.Whir.Level} {back : Bytes} {claim₁ first₁ first lambda : Val}
    {pt res positions values : List Val} {xs extra : List Nat} {leaf : Nat → List K}
    (hk : k + 1 = c.folds.length) (hl : c.levels[k]? = some l) (hm : LevelMatchU w c lanes k st ss roots)
    (hstart : (st.folds ++ pt).length = c.folds.sum) (hmu : 2 ≤ classMu c k)
    (hmuTop : classMu c k ≤ muTop) (hmuRounds : classMu c k ≤ rounds)
    (fold : BackRunU w t u₁ roots [] [] (sumcheck (eval w st.claim) 3 (List.replicate l.fold none))
      (pt.map (eval w), eval w claim₁))
    (residual : BackRunU w u₁ u₂ roots [] [] (stockResidual (2 ^ classMu c k / 4))
      ((res.map (eval w)).take (4 * (2 ^ classMu c k / 4)), eval w first₁))
    (hresLength : 2 ^ classMu c k ≤ res.length) (hresZero : ∀ x ∈ res.drop (2 ^ classMu c k), eval w x = 0)
    (hresFits : res.length ≤ st.residual.length)
    (next : BackRunU w u₂ u₃ roots [] [] (Pure.pure ()) ()) (hfirst : eval w first = eval w first₁)
    (queries : FrontRunU w u₃ u₄ (sampleQueriesFrom (classHeight c k) l.queries (eval w first)) xs)
    (hcount : 0 < l.queries) (hpos : positions.map (eval w) = (xs ++ extra).map eOfNat)
    (lam : BackRunU w u₄ u roots [] [] (Pure.pure ()) ()) (hlam : eval w lambda = 0)
    (rows : BackRunU w u v roots [] [] (Pure.pure ()) ())
    (opens : BackRunU w v v roots [] back (VerifierProgram.queryOpenings k xs) (xs.map leaf))
    (hvl : values.length = positions.length)
    (hvals : values.map (eval w) = (xs ++ extra).map fun q =>
      foldRow (if k = 0 then (leaf q).reverse.map ofK else extRow (leaf q)) (pt.map (eval w)))
    (claim : eval w st'.claim = eval w claim₁)
    (glued₀ : lambda = .constant 0 → st'.glued = st.glued)
    (glued : lambda ≠ .constant 0 → ∃ g, st'.glued = st.glued ++ [g] ∧ g.lam = lambda)
    (folds : st'.folds = st.folds ++ pt)
    (residualSum : st'.residual.map (eval w) = List.zipWith (· + ·) (st.residual.map (eval w))
      (res.map (eval w)) ++ (st.residual.drop res.length).map (eval w))
    (hlast : eval w slot.last = 1) (hslots : xs.length ≤ st.values.length)
    (hslotsNormalized : xs.length ≤ st.normalized.length) (hrounds : ∀ cs ∈ st.normalized, cs.length = rounds)
    (sums : ∃ normalized, SlotCoords w muTop positions normalized ∧ normalized.length = positions.length ∧
      ∀ j v₀ cs₀, st.values[j]? = some v₀ → st.normalized[j]? = some cs₀ →
        ∀ y ys, values[if j < values.length then j else 0]? = some y →
          normalized[if j < values.length then j else 0]? = some ys →
        ∃ v cs, st'.values[j]? = some v ∧ st'.normalized[j]? = some cs ∧
          eval w v = eval w v₀ + eval w slot.last * eval w y ∧
          cs.map (eval w) = List.zipWith (fun a b => a + eval w slot.last * b) (cs₀.map (eval w))
            (ys.map (eval w)) ++ (cs₀.drop ys.length).map (eval w)) :
    ∃ last, BackRunU w t v roots [] back (stockLastHead c.logN k l ss) last ∧ LastMatchU w c st' last := by
  have hmuSum : classMu c k = c.logN - c.folds.sum := by rw [classMu, hk, List.take_length]
  have halphas : (ss.alphas ++ pt.map (eval w)).length = c.folds.sum := by
    rw [hm.alphas, ← List.map_append, List.length_map, hstart]
  have four : 4 * (2 ^ classMu c k / 4) = 2 ^ classMu c k := Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 hmu)
  have hheight : classHeight c k = classMu c k + l.logInvRate := by
    simp [classHeight, Config.logInvRates, hl]
  rw [hheight, hfirst] at queries
  refine ⟨⟨{ ss with claim := eval w claim₁, alphas := ss.alphas ++ pt.map (eval w) }, pt.map (eval w),
    (res.map (eval w)).take (4 * (2 ^ classMu c k / 4)), xs, xs.map leaf⟩, ?_, ?_⟩
  · rw [stockLastHead, hm.claim]
    refine fold.then ?_
    dsimp only
    rw [halphas, ← hmuSum, residual_then four _ hcount]
    refine residual.then (BackRunU.skip next (BackRunU.front queries ?_))
    exact BackRunU.skip lam (BackRunU.skip rows (BackRunU.bindPure _ opens))
  obtain ⟨normalized, hcoords, hnl, hsum⟩ := sums
  have hglued : GluedReadsU w c.logN st'.glued ss.glued := by
    by_cases h0 : lambda = .constant 0
    · rw [glued₀ h0]
      exact hm.glued
    · obtain ⟨g, hg, hgl⟩ := glued h0
      rw [hg]
      exact GluedReadsU.zero base hm.glued g (hgl ▸ hlam)
  have hres : ∃ m, st'.residual.map (eval w) = (res.map (eval w)).take (4 * (2 ^ classMu c k / 4)) ++
      List.replicate m 0 := by
    rw [residualSum, List.map_drop]
    refine residual_pad (fun z hz => ?_) (by simpa using hresFits) fun x hx => ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hm.residual y hy
    · rw [four, ← List.map_drop] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hresZero y hy
  refine ⟨claim.symm, (by rw [folds, hstart] : st'.folds.length = c.folds.sum).ge, ?_, ?_, hglued, ?_, hres,
    by simp, ?_⟩
  · show ss.alphas ++ pt.map (eval w) = _
    rw [folds, ← hstart, List.take_length, List.map_append, hm.alphas]
  · rw [folds, ← hstart, List.drop_length]
    simp
  · show ((res.map (eval w)).take (4 * (2 ^ classMu c k / 4))).length = _
    rw [List.length_take, List.length_map, four, ← hmuSum]
    exact min_eq_left hresLength
  intro j q row hq hrow
  change xs[j]? = some q at hq
  change (xs.map leaf)[j]? = some row at hrow
  have hj : j < xs.length := (List.getElem?_eq_some_iff.mp hq).1
  obtain rfl : row = leaf q := by
    rw [List.getElem?_map, hq] at hrow
    exact (Option.some.inj hrow).symm
  have hplen : positions.length = (xs ++ extra).length := by simpa using congrArg List.length hpos
  have hjv : j < values.length := by rw [hvl, hplen, List.length_append]; omega
  have hjn : j < normalized.length := by rw [hnl, hplen, List.length_append]; omega
  have hjs : j < st.values.length := by omega
  have hjc : j < st.normalized.length := by omega
  obtain ⟨v, cs, hv, hcs, hvv, hcsv⟩ := hsum j _ _ (List.getElem?_eq_getElem hjs) (List.getElem?_eq_getElem hjc)
    values[j] normalized[j] (by rw [ite_eq_left hjv]; exact List.getElem?_eq_getElem hjv)
    (by rw [ite_eq_left hjv]; exact List.getElem?_eq_getElem hjn)
  have hy : eval w values[j] = foldRow (if k = 0 then (leaf q).reverse.map ofK else extRow (leaf q))
      (pt.map (eval w)) := by
    have := congrArg (·[j]?) hvals
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjv, List.getElem?_append_left hj, hq,
      Option.map_some] at this
    exact Option.some.inj this
  have hys : normalized[j].map (eval w) = ((subspaceAt muTop (K.ofBits q)).take muTop).map ofK := by
    have := congrArg (·[j]?) (hcoords (xs ++ extra) hpos)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjn, List.getElem?_append_left hj, hq,
      Option.map_some] at this
    exact Option.some.inj this
  refine ⟨v, cs, hv, hcs, ?_, muTop, ?_⟩
  · show _ = foldRow _ (pt.map (eval w))
    rw [hvv, hm.values _ (List.getElem_mem hjs), hlast, zero_add, one_mul, hy, ← hk]
    simp only [Nat.add_eq_right]
  have hmem := List.getElem_mem hjc
  obtain ⟨more, hmore⟩ := coords_prefix (n := normalized[j].length) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact hm.normalized _ hmem x hx) hmuTop
    (by rw [List.length_map, hrounds _ hmem]; exact hmuRounds) hys
  refine ⟨more, hmuSum ▸ hmuTop, ?_⟩
  rw [hcsv, hlast, List.map_drop, ← hmuSum, hmore]

end VerifierCircuit.Proof
