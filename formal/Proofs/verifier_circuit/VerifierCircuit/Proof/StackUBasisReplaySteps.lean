module

public import VerifierCircuit.Proof.StackUWeightReplay
public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.StackUClaims
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption

/-! # The allocation of the weights of the stacked claims

The weight above the window of a column and the weights of the claims on the stack, at what the places of the stack
share at a bounded point, extend an allocated builder and are bounded (`above_partial`, `onStack_partial`). Where the
lookups succeed at a point of `n` coordinates (`BasisFits`), they also run (`above_replay`, `onStack_replay`). Each
keeps the raw constraints (`above_raw`, `onStack_raw`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The lookups of the stacked basis succeed at a stack point of `n` coordinates. The places of the stack fit as a cube,
q_keccak has a place, each place of the stack fits, and the kappa of each grouped place has a window above. -/
structure BasisFits (P : Placements) (n : Nat) : Prop where
  cube : CubeFits P 0 n
  qkeccak : P.commits LeanVM.Protocol.Verifier.qkeccak
  places : ∀ place ∈ cubePlaces P 0, PlaceFits P 0 n place
  windows : ∀ g kappa window carry, Place.grouped g kappa window carry ∈ cubePlaces P 0 →
    ∃ above, P.aboveWindow[kappa]? = some above

/-- The place of a column is a place of the stack. -/
theorem mem_cubePlaces {P : Placements} {column : Nat} {place : Place} (found : P.columns[column]?.join = some place) :
    place ∈ cubePlaces P 0 := by
  simpa [cubePlaces] using List.reduceOption_mem_iff.mpr
    (List.mem_of_getElem? (Option.join_eq_some_iff.mp found))

private theorem place_bound {P : Placements} {s : Builder} (hP : PlacementsBound P s) {column : Nat} {place : Place}
    (found : P.columns[column]?.join = some place) : PlaceBound place s :=
  hP.columns _ (List.mem_of_getElem? (Option.join_eq_some_iff.mp found)) place rfl

private theorem padded_bound {point : List Val} {s : Builder} (h : ListBound point s) (k : Nat) :
    ListBound (point ++ List.replicate k (Val.constant 0)) s := fun v m =>
  (List.mem_append.mp m).elim (h v) fun z => (List.eq_of_mem_replicate z) ▸ constant_bound _ _

private theorem pushed_bound {xs : List Val} {v : Val} {s : Builder} (h : ListBound xs s) (hv : ValBound v s) :
    ListBound (xs ++ [v]) s := fun u m =>
  (List.mem_append.mp m).elim (h u) fun e => (List.mem_singleton.mp e) ▸ hv

theorem above_partial {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s) (column : Nat)
    {shared : At} (hshared : SharedBound shared s) : PartialReplay s (P.above column shared) ValBound := by
  unfold Placements.above
  exact (option_partial hs _).next fun _ b hb sb found =>
    weight_partial hb (hP.grow sb) ((place_bound hP found).grow sb) (hshared.grow sb)

theorem above_replay {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s) {n column : Nat}
    {place : Place} (found : P.columns[column]?.join = some place) (fits : PlaceFits P 0 n place) {shared : At}
    (hshared : SharedBound shared s) (sharedFits : SharedFits P 0 n shared) :
    Replay s (P.above column shared) ValBound := by
  unfold Placements.above
  refine (option_replay hs found (P := fun p _ => p = place) rfl).next fun p b hb sb e => ?_
  subst p
  exact weight_replay hb (hP.grow sb) ((place_bound hP found).grow sb) fits (hshared.grow sb) sharedFits

theorem above_raw (w : Word → UInt64) (base : BaseWords w) (P : Placements) (column : Nat) (shared : At) :
    RawAction w (P.above column shared) := by
  unfold Placements.above
  exact (Reads.option w _).raw.bind fun place => (weight_value w base P [] [] shared [] place).raw

/-- A fold whose each step adds one to `count` adds the length of its list. -/
private theorem foldlM_count {α β : Type} {f : β → α → Build β} (count : β → Nat)
    (step : ∀ v x, BuildReturns (f v x) (fun r => count r = count v + 1)) :
    ∀ (xs : List α) (a : β), BuildReturns (xs.foldlM f a) (fun r => count r = count a + xs.length)
  | [], _ => BuildReturns.pure rfl
  | x :: xs, a => by
    rw [List.foldlM_cons]
    exact (step a x).bind fun r hr => (foldlM_count count step xs r).imp fun _ h => by
      simp only [List.length_cons]; omega

/-- The claims on the stack have one weight each. -/
theorem onStack_length (P : Placements) (claims : List ColumnClaim) (shared : At) :
    BuildReturns (P.onStack claims shared) (fun weights => weights.length = claims.length) := by
  unfold Placements.onStack
  refine (foldlM_count (fun r => r.1.length) ?_ claims _).bind fun r hr => ?_
  · rintro ⟨weights, windows⟩ claim
    refine BuildReturns.skip _ fun place => ?_
    cases place with
    | fixed bits kappa => exact BuildReturns.skip _ fun _ => BuildReturns.pure (by simp)
    | grouped g kappa window carry =>
      dsimp only
      simp only [pure_bind]
      split
      · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure (by simp)
      · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
          BuildReturns.skip _ fun _ => BuildReturns.pure (by simp)
  · obtain ⟨weights, windows⟩ := r
    exact BuildReturns.pure (by simpa using hr)

/-- The weights so far and the windows that the claims share are bounded. -/
private def WeightsBound (r : List Val × List (List Val × Source × Val)) (b : Builder) : Prop :=
  ListBound r.1 b ∧ ∀ e ∈ r.2, ValBound e.2.2 b

private theorem WeightsBound.grow {r : List Val × List (List Val × Source × Val)} {b c : Builder} (h : WeightsBound r b)
    (g : b.values.size ≤ c.values.size) : WeightsBound r c :=
  ⟨listBound_grow h.1 g, fun e m => valBound_grow (h.2 e m) g⟩

/-- The window of a claim at a bounded point is bounded. -/
private theorem claimWindow_replay {s : Builder} (hs : Allocated s) {point above x : List Val}
    (hp : ListBound point s) (ha : ListBound above s) (hx : ListBound x s) :
    Replay s (((point.zip above).zip x).foldlM (fun window ((p, above), x) => do
      let below ← (Val.constant 1).add above
      window.mul (← (← (Val.constant 1).add p).add (← below.mul x))) (Val.constant 1)) ValBound := by
  refine Replay.listFold _ _ (P := ValBound) hs (constant_bound _ _) ?_
  rintro ⟨⟨p, a⟩, y⟩ m b hb sb acc hacc
  have ⟨mpa, my⟩ := List.of_mem_zip m
  have ⟨mp, ma⟩ := List.of_mem_zip mpa
  refine (add_replay hb _ _ (constant_bound _ _) (valBound_grow (ha a ma) sb)).next fun below c hc bc h₁ => ?_
  refine (add_replay hc _ _ (constant_bound _ _) (valBound_grow (hp p mp) (by omega))).next fun q d hd cd h₂ => ?_
  refine (mul_replay hd _ _ (valBound_grow h₁ cd) (valBound_grow (hx y my) (by omega))).next
    fun r e he de h₃ => ?_
  refine (add_replay he _ _ (valBound_grow h₂ de) h₃).next fun t f hf ef h₄ => ?_
  exact mul_replay hf _ _ (valBound_grow hacc (by omega)) h₄

theorem onStack_partial {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s)
    {claims : List ColumnClaim} (hclaims : ∀ c ∈ claims, ListBound c.point s) {shared : At}
    (hshared : SharedBound shared s) : PartialReplay s (P.onStack claims shared) ListBound := by
  unfold Placements.onStack
  refine (PartialReplay.listFold claims _ hs (P := WeightsBound) ⟨by simp [ListBound], by simp⟩ ?_).next
    fun r b hb _ hr => (Replay.pure hb hr.1).partial
  rintro claim mc b hb sb ⟨weights, windows⟩ hr
  refine (option_partial hb _).next fun place c hc bc found => ?_
  have sc : s.values.size ≤ c.values.size := by omega
  have hplace := (place_bound hP found).grow sc
  have hx := (hshared.grow sc).1
  have hr' := hr.grow bc
  cases place with
  | fixed bits kappa =>
    exact (stackedWeight_partial hc hplace (padded_bound (listBound_grow (hclaims claim mc) sc) _) hx).next
      fun v d hd cd hv => (Replay.pure hd ⟨pushed_bound (hr'.grow cd).1 hv, (hr'.grow cd).2⟩).partial
  | grouped g kappa window carry =>
    have tail (fresh : Val) (windows' : List (List Val × Source × Val)) (d : Builder) (hd : Allocated d)
        (cd : c.values.size ≤ d.values.size) (hfresh : ValBound fresh d) (hwindows : ∀ e ∈ windows', ValBound e.2.2 d) :
        PartialReplay d (do
          let wt ← P.weight (.grouped g kappa window carry) shared
          let pr ← fresh.mul wt
          pure (weights ++ [pr], windows')) WeightsBound := by
      refine (weight_partial hd (hP.grow (by omega)) (hplace.grow cd) (hshared.grow (by omega))).next
        fun wt e he de hwt => ?_
      exact (mul_replay he _ _ (valBound_grow hfresh de) hwt).partial.next fun pr f hf ef hpr =>
        (Replay.pure hf ⟨pushed_bound (listBound_grow hr'.1 (by omega)) hpr,
          fun u m => valBound_grow (hwindows u m) (by omega)⟩).partial
    dsimp only
    simp only [pure_bind]
    split
    · rename_i cached
      exact tail _ _ c hc le_rfl (hr'.2 _ (List.mem_of_find?_eq_some cached)) hr'.2
    · refine (option_partial hc _).next fun above d hd cd aboveFound => ?_
      refine (claimWindow_replay hd (listBound_grow (hclaims claim mc) (by omega))
        (listBound_grow (hP.above _ _ aboveFound) (by omega)) (listBound_grow hx cd)).partial.next
        fun fresh e he de hfresh => tail fresh _ e he (by omega) hfresh fun u m => ?_
      rcases List.mem_append.mp m with old | new
      · exact valBound_grow (hr'.2 u old) (by omega)
      · exact (List.mem_singleton.mp new) ▸ hfresh

theorem onStack_replay {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s) {n : Nat}
    (fits : BasisFits P n) {claims : List ColumnClaim} (hclaims : ∀ c ∈ claims, ListBound c.point s)
    (kept : ∀ c ∈ claims, P.commits c.column) (short : ∀ c ∈ claims, c.point.length ≤ n) {shared : At}
    (hshared : SharedBound shared s) (sharedFits : SharedFits P 0 n shared) :
    Replay s (P.onStack claims shared) (fun weights b => ListBound weights b ∧ weights.length = claims.length) := by
  suffices bound : Replay s (P.onStack claims shared) ListBound by
    obtain ⟨weights, b, run, hb, e, hw⟩ := bound
    exact ⟨weights, b, run, hb, e, hw, (onStack_length P claims shared).run run⟩
  unfold Placements.onStack
  refine (Replay.listFold claims _ hs (P := WeightsBound) ⟨by simp [ListBound], by simp⟩ ?_).next
    fun r b hb _ hr => Replay.pure hb hr.1
  rintro claim mc b hb sb ⟨weights, windows⟩ hr
  obtain ⟨place, found⟩ := Option.isSome_iff_exists.mp (kept claim mc)
  refine (option_replay hb found (P := fun p _ => p = place) rfl).next fun p c hc bc e => ?_
  subst p
  have sc : s.values.size ≤ c.values.size := by omega
  have hplace := (place_bound hP found).grow sc
  have hx := (hshared.grow sc).1
  have hr' := hr.grow bc
  have member := mem_cubePlaces found
  have placeFits := fits.places _ member
  cases place with
  | fixed bits kappa =>
    obtain ⟨length, -⟩ := placeFits
    have le := short claim mc
    refine (stackedWeight_replay hc hplace (padded_bound (listBound_grow (hclaims claim mc) sc) _) hx
      ⟨by simp; omega, by simp [sharedFits.point]; omega⟩).next
      fun v d hd cd hv => Replay.pure hd ⟨pushed_bound (hr'.grow cd).1 hv, (hr'.grow cd).2⟩
  | grouped g kappa window carry =>
    obtain ⟨above, aboveFound⟩ := fits.windows g kappa window carry member
    have tail (fresh : Val) (windows' : List (List Val × Source × Val)) (d : Builder) (hd : Allocated d)
        (cd : c.values.size ≤ d.values.size) (hfresh : ValBound fresh d) (hwindows : ∀ e ∈ windows', ValBound e.2.2 d) :
        Replay d (do
          let wt ← P.weight (.grouped g kappa window carry) shared
          let pr ← fresh.mul wt
          pure (weights ++ [pr], windows')) WeightsBound := by
      refine (weight_replay hd (hP.grow (by omega)) (hplace.grow cd) placeFits (hshared.grow (by omega))
        sharedFits).next fun wt e he de hwt => ?_
      exact (mul_replay he _ _ (valBound_grow hfresh de) hwt).next fun pr f hf ef hpr =>
        Replay.pure hf ⟨pushed_bound (listBound_grow hr'.1 (by omega)) hpr,
          fun u m => valBound_grow (hwindows u m) (by omega)⟩
    dsimp only
    simp only [pure_bind]
    split
    · rename_i cached
      exact tail _ _ c hc le_rfl (hr'.2 _ (List.mem_of_find?_eq_some cached)) hr'.2
    · refine (option_replay hc aboveFound (P := fun a _ => a = above) rfl).next fun a d hd cd e => ?_
      subst a
      refine (claimWindow_replay hd (listBound_grow (hclaims claim mc) (by omega))
        (listBound_grow (hP.above _ _ aboveFound) (by omega)) (listBound_grow hx cd)).next
        fun fresh e he de hfresh => tail fresh _ e he (by omega) hfresh fun u m => ?_
      rcases List.mem_append.mp m with old | new
      · exact valBound_grow (hr'.2 u old) (by omega)
      · exact (List.mem_singleton.mp new) ▸ hfresh

theorem onStack_raw (w : Word → UInt64) (base : BaseWords w) (P : Placements) (claims : List ColumnClaim)
    (shared : At) : RawAction w (P.onStack claims shared) := by
  unfold Placements.onStack
  refine (RawAction.fold _ (fun r claim => ?_) claims _).bind fun r => Reads.pure w _ trivial
  obtain ⟨weights, windows⟩ := r
  refine (Reads.option w _).raw.bind fun place => ?_
  cases place with
  | fixed bits kappa =>
    exact (stackedWeight_reads w base bits _ shared.point).raw.bind fun _ => Reads.pure w _ trivial
  | grouped g kappa window carry =>
    have tail (fresh : Val) (windows' : List (List Val × Source × Val)) : RawAction w (do
        let wt ← P.weight (.grouped g kappa window carry) shared
        let pr ← fresh.mul wt
        pure (weights ++ [pr], windows')) :=
      (weight_value w base P [] [] shared [] _).raw.bind fun _ =>
        (mul_reads w base.oneExt base.zeroExt _ _).raw.bind fun _ => Reads.pure w _ trivial
    dsimp only
    simp only [pure_bind]
    split
    · exact tail _ _
    · exact (Reads.option w _).raw.bind fun above =>
        (windowFold_reads w base _ (fun _ _ _ _ => rfl) claim.point above shared.point).raw.bind fun _ => tail _ _

end VerifierCircuit.Proof
