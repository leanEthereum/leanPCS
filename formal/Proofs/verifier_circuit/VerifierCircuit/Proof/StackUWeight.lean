module

public import VerifierCircuit.Proof.StackUAlgebra
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! # The weights of the places of a cube at a point

`atCube` reads as the values that the places of a cube share at the point (`AtReads`). These are the weight of each
candidate of a group above its window and the window coordinates of each kappa (`atCube_reads`). The weight of a place
that reads as a stock placement then reads as `eqAbove` at the whole point (`weight_reads`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout)

private theorem above_value {w : Word → UInt64} {bound : Nat} {above : List Val}
    (h : above.map (eval w) = (List.range above.length).map fun k => if bound ≤ k then 1 else 0) {j : Nat} {a : Val}
    (found : above[j]? = some a) : eval w a = if bound ≤ j then 1 else 0 := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have := congrArg (·[j]?) h
  simp only [List.getElem?_map, found, List.getElem?_range inside, Option.map_some, Option.some.injEq] at this
  exact this

private theorem lookup_value {w : Word → UInt64} {point : List Val} {k : Nat} {x : Val} (found : point[k]? = some x) :
    (point.map (eval w)).getD k 0 = eval w x := by
  simp [List.getD_eq_getElem?_getD, found]

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨y, hy, r⟩ := ih member
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

/-- A window that reads as the coordinates from `v` reads as a cut of `xs` from `v`. -/
private theorem window_values {w : Word → UInt64} {xs : List E} {v width : Nat} {shifted : List Val}
    (h : List.Forall₂ (fun m x => v + m < xs.length ∧ eval w x = xs.getD (v + m) 0) (List.range width) shifted) :
    shifted.map (eval w) = (xs.drop v).take shifted.length := by
  have length := h.length_eq
  simp only [List.length_range] at length
  have fits : v + width ≤ xs.length ∨ width = 0 := by
    rcases Nat.eq_zero_or_pos width with zero | pos
    · exact .inr zero
    · have := (h.get (i := width - 1) (by simp; omega) (by omega)).1
      simp at this
      omega
  apply List.ext_getElem (by simp; omega)
  intro m hm _
  have each := h.get (i := m) (by simp at hm ⊢; omega) (by simpa using hm)
  simp only [List.get_eq_getElem, List.getElem_range] at each
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, each.2, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem each.1, Option.getD_some]

attribute [local instance] lexOrd

/-- The widths that `atCube` takes for the kappas cover the window of each grouped place. -/
private theorem widths_cover {step : Std.TreeMap Source Nat → Place → Std.TreeMap Source Nat}
    (grow : ∀ (widths : Std.TreeMap Source Nat) (g : Nat) (kappa : Source) (window : List Val) (carry : Val), ∃ width,
      (step widths (.grouped g kappa window carry))[kappa]? = some width ∧ window.length ≤ width)
    (keep : ∀ (widths : Std.TreeMap Source Nat) (place : Place) (kappa : Source) (width : Nat),
      widths[kappa]? = some width →
      ∃ width', (step widths place)[kappa]? = some width' ∧ width ≤ width') :
    ∀ (places : List Place) (widths : Std.TreeMap Source Nat) (g : Nat) (kappa : Source) (window : List Val)
      (carry : Val), Place.grouped g kappa window carry ∈ places →
        ∃ width, (places.foldl step widths)[kappa]? = some width ∧ window.length ≤ width := by
  have kept : ∀ (places : List Place) (widths : Std.TreeMap Source Nat) (kappa : Source) (width : Nat),
      widths[kappa]? = some width →
      ∃ width', (places.foldl step widths)[kappa]? = some width' ∧ width ≤ width' := by
    intro places
    induction places with
    | nil => exact fun _ _ width found => ⟨width, found, le_rfl⟩
    | cons place places ih =>
      intro widths kappa width found
      obtain ⟨width', found', le'⟩ := keep widths place kappa width found
      obtain ⟨width'', found'', le''⟩ := ih _ kappa width' found'
      exact ⟨width'', found'', le_trans le' le''⟩
  intro places
  induction places with
  | nil => intro _ _ _ _ _ member; cases member
  | cons place places ih =>
    intro widths g kappa window carry member
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨width, found, le⟩ := grow widths g kappa window carry
      obtain ⟨width', found', le'⟩ := kept places _ kappa width found
      exact ⟨width', found', le_trans le le'⟩
    · exact ih _ g kappa window carry member

/-- The windows of a fold of the widths of the places hold each kappa of a grouped place, with at least the width of
its window. -/
theorem windows_found {step : Std.TreeMap Source Nat → Place → Std.TreeMap Source Nat}
    (grouped : ∀ widths g kappa window carry, step widths (.grouped g kappa window carry) =
      widths.insert kappa (max (widths.getD kappa 0) window.length))
    (fixed : ∀ widths bits kappa, step widths (.fixed bits kappa) = widths)
    {places : List Place} {windows : List (Source × List Val)} {R : Source × Nat → Source × List Val → Prop}
    (rel : List.Forall₂ (fun x out => out.1 = x.1 ∧ R x out)
      (places.foldl step (∅ : Std.TreeMap Source Nat)).toList windows)
    {g : Nat} {kappa : Source} {window : List Val} {carry : Val} (member : .grouped g kappa window carry ∈ places) :
    ∃ width shifted, window.length ≤ width ∧ R (kappa, width) (kappa, shifted) ∧
      (Std.TreeMap.ofList windows compare)[kappa]? = some shifted := by
  obtain ⟨width, found, le⟩ :
      ∃ width, (places.foldl step (∅ : Std.TreeMap Source Nat))[kappa]? = some width ∧ window.length ≤ width := by
    refine widths_cover (fun widths g kappa window carry => ⟨_, by rw [grouped]; exact
      Std.TreeMap.getElem?_insert_self, le_max_right _ _⟩) ?_ places ∅ g kappa window carry member
    intro widths place kappa width found
    cases place with
    | fixed bits k => exact ⟨width, by rw [fixed]; exact found, le_rfl⟩
    | grouped g k window carry =>
      rw [grouped, Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        refine ⟨_, rfl, ?_⟩
        rw [Std.TreeMap.getD_eq_getD_getElem?, found, Option.getD_some]
        exact le_max_left _ _
      · exact ⟨width, found, le_rfl⟩
  obtain ⟨⟨kappa', shifted⟩, memOut, e, holds⟩ :=
    forall₂_mem_left rel (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only at e
  subst e
  have keys : windows.map Prod.fst = (places.foldl step (∅ : Std.TreeMap Source Nat)).toList.map Prod.fst :=
    forall₂_map_eq (rel.imp fun _ _ h => h.1)
  have distinct : windows.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have := Std.TreeMap.distinct_keys_toList (t := places.foldl step (∅ : Std.TreeMap Source Nat))
    rw [← List.pairwise_map (R := fun a b => ¬ compare a b = .eq)] at this ⊢
    rwa [keys]
  exact ⟨width, shifted, le, holds, Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self distinct memOut⟩

/-- The places of cube `cube` that `atCube` reads. These are the committed columns for the stack (cube 0), else the
blocks of bus side `cube`. -/
def cubePlaces (P : Placements) (cube : Nat) : List Place :=
  if cube = 0 then P.columns.reduceOption else (P.sides[cube]?.map (·.toList.flatten)).getD []

/-- The weights that a group shares read at `xs`. For each candidate `U` of the group, a multiple of
`2^(size + width)`, `eqEval` of its bits and the coordinates from `size + width` up. -/
def CandidateReads (w : Word → UInt64) (value : Source → Nat) (xs : List E) (group : Group) (highs : Vector Val 2) :
    Prop :=
  ∀ (c : Fin 2) (U : Nat), group.high[c] ≠ [] →
    group.high[c].map (eval w) = LeanVM.Protocol.Verifier.selectorPoint U group.high[c].length →
    2 ^ (value group.kappa + group.width) ∣ U →
    eval w highs[c] = LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.Verifier.selectorPoint (U >>> (value group.kappa
                                                                                                       + group.width))
      (xs.length - (value group.kappa + group.width))) (xs.drop (value group.kappa + group.width))

/-- The values that the places of a cube share read at the point `xs`. These are the point, the weights of the
candidates of each group, and for each grouped place a window of the coordinates from its size, at least as long as its
window bits. -/
structure AtReads (w : Word → UInt64) (value : Source → Nat) (groups : List Group) (places : List Place)
    (shared : At) (xs : List E) : Prop where
  point : shared.point.map (eval w) = xs
  highs : ∀ (g : Nat) (group : Group), groups[g]? = some group → ∃ highs, shared.highs[g]? = some highs ∧
    CandidateReads w value xs group highs
  windows : ∀ g kappa window carry, Place.grouped g kappa window carry ∈ places → ∃ win,
    shared.windows[kappa]? = some win ∧ window.length ≤ win.length ∧
      win.map (eval w) = (xs.drop (value kappa)).take win.length

/-- `atCube` reads as the values that the places of the cube share at the whole point, where the placements read as the
stock placements of a class. -/
theorem atCube_value (w : Word → UInt64) (base : BaseWords w) (P : Placements) (cube : Nat) (point : List Val) :
    Reads w (P.atCube cube point) (fun shared => ∀ value l, PlacementsReads w value P l →
      AtReads w value (P.groups[cube]?.getD []) (cubePlaces P cube) shared (point.map (eval w))) := by
  unfold Placements.atCube
  refine (Reads.option w P.groups[cube]?).bind (fun groups => ?_)
    (Q := fun groups shared => ∀ value l, PlacementsReads w value P l →
      AtReads w value groups (cubePlaces P cube) shared (point.map (eval w)))
    fun groups shared found h value l reads => by rw [found]; exact h value l reads
  refine (Reads.forall₂ groups (R := fun group highs => ∀ value l, PlacementsReads w value P l →
      CandidateReads w value (point.map (eval w)) group highs) fun group _ => ?_).bind
    (fun highs => ?_) (Q := fun highs shared => List.Forall₂ (fun group highs => ∀ value l,
      PlacementsReads w value P l → CandidateReads w value (point.map (eval w)) group highs) groups highs →
        ∀ value l, PlacementsReads w value P l → AtReads w value groups (cubePlaces P cube) shared (point.map (eval w)))
    fun highs shared h k => k h
  · refine (Reads.option w P.aboveWindow[group.kappa]?).bind (fun above => ?_)
      (Q := fun above highs => ∀ value : Source → Nat, above.map (eval w) =
        (List.range above.length).map (fun k => if value group.kappa ≤ k then 1 else 0) →
          CandidateReads w value (point.map (eval w)) group highs)
      fun above highs found k value l reads => k value (reads.above _ _ found)
    refine (Reads.forall₂ (List.range point.length) (R := fun k mk => (k < group.width → eval w mk = 0) ∧
      (group.width ≤ k → ∃ a, above[k - group.width]? = some a ∧ eval w mk = eval w a * (point.map (eval w)).getD k 0))
      fun k _ => ?_).bind (fun masked => ?_) (Q := fun masked highs => List.Forall₂ (fun k mk =>
        (k < group.width → eval w mk = 0) ∧ (group.width ≤ k → ∃ a, above[k - group.width]? = some a ∧
          eval w mk = eval w a * (point.map (eval w)).getD k 0)) (List.range point.length) masked →
        ∀ value : Source → Nat, above.map (eval w) =
          (List.range above.length).map (fun k => if value group.kappa ≤ k then 1 else 0) →
            CandidateReads w value (point.map (eval w)) group highs) fun masked highs h k => k h
    · split
      · exact Reads.pure w _ ⟨fun _ => eval_constant w 0, fun h => absurd h (by omega)⟩
      · refine (Reads.option w above[k - group.width]?).bind (fun a => (Reads.option w point[k]?).bind
          (fun x => mul_reads w base.oneExt base.zeroExt a x)
          (Q := fun x mk => eval w mk = eval w a * eval w x)
          (R := fun mk => ∃ x, point[k]? = some x ∧ eval w mk = eval w a * eval w x) fun x mk hx hm => ⟨x, hx, hm⟩)
          fun a mk ha ⟨x, hx, hm⟩ => ⟨fun h => absurd h (by omega), fun _ => ⟨a, ha, by rw [hm, lookup_value hx]⟩⟩
    · refine (Reads.vectorMapM group.high (Reads.forall₂ group.high.toList (R := fun bits h => bits ≠ [] →
        (List.take point.length bits).length = point.length ∧ point.length = masked.length ∧
        eval w h = LeanVM.Protocol.Verifier.eqEval (List.zipWith (· + ·) (List.replicate point.length 0)
          ((List.take point.length bits).map (eval w))) (masked.map (eval w))) fun bits _ => ?_)).imp
        fun highs h masks value aboveRead => ?_
      · split
        · rename_i empty
          exact Reads.pure w _ fun nonempty => absurd (List.isEmpty_iff.mp empty) nonempty
        · refine (stackedWeight_reads w base _ _ _).imp fun h ⟨l1, l2, e⟩ _ =>
            ⟨by simpa using l1, by simpa using l2, ?_⟩
          simpa using e
      · intro c U nonempty bitsRead aligned
        obtain ⟨takeLength, maskedLength, weight⟩ := forall₂_vector h c nonempty
        have maskedValues : masked.map (eval w) =
            List.replicate (min (value group.kappa + group.width) (point.map (eval w)).length) 0 ++
              (point.map (eval w)).drop (value group.kappa + group.width) := by
          rw [← range_mask, List.length_map]
          refine forall₂_map_eq (masks.imp fun k mk ⟨low, high⟩ => ?_)
          by_cases below : k < group.width
          · rw [low below]
            simp [show ¬ value group.kappa + group.width ≤ k by omega]
          · obtain ⟨a, found, e⟩ := high (by omega)
            rw [e, above_value aboveRead found]
            by_cases le : value group.kappa ≤ k - group.width
            · simp [le, show value group.kappa + group.width ≤ k by omega]
            · simp [le, show ¬ value group.kappa + group.width ≤ k by omega]
        have bits : (List.take point.length group.high[c]).map (eval w) =
            LeanVM.Protocol.Verifier.selectorPoint U (point.map (eval w)).length := by
          rw [List.map_take, bitsRead, selectorPoint_take _ _ _ (by simp at takeLength; omega), List.length_map]
        rw [weight, bits, maskedValues,
          show point.length = (LeanVM.Protocol.Verifier.selectorPoint U (point.map (eval w)).length).length
          by simp [LeanVM.Protocol.Verifier.selectorPoint], zipWith_zeros, eqEval_aligned _ _ _ aligned]
  · rw [show ∀ (a b : Build (List Place)) (jp : List Place → Build At),
      (if cube = 0 then a >>= jp else b >>= jp) = (if cube = 0 then a else b) >>= jp from
        fun a b jp => by split <;> rfl]
    have placesRead : Reads w (if cube = 0 then pure P.columns.reduceOption
        else (fun x => x.toList.flatten) <$> liftM P.sides[cube]?) (· = cubePlaces P cube) := by
      split
      · rename_i zero
        exact Reads.pure w _ (by simp [cubePlaces, zero])
      · rename_i nonzero
        exact (Reads.option w P.sides[cube]?).map _ fun sides found => by simp [cubePlaces, nonzero, found]
    refine placesRead.bind (fun places => ?_) (Q := fun places shared => places = cubePlaces P cube →
      List.Forall₂ (fun group highs => ∀ value l, PlacementsReads w value P l →
        CandidateReads w value (point.map (eval w)) group highs) groups highs →
          ∀ value l, PlacementsReads w value P l → AtReads w value groups (cubePlaces P cube) shared
            (point.map (eval w))) fun places shared e k => k e
    dsimp only
    refine (Reads.forall₂ _ (R := fun (x : Source × Nat) (out : Source × List Val) => out.1 = x.1 ∧
      ∃ kappa, P.kappas[x.1]? = some kappa ∧ List.Forall₂ (fun m y => ∀ v, OneHotReads w kappa.oneHot v →
        v + m < point.length ∧ eval w y = (point.map (eval w)).getD (v + m) 0) (List.range x.2) out.2)
      fun x _ => ?_).bind (fun windows => Reads.pure w _ (P := (· = _)) rfl) ?_
    · refine (Reads.option w P.kappas[x.1]?).bind (fun kappa => ?_) (Q := fun kappa out => out.1 = x.1 ∧
        List.Forall₂ (fun m y => ∀ v, OneHotReads w kappa.oneHot v → v + m < point.length ∧
          eval w y = (point.map (eval w)).getD (v + m) 0) (List.range x.2) out.2)
        fun kappa out found ⟨e, rel⟩ => ⟨e, kappa, found, rel⟩
      refine (Reads.forall₂ (List.range x.2) (R := fun m y => ∀ v, OneHotReads w kappa.oneHot v →
        v + m < point.length ∧ eval w y = (point.map (eval w)).getD (v + m) 0) fun m _ => ?_).bind
        (fun shifted => Reads.pure w (x.1, shifted) (P := (· = (x.1, shifted))) rfl)
        fun shifted out rel e => by subst e; exact ⟨rfl, rel⟩
      refine (Reads.forall₂ _ (R := fun k y => point[k + m]? = some y) fun k _ => Reads.option w _).bind
        (fun values => oneHotSelect_value w base kappa.oneHot values) fun values y rel ⟨length, pick⟩ v onehot => ?_
      obtain ⟨low, below, _⟩ := onehot
      have count : kappa.oneHot.high + 1 - kappa.oneHot.low = kappa.oneHot.entries.length := by
        unfold OneHot.high
        omega
      have index : v - kappa.oneHot.low < values.length := by omega
      have found := rel.get (i := v - kappa.oneHot.low) (by simp; omega) index
      simp only [List.get_eq_getElem, List.getElem_range'] at found
      rw [show kappa.oneHot.low + 1 * (v - kappa.oneHot.low) + m = v + m by omega] at found
      refine ⟨(List.getElem?_eq_some_iff.mp found).1, ?_⟩
      rw [pick v ⟨low, below, ‹_›⟩, ← List.getElem_eq_getD default, lookup_value found]
    · intro windows shared rel e placesEq candidates value l reads
      subst e
      refine ⟨rfl, fun g group found => forall₂_lookup (candidates.imp fun _ _ h => h value l reads) found,
        fun g kappa window carry member => ?_⟩
      rw [← placesEq] at member
      obtain ⟨width, shifted, le, ⟨oneHot, kappaFound, shiftedRead⟩, found⟩ :=
        windows_found (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) rel member
      have onehot := reads.kappas _ _ kappaFound
      refine ⟨shifted, found, by rw [← shiftedRead.length_eq]; simpa using le,
        window_values (shiftedRead.imp fun m y h => ?_)⟩
      obtain ⟨inside, e⟩ := h _ onehot
      exact ⟨by simpa using inside, e⟩

/-- `atCube` reads as the values that the places of the cube share at the whole point. -/
theorem atCube_reads (w : Word → UInt64) (base : BaseWords w) {value : Source → Nat} {P : Placements} {l : Layout}
    (reads : PlacementsReads w value P l) (cube : Nat) (point : List Val) :
    Reads w (P.atCube cube point) (fun shared =>
      AtReads w value (P.groups[cube]?.getD []) (cubePlaces P cube) shared (point.map (eval w))) :=
  (atCube_value w base P cube point).imp fun _ h => h value l reads

/-- The weight of a place reads as `p.eqAbove xs` at the whole point, where the shared values read at `xs`, for each
stock placement `p` that the place reads as. A fixed place needs an index aligned to its size, since its factors below
the size are `1 + bit`. -/
theorem weight_value (w : Word → UInt64) (base : BaseWords w) (P : Placements) (groups : List Group)
    (places : List Place) (shared : At) (xs : List E) (place : Place) :
    Reads w (P.weight place shared) (fun v => ∀ value l, PlacementsReads w value P l →
      AtReads w value groups places shared xs → ∀ p : Placement, PlaceReads w value groups place p → place ∈ places →
        2 ^ p.variableCount ∣ p.index → eval w v = p.eqAbove xs) := by
  cases place with
  | fixed bits kappa =>
    unfold Placements.weight
    refine (Reads.option w P.aboveWindow[kappa]?).bind (fun above => (aboveMasked_reads w base above shared.point).bind
      (fun m => stackedWeight_reads w base bits _ m) (R := fun v => ∃ m : List Val,
        m.map (eval w) = List.zipWith (· * ·) (above.map (eval w)) (shared.point.map (eval w)) ∧
        bits.length = shared.point.length ∧ shared.point.length = m.length ∧
        eval w v = LeanVM.Protocol.Verifier.eqEval (List.zipWith (· + ·) (List.replicate shared.point.length 0)
          (bits.map (eval w))) (m.map (eval w)))
      fun m v hm ⟨l1, l2, e⟩ => ⟨m, hm, by simpa using l1, by simpa using l2, by simpa using e⟩) ?_
    rintro above v found ⟨m, masks, bitsLength, maskedLength, e⟩ value l reads sharedReads p ⟨size, bitsRead⟩ _ aligned
    have point := sharedReads.point
    have aboveRead := reads.above _ _ found
    have fits : shared.point.length ≤ above.length := by
      have := congrArg List.length masks
      simp only [List.length_map, List.length_zipWith] at this
      omega
    rw [e, masks, aboveRead, point, zipWith_above (value kappa) _ xs (by simp) (by simp [← point]; omega), bitsRead,
      show shared.point.length = (LeanVM.Protocol.Verifier.selectorPoint p.index bits.length).length by
        simp [LeanVM.Protocol.Verifier.selectorPoint, bitsLength], zipWith_zeros,
      show bits.length = xs.length by rw [← point, bitsLength, List.length_map], size,
      eqEval_aligned _ _ _ aligned, Placement.eqAbove]
  | grouped g kappa window carry =>
    unfold Placements.weight
    refine (Reads.option w shared.highs[g]?).bind (fun hs => ?_) (Q := fun hs v => ∃ win',
      shared.windows[kappa]? = some win' ∧ eval w v = (eval w carry * (eval w hs[1] + eval w hs[0]) + eval w hs[0]) *
        LeanVM.Protocol.Verifier.eqEval (window.map (eval w)) (win'.map (eval w))) ?_
    · refine (Reads.option w shared.windows[kappa]?).bind (fun win' => ?_) (Q := fun win' v => eval w v =
        (eval w carry * (eval w hs[1] + eval w hs[0]) + eval w hs[0]) *
          LeanVM.Protocol.Verifier.eqEval (window.map (eval w)) (win'.map (eval w))) ?_
      · refine (eqFold_reads w base _ (fun _ _ _ => rfl) window win').bind (fun within => ?_)
          (Q := fun within v => eval w v = (eval w carry * (eval w hs[1] + eval w hs[0]) + eval w hs[0]) *
            eval w within) fun within v hw hv => by rw [hv, hw]
        exact (mux_reads w base carry hs[1] hs[0]).bind (fun mx => mul_reads w base.oneExt base.zeroExt mx within)
          fun mx v hm hv => by rw [hv, hm]
      · exact fun win' v found hv => ⟨win', found, hv⟩
    rintro hs v found ⟨win', winFound', hv⟩ value l reads sharedReads p placeReads member _
    obtain ⟨size, group, c, U, W, groupFound, nonempty, carryRead, highRead, windowRead, windowFits, widths, alignedU,
      index⟩ := placeReads
    obtain ⟨highs, highsFound, candidates⟩ := sharedReads.highs g group groupFound
    obtain ⟨win, winFound, winLength, winRead⟩ := sharedReads.windows g kappa window carry member
    have high := candidates c U nonempty highRead (by rw [widths]; exact alignedU)
    rw [highsFound, Option.some.injEq] at found
    rw [winFound, Option.some.injEq] at winFound'
    subst found winFound'
    rw [hv, winRead, windowRead, eqEval_take_right _ _ _ (by simpa [LeanVM.Protocol.Verifier.selectorPoint] using
                                                              winLength),
      ← eqEval_take_right _ _ window.length (by simp [LeanVM.Protocol.Verifier.selectorPoint]), size,
      ← eqAbove_grouped p U W window.length xs windowFits alignedU index, ← size]
    rw [widths, ← size] at high
    have carried : eval w carry * (eval w highs[1] + eval w highs[0]) + eval w highs[0] = eval w highs[c] := by
      rw [carryRead]
      match c with
      | 0 => simp
      | 1 =>
        simp only [ite_true, one_mul]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rfl
    rw [carried, high, mul_comm]

end VerifierCircuit.Proof
