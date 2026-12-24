module

public import Membership.Zk.Compose.Coupling.Read

/-!
# `W`'s masks: the honest prover's draws and the uniform table

The honest prover (`Spec.Membership.proveCellsWith`, `crates/membership/quotient/src/v5z/layout.rs`'s
`masked_witness`) draws `W`'s masks run by run (`wDraws`: the `h = 0` run of every masked lane, of `shortRun` words,
then the `h = 1` run of every masked partner lane, of `2^(inLane n − 1)` or `hRun` words) and stores each in its
lane's entry; `wMasksWith` is that part of the prover, word for word. The zero-knowledge layout reads them from one
table of `2^n` uniform words, each run at its own positions (`wMaskLow`, `wMaskHigh`, `PcsUse.Zk.Layouts`).

**`wTable_sameLaw`**: with fresh uniform words for the prover's draws, `W`'s table has the same law both ways, for
any data, when `hRun ≤ 2^(inLane n − 1)` (`wTable_sameLaw_deployed`: at `2^26` words). Both are `wTable` of the words
the table reads (`wRead`): the prover's runs are uniform on the lists of their lengths (`mapM_draws_zUniformOn`), and
so are the table's words at the runs' positions, which are distinct (the runs lie in distinct blocks of
`2^(inLane n − 1)` words) (`read_zUniformOn`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM.Parameters LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-- **The honest prover's draws of `W`'s masks** (`proveCellsWith`, word for word): each run of `wDraws n` drawn and
stored at its lane, the `h = 0` runs then the `h = 1` runs. -/
def wMasksWith {M : Type → Type} [Monad M] (draw : UInt64 → Nat → M (List K)) (n : Nat) :
    M (Array (Array K) × Array (Array K)) := do
  let (lowDraws, highDraws) := wDraws n
  let mut maskLow : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in lowDraws do
    maskLow := maskLow.set! lane (← draw stream count).toArray
  let mut maskHigh : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in highDraws do
    maskHigh := maskHigh.set! lane (← draw stream count).toArray
  return (maskLow, maskHigh)

/-- **The prover's draws of `W`'s masks are its runs drawn in order, then stored.** -/
theorem wMasksWith_eq {M : Type → Type} [Monad M] [LawfulMonad M] (draw : UInt64 → Nat → M (List K))
    (n : Nat) :
    wMasksWith draw n =
      (fun ab : List (List K) × List (List K) ↦
          (setAll Prod.fst (wDraws n).1 ab.1 (Array.replicate 64 #[]),
            setAll Prod.fst (wDraws n).2 ab.2 (Array.replicate 64 #[]))) <$>
        (do
          let a ← (wDraws n).1.mapM fun e ↦ draw e.2.1 e.2.2
          let b ← (wDraws n).2.mapM fun e ↦ draw e.2.1 e.2.2
          pure (a, b)) := by
  unfold wMasksWith
  rcases h : wDraws n with ⟨low, high⟩
  simp only
  rw [forIn_set_eq Prod.fst (fun e ↦ draw e.2.1 e.2.2) _ (fun _ _ ↦ by simp) low,
    forIn_set_eq Prod.fst (fun e ↦ draw e.2.1 e.2.2) _ (fun _ _ ↦ by simp) high]
  simp only [map_bind, bind_map_left, map_pure]

/-! ## What `W`'s masks read of the uniform table -/

/-- The masked lanes. -/
theorem mem_wMasked {lane : Nat} :
    lane ∈ (List.range 64).filter wLaneMasked ↔ lane < 64 ∧ wLaneMasked lane = true := by
  simp

theorem nodup_wMasked : ((List.range 64).filter wLaneMasked).Nodup := List.nodup_range.filter _

/-- The positions of the `h = 0` run of the draw `e` (lane `e.1`) in the uniform table (`wMaskLow`). -/
def wLowAt (n : Nat) (e : Nat × UInt64 × Nat) (x : Nat) : Nat := e.1 * 2 ^ inLane n + x

/-- The positions of the `h = 1` run of the draw `e` (lane `e.1`) in the uniform table (`wMaskHigh`). -/
def wHighAt (n : Nat) (e : Nat × UInt64 × Nat) (x : Nat) : Nat :=
  e.1 * 2 ^ inLane n + 2 ^ (inLane n - 1) + x

/-- A run read at positions. -/
def runAt {N : Nat} (v : Vector K N) (pos : Nat → Nat) (count : Nat) : List K :=
  (List.range count).map fun x ↦ v.toArray.getD (pos x) 0

/-- **What `W`'s masks read of the uniform table**: the words at each run's positions, run by run. -/
def wRead (n : Nat) (v : Vector K (2 ^ n)) : List (List K) × List (List K) :=
  ((wDraws n).1.map fun e ↦ runAt v (wLowAt n e) e.2.2, (wDraws n).2.map fun e ↦ runAt v (wHighAt n e) e.2.2)

theorem wRead_fst {n : Nat} (v : Vector K (2 ^ n)) :
    (wRead n v).1 = (wDraws n).1.map fun e ↦ runAt v (wLowAt n e) e.2.2 := rfl

theorem wRead_snd {n : Nat} (v : Vector K (2 ^ n)) :
    (wRead n v).2 = (wDraws n).2.map fun e ↦ runAt v (wHighAt n e) e.2.2 := rfl

/-- The runs' positions, in order: `W`'s `h = 0` runs, then its `h = 1` runs. -/
def wPositions (n : Nat) : List Nat :=
  (wDraws n).1.flatMap (fun e ↦ (List.range e.2.2).map (wLowAt n e)) ++
    (wDraws n).2.flatMap fun e ↦ (List.range e.2.2).map (wHighAt n e)

/-- The count of a draw. -/
abbrev drawCount (e : Nat × UInt64 × Nat) : Nat := e.2.2

/-- The words of a list of runs of `Shape`, the runs given by a function. -/
theorem map_mem_shape {α : Type} (count : α → Nat) (l : List α) (f : α → List K)
    (h : ∀ a ∈ l, (f a).length = count a) : l.map f ∈ Shape count l := by
  show List.Forall₂ _ _ _
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  exact h

/-- Runs read at positions, in order, are the words at the positions in order. -/
theorem flatten_map_runAt {α : Type} {N : Nat} (v : Vector K N) (pos : α → Nat → Nat) (count : α → Nat) :
    ∀ l : List α, (l.map fun e ↦ runAt v (pos e) (count e)).flatten =
      readAt (l.flatMap fun e ↦ (List.range (count e)).map (pos e)) v
  | [] => rfl
  | e :: l => by
    rw [List.map_cons, List.flatten_cons, flatten_map_runAt v pos count l, List.flatMap_cons, readAt, readAt,
      List.map_append, List.map_map]
    rfl

section Shape

variable {n : Nat} (hn : hRun ≤ 2 ^ (inLane n - 1))
include hn

theorem seven_le_inLane : 7 ≤ inLane n := by
  by_contra hc
  have : 2 ^ (inLane n - 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [hRun] at hn
  omega

theorem two_pow_inLane : 2 ^ inLane n = 2 * 2 ^ (inLane n - 1) := by
  have := seven_le_inLane hn
  rw [← pow_succ']
  congr 1
  omega

theorem two_pow_n : 2 ^ n = 64 * 2 ^ inLane n := by
  have := seven_le_inLane hn
  rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]
  congr 1
  simp only [inLane, laneFold] at this ⊢
  omega

theorem wDraws_fst_keys : (wDraws n).1.map Prod.fst = (List.range 64).filter wLaneMasked := by
  simp [wDraws, List.map_map, Function.comp_def]

theorem wDraws_snd_keys :
    (wDraws n).2.map Prod.fst = ((List.range 64).filter wLaneMasked).filter (· % 2 = 1) := by
  simp [wDraws, List.map_map, Function.comp_def]

theorem lt_of_mem_wDraws_fst {e : Nat × UInt64 × Nat} (he : e ∈ (wDraws n).1) : e.1 < 64 := by
  have : e.1 ∈ (wDraws n).1.map Prod.fst := List.mem_map_of_mem he
  rw [wDraws_fst_keys hn] at this
  exact (mem_wMasked.mp this).1

theorem lt_of_mem_wDraws_snd {e : Nat × UInt64 × Nat} (he : e ∈ (wDraws n).2) : e.1 < 64 := by
  have : e.1 ∈ (wDraws n).2.map Prod.fst := List.mem_map_of_mem he
  rw [wDraws_snd_keys hn] at this
  exact (mem_wMasked.mp (List.mem_filter.mp this).1).1

theorem count_le_of_mem_wDraws_fst {e : Nat × UInt64 × Nat} (he : e ∈ (wDraws n).1) :
    e.2.2 ≤ 2 ^ (inLane n - 1) := by
  simp only [wDraws, List.mem_map] at he
  obtain ⟨lane, -, rfl⟩ := he
  exact min_le_right _ _

theorem count_le_of_mem_wDraws_snd {e : Nat × UInt64 × Nat} (he : e ∈ (wDraws n).2) :
    e.2.2 ≤ 2 ^ (inLane n - 1) := by
  simp only [wDraws, List.mem_map] at he
  obtain ⟨lane, -, rfl⟩ := he
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hn

/-- The runs of `W`'s draws lie in distinct blocks of `2^(inLane n − 1)` words: block `2 · lane` for the `h = 0` run
of a lane, `2 · lane + 1` for its `h = 1` run. -/
theorem wPositions_eq :
    wPositions n =
      ((wDraws n).1.map (fun e : Nat × UInt64 × Nat ↦ (2 * e.1, e.2.2)) ++
          (wDraws n).2.map fun e : Nat × UInt64 × Nat ↦ (2 * e.1 + 1, e.2.2)).flatMap
        fun e : Nat × Nat ↦ (List.range e.2).map (e.1 * 2 ^ (inLane n - 1) + ·) := by
  have h2 := two_pow_inLane hn
  unfold wPositions
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun e _ ↦ List.map_congr_left fun x _ ↦ ?_
    simp only [wLowAt, h2]
    ring
  · refine List.flatMap_congr fun e _ ↦ List.map_congr_left fun x _ ↦ ?_
    simp only [wHighAt, h2]
    ring

/-- **The runs' positions are distinct.** -/
theorem nodup_wPositions : (wPositions n).Nodup := by
  rw [wPositions_eq hn]
  refine nodup_blocks _ Prod.fst Prod.snd _ ?_ fun e he ↦ ?_
  · rw [List.map_append, List.map_map, List.map_map]
    have e1 : (Prod.fst ∘ fun e : Nat × UInt64 × Nat ↦ (2 * e.1, e.2.2)) = (2 * ·) ∘ Prod.fst := rfl
    have e2 : (Prod.fst ∘ fun e : Nat × UInt64 × Nat ↦ (2 * e.1 + 1, e.2.2)) = (2 * · + 1) ∘ Prod.fst := rfl
    rw [e1, e2, ← List.map_map, ← List.map_map, wDraws_fst_keys hn, wDraws_snd_keys hn]
    refine List.nodup_append.mpr ⟨nodup_wMasked.map fun a b h ↦ by omega,
      (nodup_wMasked.filter _).map fun a b h ↦ by omega, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    omega
  · simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact count_le_of_mem_wDraws_fst hn he'
    · exact count_le_of_mem_wDraws_snd hn he'

/-- **The runs' positions are in the table.** -/
theorem lt_of_mem_wPositions {p : Nat} (hp : p ∈ wPositions n) : p < 2 ^ n := by
  rw [wPositions_eq hn] at hp
  have h := lt_of_mem_blocks (nb := 128) (fun e he ↦ ?_) (fun e he ↦ ?_) hp
  · rw [two_pow_n hn, two_pow_inLane hn]
    omega
  · simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · have := lt_of_mem_wDraws_fst hn he'; dsimp only; omega
    · have := lt_of_mem_wDraws_snd hn he'; dsimp only; omega
  · simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact count_le_of_mem_wDraws_fst hn he'
    · exact count_le_of_mem_wDraws_snd hn he'

/-- **What `W`'s masks read is uniform** on the lists of the runs' lengths. -/
theorem wRead_zUniformOn :
    (wRead n <$> uniformTable n).ZUniformOn (Shape drawCount (wDraws n).1 ×ˢ Shape drawCount (wDraws n).2) := by
  have hprod := Rpm.zUniformOn_prod (mapM_draws_zUniformOn drawCount (wDraws n).1)
    (mapM_draws_zUniformOn drawCount (wDraws n).2)
  have hl1 : ∀ A ∈ Shape drawCount (wDraws n).1, A.flatten.length = ((wDraws n).1.map drawCount).sum :=
    length_flatten_of_shape drawCount _
  have hl2 : ∀ B ∈ Shape drawCount (wDraws n).2, B.flatten.length = ((wDraws n).2.map drawCount).sum :=
    length_flatten_of_shape drawCount _
  refine read_zUniformOn (wRead n) (fun ab ↦ ab.1.flatten ++ ab.2.flatten) hprod.1 hprod.2.1
    (nodup_wPositions hn) (fun _ ↦ lt_of_mem_wPositions hn) (fun v ↦ ⟨?_, ?_⟩) (fun v ↦ ?_) ?_ ?_
  · rw [wRead_fst]
    exact map_mem_shape drawCount (wDraws n).1 _ fun e _ ↦ by simp [runAt]
  · rw [wRead_snd]
    exact map_mem_shape drawCount (wDraws n).2 _ fun e _ ↦ by simp [runAt]
  · show ((wDraws n).1.map fun e ↦ runAt v (wLowAt n e) e.2.2).flatten ++
        ((wDraws n).2.map fun e ↦ runAt v (wHighAt n e) e.2.2).flatten = readAt (wPositions n) v
    rw [flatten_map_runAt v (wLowAt n) drawCount, flatten_map_runAt v (wHighAt n) drawCount, wPositions,
      readAt, readAt, readAt, List.map_append]
  · rintro ⟨A, B⟩ ⟨hA, hB⟩ ⟨A', B'⟩ ⟨hA', hB'⟩ h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hl1 A hA, hl1 A' hA'])
    exact Prod.ext (flatten_injOn drawCount _ hA hA' h1) (flatten_injOn drawCount _ hB hB' h2)
  · rintro ⟨A, B⟩ ⟨hA, hB⟩
    simp only [List.length_append, hl1 A hA, hl2 B hB, wPositions, List.length_flatMap, List.length_map,
      List.length_range]

end Shape

/-! ## The table both ways -/

/-- **`wTable` reads the masks of a lane only at its runs**: the `h = 0` masks of a masked lane below `shortRun`, the
`h = 1` masks of a masked partner lane below its run. -/
theorem wTable_congr {n : Nat} (hn : hRun ≤ 2 ^ (inLane n - 1)) (data : Array K) {A A' B B' : Nat → Array K}
    (hA : ∀ lane < 64, wLaneMasked lane = true → ∀ x < min (shortRun n) (2 ^ (inLane n - 1)),
      (A lane).getD x 0 = (A' lane).getD x 0)
    (hB : ∀ lane < 64, lane % 2 = 1 → partnerMasked (lane / 2) = true →
      ∀ x < (if partnerDense.contains (lane / 2) then 2 ^ (inLane n - 1) else hRun),
        (B lane).getD x 0 = (B' lane).getD x 0) :
    wTable n data A B = wTable n data A' B' := by
  unfold wTable
  dsimp only
  congr 1
  funext i
  have hlane : i.val / 2 ^ inLane n < 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc i.val < 2 ^ n := i.isLt
      _ = 64 * 2 ^ inLane n := two_pow_n hn
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  all_goals first
    | rfl
    | (refine hA _ hlane ?_ _ (by assumption); simp_all [wLaneMasked, partnerMasked])
    | (refine hB _ hlane (by omega) ?_ _ ?_ <;> simp_all [partnerMasked])

/-- Entry `x` of `runAt v pos count` is `v` at `pos x`. -/
theorem runAt_getD {N : Nat} (v : Vector K N) (pos : Nat → Nat) {count x : Nat} (hx : x < count) :
    (runAt v pos count).toArray.getD x 0 = v.toArray.getD (pos x) 0 := by
  simp [runAt, Array.getD_eq_getD_getElem?, hx]

/-- **The layout's `W` is `wTable` of what it reads**, stored as the prover stores its runs. -/
theorem wTable_read {n : Nat} (hn : hRun ≤ 2 ^ (inLane n - 1)) (data : Array K) (v : Vector K (2 ^ n)) :
    wTable n data (wMaskLow n v.toArray) (wMaskHigh n v.toArray) =
      wTable n data ((setAll Prod.fst (wDraws n).1 (wRead n v).1 (Array.replicate 64 #[])).getD · #[])
        ((setAll Prod.fst (wDraws n).2 (wRead n v).2 (Array.replicate 64 #[])).getD · #[]) := by
  refine wTable_congr hn data (fun lane hlane hm x hx ↦ ?_) (fun lane hlane hodd hp x hx ↦ ?_)
  · have hmem : (lane, Spec.Chacha.streamW + lane.toUInt64, min (shortRun n) (2 ^ (inLane n - 1))) ∈
        (wDraws n).1 := by
      simp only [wDraws, List.mem_map, mem_wMasked]
      exact ⟨lane, ⟨hlane, hm⟩, rfl⟩
    have hkeys : ((wDraws n).1.map Prod.fst).Nodup := by rw [wDraws_fst_keys hn]; exact nodup_wMasked
    have h := getD_setAll_map Prod.fst (fun e ↦ runAt v (wLowAt n e) e.2.2) (Array.replicate 64 #[]) hkeys hmem
      (by simpa using hlane)
    simp only at h
    rw [wRead_fst, h, runAt_getD v _ hx]
    unfold wMaskLow
    simp [Array.getD_eq_getD_getElem?, lt_of_lt_of_le hx (min_le_right _ _), wLowAt]
  · have hmem : (lane, Spec.Chacha.streamW + 64 + lane.toUInt64,
        if partnerDense.contains (lane / 2) then 2 ^ (inLane n - 1) else hRun) ∈ (wDraws n).2 := by
      simp only [wDraws, List.mem_map, List.mem_filter, List.mem_range]
      refine ⟨lane, ⟨⟨hlane, ?_⟩, by simpa using hodd⟩, rfl⟩
      simp [wLaneMasked, hp]
    have hkeys : ((wDraws n).2.map Prod.fst).Nodup := by
      rw [wDraws_snd_keys hn]; exact nodup_wMasked.filter _
    have hx' : x < 2 ^ (inLane n - 1) := by split_ifs at hx <;> omega
    have h := getD_setAll_map Prod.fst (fun e ↦ runAt v (wHighAt n e) e.2.2) (Array.replicate 64 #[]) hkeys
      hmem (by simpa using hlane)
    simp only at h
    rw [wRead_snd, h, runAt_getD v _ hx]
    unfold wMaskHigh
    simp [Array.getD_eq_getD_getElem?, hx', wHighAt]

/-- **`W`'s masks: the honest prover's draws and the uniform table have the same law.** With fresh uniform words for
the prover's draws (`draws count uniformWord`), the table `proveCellsWith` commits, `wTable` of the data and of its
runs, has the law of `IsWLayout`'s table, `wTable` of the data and of the masks read from a uniform table
(`wMaskLow`, `wMaskHigh`), for any data, when the short partner runs fit in their half lane
(`hRun ≤ 2^(inLane n − 1)`). -/
theorem wTable_sameLaw {n : Nat} (hn : hRun ≤ 2 ^ (inLane n - 1)) (data : Array K) :
    Rpm.Coins.ZSameLaw
      ((fun mk : Array (Array K) × Array (Array K) ↦ wTable n data (mk.1.getD · #[]) (mk.2.getD · #[])) <$>
        wMasksWith (fun _ count ↦ draws count uniformWord) n)
      ((fun masks : Vector K (2 ^ n) ↦
          wTable n data (wMaskLow n masks.toArray) (wMaskHigh n masks.toArray)) <$> uniformTable n) := by
  have hprod := Rpm.zUniformOn_prod (mapM_draws_zUniformOn drawCount (wDraws n).1)
    (mapM_draws_zUniformOn drawCount (wDraws n).2)
  have hsame := Rpm.Coins.ZSameLaw.of_uniformOn hprod (wRead_zUniformOn hn)
  rw [wMasksWith_eq, Functor.map_map]
  have e : (fun masks : Vector K (2 ^ n) ↦
      wTable n data (wMaskLow n masks.toArray) (wMaskHigh n masks.toArray)) <$> uniformTable n =
      (fun ab : List (List K) × List (List K) ↦
        wTable n data ((setAll Prod.fst (wDraws n).1 ab.1 (Array.replicate 64 #[])).getD · #[])
          ((setAll Prod.fst (wDraws n).2 ab.2 (Array.replicate 64 #[])).getD · #[])) <$>
        (wRead n <$> uniformTable n) := by
    rw [Functor.map_map]
    exact congrArg (· <$> uniformTable n) (funext fun v ↦ wTable_read hn data v)
  rw [e]
  exact zSameLaw_map hsame _

/-- **At the deployed size** (`2^26` words, `IsWLayout`'s). -/
theorem wTable_sameLaw_deployed (data : Array K) :
    Rpm.Coins.ZSameLaw
      ((fun mk : Array (Array K) × Array (Array K) ↦
          wTable (wDataVars + 2) data (mk.1.getD · #[]) (mk.2.getD · #[])) <$>
        wMasksWith (fun _ count ↦ draws count uniformWord) (wDataVars + 2))
      ((fun masks : Vector K (2 ^ (wDataVars + 2)) ↦
          wTable (wDataVars + 2) data (wMaskLow (wDataVars + 2) masks.toArray)
            (wMaskHigh (wDataVars + 2) masks.toArray)) <$> uniformTable (wDataVars + 2)) :=
  wTable_sameLaw (by decide) data

/-- info: 'Membership.Zk.Compose.wTable_sameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wTable_sameLaw

/-- info: 'Membership.Zk.Compose.wTable_sameLaw_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wTable_sameLaw_deployed

end Membership.Zk.Compose

end
