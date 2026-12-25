module

public import PcsUse.Zk.Step.RunIdealHit
public import LeanVM.Pcs.Zk.Step.RunIdealPlant

/-!
# The run against the ideal opening: a planted tree

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealPlant.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`plant_step_proved`: the step S1 of `RunIdealSteps.lean`. From states of size `N` with the
invariant of the simulator, an event computed after `plant` is at most as likely as an event
computed after a uniform point, plus `plantErr N`.

* `prEvent_bind_le_uniform`: an event after a draw against an event after a uniform value, for a
  relation between the draws and the values that holds at each value with probability at most
  that of the value.
* `prEvent_oodCoord_eq`: the coordinate read from a uniform state takes a value with probability
  at most `2^-192`.
* `sized3_of_mem_support_runS`: a computation of cost `Q` takes states of size `N`, the rooted
  states counted, to states of size `N + Q`.
* `held_of_mem_support`, `runS_held`: the calls of `π` at the inputs of a point leave them edges
  of the simulator (`Held`), and are answered again alike.
* `prEvent_point_eq_le`, `prEvent_not_capFree_le`: from new inputs the point takes a value, no
  answer of the capacity of the inputs (`CapFree`), with probability at most `2^-192` for each
  coordinate, and an answer has that capacity with probability at most `2^-512` for each.
* `prEvent_not_ready_once_le`: the inputs of the point of a fresh root are new but with
  probability the size of the states over `2^320`, counted once for all the coordinates.
* `plantRun`, `runS_plantStep`, `gameEnv_plant_run`: the step as the planted tree, then the calls
  of the point once.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost cost_bind cost_pure blocks)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## An event after a draw against a uniform value -/

/-! ## A coordinate takes a value -/

/-! ## The rooted states of the simulator -/

/-! ## The calls of a point, on the whole support -/

/-- The calls of `π` at a list of inputs, the first apart. -/
theorem runS_mapM_perm_cons {ι : Type} (u : ι → KeccakState) (b : ι) (bs : List ι) (s : RomSim)
    (c : RomCache) :
    runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
      simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
        (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
          runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
  rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
  simp only [bind_map_left, bind_pure_comp, runS_map]

/-- **The calls of `π` at a list of inputs keep the answers of the simulator and leave the inputs
answered** with the coordinates they give. -/
theorem held_of_mem_support {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache)
      (w : (List E × RomSim) × RomCache),
      w ∈ support (runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c) →
      (∀ x y, Common.forwardLookup s.edges x = some y →
        Common.forwardLookup w.1.2.edges x = some y) ∧
        Held w.1.2 (bs.map fun b ↦ state320Equiv (u b)) w.1.1
  | [], s, c, w, hw => by
    rw [List.mapM_nil, runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ h ↦ h, List.Forall₂.nil⟩
  | b :: bs, s, c, w, hw => by
    rw [runS_mapM_perm_cons] at hw
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at hw
    obtain ⟨w₁, hw₁, v, hv, rfl⟩ := hw
    obtain ⟨hk₁, hx₁⟩ := simStep_forward_support hw₁
    obtain ⟨hk, hheld⟩ := held_of_mem_support u bs w₁.1.2 w₁.2 v hv
    exact ⟨fun x y h ↦ hk x y (hk₁ x y h), List.Forall₂.cons ⟨w₁.1.1, hk _ _ hx₁, rfl⟩ hheld⟩

/-- **Inputs that the simulator answers are answered again alike**, and nothing changes. -/
theorem runS_held {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (zs : List E) (s : RomSim) (c : RomCache),
      Held s (bs.map fun b ↦ state320Equiv (u b)) zs →
      runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c = pure ((zs, s), c)
  | [], zs, s, c, h => by
    obtain rfl := List.forall₂_nil_left_iff.mp h
    rw [List.mapM_nil, runS_pure]
  | b :: bs, zs, s, c, h => by
    obtain ⟨z, zs', ⟨y, hy, rfl⟩, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [runS_mapM_perm_cons, simStep_hit c hy, pure_bind, runS_held u bs zs' s c hrest, map_pure]

/-! ## The calls of a point, from new inputs -/

/-- **The calls of `π` at new inputs of one capacity are answered outside it**, except with
probability `2^-512` for each. -/
theorem prEvent_not_capFree_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ CapFree cap w.1.2 (bs.map fun b ↦ state320Equiv (u b))] ≤
        bs.length * (1 / 2 ^ 512) := by
  intro bs
  induction bs with
  | nil =>
    intro s c _ _ _
    exact (prEvent_eq_zero_of_forall_not _ _ fun w h ↦
      h fun x hx ↦ absurd hx List.not_mem_nil).le.trans zero_le
  | cons b bs ih =>
    intro s c hnd hcap hready
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_perm_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _ (fun y : Common.KState320 ↦ y.2 = cap) _
      (ε := bs.length * (1 / 2 ^ 512)) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      have hr := ready_next (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy
      refine (prEvent_mono_of_support _ _ _ fun v hv hbad hfree ↦ hbad ?_).trans
        (ih (next y).1 (next y).2 hnd' (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr)
      intro x' hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨y, (held_of_mem_support u bs _ _ v hv).1 _ _ (by
          rw [(hnext y).1]
          exact forwardLookup_cons_self _ _ _), hy⟩
      · exact hfree x' hx'
    · calc _ ≤ (1 / 2 ^ 512 : ℝ≥0∞) + bs.length * (1 / 2 ^ 512) :=
            add_le_add (prEvent_cap_eq cap) le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * (1 / 2 ^ 512) := by
          rw [List.length_cons]
          push_cast
          ring

/-- **The point of new inputs of one capacity takes a value**, no answer of that capacity, with
probability at most `2^-192` for each coordinate. -/
theorem prEvent_point_eq_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache) (target : List E),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          w.1.1 = target ∧ CapFree cap w.1.2 (bs.map fun b ↦ state320Equiv (u b))] ≤
        (1 / 2 ^ 192) ^ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro s c target _ _ _
    rw [List.length_nil, pow_zero]
    exact prEvent_le_one _
  | cons b bs ih =>
    intro s c target hnd hcap hready
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_perm_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    cases target with
    | nil =>
      refine (prEvent_bind_le_of_forall_le _ _ _ (ε := 0) fun y ↦ ?_).trans zero_le
      rw [prEvent_map]
      exact (prEvent_eq_zero_of_forall_not _ _ fun v h ↦ List.cons_ne_nil _ _ h.1).le
    | cons z tl =>
      refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _
        (fun y : Common.KState320 ↦ oodCoord (state320Equiv.symm y) = z ∧ y.2 ≠ cap) _
        (ε := (1 / 2 ^ 192) ^ bs.length) (fun y hy ↦ ?_) fun y hy ↦ ?_).trans ?_
      · rw [prEvent_map]
        have hr := ready_next (hcap _ List.mem_cons_self) hxn
          (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
          (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) (hnext y).1 (hnext y).2.1
          (hnext y).2.2 hy.2
        refine (prEvent_mono _ _ _ fun v hv ↦ ?_).trans
          (ih (next y).1 (next y).2 tl hnd' (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr)
        exact ⟨(List.cons.inj hv.1).2, fun x' hx' ↦ hv.2 x' (List.mem_cons_of_mem _ hx')⟩
      · rw [prEvent_map]
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun v hv hq ↦ hy ?_
        obtain ⟨y', hy', hcapy⟩ := hq.2 _ List.mem_cons_self
        have hyy : Common.forwardLookup v.1.2.edges (state320Equiv (u b)) = some y :=
          (held_of_mem_support u bs _ _ v hv).1 _ _ (by
            rw [(hnext y).1]
            exact forwardLookup_cons_self _ _ _)
        rw [hyy] at hy'
        obtain rfl := Option.some.inj hy'
        exact ⟨(List.cons.inj hq.1).1, hcapy⟩
      · calc _ ≤ (1 / 2 ^ 192 : ℝ≥0∞) * (1 / 2 ^ 192) ^ bs.length :=
              mul_le_mul' ((prEvent_mono _ _ _ fun y hy ↦ hy.1).trans (prEvent_oodCoord_eq z))
                le_rfl
          _ = (1 / 2 ^ 192) ^ (b :: bs).length := (pow_succ' _ _).symm

/-! ## The inputs of the point of a fresh root -/

/-! ## The cost of the step -/

/-- **The height of the planted tree** on an admitted layout: at least one and at most `30`, for
a point of at most `32` coordinates. -/
theorem zkHeight_succ {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) :
    ∃ k, zkHeight n logInvRate = k + 1 ∧ k + 1 ≤ 30 ∧ n + 2 ≤ 32 := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv.zk
  have hh := levelHeight_first hv.zk hl
  have hz : zkHeight n logInvRate = levelHeight (n + 2) first.whir := by
    simp only [zkHeight, zkLevels, hl, Option.getD_some, List.head?_cons, Option.map_some]
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hv.zk
  dsimp only at h1 h2 h3 h4
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  exact ⟨n - 5 + logInvRate, by omega, by omega, by omega⟩

/-- **The cost of a planted tree and its point twice** on an admitted layout is at most
`plantCost`. -/
theorem plantStep_cost {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) :
    Common.QueryCostAtMost (plantStep n logInvRate) callCost plantCost := by
  obtain ⟨k, hk, hk30, hn⟩ := zkHeight_succ hv
  have hp : 2 ^ zkHeight n logInvRate ≤ 2 ^ 30 := by
    rw [hk]
    exact Nat.pow_le_pow_right (by norm_num) hk30
  unfold plantStep
  refine cost_bind (a := 2 ^ 30) (b := 64) ((plantLevels_callCost _).mono hp) (fun _ ↦ ?_)
    (by unfold plantCost; norm_num)
  refine cost_bind (a := 32) (b := 32)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) (by omega)
  exact cost_bind (a := 32) (b := 0)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ cost_pure _ 0) (by omega)

/-! ## The step as a planted tree and the calls of its point -/

/-- **The planted tree, then the calls of the point of its root**: the levels and the cache after
the tree, with the point, the simulator and the cache after the calls. -/
noncomputable def plantRun (shape : Shape) (height : Nat) (s : RomSim) (c : RomCache) :
    ProbComp ((List (Array Digest320) × RomCache) × ((List E × RomSim) × RomCache)) :=
  (((List.range (2 ^ height)).mapM fun _ ↦ uniformDigest.toProbComp) >>= fun leaves ↦
      levelsRun height leaves.toArray c) >>= fun t ↦
    (fun w ↦ (t, w)) <$> runS ((List.range shape.n).mapM fun b ↦
      oodCoord <$> lazyOps.perm (oodInput shape (rootAt height t.1) b)) s t.2

/-- **The run of `plantStep`**: the second point is the first, each of its inputs being an edge
of the simulator after the first calls. -/
theorem runS_plantStep (n logInvRate : Nat) (s : RomSim) (c : RomCache) :
    runS (plantStep n logInvRate) s c =
      (fun z ↦ (((z.1.1.toArray, z.2.1.1, z.2.1.1), z.2.1.2), z.2.2)) <$>
        plantRun ⟨n + 2, logInvRate⟩ (zkHeight n logInvRate) s c := by
  unfold plantStep plantRun
  simp only [oodPointWith_eq]
  rw [runS_bind, runS_plantLevels, bind_map_left, map_bind]
  refine bind_congr fun t ↦ ?_
  dsimp only
  rw [plantedRoot_toArray, Functor.map_map, runS_bind, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun w hw ↦ ?_
  have hheld := (held_of_mem_support _ _ _ _ w hw).2
  rw [runS_bind, runS_held _ _ _ _ _ hheld, pure_bind, runS_pure]
  rfl

/-- The answer and the state that `plant` leaves, from a run of `plantRun`. -/
def plantOut {n : Nat} (st : GState n)
    (z : (List (Array Digest320) × RomCache) × ((List E × RomSim) × RomCache)) :
    (List E × List E) × GState n :=
  ((z.2.1.1, z.2.1.1), ({ st.1 with levels := z.1.1.toArray }, (z.2.1.2, z.2.2)))

/-- **The step `plant` of the environment** is `plantRun`, read by `plantOut`. -/
theorem gameEnv_plant_run (choice : EnvChoice) (st : GState choice.n) :
    (gameEnv plainBase choice .plant).run st =
      plantOut st <$> plantRun ⟨choice.n + 2, choice.logInvRate⟩
        (zkHeight choice.n choice.logInvRate) st.2.1 st.2.2 := by
  rw [gameEnv_run, gameMove_plant_run, runS_bind, runS_plantStep]
  simp only [runS_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- **What `plant` leaves on the whole support**, where the invariant of the simulator is kept:
`PlantPost` at the point of the answer. -/
theorem plantOut_post {choice : EnvChoice}
    (hvalid : ZkLayout.Valid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) :
    ∀ z ∈ support (plantRun ⟨choice.n + 2, choice.logInvRate⟩
        (zkHeight choice.n choice.logInvRate) st.2.1 st.2.2),
      SimInv z.2.1.2 z.2.2 → ∃ u, PlantPost choice N st (plantOut st z) u := by
  intro z hz hinv
  have hsz : Sized3 (N + plantCost) z.2.1.2 z.2.2 := by
    refine sized3_of_mem_support_runS _ (plantStep_cost hvalid) hs
      (((z.1.1.toArray, z.2.1.1, z.2.1.1), z.2.1.2), z.2.2) ?_
    rw [runS_plantStep, support_map]
    exact Set.mem_image_of_mem _ hz
  simp only [plantRun, mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨t, -, w, hw, rfl⟩ := hz
  obtain ⟨hlen, hget⟩ := (held_of_mem_support _ _ _ _ w hw).2.getD
  rw [List.length_map, List.length_range] at hlen
  obtain ⟨u, hu⟩ := exists_ofFn_eq w.1.1 hlen
  refine ⟨u, ?_⟩
  unfold PlantPost PointAt plantOut
  refine ⟨hu.symm, hu.symm, rfl, ⟨List.length_ofFn, fun b hb ↦ ?_⟩, hsz, hinv⟩
  obtain ⟨y, hy1, hy2⟩ := hget b (by rw [List.length_map, List.length_range]; exact hb)
  rw [List.getElem_map, List.getElem_range] at hy1
  exact ⟨y, hy1, by rw [hu]; exact hy2⟩

/-- **The point of the planted root takes a value**, its inputs new after the tree and no answer
of their capacity, with probability at most `2^-192` for each coordinate. -/
theorem plantRun_point_le (shape : Shape) (hn : shape.n ≤ 256) (height : Nat) (s : RomSim)
    (c : RomCache) (target : List E) :
    Pr{let z ← plantRun shape height s c}[
        Ready s z.1.2 (oodInputs shape (rootAt height z.1.1)) ∧ z.2.1.1 = target ∧
          CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs shape (rootAt height z.1.1))] ≤
      (1 / 2 ^ 192) ^ shape.n := by
  unfold plantRun
  refine prEvent_bind_le_of_forall_le _ _ _ fun t ↦ ?_
  rw [prEvent_map]
  by_cases hr : Ready s t.2 (oodInputs shape (rootAt height t.1))
  · have := prEvent_point_eq_le (oodInput shape (rootAt height t.1)) Common.KState320.zero.2
      (List.range shape.n) s t.2 target (oodInputs_nodup shape hn _) (oodInputs_cap shape _) hr
    rw [List.length_range] at this
    exact (prEvent_mono _ _ _ fun w hw ↦ hw.2).trans this
  · exact (prEvent_eq_zero_of_forall_not _ _ fun w hw ↦ hr hw.1).le.trans zero_le

/-- **The inputs of the point of the planted root are new and answered outside their capacity**
but for the root not being a fresh answer of `H`, an input of its point not being new, or an
answer of the zero capacity. -/
theorem plantRun_not_ready_le (shape : Shape) (hn : shape.n ≤ 256) {N : Nat} {s : RomSim}
    {c : RomCache} (hs : Sized N s c) (k : Nat) :
    Pr{let z ← plantRun shape (k + 1) s c}[
        ¬(Ready s z.1.2 (oodInputs shape (rootAt (k + 1) z.1.1)) ∧
          CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs shape (rootAt (k + 1) z.1.1)))] ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (((N + 2 ^ (k + 1) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
          (shape.n : ℝ≥0∞) * (1 / 2 ^ 512) := by
  obtain ⟨hsE, L, hLN, hL⟩ := hs
  unfold plantRun
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦
      ¬Ready s t.2 (oodInputs shape (rootAt (k + 1) t.1))) _
    (ε := (shape.n : ℝ≥0∞) * (1 / 2 ^ 512)) fun t ht ↦ ?_).trans (add_le_add ?_ le_rfl)
  · rw [prEvent_map]
    have hr := not_not.mp ht
    have := prEvent_not_capFree_le (oodInput shape (rootAt (k + 1) t.1)) Common.KState320.zero.2
      (List.range shape.n) s t.2 (oodInputs_nodup shape hn _) (oodInputs_cap shape _) hr
    rw [List.length_range] at this
    exact (prEvent_mono _ _ _ fun w hw hfree ↦ hw ⟨hr, hfree⟩).trans this
  · exact plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬Ready s c' (oodInputs shape root))
      (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320)
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_ready_once_le shape hn s hsE c2 key L2 hL2 hM2)
      k c L hL (by omega)

/-! ## S1 -/

/-- **The planted point against a uniform point** (`plant_step_proved`). From states of size `N` with
the invariant of the simulator, an event computed after `plant` is at most as likely as an event
computed after a uniform point, plus `plantErr N`, if it is so for each answer of `plant` with
what `plant` leaves (`PlantPost`), up to `η`, and up to `η'` more at the points outside `P`,
which is paid only as often as a uniform point is outside `P`. -/
theorem plant_step_proved {choice : EnvChoice}
    (hvalid : ZkLayout.Valid choice.n choice.logInvRate)
    {N : Nat} (st : GState choice.n) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (K : (List E × List E) × GState choice.n → ProbComp Prop)
    (G : (Fin (choice.n + 2) → E) → ProbComp Prop) (P : (Fin (choice.n + 2) → E) → Prop)
    (η η' : ℝ≥0∞)
    (h : ∀ w ∈ support ((gameEnv plainBase choice .plant).run st), ∀ u, PlantPost choice N st w u →
      (P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η) ∧
        (¬P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η + η')) :
    Pr{let b ← (gameEnv plainBase choice .plant).run st >>= K}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= G}[b] + η +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬P u] * η' + ENNReal.ofReal (plantErr N) := by
  obtain ⟨k, hk, hk30, hn32⟩ := zkHeight_succ hvalid
  have hn : (⟨choice.n + 2, choice.logInvRate⟩ : Shape).n ≤ 256 := by
    show choice.n + 2 ≤ 256
    omega
  have hpost := plantOut_post hvalid st hs
  rw [gameEnv_plant_run] at h ⊢
  rw [bind_map_left]
  refine prEvent_bind_le_uniform _ _ G P
    (fun z u ↦ (Ready st.2.1 z.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
        (rootAt (zkHeight choice.n choice.logInvRate) z.1.1)) ∧
      CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
        (rootAt (zkHeight choice.n choice.logInvRate) z.1.1))) ∧
      PlantPost choice N st (plantOut st z) u) (fun u ↦ ?_) ?_
    fun z hz u hR ↦ h _ (by rw [support_map]; exact Set.mem_image_of_mem _ hz) u hR.2
  · rw [card_point_inv]
    refine (prEvent_mono _ _ _ fun z hz ↦ ?_).trans
      (plantRun_point_le _ hn _ _ _ (List.ofFn u))
    exact ⟨hz.1.1, hz.2.1, hz.1.2⟩
  · refine (prEvent_mono_of_support _ _
      (fun z ↦ ¬(Ready st.2.1 z.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
          (rootAt (zkHeight choice.n choice.logInvRate) z.1.1)) ∧
        CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
          (rootAt (zkHeight choice.n choice.logInvRate) z.1.1))) ∨ ¬SimInv z.2.1.2 z.2.2)
      fun z hz hno ↦ ?_).trans ((prEvent_or_le _ _ _).trans ?_)
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      obtain ⟨u, hu⟩ := hpost z hz hc.2
      exact hno ⟨u, hc.1, hu⟩
    · have hroot := plantRun_not_ready_le ⟨choice.n + 2, choice.logInvRate⟩ hn hs.1 k
        (s := st.2.1) (c := st.2.2)
      rw [← hk] at hroot
      have hsim := simInv_kept_proved (plantStep choice.n choice.logInvRate) (plantStep_cost hvalid) hs
        hinv
      rw [runS_plantStep, prEvent_map] at hsim
      have h0 : (0 : ℝ) ≤ invErr N plantCost := by unfold invErr; positivity
      rw [plantErr, ENNReal.ofReal_add (by positivity) h0]
      refine add_le_add (hroot.trans ?_) hsim
      rw [hk]
      exact plantErr_terms_le hk30 hn32

end LeanPcs.Zk.Masked

end
