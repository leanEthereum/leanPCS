-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimLayout
import RecCircuit.IvSimSeed
import RecCircuit.IvSimSponge

/-!
# Post-seed cell isolation (`SafePost`), known regions (`KnownRoles`), `seed_unique_fwd`, and `fpos` injectivity

Proves the structural properties needed by `IvSimCompile` and `IvCheck`:
1. `KnownRoles` / `RegionsKnown`: every region registered by `compileM` is one of the 16 fixed
   template regions (giving disjointness of `xorPolyL`, `sumPolyL`, and `chiB 0` roles by `decide`).
2. `SafePost lo hi`: after the seed sponge creates IV constants `[lo, hi)`, every subsequent builder
   operation never writes any value in `[lo, hi)` to `cell`, preserves `RegionsKnown`, `PackZeroOut`,
   and existing `rowRegion`/`regions`/`logWidth`, and keeps `producer.size` monotone.
3. `seed_unique_fwd`: after `keccak256` on the seed message, each IV constant `lo + j` (`j < 256`)
   appears in at most one `.forward` slot in `cell`, `RegionsKnown` holds, `packZero = none`, and
   every output digest bit is `≥ hi`.
4. `fpos_inj_of_completeValues`: `fpos` is injective on `{ p < rows * 16 | s.produced[p] ≠ NONE }`
   directly from `c.completeValues` (`valueOk`), `KLive.prodBi`, and `freeReads` never appearing
   in `s.produced`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder LeanVM.Parameters

namespace IvSim

/-! ## Known template regions and role disjointness -/

def KnownRoles (roles : Array Formula) : Prop :=
  roles = Builder.k0Roles ∨ roles = Builder.k1Roles ∨ roles = Builder.kdRoles ∨
  roles = Builder.kprepRoles ∨ roles = Builder.xorRoles 16 ∨ roles = Builder.bitRoles 16 ∨
  roles = Builder.copyRoles 16 ∨ roles = Builder.packRoles 16 ∨ roles = Builder.topRoles 16 ∨
  roles = Builder.endedRoles .mul 16 ∨ roles = Builder.endedRoles .add 16 ∨
  roles = Builder.forwardedRoles .mul 16 ∨ roles = Builder.forwardedRoles .add 16 ∨
  roles = Builder.portRoles 16 3 ∨ roles = Builder.portRoles 16 4 ∨
  roles = Array.replicate 16 Builder.spare

def RegionsKnown (s : St) : Prop :=
  ∀ i < s.regions.size, KnownRoles (s.regions.getD i default).roles

private def regionRoleDisjCheck (roles : Array Formula) : Bool :=
  ((List.range 16).all fun rx =>
    (List.range 16).all fun rs =>
      (List.range 5).all fun yc =>
        !(roles.getD rx .forward == .expr (Ctx.xorPolyL rx) &&
          decide (5 ≤ rs) &&
          roles.getD rs .forward == .expr (Ctx.sumPolyL (rs - 5)) &&
          rx + 1 == rs - 5 + yc)) &&
  ((List.range 16).all fun rx =>
    (List.range 16).all fun rc =>
      (List.range 5).all fun x' =>
        !(roles.getD rx .forward == .expr (Ctx.xorPolyL rx) &&
          roles.getD rc .forward == .expr (Builder.chiB 0).build &&
          rx + 1 == x')) &&
  ((List.range 16).all fun rs =>
    (List.range 16).all fun rc =>
      !(decide (5 ≤ rs) &&
        roles.getD rs .forward == .expr (Ctx.sumPolyL (rs - 5)) &&
        roles.getD rc .forward == .expr (Builder.chiB 0).build))

private theorem regionRoleDisjCheck_of_known {roles : Array Formula} (h : KnownRoles roles) :
    regionRoleDisjCheck roles = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem knownRoles_xor_sum_ne {roles : Array Formula} (h : KnownRoles roles)
    {rx rs yc : ℕ} (hrx : rx < 16) (hrs : rs < 16) (hrs5 : 5 ≤ rs) (hyc : yc < 5)
    (hx : roles.getD rx .forward = .expr (Ctx.xorPolyL rx))
    (hs : roles.getD rs .forward = .expr (Ctx.sumPolyL (rs - 5))) :
    rx + 1 ≠ rs - 5 + yc := by
  have hc := regionRoleDisjCheck_of_known h
  unfold regionRoleDisjCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc
  have h1 := hc.1.1 rx hrx rs hrs yc hyc
  intro heq
  simp [hx, hrs5, hs, heq] at h1

theorem knownRoles_xor_chi_ne {roles : Array Formula} (h : KnownRoles roles)
    {rx rc x' : ℕ} (hrx : rx < 16) (hrc : rc < 16) (hx' : x' < 5)
    (hx : roles.getD rx .forward = .expr (Ctx.xorPolyL rx))
    (hc0 : roles.getD rc .forward = .expr (Builder.chiB 0).build) :
    rx + 1 ≠ x' := by
  have hc := regionRoleDisjCheck_of_known h
  unfold regionRoleDisjCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc
  have h1 := hc.1.2 rx hrx rc hrc x' hx'
  intro heq
  simp [hx, hc0, heq] at h1

theorem knownRoles_sum_chi_false {roles : Array Formula} (h : KnownRoles roles)
    {rs rc : ℕ} (hrs : rs < 16) (hrc : rc < 16) (hrs5 : 5 ≤ rs)
    (hs : roles.getD rs .forward = .expr (Ctx.sumPolyL (rs - 5)))
    (hc0 : roles.getD rc .forward = .expr (Builder.chiB 0).build) : False := by
  have hc := regionRoleDisjCheck_of_known h
  unfold regionRoleDisjCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc
  have h1 := hc.2 rs hrs rc hrc
  simp [hrs5, hs, hc0] at h1

private theorem k0_k1_low5_ne_fwd {xp : ℕ} (hxp : xp < 5) :
    Builder.k0Roles.getD xp .forward ≠ .forward ∧ Builder.k1Roles.getD xp .forward ≠ .forward := by
  interval_cases xp <;> decide +kernel

/-! ## `Outside`, `PackZeroOut`, and `SafePost` -/

/-- A value is outside the seed IV constant range `[lo, hi)`. -/
def Outside (lo hi v : ℕ) : Prop := v < lo ∨ hi ≤ v

theorem outside_of_ge {lo hi v : ℕ} (h : hi ≤ v) : Outside lo hi v := Or.inr h
theorem outside_of_lt {lo hi v : ℕ} (h : v < lo) : Outside lo hi v := Or.inl h

/-- `s.packZero`, if initialized, is `Outside lo hi`. -/
def PackZeroOut (lo hi : ℕ) (s : St) : Prop :=
  ∀ z, s.packZero = some z → Outside lo hi z

/-- Relation between states after the seed sponge: `producer.size` grows, `logWidth` is unchanged,
existing `rowRegion` and `regions` are preserved, any newly added region has `KnownRoles`, `PackZeroOut`
is preserved, and any changed `cell` slot receives a value `Outside lo hi`. -/
structure SafePost (lo hi : ℕ) (s s' : St) : Prop where
  prodLe : s.producer.size ≤ s'.producer.size
  logEq : s'.logWidth = s.logWidth
  rrLe : s.rowRegion.size ≤ s'.rowRegion.size
  rrEq : ∀ i < s.rowRegion.size, s'.rowRegion.getD i 0 = s.rowRegion.getD i 0
  regLe : s.regions.size ≤ s'.regions.size
  regEq : ∀ i < s.regions.size, s'.regions.getD i default = s.regions.getD i default
  regNew : ∀ i, s.regions.size ≤ i → i < s'.regions.size → KnownRoles (s'.regions.getD i default).roles
  pzOut : PackZeroOut lo hi s → PackZeroOut lo hi s'
  cellOut : ∀ p, s'.cell.getD p NONE ≠ s.cell.getD p NONE → Outside lo hi (s'.cell.getD p NONE)

theorem safePost_refl (lo hi : ℕ) (s : St) : SafePost lo hi s s where
  prodLe := Nat.le_refl _
  logEq := rfl
  rrLe := Nat.le_refl _
  rrEq := fun _ _ => rfl
  regLe := Nat.le_refl _
  regEq := fun _ _ => rfl
  regNew := fun _ h1 h2 => by omega
  pzOut := id
  cellOut := fun _ h => absurd rfl h

theorem safePost_trans {lo hi : ℕ} {s1 s2 s3 : St}
    (h1 : SafePost lo hi s1 s2) (h2 : SafePost lo hi s2 s3) : SafePost lo hi s1 s3 where
  prodLe := Nat.le_trans h1.prodLe h2.prodLe
  logEq := h2.logEq.trans h1.logEq
  rrLe := Nat.le_trans h1.rrLe h2.rrLe
  rrEq := fun i hi' => (h2.rrEq i (Nat.lt_of_lt_of_le hi' h1.rrLe)).trans (h1.rrEq i hi')
  regLe := Nat.le_trans h1.regLe h2.regLe
  regEq := fun i hi' => (h2.regEq i (Nat.lt_of_lt_of_le hi' h1.regLe)).trans (h1.regEq i hi')
  regNew := fun i hge hlt => by
    by_cases hlt2 : i < s2.regions.size
    · rw [h2.regEq i hlt2]; exact h1.regNew i hge hlt2
    · exact h2.regNew i (Nat.le_of_not_lt hlt2) hlt
  pzOut := fun hpz => h2.pzOut (h1.pzOut hpz)
  cellOut := fun p hne => by
    by_cases h23 : s3.cell.getD p NONE = s2.cell.getD p NONE
    · rw [h23]; exact h1.cellOut p (h23 ▸ hne)
    · exact h2.cellOut p h23

theorem regionsKnown_of_safePost {lo hi : ℕ} {s s' : St}
    (hK : RegionsKnown s) (hS : SafePost lo hi s s') : RegionsKnown s' := fun i hi' => by
  by_cases hlt : i < s.regions.size
  · rw [hS.regEq i hlt]; exact hK i hlt
  · exact hS.regNew i (Nat.le_of_not_lt hlt) hi'

theorem safePost_of_eq {lo hi : ℕ} {s s' : St}
    (hpr : s'.producer = s.producer) (hlog : s'.logWidth = s.logWidth)
    (hrr : s'.rowRegion = s.rowRegion) (hreg : s'.regions = s.regions)
    (hpz : s'.packZero = s.packZero) (hcell : s'.cell = s.cell) : SafePost lo hi s s' where
  prodLe := by rw [hpr]
  logEq := hlog
  rrLe := by rw [hrr]
  rrEq := fun _ _ => by rw [hrr]
  regLe := by rw [hreg]
  regEq := fun _ _ => by rw [hreg]
  regNew := fun _ h1 h2 => by rw [hreg] at h2; omega
  pzOut := fun h z hz => h z (hpz ▸ hz)
  cellOut := fun _ hne => absurd (by rw [hcell]) hne

/-- `SafePost` preserves uniqueness of `.forward` placements of any value `v ∈ [lo, hi)`. -/
theorem unique_fwd_of_safePost {lo hi v : ℕ} {s s' : St}
    (hlo : 0 < lo) (hv1 : lo ≤ v) (hv2 : v < hi) (hvne : v ≠ NONE)
    (hcSize : s.cell.size = s.rowRegion.size * 2 ^ s.logWidth)
    (hregSize : ∀ i < s.rowRegion.size, s.rowRegion.getD i 0 < s.regions.size)
    (hS : SafePost lo hi s s')
    {p0 : ℕ} (huniq : ∀ p < s.rowRegion.size * 2 ^ s.logWidth,
      s.cell.getD p 0 = v → s.formulaAtRaw p = .forward → p = p0) :
    ∀ p < s'.rowRegion.size * 2 ^ s'.logWidth,
      s'.cell.getD p 0 = v → s'.formulaAtRaw p = .forward → p = p0 := by
  intro p _ hcel hfm
  have hcelN : s'.cell.getD p NONE = v := by
    by_cases hlt : p < s'.cell.size
    · simp only [Array.getD, hlt, ↓reduceDIte] at hcel ⊢; exact hcel
    · simp only [Array.getD, hlt, ↓reduceDIte] at hcel; omega
  have hcel_eq : s'.cell.getD p NONE = s.cell.getD p NONE := by
    by_contra hne
    rcases hS.cellOut p hne with hlt | hge <;> omega
  have hscel : s.cell.getD p NONE = v := hcel_eq.symm.trans hcelN
  have hplt_cell : p < s.cell.size := by
    by_contra hge
    simp [Array.getD, hge] at hscel
    exact hvne hscel.symm
  have hplt_s : p < s.rowRegion.size * 2 ^ s.logWidth := hcSize ▸ hplt_cell
  have hcel0 : s.cell.getD p 0 = v := by
    simp only [Array.getD, hplt_cell, ↓reduceDIte] at hscel ⊢; exact hscel
  have hfm_eq : s'.formulaAtRaw p = s.formulaAtRaw p := by
    unfold St.formulaAtRaw
    dsimp only
    rw [hS.logEq]
    have hdiv : p / 2 ^ s.logWidth < s.rowRegion.size := by
      have hpos : 0 < 2 ^ s.logWidth := Nat.two_pow_pos _
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hplt_s)
    rw [hS.rrEq _ hdiv, hS.regEq _ (hregSize _ hdiv)]
  exact huniq p hplt_s hcel0 (hfm_eq ▸ hfm)

/-! ## `SafePost` for Builder primitives -/

private theorem cell_append_replicate_none (a : Array ℕ) (w p : ℕ) :
    (a ++ Array.replicate w NONE).getD p NONE = a.getD p NONE := by
  by_cases hlt : p < a.size
  · exact array_getD_append_lt a _ NONE p hlt
  · rw [array_getD_append_ge a _ NONE p (Nat.le_of_not_lt hlt)]
    have h1 : a.getD p NONE = NONE := by simp [Array.getD, hlt]
    rw [h1]
    by_cases hlt2 : p - a.size < w
    · simp [Array.getD, hlt2]
    · simp [Array.getD, hlt2]

theorem safePost_row {lo hi reg r : ℕ} {s s' : St}
    (h : (Builder.row reg).run s = .ok (r, s')) : SafePost lo hi s s' := by
  simp [Builder.row, Builder.width] at h; rcases h with ⟨rfl, rfl⟩
  exact
    { prodLe := Nat.le_refl _
      logEq := rfl
      rrLe := by simp
      rrEq := fun i hi' => array_getD_push_lt _ _ _ _ hi'
      regLe := Nat.le_refl _
      regEq := fun _ _ => rfl
      regNew := fun _ h1 h2 => by dsimp only at h2; omega
      pzOut := id
      cellOut := fun p hne => absurd (cell_append_replicate_none s.cell (2 ^ s.logWidth) p) hne }

theorem safePost_region {lo hi : ℕ} {name : String} {roles : Array Formula} {s s' : St} {r : ℕ}
    (hK : KnownRoles roles) (h : (Builder.region name roles).run s = .ok (r, s')) :
    SafePost lo hi s s' := by
  unfold Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_pure] at h
  cases hsz : (roles.size == 2 ^ s.logWidth)
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte] at h
    cases hlk : s.regionIndex.lookup name with
    | some idx =>
      rw [hlk] at h; dsimp only at h
      cases heq : ((s.regions.getD idx default).roles == roles)
      · rw [heq] at h; cases h
      · rw [heq] at h; rcases h with ⟨rfl, rfl⟩; exact safePost_refl _ _ _
    | none =>
      rw [hlk] at h; rcases h with ⟨rfl, rfl⟩
      exact
        { prodLe := Nat.le_refl _
          logEq := rfl
          rrLe := Nat.le_refl _
          rrEq := fun _ _ => rfl
          regLe := by simp
          regEq := fun i hi' => array_getD_push_lt _ _ _ _ hi'
          regNew := fun i hge hlt => by
            have heq : i = s.regions.size := by simp at hlt; omega
            subst heq; rw [array_getD_push_eq]; exact hK
          pzOut := id
          cellOut := fun _ hne => absurd rfl hne }

private theorem region_meta {name : String} {roles : Array Formula} {s s' : St} {r : ℕ}
    (h : (Builder.region name roles).run s = .ok (r, s')) :
    s'.producer.size = s.producer.size ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell ∧ s'.logWidth = s.logWidth := by
  unfold Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_pure] at h
  cases hsz : (roles.size == 2 ^ s.logWidth)
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte] at h
    cases hlk : s.regionIndex.lookup name with
    | some idx =>
      rw [hlk] at h; dsimp only at h
      cases heq : ((s.regions.getD idx default).roles == roles)
      · rw [heq] at h; cases h
      · rw [heq] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      rw [hlk] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem place_meta {rw role val : ℕ} {s s' : St} {a : Unit}
    (h : (Builder.place rw role val).run s = .ok (a, s')) :
    s' = { s with cell := s.cell.set! (rw * 2 ^ s.logWidth + role) val } ∧ val < s.producer.size := by
  unfold Builder.place at h
  simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
  by_cases h1 : role < 2 ^ s.logWidth
  · simp only [h1, ↓reduceIte] at h
    cases h2 : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h
      cases h3 : decide (val < s.producer.size)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [h3] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact ⟨rfl, of_decide_eq_true h3⟩
  · simp only [h1, ↓reduceIte] at h; cases h

private theorem produce_meta {rw role : ℕ} {s s' : St} {v : Val}
    (h : (Builder.produce rw role).run s = .ok (v, s')) :
    v = s.producer.size ∧
    s' = { s with producer := s.producer.push (rw * 2 ^ s.logWidth + role),
                  produced := s.produced.set! (rw * 2 ^ s.logWidth + role) s.producer.size } := by
  unfold Builder.produce Builder.newValue at h
  simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
  by_cases h1 : role < 2 ^ s.logWidth
  · simp only [h1, ↓reduceIte] at h
    cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h
      cases h3 : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [h3] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [h1, ↓reduceIte] at h; cases h

private theorem setKappa_meta {rw role : ℕ} {k : K} {s s' : St} {a : Unit}
    (h : (Builder.setKappa rw role k).run s = .ok (a, s')) :
    s'.producer = s.producer ∧ s'.logWidth = s.logWidth ∧ s'.rowRegion = s.rowRegion ∧
    s'.regions = s.regions ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.setKappa at h
  simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_modify, bm_run_pure] at h
  by_cases h1 : role < 2 ^ s.logWidth
  · simp only [h1, ↓reduceIte] at h
    cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h
      cases h3 : (k != 0)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [h3] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, ↓reduceIte] at h; cases h

theorem safePost_place {lo hi rw role val : ℕ} {s s' : St} {a : Unit}
    (hout : Outside lo hi val) (h : (Builder.place rw role val).run s = .ok (a, s')) :
    SafePost lo hi s s' := by
  obtain ⟨rfl, _⟩ := place_meta h
  exact
    { prodLe := Nat.le_refl _
      logEq := rfl
      rrLe := Nat.le_refl _
      rrEq := fun _ _ => rfl
      regLe := Nat.le_refl _
      regEq := fun _ _ => rfl
      regNew := fun _ h1 h2 => by dsimp only at h2; omega
      pzOut := id
      cellOut := fun p hne => by
        dsimp only at hne ⊢
        by_cases hp : p = rw * 2 ^ s.logWidth + role
        · rw [hp] at hne ⊢
          by_cases hlt : rw * 2 ^ s.logWidth + role < s.cell.size
          · rw [array_getD_set!_eq _ _ _ _ hlt]; exact hout
          · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hne
            simp [hlt, Array.getD_eq_getD_getElem?] at hne
        · rw [array_getD_set!_ne _ _ _ _ _ hp] at hne; exact absurd rfl hne }

theorem safePost_produce {lo hi rw role : ℕ} {s s' : St} {v : Val}
    (h : (Builder.produce rw role).run s = .ok (v, s')) :
    SafePost lo hi s s' ∧ s.producer.size ≤ v ∧ v < s'.producer.size := by
  obtain ⟨rfl, rfl⟩ := produce_meta h
  exact ⟨⟨by simp, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl,
    fun _ h1 h2 => by dsimp only at h2; omega, id, fun _ hne => absurd rfl hne⟩, Nat.le_refl _, by simp⟩

theorem safePost_free {lo hi : ℕ} {s s' : St} {v : Val}
    (h : Builder.free.run s = .ok (v, s')) :
    SafePost lo hi s s' ∧ v = s.producer.size ∧ s'.producer = s.producer.push NONE ∧ s'.produced = s.produced := by
  simp [Builder.free] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨⟨by simp, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl,
    fun _ h1 h2 => by dsimp only at h2; omega, id, fun _ hne => absurd rfl hne⟩, rfl, rfl, rfl⟩

theorem safePost_setKappa {lo hi rw role : ℕ} {k : K} {s s' : St} {a : Unit}
    (h : (Builder.setKappa rw role k).run s = .ok (a, s')) : SafePost lo hi s s' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := setKappa_meta h
  exact safePost_of_eq m1 m2 m3 m4 m5 m6

theorem safePost_poolPush {lo hi : ℕ} {u : ℕ × ℕ} {s s' : St} {a : Unit}
    (h : (Builder.poolPush u).run s = .ok (a, s')) : SafePost lo hi s s' := by
  simp only [Builder.poolPush, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩; exact safePost_of_eq rfl rfl rfl rfl rfl rfl

theorem safePost_poolPop {lo hi : ℕ} {s s' : St} {a : Option (ℕ × ℕ)}
    (h : Builder.poolPop.run s = .ok (a, s')) : SafePost lo hi s s' := by
  unfold Builder.poolPop at h
  simp only [bm_run_bind, bm_run_get, bm_run_ite, bm_run_modify, bm_run_pure] at h
  by_cases hlt : s.poolHead < s.pool.size
  · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact safePost_of_eq rfl rfl rfl rfl rfl rfl
  · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact safePost_refl _ _ _

theorem safePost_offer {lo hi rw role : ℕ} {s s' : St} {a : Unit}
    (h : (Builder.offer rw role).run s = .ok (a, s')) : SafePost lo hi s s' := by
  simp only [Builder.offer, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩; exact safePost_of_eq rfl rfl rfl rfl rfl rfl

theorem safePost_port {lo hi rw role : ℕ} {src : Source} {s s' : St} {a : Unit}
    (h : (Builder.port rw role src).run s = .ok (a, s')) : SafePost lo hi s s' := by
  unfold Builder.port at h
  simp only [bm_run_bind, bm_run_get, bm_run_pos, bm_run_formula, bm_run_need, bm_run_modify] at h
  by_cases h1 : role < 2 ^ s.logWidth
  · simp only [h1, ↓reduceIte] at h
    cases h2 : ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward).isPort
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h
      cases h3 : (!s.portSrc.any fun x => x.1 == rw * 2 ^ s.logWidth + role)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [h3] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact safePost_of_eq rfl rfl rfl rfl rfl rfl
  · simp only [h1, ↓reduceIte] at h; cases h

theorem safePost_unitsNext {lo hi : ℕ} {u : Units} {s s' : St} {a : Units × ℕ × ℕ}
    (h : u.next.run s = .ok (a, s')) : SafePost lo hi s s' := by
  unfold Units.next at h
  cases heq : (u.used == u.perRow)
  · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact safePost_refl _ _ _
  · rw [heq] at h; simp only [↓reduceIte, bm_run_bind, bm_run_pure] at h
    cases hr : (Builder.row u.region).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h; dsimp only at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact safePost_row hr

theorem safePost_fresh {lo hi : ℕ} {k : K} {s s' : St} {v : Val}
    (hlog : s.logWidth = 4) (h : (Builder.fresh k).run s = .ok (v, s')) :
    SafePost lo hi s s' ∧ s.producer.size ≤ v ∧ v < s'.producer.size ∧
    (∀ p, s'.cell.getD p NONE = s.cell.getD p NONE) ∧ s'.packZero = s.packZero := by
  have hTail : ∀ {rw role : ℕ} {sm : St},
      (do Builder.setKappa rw role k; Builder.produce rw role).run sm = .ok (v, s') →
      SafePost lo hi sm s' ∧ sm.producer.size ≤ v ∧ v < s'.producer.size ∧
      (∀ p, s'.cell.getD p NONE = sm.cell.getD p NONE) ∧ s'.packZero = sm.packZero := by
    intro rw role sm ht
    rw [bm_run_bind] at ht; cases hk : (Builder.setKappa rw role k).run sm with
    | error _ => rw [hk] at ht; cases ht
    | ok pk =>
      rw [hk] at ht; dsimp only at ht
      obtain ⟨sp2, hle, hlt⟩ := safePost_produce ht
      obtain ⟨m1, _, _, _, m5, m6⟩ := setKappa_meta hk
      obtain ⟨_, rfl⟩ := produce_meta ht
      exact ⟨safePost_trans (safePost_setKappa hk) sp2, by rw [← m1]; exact hle, hlt, fun p => by dsimp only; rw [m6], m5⟩
  have hUnCell : ∀ {u : Units} {sa sb : St} {res}, u.next.run sa = .ok (res, sb) →
      sb.producer.size = sa.producer.size ∧ (∀ p, sb.cell.getD p NONE = sa.cell.getD p NONE) ∧ sb.packZero = sa.packZero := by
    intro u sa sb res hn
    unfold Units.next at hn
    cases heq : (u.used == u.perRow)
    · rw [heq] at hn; simp only [Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨_, rfl⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
    · rw [heq] at hn; simp only [↓reduceIte, bm_run_bind, bm_run_pure] at hn
      cases hr : (Builder.row u.region).run sa with
      | error _ => rw [hr] at hn; cases hn
      | ok pr =>
        rw [hr] at hn; dsimp only at hn; simp only [Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
        simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩
        exact ⟨rfl, fun p => cell_append_replicate_none sa.cell (2 ^ sa.logWidth) p, rfl⟩
  unfold Builder.fresh Builder.width at h
  rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h
  have hsp0 : SafePost lo hi s { s with constMade := s.constMade + 1 } := safePost_of_eq rfl rfl rfl rfl rfl rfl
  cases hbk : s.spare.back? with
  | some slot =>
    rw [hbk] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
    rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
    have hsp1 : SafePost lo hi s { s with constMade := s.constMade + 1, spare := s.spare.pop } := safePost_of_eq rfl rfl rfl rfl rfl rfl
    obtain ⟨sp2, hle, hlt, hc, hpz⟩ := hTail h
    exact ⟨safePost_trans hsp1 sp2, hle, hlt, hc, hpz⟩
  | none =>
    rw [hbk] at h
    cases hcu : s.constUnits with
    | some u =>
      rw [hcu] at h; dsimp only at h; rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
      rw [bm_run_bind] at h
      cases hn : u.next.run { s with constUnits := some u, constMade := s.constMade + 1 } with
      | error _ => rw [hn] at h; cases h
      | ok pn =>
        rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
        have hsp1 : SafePost lo hi s sm := by
          have := safePost_unitsNext (lo := lo) (hi := hi) hn
          have heq : ({ s with constUnits := some u, constMade := s.constMade + 1 } : St) = { s with constMade := s.constMade + 1 } := by
            cases s; simp at hcu ⊢; exact hcu.symm
          rw [heq] at this; exact safePost_trans hsp0 this
        obtain ⟨hpr1, hc1, hpz1⟩ := hUnCell hn
        rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
        cases hrz : (role == 0)
        · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h
          rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          obtain ⟨sp2, hle, hlt, hc2, hpz2⟩ := hTail (sm := { sm with constUnits := some u' }) h
          exact ⟨safePost_trans (safePost_trans hsp1 (safePost_of_eq (s' := { sm with constUnits := some u' }) rfl rfl rfl rfl rfl rfl)) sp2, by dsimp only at hle hpr1; omega, hlt, fun p => (hc2 p).trans (hc1 p), hpz2.trans hpz1⟩
        · simp only [hrz, ↓reduceIte] at h
          rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
          rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          obtain ⟨sp2, hle, hlt, hc2, hpz2⟩ := hTail (sm := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) h
          exact ⟨safePost_trans (safePost_trans hsp1 (safePost_of_eq (s' := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) rfl rfl rfl rfl rfl rfl)) sp2, by dsimp only at hle hpr1; omega, hlt, fun p => (hc2 p).trans (hc1 p), hpz2.trans hpz1⟩
    | none =>
      rw [hcu] at h; dsimp only at h
      rw [bm_run_bind, bm_run_bind, bm_run_get] at h; dsimp only at h
      rw [bm_run_pure] at h; dsimp only at h; rw [bm_run_bind] at h
      have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
      rw [hw] at h
      cases hr : (Builder.region "const" (Array.replicate 16 Builder.spare)).run { s with constUnits := none, constMade := s.constMade + 1 } with
      | error _ => rw [hr] at h; cases h
      | ok pr =>
        rcases pr with ⟨r, sr⟩; rw [hr] at h; dsimp only at h
        rw [bm_run_bind, bm_run_pure] at h; dsimp only at h; rw [bm_run_bind] at h
        have hKnownC : KnownRoles (Array.replicate 16 Builder.spare) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
        have hsp_r : SafePost lo hi s sr := by
          have := safePost_region (lo := lo) (hi := hi) hKnownC hr
          have heq : ({ s with constUnits := none, constMade := s.constMade + 1 } : St) = { s with constMade := s.constMade + 1 } := by
            cases s; simp at hcu ⊢; exact hcu.symm
          rw [heq] at this; exact safePost_trans hsp0 this
        obtain ⟨hrm1, hrm2, hrm3, _⟩ := region_meta hr
        cases hn : (Units.new r 1 16).next.run sr with
        | error _ => rw [hn] at h; cases h
        | ok pn =>
          rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
          have hsp1 := safePost_trans hsp_r (safePost_unitsNext hn)
          obtain ⟨hpr1, hc1, hpz1⟩ := hUnCell hn
          rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
          cases hrz : (role == 0)
          · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h
            rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
            obtain ⟨sp2, hle, hlt, hc2, hpz2⟩ := hTail (sm := { sm with constUnits := some u' }) h
            exact ⟨safePost_trans (safePost_trans hsp1 (safePost_of_eq (s' := { sm with constUnits := some u' }) rfl rfl rfl rfl rfl rfl)) sp2, by dsimp only at hle hrm1; omega, hlt, fun p => (hc2 p).trans ((hc1 p).trans (by rw [hrm3])), hpz2.trans (hpz1.trans hrm2)⟩
          · simp only [hrz, ↓reduceIte] at h
            rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
            rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
            obtain ⟨sp2, hle, hlt, hc2, hpz2⟩ := hTail (sm := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) h
            exact ⟨safePost_trans (safePost_trans hsp1 (safePost_of_eq (s' := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) rfl rfl rfl rfl rfl rfl)) sp2, by dsimp only at hle hrm1; omega, hlt, fun p => (hc2 p).trans ((hc1 p).trans (by rw [hrm3])), hpz2.trans (hpz1.trans hrm2)⟩

/-! ## `SafePost` loop combinators -/

theorem safePost_forIn_list {lo hi : ℕ} {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β))
    (P : St → β → Prop)
    (hf : ∀ x ∈ xs, ∀ b s s' r, P s b → (f x b).run s = .ok (r, s') →
      SafePost lo hi s s' ∧ (match r with | .yield b' => P s' b' | .done b' => P s' b'))
    {s s' : St} {b : β} (hP0 : P s init) (h : (forIn xs init f).run s = .ok (b, s')) :
    SafePost lo hi s s' ∧ P s' b := by
  induction xs generalizing init s with
  | nil =>
    rw [List.forIn_nil, bm_run_pure] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨safePost_refl _ _ _, hP0⟩
  | cons x xs ih =>
    rw [List.forIn_cons, bm_run_bind] at h
    cases h1 : (f x init).run s with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      obtain ⟨sp1, hP1⟩ := hf x List.mem_cons_self init s p.2 p.1 hP0 h1
      cases hp : p.1 with
      | done b' =>
        rw [hp, bm_run_pure] at h; rcases h with ⟨rfl, rfl⟩
        rw [hp] at hP1; exact ⟨sp1, hP1⟩
      | yield b' =>
        rw [hp] at h hP1
        obtain ⟨sp2, hP2⟩ := ih b' (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hP1 h
        exact ⟨safePost_trans sp1 sp2, hP2⟩

theorem safePost_forIn_range {lo hi : ℕ} {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → BM (ForInStep β))
    (P : St → β → Prop)
    (hf : ∀ i b s s' res, P s b → (f i b).run s = .ok (res, s') →
      SafePost lo hi s s' ∧ (match res with | .yield b' => P s' b' | .done b' => P s' b'))
    {s s' : St} {b : β} (hP0 : P s init) (h : (forIn r init f).run s = .ok (b, s')) :
    SafePost lo hi s s' ∧ P s' b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact safePost_forIn_list _ init f P (fun i _ => hf i) hP0 h

theorem safePost_forIn_array {lo hi : ℕ} {α β : Type} (xs : Array α) (init : β) (f : α → β → BM (ForInStep β))
    (P : St → β → Prop)
    (hf : ∀ x ∈ xs.toList, ∀ b s s' res, P s b → (f x b).run s = .ok (res, s') →
      SafePost lo hi s s' ∧ (match res with | .yield b' => P s' b' | .done b' => P s' b'))
    {s s' : St} {b : β} (hP0 : P s init) (h : (forIn xs init f).run s = .ok (b, s')) :
    SafePost lo hi s s' ∧ P s' b := by
  rw [← Array.forIn_toList] at h
  exact safePost_forIn_list xs.toList init f P hf hP0 h

private theorem array_getD_eq_getElem {α : Type} (a : Array α) (d : α) {i : ℕ} (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

private theorem array_getD_set!_oob {α : Type} (a : Array α) (i : ℕ) (x d : α) (h : ¬ (i < a.size)) :
    (a.set! i x).getD i d = d := by
  rw [Array.set!_eq_setIfInBounds, Array.getD]; simp [h]

private theorem row_k01 {reg : ℕ} {sa sb : St} {rw0 : ℕ}
    (h : (Builder.row reg).run sa = .ok (rw0, sb)) : sb.k0 = sa.k0 ∧ sb.k1 = sa.k1 := by
  simp [Builder.row, Builder.width] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## `SafePost` for templates (`bitAndCopy`, `copy`, `xor`, `pack`, `arith`, `portOf`, `freeElement`, `dMix`, `permute`, `keccak256Lanes`) -/

theorem safePost_bitAndCopy {lo hi : ℕ} {s s' : St} {vc : Val × Val}
    (hhi : hi ≤ s.producer.size) (h : Builder.bitAndCopy.run s = .ok (vc, s')) :
    SafePost lo hi s s' ∧ hi ≤ vc.1 ∧ hi ≤ vc.2 := by
  unfold Builder.bitAndCopy at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
  cases hn : s.bitUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩; rw [hn] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h; rw [bm_run_bind] at h
    have hsp1 : SafePost lo hi s { sm with bitUnits := u } :=
      safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
    cases hp1 : (Builder.produce rw base).run { sm with bitUnits := u } with
    | error _ => rw [hp1] at h; cases h
    | ok pp1 =>
      rw [hp1] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨hsp2, hv_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp1
      have hv_hi : hi ≤ pp1.1 := Nat.le_trans hhi (Nat.le_trans hsp1.prodLe hv_ge)
      cases hpl : (Builder.place rw base pp1.1).run pp1.2 with
      | error _ => rw [hpl] at h; cases h
      | ok ppl =>
        rw [hpl] at h; dsimp only at h; rw [bm_run_bind] at h
        have hsp3 := safePost_place (lo := lo) (hi := hi) (outside_of_ge hv_hi) hpl
        cases hp2 : (Builder.produce rw (base + 1)).run ppl.2 with
        | error _ => rw [hp2] at h; cases h
        | ok pp2 =>
          rw [hp2] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsp4, hc_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp2
          have hsp13 := safePost_trans hsp1 (safePost_trans hsp2 hsp3)
          exact ⟨safePost_trans hsp13 hsp4, hv_hi, Nat.le_trans hhi (Nat.le_trans hsp13.prodLe hc_ge)⟩

theorem safePost_copy {lo hi : ℕ} {v : Val} {s s' : St} {c : Val}
    (hhi : hi ≤ s.producer.size) (hv : Outside lo hi v)
    (h : (Builder.copy v).run s = .ok (c, s')) : SafePost lo hi s s' ∧ hi ≤ c := by
  unfold Builder.copy at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
  cases hn : s.copyUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩; rw [hn] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h; rw [bm_run_bind] at h
    have hsp1 : SafePost lo hi s { sm with copyUnits := u } :=
      safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
    cases hpl : (Builder.place rw (base + 1) v).run { sm with copyUnits := u } with
    | error _ => rw [hpl] at h; cases h
    | ok ppl =>
      rw [hpl] at h; dsimp only at h
      have hsp2 := safePost_place (lo := lo) (hi := hi) hv hpl
      obtain ⟨hsp3, hc_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) h
      have hsp12 := safePost_trans hsp1 hsp2
      exact ⟨safePost_trans hsp12 hsp3, Nat.le_trans hhi (Nat.le_trans hsp12.prodLe hc_ge)⟩

theorem safePost_xor {lo hi : ℕ} {a b : Val} {s s' : St} {x : Val}
    (hhi : hi ≤ s.producer.size) (ha : Outside lo hi a) (hb : Outside lo hi b)
    (h : (Builder.xor a b).run s = .ok (x, s')) : SafePost lo hi s s' ∧ hi ≤ x := by
  unfold Builder.xor at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
  cases hn : s.xorUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩; rw [hn] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h; rw [bm_run_bind] at h
    have hsp1 : SafePost lo hi s { sm with xorUnits := u } :=
      safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
    cases hpl1 : (Builder.place rw base a).run { sm with xorUnits := u } with
    | error _ => rw [hpl1] at h; cases h
    | ok ppl1 =>
      rw [hpl1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases hpl2 : (Builder.place rw (base + 1) b).run ppl1.2 with
      | error _ => rw [hpl2] at h; cases h
      | ok ppl2 =>
        rw [hpl2] at h; dsimp only at h
        have hsp123 := safePost_trans hsp1 (safePost_trans (safePost_place ha hpl1) (safePost_place hb hpl2))
        obtain ⟨hsp4, hx_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) h
        exact ⟨safePost_trans hsp123 hsp4, Nat.le_trans hhi (Nat.le_trans hsp123.prodLe hx_ge)⟩

theorem safePost_pack {lo hi : ℕ} {bits : List (ℕ × Val)} {s s' : St} {out : Val}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size) (hpz : PackZeroOut lo hi s)
    (hbits : ∀ t ∈ bits, Outside lo hi t.2)
    (h : (Builder.pack bits).run s = .ok (out, s')) : SafePost lo hi s s' ∧ hi ≤ out := by
  unfold Builder.pack at h
  rw [bm_run_bind, bm_run_need] at h
  cases hne : (!bits.isEmpty) <;> simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  · rw [bm_run_bind] at h
    cases hat : (forIn (m := BM) bits (Array.replicate 64 (none : Option Val)) fun t at_ => do
        need (t.1 < 64 && (at_.getD t.1 none).isNone) "distinct exponents below 64"
        pure (ForInStep.yield (at_.set! t.1 (some t.2)))).run s with
    | error _ => rw [hat] at h; cases h
    | ok pat =>
      rw [hat] at h; dsimp only at h
      have hat_spec : pat.2 = s ∧ ∀ i v, pat.1.getD i none = some v → Outside lo hi v := by
        have hAux : ∀ (xs : List (ℕ × Val)) (acc : Array (Option Val)) {sa sb : St} {res : Array (Option Val)},
            (∀ t ∈ xs, Outside lo hi t.2) →
            (∀ i v, acc.getD i none = some v → Outside lo hi v) →
            (forIn (m := BM) xs acc fun t at_ => do
              need (t.1 < 64 && (at_.getD t.1 none).isNone) "distinct exponents below 64"
              pure (ForInStep.yield (at_.set! t.1 (some t.2)))).run sa = .ok (res, sb) →
            sb = sa ∧ ∀ i v, res.getD i none = some v → Outside lo hi v := by
          intro xs; induction xs with
          | nil =>
            intro acc sa sb res _ hacc hr
            simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩; exact ⟨rfl, hacc⟩
          | cons t xs ih =>
            intro acc sa sb res hxs hacc hr
            rw [List.forIn_cons, bm_run_bind, bm_run_bind, bm_run_need] at hr
            cases hc : (decide (t.1 < 64) && (acc.getD t.1 none).isNone) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
            · cases hr
            · simp only [bm_run_pure] at hr
              refine ih (acc.set! t.1 (some t.2)) (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) ?_ hr
              intro i v hv
              by_cases hi' : i = t.1
              · rw [hi'] at hv
                by_cases hlt : t.1 < acc.size
                · rw [array_getD_set!_eq _ _ _ _ hlt] at hv; cases hv; exact hxs t List.mem_cons_self
                · simp [Array.getD, hlt] at hv
              · rw [array_getD_set!_ne _ _ _ _ _ hi'] at hv; exact hacc i v hv
        exact hAux bits (Array.replicate 64 none) hbits (fun i v hv => by
          by_cases hlt : i < 64 <;> simp [Array.getD, hlt] at hv) hat
      rcases hat_spec with ⟨hs_eq, hat_out⟩
      rw [hs_eq] at h
      set topE := bits.foldl (fun m t => max m t.1) 0
      set tTop := topE / Builder.WINDOW
      set topK := topE - Builder.WINDOW * tTop + 1
      set kOf := fun (t : ℕ) => if t == tTop && topK ≤ Builder.TOP then Builder.TOP else Builder.WINDOW
      set absent := (List.range (tTop + 1)).any fun t => (List.range (kOf t)).any fun i => (pat.1.getD (Builder.WINDOW * t + i) none).isNone
      rw [bm_run_bind, bm_run_get] at h; dsimp only at h
      have hAfterPz : ∀ {spz : St}, SafePost lo hi s spz → PackZeroOut lo hi spz →
          ((do
            let mut acc : Option Val := none
            let mut windows : Array (Array Val × Option Val × Val) := #[]
            for t' in [0:tTop + 1] do
              let t := tTop - t'
              let lo' := Builder.WINDOW * t
              let k := kOf t
              let zero := (← get).packZero
              let mut cells : Array Val := #[]
              for i in [0:k] do
                match (pat.1.getD (lo' + i) none).orElse fun _ => zero with
                | some v => cells := cells.push v
                | none => throw "a zero when a bit is absent"
              let (r, base, accRole, accIn) ← match acc with
                | none =>
                  if k == Builder.TOP then do
                    let (u, r, base) ← (← get).packTop.next
                    modify fun s => { s with packTop := u }
                    pure (r, base, base + Builder.TOP, none)
                  else do
                    let (u, r, base) ← (← get).packNext.next
                    modify fun s => { s with packNext := u }
                    let z ← Builder.fresh 0
                    Builder.place r (base + 15) z
                    pure (r, base, base + 15, some z)
                | some prev => do
                  let (u, r, base) ← (← get).packNext.next
                  modify fun s => { s with packNext := u }
                  Builder.place r (base + 15) prev
                  pure (r, base, base + 15, some prev)
              for i in [0:cells.size] do
                Builder.place r (base + i) (cells.getD i 0)
              let out ← Builder.produce r accRole
              windows := windows.push (cells, accIn, out)
              acc := some out
            match acc with
            | some out => do
              modify fun s => { s with packs := s.packs.push ⟨bits, windows, out⟩ }
              pure out
            | none => throw "a window" : BM Val)).run spz = .ok (out, s') →
          SafePost lo hi s s' ∧ hi ≤ out := by
        intro spz hsp0 hpz0 h'
        rw [bm_run_bind] at h'
        cases hloop : (forIn (m := BM) [0:tTop + 1] ((none : Option Val), (#[] : Array (Array Val × Option Val × Val))) _).run spz with
        | error _ => rw [hloop] at h'; cases h'
        | ok ploop =>
          rw [hloop] at h'; dsimp only at h'
          have hloop_sp' : SafePost lo hi spz ploop.2 ∧
              (ploop.2.logWidth = 4 ∧ hi ≤ ploop.2.producer.size ∧ PackZeroOut lo hi ploop.2 ∧ ∀ v, ploop.1.1 = some v → hi ≤ v) := by
            refine safePost_forIn_range _ _ _ (fun st p => st.logWidth = 4 ∧ hi ≤ st.producer.size ∧ PackZeroOut lo hi st ∧ ∀ v, p.1 = some v → hi ≤ v)
              (fun t' st sa sb res ⟨hlogA, hhiA, hpzA, haccA⟩ hr => ?_)
              ⟨hsp0.logEq.trans hlog, Nat.le_trans hhi hsp0.prodLe, hpz0, fun _ hv => by cases hv⟩ hloop
            rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr; rw [bm_run_bind] at hr
            cases hc : (forIn (m := BM) [0:kOf (tTop - t')] (#[] : Array Val) _).run sa with
            | error _ => rw [hc] at hr; cases hr
            | ok pc =>
              rw [hc] at hr; dsimp only at hr
              have hc_spec : pc.2 = sa ∧ ∀ i < pc.1.size, Outside lo hi (pc.1.getD i 0) := by
                have hC : ∀ (xs : List ℕ) (acc : Array Val) {sc sd : St} {r : Array Val},
                    (∀ i < acc.size, Outside lo hi (acc.getD i 0)) →
                    (forIn (m := BM) xs acc fun i cells =>
                      match (pat.1.getD (Builder.WINDOW * (tTop - t') + i) none).orElse (fun _ => sa.packZero) with
                      | some v => pure (ForInStep.yield (cells.push v))
                      | none => throw "a zero when a bit is absent").run sc = .ok (r, sd) →
                    sd = sc ∧ ∀ i < r.size, Outside lo hi (r.getD i 0) := by
                  intro xs; induction xs with
                  | nil =>
                    intro acc sc sd r ha h''
                    simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h''
                    rcases h'' with ⟨rfl, rfl⟩; exact ⟨rfl, ha⟩
                  | cons i xs ih =>
                    intro acc sc sd r ha h''
                    rw [List.forIn_cons, bm_run_bind] at h''
                    cases hopt : (pat.1.getD (Builder.WINDOW * (tTop - t') + i) none) with
                    | some v =>
                      simp only [hopt, Option.orElse_some, bm_run_pure] at h''
                      refine ih (acc.push v) (fun j hj => ?_) h''
                      simp only [Array.size_push] at hj
                      by_cases hlt : j < acc.size
                      · rw [array_getD_push_lt _ _ _ _ hlt]; exact ha j hlt
                      · have heq : j = acc.size := by omega
                        subst heq; rw [array_getD_push_eq]; exact hat_out _ _ hopt
                    | none =>
                      simp only [hopt, Option.orElse_none] at h''
                      cases hpz' : sa.packZero with
                      | none =>
                        have hsub : (match sa.packZero with
                          | some v => pure (ForInStep.yield (acc.push v))
                          | none => (throw "a zero when a bit is absent" : BM (ForInStep (Array Val)))) =
                          throw "a zero when a bit is absent" := by rw [hpz']
                        rw [hsub] at h''; simp at h''
                      | some z =>
                        have hsub : (match sa.packZero with
                          | some v => pure (ForInStep.yield (acc.push v))
                          | none => (throw "a zero when a bit is absent" : BM (ForInStep (Array Val)))) =
                          pure (ForInStep.yield (acc.push z)) := by rw [hpz']
                        rw [hsub, bm_run_pure] at h''
                        refine ih (acc.push z) (fun j hj => ?_) h''
                        simp only [Array.size_push] at hj
                        by_cases hlt : j < acc.size
                        · rw [array_getD_push_lt _ _ _ _ hlt]; exact ha j hlt
                        · have heq : j = acc.size := by omega
                          subst heq; rw [array_getD_push_eq]; exact hpzA z hpz'
                rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hc
                exact hC _ #[] (fun _ hi' => by simp at hi') hc
              rcases hc_spec with ⟨hcsa, hc_out⟩
              rw [hcsa] at hr
              have hRest : ∀ (r base accRole : ℕ) (accIn : Option Val) {sm : St},
                  SafePost lo hi sa sm →
                  (do
                    for i in [0:pc.1.size] do Builder.place r (base + i) (pc.1.getD i 0)
                    let out ← Builder.produce r accRole
                    pure (ForInStep.yield (some out, st.2.push (pc.1, accIn, out)))).run sm = .ok (res, sb) →
                  SafePost lo hi sa sb ∧ ∃ b', res = .yield b' ∧
                    sb.logWidth = 4 ∧ hi ≤ sb.producer.size ∧ PackZeroOut lo hi sb ∧ ∀ v, b'.1 = some v → hi ≤ v := by
                intro r base accRole accIn sm hsp_m hrest
                rw [bm_run_bind] at hrest
                cases hpls : (forIn (m := BM) [0:pc.1.size] () fun i _ => do Builder.place r (base + i) (pc.1.getD i 0); pure (ForInStep.yield ())).run sm with
                | error _ => rw [hpls] at hrest; cases hrest
                | ok ppls =>
                  rw [hpls] at hrest; dsimp only at hrest; rw [bm_run_bind] at hrest
                  have hsp_pls : SafePost lo hi sm ppls.2 := by
                    have hAuxP : ∀ (xs : List ℕ) {sc sd : St} {u},
                        (∀ i ∈ xs, i < pc.1.size) →
                        (forIn (m := BM) xs () fun i _ => do Builder.place r (base + i) (pc.1.getD i 0); pure (ForInStep.yield ())).run sc = .ok (u, sd) →
                        SafePost lo hi sc sd := by
                      intro xs; induction xs with
                      | nil => intro sc sd u _ h''; rw [List.forIn_nil, bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩; exact safePost_refl _ _ _
                      | cons i xs ih =>
                        intro sc sd u hxs h''
                        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h''
                        cases hpl : (Builder.place r (base + i) (pc.1.getD i 0)).run sc with
                        | error _ => rw [hpl] at h''; cases h''
                        | ok ppl =>
                          rw [hpl] at h''; simp only [bm_run_pure] at h''
                          exact safePost_trans (safePost_place (hc_out i (hxs i List.mem_cons_self)) hpl)
                            (ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) h'')
                    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hpls
                    exact hAuxP _ (fun i hi' => by rw [List.mem_range'] at hi'; rcases hi' with ⟨j, hj, rfl⟩; simp at hj ⊢; exact hj) hpls
                  cases hpd : (Builder.produce r accRole).run ppls.2 with
                  | error _ => rw [hpd] at hrest; cases hrest
                  | ok ppd =>
                    rw [hpd] at hrest; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrest
                    rcases hrest with ⟨rfl, rfl⟩
                    obtain ⟨hsp_pd, hge, _⟩ := safePost_produce (lo := lo) (hi := hi) hpd
                    have hsp_all := safePost_trans hsp_m (safePost_trans hsp_pls hsp_pd)
                    refine ⟨hsp_all, _, rfl, hsp_all.logEq.trans hlogA, Nat.le_trans hhiA hsp_all.prodLe, hsp_all.pzOut hpzA, fun v hv => ?_⟩
                    cases hv
                    exact Nat.le_trans hhiA (Nat.le_trans (safePost_trans hsp_m hsp_pls).prodLe hge)
              cases hacc : st.1 with
              | none =>
                rw [hacc] at hr; dsimp only at hr
                split_ifs at hr with htop
                · rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                  cases hn : sa.packTop.next.run sa with
                  | error _ => rw [hn] at hr; cases hr
                  | ok pn =>
                    rcases pn with ⟨⟨u, r, base⟩, sm⟩; rw [hn] at hr; dsimp only at hr
                    rw [bm_run_bind, bm_run_modify] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_pure] at hr; dsimp only at hr
                    have hsp_m : SafePost lo hi sa { sm with packTop := u } :=
                      safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
                    obtain ⟨a1, b', rfl, a2⟩ := hRest r base (base + Builder.TOP) none hsp_m hr
                    exact ⟨a1, a2⟩
                · rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                  cases hn : sa.packNext.next.run sa with
                  | error _ => rw [hn] at hr; cases hr
                  | ok pn =>
                    rcases pn with ⟨⟨u, r, base⟩, sm⟩; rw [hn] at hr; dsimp only at hr
                    rw [bm_run_bind, bm_run_modify] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                    have hsp_m1 : SafePost lo hi sa { sm with packNext := u } :=
                      safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
                    cases hf : (Builder.fresh 0).run { sm with packNext := u } with
                    | error _ => rw [hf] at hr; cases hr
                    | ok pf =>
                      rw [hf] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                      obtain ⟨hsp_f, hfz, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (hsp_m1.logEq.trans hlogA) hf
                      cases hpl : (Builder.place r (base + 15) pf.1).run pf.2 with
                      | error _ => rw [hpl] at hr; cases hr
                      | ok ppl =>
                        rw [hpl] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_pure] at hr; dsimp only at hr
                        have hsp_m := safePost_trans hsp_m1 (safePost_trans hsp_f (safePost_place (outside_of_ge (Nat.le_trans hhiA (Nat.le_trans hsp_m1.prodLe hfz))) hpl))
                        obtain ⟨a1, b', rfl, a2⟩ := hRest r base (base + 15) (some pf.1) hsp_m hr
                        exact ⟨a1, a2⟩
              | some prev =>
                rw [hacc] at hr; dsimp only at hr
                rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                cases hn : sa.packNext.next.run sa with
                | error _ => rw [hn] at hr; cases hr
                | ok pn =>
                  rcases pn with ⟨⟨u, r, base⟩, sm⟩; rw [hn] at hr; dsimp only at hr
                  rw [bm_run_bind, bm_run_modify] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                  have hsp_m1 : SafePost lo hi sa { sm with packNext := u } :=
                    safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
                  cases hpl : (Builder.place r (base + 15) prev).run { sm with packNext := u } with
                  | error _ => rw [hpl] at hr; cases hr
                  | ok ppl =>
                    rw [hpl] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_pure] at hr; dsimp only at hr
                    have hsp_m := safePost_trans hsp_m1 (safePost_place (outside_of_ge (haccA prev hacc)) hpl)
                    obtain ⟨a1, b', rfl, a2⟩ := hRest r base (base + 15) (some prev) hsp_m hr
                    exact ⟨a1, a2⟩
          have hloop_sp : SafePost lo hi spz ploop.2 ∧ ∀ v, ploop.1.1 = some v → hi ≤ v :=
            ⟨hloop_sp'.1, hloop_sp'.2.2.2.2⟩
          cases hout' : ploop.1.1 with
          | none => rw [hout'] at h'; simp at h'
          | some v =>
            rw [hout'] at h'; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'
            rcases h' with ⟨rfl, rfl⟩
            exact ⟨safePost_trans hsp0 (safePost_trans hloop_sp.1 (safePost_of_eq rfl rfl rfl rfl rfl rfl)), hloop_sp.2 v hout'⟩
      by_cases hcond : (absent && s.packZero.isNone) = true
      · simp only [hcond, ↓reduceIte] at h
        rw [bm_run_bind] at h
        cases hf : (Builder.fresh 0).run s with
        | error _ => rw [hf] at h; cases h
        | ok pf =>
          rw [hf] at h; dsimp only at h
          rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
          obtain ⟨hspf, hfz, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hlog hf
          have hz_hi : hi ≤ pf.1 := Nat.le_trans hhi hfz
          have hsp_pz : SafePost lo hi pf.2 { pf.2 with packZero := some pf.1 } :=
            ⟨Nat.le_refl _, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl,
              fun _ a b => by dsimp only at b; omega, fun _ z hz => by cases hz; exact outside_of_ge hz_hi, fun _ hne => absurd rfl hne⟩
          exact hAfterPz (spz := { pf.2 with packZero := some pf.1 }) (safePost_trans hspf hsp_pz)
            (fun z hz => by cases hz; exact outside_of_ge hz_hi) h
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        exact hAfterPz (safePost_refl _ _ _) hpz h

theorem safePost_arith {lo hi : ℕ} {op : Op} {a b : Array Val} {endA : Bool} {s s' : St} {out : Array Val}
    (hhi : hi ≤ s.producer.size)
    (ha : ∀ l < 3, Outside lo hi (a.getD l 0))
    (hb : ∀ l < 3, Outside lo hi (b.getD l 0))
    (h : (Builder.arith op a b endA).run s = .ok (out, s')) :
    SafePost lo hi s s' ∧ out.size = 3 ∧ ∀ l < 3, hi ≤ out.getD l 0 := by
  unfold Builder.arith at h
  rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
  set s0 : St := { s with arithCounts := s.arithCounts.modify (Builder.opIndex op) fun c => c.modify (if endA then 0 else 1) (· + 1) }
  have hsp0 : SafePost lo hi s s0 := safePost_of_eq rfl rfl rfl rfl rfl rfl
  have hKb : ∀ (k : ℕ) (b' : Array Val), (∀ l < 3, Outside lo hi (b'.getD l 0)) →
      (do
        let (s : St) ← get
        let (u, slots) : Units × ℕ := if endA then (s.ended.getD k default, 0) else (s.forwarded.getD k default, 6)
        let (u, r, base) ← u.next
        modify fun (s : St) => if endA then { s with ended := s.ended.set! k u } else { s with forwarded := s.forwarded.set! k u }
        for l in [0:3] do
          Builder.place r (base + l) (a.getD l 0)
          Builder.place r (base + 3 + l) (b'.getD l 0)
        let mut out : Array Val := #[]
        for l in [0:3] do out := out.push (← Builder.produce r (base + slots + l))
        return out).run s0 = .ok (out, s') →
      SafePost lo hi s s' ∧ out.size = 3 ∧ ∀ l < 3, hi ≤ out.getD l 0 := by
    intro k b' hb' hr
    rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr; rw [bm_run_bind] at hr
    set u0 := (if endA then (s0.ended.getD k default, 0) else (s0.forwarded.getD k default, 6)).1
    set slots := (if endA then (s0.ended.getD k default, 0) else (s0.forwarded.getD k default, 6)).2
    cases hn : u0.next.run s0 with
    | error _ => rw [hn] at hr; cases hr
    | ok pn =>
      rcases pn with ⟨⟨u, r, base⟩, sm⟩; rw [hn] at hr; dsimp only at hr
      rw [bm_run_bind, bm_run_modify] at hr; dsimp only at hr; rw [bm_run_bind] at hr
      set sm1 : St := if endA then { sm with ended := sm.ended.set! k u } else { sm with forwarded := sm.forwarded.set! k u }
      have hsp1 : SafePost lo hi s sm1 := by
        refine safePost_trans hsp0 (safePost_trans (safePost_unitsNext hn) ?_)
        cases endA <;> exact safePost_of_eq rfl rfl rfl rfl rfl rfl
      cases hpl : (forIn (m := BM) [0:3] () fun l _ => do
          Builder.place r (base + l) (a.getD l 0)
          Builder.place r (base + 3 + l) (b'.getD l 0)
          pure (ForInStep.yield ())).run sm1 with
      | error _ => rw [hpl] at hr; cases hr
      | ok ppl =>
        rw [hpl] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        have hsp_pl : SafePost lo hi sm1 ppl.2 := by
          have hrg : List.range' ([0:3] : Std.Legacy.Range).start ([0:3] : Std.Legacy.Range).size ([0:3] : Std.Legacy.Range).step = [0, 1, 2] := by decide
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg] at hpl
          exact (safePost_forIn_list [0, 1, 2] () _ (fun _ _ => True) (fun l hl _ sc sd res _ h' => by
            have hl3 : l < 3 := by simp at hl; omega
            rw [bm_run_bind] at h'; cases h1 : (Builder.place r (base + l) (a.getD l 0)).run sc with
            | error _ => rw [h1] at h'; cases h'
            | ok p1 =>
              rw [h1] at h'; dsimp only at h'; rw [bm_run_bind] at h'
              cases h2 : (Builder.place r (base + 3 + l) (b'.getD l 0)).run p1.2 with
              | error _ => rw [h2] at h'; cases h'
              | ok p2 =>
                rw [h2] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                exact ⟨safePost_trans (safePost_place (ha l hl3) h1) (safePost_place (hb' l hl3) h2), trivial⟩) trivial hpl).1
        cases hpd : (forIn (m := BM) [0:3] (#[] : Array Val) fun l out => do
            let v ← Builder.produce r (base + slots + l)
            pure (ForInStep.yield (out.push v))).run ppl.2 with
        | error _ => rw [hpd] at hr; cases hr
        | ok ppd =>
          rw [hpd] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl⟩
          have hsp_pd : SafePost lo hi ppl.2 ppd.2 ∧ ppd.1.size = 3 ∧ ∀ l < 3, hi ≤ ppd.1.getD l 0 := by
            have hrg : List.range' ([0:3] : Std.Legacy.Range).start ([0:3] : Std.Legacy.Range).size ([0:3] : Std.Legacy.Range).step = [0, 1, 2] := by decide
            rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg] at hpd
            have h12 := safePost_forIn_list [0, 1, 2] (#[] : Array Val) _
              (fun st acc => hi ≤ st.producer.size ∧ ∀ l < acc.size, hi ≤ acc.getD l 0)
              (fun l _ acc sc sd res ⟨hhiC, hacc⟩ h' => by
                rw [bm_run_bind] at h'; cases hp' : (Builder.produce r _).run sc with
                | error _ => rw [hp'] at h'; cases h'
                | ok pp' =>
                  rw [hp'] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                  obtain ⟨hsp', hge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp'
                  refine ⟨hsp', Nat.le_trans hhiC hsp'.prodLe, fun j hj => ?_⟩
                  simp only [Array.size_push] at hj
                  by_cases hlt : j < acc.size
                  · rw [array_getD_push_lt _ _ _ _ hlt]; exact hacc j hlt
                  · have heq : j = acc.size := by omega
                    subst heq; rw [array_getD_push_eq]; exact Nat.le_trans hhiC hge)
              ⟨Nat.le_trans hhi (safePost_trans hsp1 hsp_pl).prodLe, fun _ hl => by simp at hl⟩ hpd
            have hsz : ppd.1.size = 3 := by
              have hSz : ∀ (xs : List ℕ) (acc : Array Val) {sc sd : St} {res : Array Val},
                  (forIn (m := BM) xs acc fun l out => do
                    let v ← Builder.produce r (base + slots + l)
                    pure (ForInStep.yield (out.push v))).run sc = .ok (res, sd) →
                  res.size = acc.size + xs.length := by
                intro xs; induction xs with
                | nil => intro acc sc sd res h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, _⟩; simp
                | cons l xs ih =>
                  intro acc sc sd res h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                  cases hp' : (Builder.produce r _).run sc with
                  | error _ => rw [hp'] at h'; cases h'
                  | ok pp' => rw [hp'] at h'; simp only [bm_run_pure] at h'; have := ih (acc.push pp'.1) h'; simp at this ⊢; omega
              simpa using hSz [0, 1, 2] #[] hpd
            exact ⟨h12.1, hsz, fun l hl => h12.2.2 l (by omega)⟩
          exact ⟨safePost_trans (safePost_trans hsp1 hsp_pl) hsp_pd.1, hsp_pd.2.1, hsp_pd.2.2⟩
  cases op
  · exact hKb 0 b hb h
  · exact hKb 1 b hb h
  · exact hKb 0 a ha h

theorem safePost_portOf {lo hi : ℕ} {limbs : Array Val} {src : Source} {s s' : St} {a : Unit}
    (hl : ∀ l < limbs.size, Outside lo hi (limbs.getD l 0))
    (h : (Builder.portOf limbs src).run s = .ok (a, s')) : SafePost lo hi s s' := by
  unfold Builder.portOf at h
  rw [bm_run_bind, bm_run_need] at h
  cases hsz : (limbs.size == src.limbs) <;> simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  · rw [bm_run_bind, Builder.width, bm_run_bind, bm_run_get] at h; dsimp only at h
    rw [bm_run_pure] at h; dsimp only at h; rw [bm_run_bind, bm_run_get] at h; dsimp only at h
    rw [bm_run_bind] at h
    cases hn : (s.portUnits.getD (limbs.size - 3) default).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u, r, _⟩, sm⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h; rw [bm_run_bind] at h
      have hsp1 : SafePost lo hi s { sm with portUnits := sm.portUnits.set! (limbs.size - 3) u } :=
        safePost_trans (safePost_unitsNext hn) (safePost_of_eq rfl rfl rfl rfl rfl rfl)
      cases hpl : (forIn (m := BM) [0:limbs.size] () fun l _ => do
          Builder.place r l (limbs.getD l 0); pure (ForInStep.yield ())).run { sm with portUnits := sm.portUnits.set! (limbs.size - 3) u } with
      | error _ => rw [hpl] at h; cases h
      | ok ppl =>
        rw [hpl] at h; dsimp only at h
        have hsp_pl : SafePost lo hi { sm with portUnits := sm.portUnits.set! (limbs.size - 3) u } ppl.2 := by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hpl
          exact (safePost_forIn_list _ () _ (fun _ _ => True) (fun l hmem _ sc sd res _ hr => by
            have hlt : l < limbs.size := by
              rw [List.mem_range'] at hmem; rcases hmem with ⟨j, hj, rfl⟩; simp at hj ⊢; omega
            rw [bm_run_bind] at hr; cases h1 : (Builder.place r l (limbs.getD l 0)).run sc with
            | error _ => rw [h1] at hr; cases hr
            | ok p1 =>
              rw [h1] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              exact ⟨safePost_place (hl l hlt) h1, trivial⟩) trivial hpl).1
        exact safePost_trans hsp1 (safePost_trans hsp_pl (safePost_port h))

theorem safePost_freeElement {lo hi id : ℕ} {l : Array Val} {msg : Array Bit} {s s' : St}
    {res : Array Bit × (ℕ × Array Val × Array Val × Array Val)}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size) (hpz : PackZeroOut lo hi s)
    (hl : ∀ i < 3, Outside lo hi (l.getD i 0))
    (hmsg : ∀ i < msg.size, ∀ v, msg.getD i .zero = .v v → Outside lo hi v)
    (h : (Builder.freeElement l id msg).run s = .ok (res, s')) :
    SafePost lo hi s s' ∧ (∀ i < res.1.size, ∀ v, res.1.getD i .zero = .v v → Outside lo hi v) := by
  unfold Builder.freeElement at h
  rw [bm_run_bind] at h
  cases hL1 : (forIn (m := BM) [0:24] (msg, (#[] : Array Val), (#[[], [], []] : Array (List (ℕ × Val)))) _).run s with
  | error _ => rw [hL1] at h; cases h
  | ok pL1 =>
    rw [hL1] at h; dsimp only at h
    have hL1_sp : SafePost lo hi s pL1.2 ∧
        (∀ i < pL1.1.1.size, ∀ v, pL1.1.1.getD i .zero = .v v → Outside lo hi v) ∧
        (∀ li < 3, ∀ t ∈ pL1.1.2.2.getD li [], Outside lo hi t.2) := by
      have hInv := safePost_forIn_range [0:24] (msg, (#[] : Array Val), (#[[], [], []] : Array (List (ℕ × Val)))) _
        (fun st acc => hi ≤ st.producer.size ∧
          (∀ i < acc.1.size, ∀ v, acc.1.getD i .zero = .v v → Outside lo hi v) ∧
          (∀ li < 3, ∀ t ∈ acc.2.2.getD li [], Outside lo hi t.2))
        (fun byte acc sa sb r ⟨hhiA, hmA, hlbA⟩ hr => by
          rw [bm_run_bind] at hr
          cases hIn : (forIn (m := BM) [0:8] acc _).run sa with
          | error _ => rw [hIn] at hr; cases hr
          | ok pIn =>
            rw [hIn] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
            exact safePost_forIn_range [0:8] acc _
              (fun st a => hi ≤ st.producer.size ∧
                (∀ i < a.1.size, ∀ v, a.1.getD i .zero = .v v → Outside lo hi v) ∧
                (∀ li < 3, ∀ t ∈ a.2.2.getD li [], Outside lo hi t.2))
              (fun bit a sc sd r' ⟨hhiC, hmC, hlbC⟩ hr' => by
                rw [bm_run_bind] at hr'
                cases hbc : Builder.bitAndCopy.run sc with
                | error _ => rw [hbc] at hr'; cases hr'
                | ok pbc =>
                  rw [hbc] at hr'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩
                  obtain ⟨hsp, hv1, hv2⟩ := safePost_bitAndCopy (lo := lo) (hi := hi) hhiC hbc
                  refine ⟨hsp, Nat.le_trans hhiC hsp.prodLe, ?_, ?_⟩
                  · intro i hi' v hv
                    simp only [Array.size_push] at hi'
                    by_cases hlt : i < a.1.size
                    · rw [array_getD_push_lt _ _ _ _ hlt] at hv; exact hmC i hlt v hv
                    · have heq : i = a.1.size := by omega
                      subst heq; rw [array_getD_push_eq] at hv; cases hv
                      split_ifs <;> [exact outside_of_ge hv2; exact outside_of_ge hv1]
                  · intro li hli t ht
                    by_cases hliEq : li = 2 - byte / 8
                    · subst hliEq
                      by_cases hsz : 2 - byte / 8 < a.2.2.size
                      · have hget : (a.2.2.modify (2 - byte / 8) (· ++ [(8 * (7 - byte % 8) + bit, pbc.1.1)])).getD (2 - byte / 8) [] =
                            a.2.2.getD (2 - byte / 8) [] ++ [(8 * (7 - byte % 8) + bit, pbc.1.1)] := by
                          simp [Array.getD, Array.modify, Array.modifyM, hsz]
                        rw [hget, List.mem_append, List.mem_singleton] at ht
                        rcases ht with ht | rfl
                        · exact hlbC _ hli t ht
                        · exact outside_of_ge hv1
                      · have hget : (a.2.2.modify (2 - byte / 8) (· ++ [(8 * (7 - byte % 8) + bit, pbc.1.1)])).getD (2 - byte / 8) [] = [] := by
                          rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
                          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hsz)]
                        rw [hget] at ht; cases ht
                    · have hget : (a.2.2.modify (2 - byte / 8) (· ++ [(8 * (7 - byte % 8) + bit, pbc.1.1)])).getD li [] =
                          a.2.2.getD li [] := by
                        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
                        have hne' : ¬ (2 - byte / 8 = li) := Ne.symm hliEq
                        simp [hne']
                      rw [hget] at ht; exact hlbC li hli t ht)
              ⟨hhiA, hmA, hlbA⟩ hIn)
        ⟨hhi, hmsg, fun li hli t ht => by interval_cases li <;> simp [Array.getD] at ht⟩ hL1
      exact ⟨hInv.1, hInv.2.2.1, hInv.2.2.2⟩
    rcases hL1_sp with ⟨hsp1, hmsg1, hlb1⟩
    rw [bm_run_bind] at h
    cases hL2 : (forIn (m := BM) [0:3] (#[] : Array Val) fun li packed => do
        let v ← Builder.pack (pL1.1.2.2.getD li [])
        pure (ForInStep.yield (packed.push v))).run pL1.2 with
    | error _ => rw [hL2] at h; cases h
    | ok pL2 =>
      rw [hL2] at h; dsimp only at h
      have hL2_sp : SafePost lo hi pL1.2 pL2.2 ∧ ∀ li < 3, Outside lo hi (pL2.1.getD li 0) := by
        have hrg : List.range' ([0:3] : Std.Legacy.Range).start ([0:3] : Std.Legacy.Range).size ([0:3] : Std.Legacy.Range).step = [0, 1, 2] := by decide
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg] at hL2
        have hInv := safePost_forIn_list [0, 1, 2] (#[] : Array Val) _
          (fun st acc => st.logWidth = 4 ∧ hi ≤ st.producer.size ∧ PackZeroOut lo hi st ∧
            ∀ j < acc.size, hi ≤ acc.getD j 0)
          (fun li hmem acc sa sb r ⟨hlogA, hhiA, hpzA, haccA⟩ hr => by
            have hli3 : li < 3 := by simp at hmem; omega
            rw [bm_run_bind] at hr
            cases hp' : (Builder.pack (pL1.1.2.2.getD li [])).run sa with
            | error _ => rw [hp'] at hr; cases hr
            | ok pp' =>
              rw [hp'] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              obtain ⟨hsp', hv_hi⟩ := safePost_pack (lo := lo) (hi := hi) hlogA hhiA hpzA (hlb1 li hli3) hp'
              refine ⟨hsp', hsp'.logEq.trans hlogA, Nat.le_trans hhiA hsp'.prodLe, hsp'.pzOut hpzA, fun j hj => ?_⟩
              simp only [Array.size_push] at hj
              by_cases hlt : j < acc.size
              · rw [array_getD_push_lt _ _ _ _ hlt]; exact haccA j hlt
              · have heq : j = acc.size := by omega
                subst heq; rw [array_getD_push_eq]; exact hv_hi)
          ⟨hsp1.logEq.trans hlog, Nat.le_trans hhi hsp1.prodLe, hsp1.pzOut hpz, fun _ hj => by simp at hj⟩ hL2
        have hsz : pL2.1.size = 3 := by
          have hSz : ∀ (xs : List ℕ) (acc : Array Val) {sc sd : St} {res : Array Val},
              (forIn (m := BM) xs acc fun li packed => do
                let v ← Builder.pack (pL1.1.2.2.getD li [])
                pure (ForInStep.yield (packed.push v))).run sc = .ok (res, sd) →
              res.size = acc.size + xs.length := by
            intro xs; induction xs with
            | nil => intro acc sc sd res hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, _⟩; simp
            | cons l xs ih =>
              intro acc sc sd res hr; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at hr
              cases hp' : (Builder.pack _).run sc with
              | error _ => rw [hp'] at hr; cases hr
              | ok pp' => rw [hp'] at hr; simp only [bm_run_pure] at hr; have := ih (acc.push pp'.1) hr; simp at this ⊢; omega
          simpa using hSz [0, 1, 2] #[] hL2
        exact ⟨hInv.1, fun li hli => outside_of_ge (hInv.2.2.2.2 li (by omega))⟩
      rw [bm_run_bind] at h
      cases ha : (Builder.arith .add pL2.1 l true).run pL2.2 with
      | error _ => rw [ha] at h; cases h
      | ok pa =>
        rw [ha] at h; dsimp only at h; rw [bm_run_bind] at h
        have hsp12 := safePost_trans hsp1 hL2_sp.1
        obtain ⟨hsp_a, hsz_a, hge_a⟩ := safePost_arith (lo := lo) (hi := hi) (Nat.le_trans hhi hsp12.prodLe) hL2_sp.2 hl ha
        cases hp : (Builder.portOf pa.1 .zero).run pa.2 with
        | error _ => rw [hp] at h; cases h
        | ok pp =>
          rw [hp] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hsp_p := safePost_portOf (lo := lo) (hi := hi) (fun i hi' => outside_of_ge (hge_a i (by omega))) hp
          exact ⟨safePost_trans hsp12 (safePost_trans hsp_a hsp_p), hmsg1⟩

theorem safePost_roundRows {lo hi planes : ℕ} {s s' : St} {res : Array ℕ × Array (Array ℕ)}
    (h : (Builder.roundRows planes).run s = .ok (res, s')) :
    SafePost lo hi s s' ∧
    s'.producer.size = s.producer.size ∧
    (∀ p, s'.cell.getD p NONE = s.cell.getD p NONE) ∧
    s'.packZero = s.packZero ∧
    s'.k0 = s.k0 ∧ s'.k1 = s.k1 ∧
    (∀ rw ∈ res.1.toList, rw < s'.rowRegion.size ∧ s'.rowRegion.getD rw 0 = s.k0) ∧
    (∀ pl ∈ res.2.toList, ∀ rw ∈ pl.toList, rw < s'.rowRegion.size ∧ s'.rowRegion.getD rw 0 = s.k1) := by
  unfold Builder.roundRows at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
  cases hk0 : (forIn (m := BM) [0:64] (#[] : Array ℕ) fun _ k0 => do
      let r ← Builder.row s.k0; pure (ForInStep.yield (k0.push r))).run s with
  | error _ => rw [hk0] at h; cases h
  | ok pk0 =>
    rw [hk0] at h; dsimp only at h; rw [bm_run_bind] at h
    have hk0_sp : SafePost lo hi s pk0.2 ∧ pk0.2.producer.size = s.producer.size ∧
        (∀ p, pk0.2.cell.getD p NONE = s.cell.getD p NONE) ∧ pk0.2.packZero = s.packZero ∧
        (∀ rw ∈ pk0.1.toList, rw < pk0.2.rowRegion.size ∧ pk0.2.rowRegion.getD rw 0 = s.k0) := by
      have h1 := safePost_forIn_range [0:64] (#[] : Array ℕ) _
        (fun st acc => st.producer.size = s.producer.size ∧ (∀ p, st.cell.getD p NONE = s.cell.getD p NONE) ∧
          st.packZero = s.packZero ∧ ∀ rw ∈ acc.toList, rw < st.rowRegion.size ∧ st.rowRegion.getD rw 0 = s.k0)
        (fun _ acc sa sb r ⟨hpr, hcel, hpz, hacc⟩ hr => by
          rw [bm_run_bind] at hr
          cases hrw : (Builder.row s.k0).run sa with
          | error _ => rw [hrw] at hr; cases hr
          | ok prw =>
            rw [hrw] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
            have hsp := safePost_row (lo := lo) (hi := hi) hrw
            simp [Builder.row, Builder.width] at hrw; rcases hrw with ⟨rfl, rfl⟩
            refine ⟨hsp, hpr, fun p => (cell_append_replicate_none _ _ p).trans (hcel p), hpz, fun rw hrw' => ?_⟩
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hrw'
            rcases hrw' with hmem | rfl
            · obtain ⟨h1, h2⟩ := hacc rw hmem
              exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ _ _ h1]; exact h2⟩
            · exact ⟨by simp, by rw [array_getD_push_eq]⟩)
        ⟨rfl, fun _ => rfl, rfl, fun _ hm => by cases hm⟩ hk0
      exact ⟨h1.1, h1.2⟩
    cases hk1 : (forIn (m := BM) [1:planes] (#[] : Array (Array ℕ)) _).run pk0.2 with
    | error _ => rw [hk1] at h; cases h
    | ok pk1 =>
      rw [hk1] at h; dsimp only at h; rw [bm_run_bind] at h
      have hk1_sp : SafePost lo hi pk0.2 pk1.2 ∧ pk1.2.producer.size = pk0.2.producer.size ∧
          (∀ p, pk1.2.cell.getD p NONE = pk0.2.cell.getD p NONE) ∧ pk1.2.packZero = pk0.2.packZero ∧
          (∀ pl ∈ pk1.1.toList, ∀ rw ∈ pl.toList, rw < pk1.2.rowRegion.size ∧ pk1.2.rowRegion.getD rw 0 = s.k1) := by
        have h1 := safePost_forIn_range [1:planes] (#[] : Array (Array ℕ)) _
          (fun st acc => st.producer.size = pk0.2.producer.size ∧ (∀ p, st.cell.getD p NONE = pk0.2.cell.getD p NONE) ∧
            st.packZero = pk0.2.packZero ∧ ∀ pl ∈ acc.toList, ∀ rw ∈ pl.toList, rw < st.rowRegion.size ∧ st.rowRegion.getD rw 0 = s.k1)
          (fun _ acc sa sb r ⟨hpr, hcel, hpz, hacc⟩ hr => by
            rw [bm_run_bind] at hr
            cases hin : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with
            | error _ => rw [hin] at hr; cases hr
            | ok pin =>
              rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              have h2 := safePost_forIn_range [0:64] (#[] : Array ℕ) _
                (fun st pl => st.producer.size = sa.producer.size ∧ (∀ p, st.cell.getD p NONE = sa.cell.getD p NONE) ∧
                  st.packZero = sa.packZero ∧ ∀ rw ∈ pl.toList, rw < st.rowRegion.size ∧ st.rowRegion.getD rw 0 = s.k1)
                (fun _ pl sc sd r' ⟨hpr', hcel', hpz', hpl'⟩ hr' => by
                  rw [bm_run_bind] at hr'; cases hrw : (Builder.row s.k1).run sc with
                  | error _ => rw [hrw] at hr'; cases hr'
                  | ok prw =>
                    rw [hrw] at hr'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩
                    have hsp := safePost_row (lo := lo) (hi := hi) hrw
                    simp [Builder.row, Builder.width] at hrw; rcases hrw with ⟨rfl, rfl⟩
                    refine ⟨hsp, hpr', fun p => (cell_append_replicate_none _ _ p).trans (hcel' p), hpz', fun rw hrw' => ?_⟩
                    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hrw'
                    rcases hrw' with hmem | rfl
                    · obtain ⟨a1, a2⟩ := hpl' rw hmem
                      exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ _ _ a1]; exact a2⟩
                    · exact ⟨by simp, by rw [array_getD_push_eq]⟩)
                ⟨rfl, fun _ => rfl, rfl, fun _ hm => by cases hm⟩ hin
              refine ⟨h2.1, h2.2.1.trans hpr, fun p => (h2.2.2.1 p).trans (hcel p), h2.2.2.2.1.trans hpz, fun pl hpl rw hrw => ?_⟩
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at hpl
              rcases hpl with hmem | rfl
              · obtain ⟨a1, a2⟩ := hacc pl hmem rw hrw
                exact ⟨Nat.lt_of_lt_of_le a1 h2.1.rrLe, (h2.1.rrEq rw a1).trans a2⟩
              · exact h2.2.2.2.2 rw hrw)
          ⟨rfl, fun _ => rfl, rfl, fun _ hm => by cases hm⟩ hk1
        exact ⟨h1.1, h1.2⟩
      cases hpp : (forIn (m := BM) pk0.1 () fun r _ => do
          for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
          pure (ForInStep.yield ())).run pk1.2 with
      | error _ => rw [hpp] at h; cases h
      | ok ppp =>
        rw [hpp] at h; dsimp only at h; rw [bm_run_bind] at h
        have hpp_sp : SafePost lo hi pk1.2 ppp.2 ∧ ppp.2.producer.size = pk1.2.producer.size ∧
            (∀ p, ppp.2.cell.getD p NONE = pk1.2.cell.getD p NONE) ∧ ppp.2.packZero = pk1.2.packZero := by
          have h1 := safePost_forIn_array (lo := lo) (hi := hi) pk0.1 () _
            (fun st _ => st.producer.size = pk1.2.producer.size ∧ (∀ p, st.cell.getD p NONE = pk1.2.cell.getD p NONE) ∧ st.packZero = pk1.2.packZero)
            (fun rw _ _ sa sb res ⟨hpr, hcel, hpz⟩ hr => by
              rw [bm_run_bind] at hr
              cases hin : (forIn (m := BM) [0:3] () fun u _ => do Builder.poolPush (rw, 10 + 2 * u); pure (ForInStep.yield ())).run sa with
              | error _ => rw [hin] at hr; cases hr
              | ok pin =>
                rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                exact safePost_forIn_range (lo := lo) (hi := hi) [0:3] () _
                  (fun st _ => st.producer.size = pk1.2.producer.size ∧ (∀ p, st.cell.getD p NONE = pk1.2.cell.getD p NONE) ∧ st.packZero = pk1.2.packZero)
                  (fun u _ sc sd r' hst hr' => by
                    rw [bm_run_bind] at hr'; simp only [Builder.poolPush, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'
                    rcases hr' with ⟨rfl, rfl⟩
                    exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst⟩)
                  ⟨hpr, hcel, hpz⟩ hin)
            ⟨rfl, fun _ => rfl, rfl⟩ hpp
          exact ⟨h1.1, h1.2⟩
        cases hof : (forIn (m := BM) pk1.1 () fun plane _ => do
            for r in plane do Builder.offer r 15
            pure (ForInStep.yield ())).run ppp.2 with
        | error _ => rw [hof] at h; cases h
        | ok pof =>
          rw [hof] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hof_sp : SafePost lo hi ppp.2 pof.2 ∧ pof.2.producer.size = ppp.2.producer.size ∧
              (∀ p, pof.2.cell.getD p NONE = ppp.2.cell.getD p NONE) ∧ pof.2.packZero = ppp.2.packZero := by
            have h1 := safePost_forIn_array (lo := lo) (hi := hi) pk1.1 () _
              (fun st _ => st.producer.size = ppp.2.producer.size ∧ (∀ p, st.cell.getD p NONE = ppp.2.cell.getD p NONE) ∧ st.packZero = ppp.2.packZero)
              (fun pl _ _ sa sb res ⟨hpr, hcel, hpz⟩ hr => by
                rw [bm_run_bind] at hr
                cases hin : (forIn (m := BM) pl () fun r _ => do Builder.offer r 15; pure (ForInStep.yield ())).run sa with
                | error _ => rw [hin] at hr; cases hr
                | ok pin =>
                  rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                  exact safePost_forIn_array (lo := lo) (hi := hi) pl () _
                    (fun st _ => st.producer.size = ppp.2.producer.size ∧ (∀ p, st.cell.getD p NONE = ppp.2.cell.getD p NONE) ∧ st.packZero = ppp.2.packZero)
                    (fun rw _ _ sc sd r' hst hr' => by
                      rw [bm_run_bind] at hr'; simp only [Builder.offer, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'
                      rcases hr' with ⟨rfl, rfl⟩
                      exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst⟩)
                    ⟨hpr, hcel, hpz⟩ hin)
              ⟨rfl, fun _ => rfl, rfl⟩ hof
            exact ⟨h1.1, h1.2⟩
          have hsp_tail := safePost_trans hpp_sp.1 hof_sp.1
          have hsp_k1t := safePost_trans hk1_sp.1 hsp_tail
          refine ⟨safePost_trans hk0_sp.1 hsp_k1t,
            hof_sp.2.1.trans (hpp_sp.2.1.trans (hk1_sp.2.1.trans hk0_sp.2.1)),
            fun p => (hof_sp.2.2.1 p).trans ((hpp_sp.2.2.1 p).trans ((hk1_sp.2.2.1 p).trans (hk0_sp.2.2.1 p))),
            hof_sp.2.2.2.trans (hpp_sp.2.2.2.trans (hk1_sp.2.2.2.1.trans hk0_sp.2.2.2.1)),
            ?_, ?_, fun rw hrw => ?_, fun pl hpl rw hrw => ?_⟩
          · have hK0 : ∀ (xs : List ℕ) (acc : Array ℕ) {sa sb : St} {r : Array ℕ},
                (forIn (m := BM) xs acc fun _ k0 => do let r ← Builder.row s.k0; pure (ForInStep.yield (k0.push r))).run sa = .ok (r, sb) → sb.k0 = sa.k0 := by
              intro xs; induction xs with
              | nil => intro acc sa sb r h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
              | cons _ xs ihx =>
                intro acc sa sb r h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                cases hrw : (Builder.row s.k0).run sa with
                | error _ => rw [hrw] at h'; cases h'
                | ok prw => rw [hrw] at h'; simp only [bm_run_pure] at h'; exact (ihx _ h').trans (row_k01 hrw).1
            have h0 : pk0.2.k0 = s.k0 := by rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk0; exact hK0 _ #[] hk0
            have h1' : pk1.2.k0 = pk0.2.k0 := by
              have hAux : ∀ (xs : List ℕ) (acc : Array (Array ℕ)) {sa sb : St} {r : Array (Array ℕ)},
                  (forIn (m := BM) xs acc fun _ k1 => do
                    let pl ← forIn (m := BM) [0:64] (#[] : Array ℕ) fun _ a => do let rw ← Builder.row s.k1; pure (ForInStep.yield (a.push rw))
                    pure (ForInStep.yield (k1.push pl))).run sa = .ok (r, sb) → sb.k0 = sa.k0 := by
                intro xs; induction xs with
                | nil => intro acc sa sb r h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
                | cons _ xs ihx =>
                  intro acc sa sb r h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                  cases hin : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with
                  | error _ => rw [hin] at h'; cases h'
                  | ok pin =>
                    rw [hin] at h'; simp only [bm_run_pure] at h'
                    have hIn : pin.2.k0 = sa.k0 := by
                      have hR : ∀ (ys : List ℕ) (ac : Array ℕ) {sc sd : St} {res' : Array ℕ},
                          (forIn (m := BM) ys ac fun _ a => do let rw ← Builder.row s.k1; pure (ForInStep.yield (a.push rw))).run sc = .ok (res', sd) → sd.k0 = sc.k0 := by
                        intro ys; induction ys with
                        | nil => intro ac sc sd res' h''; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩; rfl
                        | cons _ ys ihy =>
                          intro ac sc sd res' h''; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h''
                          cases hrw : (Builder.row s.k1).run sc with
                          | error _ => rw [hrw] at h''; cases h''
                          | ok prw => rw [hrw] at h''; simp only [bm_run_pure] at h''; exact (ihy _ h'').trans (row_k01 hrw).1
                      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin; exact hR _ #[] hin
                    exact (ihx _ h').trans hIn
              rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk1; exact hAux _ #[] hk1
            have h2' : ppp.2.k0 = pk1.2.k0 :=
              (safePost_forIn_array (lo := lo) (hi := hi) pk0.1 () _ (fun st _ => st.k0 = pk1.2.k0)
                (fun rw _ _ sa sb _ hst hr => by
                  rw [bm_run_bind] at hr; cases hin : (forIn (m := BM) [0:3] () _).run sa with
                  | error _ => rw [hin] at hr; cases hr
                  | ok pin =>
                    rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                    exact safePost_forIn_range (lo := lo) (hi := hi) [0:3] () _ (fun st _ => st.k0 = pk1.2.k0)
                      (fun _ _ sc sd _ hst' hr' => by rw [bm_run_bind] at hr'; simp only [Builder.poolPush, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩; exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst'⟩) hst hin)
                rfl hpp).2
            have h3' : pof.2.k0 = ppp.2.k0 :=
              (safePost_forIn_array (lo := lo) (hi := hi) pk1.1 () _ (fun st _ => st.k0 = ppp.2.k0)
                (fun pl _ _ sa sb _ hst hr => by
                  rw [bm_run_bind] at hr; cases hin : (forIn (m := BM) pl () _).run sa with
                  | error _ => rw [hin] at hr; cases hr
                  | ok pin =>
                    rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                    exact safePost_forIn_array (lo := lo) (hi := hi) pl () _ (fun st _ => st.k0 = ppp.2.k0)
                      (fun _ _ _ sc sd _ hst' hr' => by rw [bm_run_bind] at hr'; simp only [Builder.offer, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩; exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst'⟩) hst hin)
                rfl hof).2
            exact h3'.trans (h2'.trans (h1'.trans h0))
          · have hK1 : ∀ (xs : List ℕ) (acc : Array ℕ) {sa sb : St} {r : Array ℕ},
                (forIn (m := BM) xs acc fun _ k0 => do let r ← Builder.row s.k0; pure (ForInStep.yield (k0.push r))).run sa = .ok (r, sb) → sb.k1 = sa.k1 := by
              intro xs; induction xs with
              | nil => intro acc sa sb r h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
              | cons _ xs ihx =>
                intro acc sa sb r h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                cases hrw : (Builder.row s.k0).run sa with
                | error _ => rw [hrw] at h'; cases h'
                | ok prw => rw [hrw] at h'; simp only [bm_run_pure] at h'; exact (ihx _ h').trans (row_k01 hrw).2
            have h0 : pk0.2.k1 = s.k1 := by rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk0; exact hK1 _ #[] hk0
            have h1' : pk1.2.k1 = pk0.2.k1 := by
              have hAux : ∀ (xs : List ℕ) (acc : Array (Array ℕ)) {sa sb : St} {r : Array (Array ℕ)},
                  (forIn (m := BM) xs acc fun _ k1 => do
                    let pl ← forIn (m := BM) [0:64] (#[] : Array ℕ) fun _ a => do let rw ← Builder.row s.k1; pure (ForInStep.yield (a.push rw))
                    pure (ForInStep.yield (k1.push pl))).run sa = .ok (r, sb) → sb.k1 = sa.k1 := by
                intro xs; induction xs with
                | nil => intro acc sa sb r h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
                | cons _ xs ihx =>
                  intro acc sa sb r h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                  cases hin : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with
                  | error _ => rw [hin] at h'; cases h'
                  | ok pin =>
                    rw [hin] at h'; simp only [bm_run_pure] at h'
                    have hIn : pin.2.k1 = sa.k1 := by
                      have hR : ∀ (ys : List ℕ) (ac : Array ℕ) {sc sd : St} {res' : Array ℕ},
                          (forIn (m := BM) ys ac fun _ a => do let rw ← Builder.row s.k1; pure (ForInStep.yield (a.push rw))).run sc = .ok (res', sd) → sd.k1 = sc.k1 := by
                        intro ys; induction ys with
                        | nil => intro ac sc sd res' h''; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩; rfl
                        | cons _ ys ihy =>
                          intro ac sc sd res' h''; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h''
                          cases hrw : (Builder.row s.k1).run sc with
                          | error _ => rw [hrw] at h''; cases h''
                          | ok prw => rw [hrw] at h''; simp only [bm_run_pure] at h''; exact (ihy _ h'').trans (row_k01 hrw).2
                      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin; exact hR _ #[] hin
                    exact (ihx _ h').trans hIn
              rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk1; exact hAux _ #[] hk1
            have h2' : ppp.2.k1 = pk1.2.k1 :=
              (safePost_forIn_array (lo := lo) (hi := hi) pk0.1 () _ (fun st _ => st.k1 = pk1.2.k1)
                (fun rw _ _ sa sb _ hst hr => by
                  rw [bm_run_bind] at hr; cases hin : (forIn (m := BM) [0:3] () _).run sa with
                  | error _ => rw [hin] at hr; cases hr
                  | ok pin =>
                    rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                    exact safePost_forIn_range (lo := lo) (hi := hi) [0:3] () _ (fun st _ => st.k1 = pk1.2.k1)
                      (fun _ _ sc sd _ hst' hr' => by rw [bm_run_bind] at hr'; simp only [Builder.poolPush, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩; exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst'⟩) hst hin)
                rfl hpp).2
            have h3' : pof.2.k1 = ppp.2.k1 :=
              (safePost_forIn_array (lo := lo) (hi := hi) pk1.1 () _ (fun st _ => st.k1 = ppp.2.k1)
                (fun pl _ _ sa sb _ hst hr => by
                  rw [bm_run_bind] at hr; cases hin : (forIn (m := BM) pl () _).run sa with
                  | error _ => rw [hin] at hr; cases hr
                  | ok pin =>
                    rw [hin] at hr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                    exact safePost_forIn_array (lo := lo) (hi := hi) pl () _ (fun st _ => st.k1 = ppp.2.k1)
                      (fun _ _ _ sc sd _ hst' hr' => by rw [bm_run_bind] at hr'; simp only [Builder.offer, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩; exact ⟨safePost_of_eq rfl rfl rfl rfl rfl rfl, hst'⟩) hst hin)
                rfl hof).2
            exact h3'.trans (h2'.trans (h1'.trans h0))
          · obtain ⟨a1, a2⟩ := hk0_sp.2.2.2.2 rw hrw
            exact ⟨Nat.lt_of_lt_of_le a1 hsp_k1t.rrLe, (hsp_k1t.rrEq rw a1).trans a2⟩
          · obtain ⟨a1, a2⟩ := hk1_sp.2.2.2.2 pl hpl rw hrw
            exact ⟨Nat.lt_of_lt_of_le a1 hsp_tail.rrLe, (hsp_tail.rrEq rw a1).trans a2⟩

theorem safePost_dMix {lo hi : ℕ} {c : Array Val} {s s' : St} {d : Array Val}
    (hhi : hi ≤ s.producer.size) (hc : ∀ u < 320, Outside lo hi (c.getD u 0))
    (h : (Builder.dMix c).run s = .ok (d, s')) :
    SafePost lo hi s s' ∧ d.size = 320 ∧ ∀ u < 320, hi ≤ d.getD u 0 := by
  unfold Builder.dMix at h
  rw [bm_run_bind] at h
  cases hL : (forIn (m := BM) [0:5] (Array.replicate 320 0) _).run s with
  | error _ => rw [hL] at h; cases h
  | ok pL =>
    rw [hL] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hOuter : ∀ (rem x : ℕ) (acc : Array Val) {sa sb : St} {res : Array Val},
        x + rem = 5 → acc.size = 320 → hi ≤ sa.producer.size →
        (∀ u < 64 * x, hi ≤ acc.getD u 0) →
        (forIn (m := BM) (List.range' x rem 1) acc fun x' d => do
          let d ← forIn (m := BM) [0:64] d fun z d => do
            let (r, slot) ← match ← Builder.poolPop with
              | some unit => pure unit
              | none => do
                let r ← Builder.row (← get).kd
                for u in [1:8] do Builder.poolPush (r, 2 * u)
                pure (r, 0)
            Builder.place r slot (c.getD (64 * ((x' + 4) % 5) + z) 0)
            Builder.place r (slot + 1) (c.getD (64 * ((x' + 1) % 5) + (z + 63) % 64) 0)
            let v ← Builder.produce r slot
            pure (ForInStep.yield (d.set! (64 * x' + z) v))
          pure (ForInStep.yield d)).run sa = .ok (res, sb) →
        SafePost lo hi sa sb ∧ res.size = 320 ∧ ∀ u < 320, hi ≤ res.getD u 0 := by
      intro rem; induction rem with
      | zero =>
        intro x acc sa sb res hx hsz _ hacc hr
        have hxeq : x = 5 := by omega
        subst hxeq
        simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, hsz, hacc⟩
      | succ rem ih =>
        intro x acc sa sb res hx hsz hhiA hacc hr
        rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
        cases hIn : (forIn (m := BM) [0:64] acc _).run sa with
        | error _ => rw [hIn] at hr; cases hr
        | ok pIn =>
          rw [hIn] at hr; simp only [bm_run_pure] at hr
          let bodyZ : ℕ → Array Val → BM (ForInStep (Array Val)) := fun z' d => do
            let (r, slot) ← match ← Builder.poolPop with
              | some unit => pure unit
              | none => do
                let r ← Builder.row (← get).kd
                for u in [1:8] do Builder.poolPush (r, 2 * u)
                pure (r, 0)
            Builder.place r slot (c.getD (64 * ((x + 4) % 5) + z') 0)
            Builder.place r (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z' + 63) % 64) 0)
            let v ← Builder.produce r slot
            pure (ForInStep.yield (d.set! (64 * x + z') v))
          have hInner : ∀ (rz z : ℕ) (accZ : Array Val) {sc sd : St} {rZ : Array Val},
              z + rz = 64 → accZ.size = 320 → hi ≤ sc.producer.size →
              (∀ u < 64 * x + z, hi ≤ accZ.getD u 0) →
              (forIn (m := BM) (List.range' z rz 1) accZ bodyZ).run sc = .ok (rZ, sd) →
              SafePost lo hi sc sd ∧ rZ.size = 320 ∧ ∀ u < 64 * x + 64, hi ≤ rZ.getD u 0 := by
            intro rz; induction rz with
            | zero =>
              intro z accZ sc sd rZ hz hszZ _ haccZ hrZ
              have hzeq : z = 64 := by omega
              subst hzeq
              simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrZ
              rcases hrZ with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, hszZ, haccZ⟩
            | succ rz ihz =>
              intro z accZ sc sd rZ hz hszZ hhiC haccZ hrZ
              rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hrZ
              cases hstep : (bodyZ z accZ).run sc with
              | error _ => rw [hstep] at hrZ; cases hrZ
              | ok pstep =>
                rw [hstep] at hrZ; dsimp only at hrZ
                have hStep : SafePost lo hi sc pstep.2 ∧ ∃ v, hi ≤ v ∧ pstep.1 = ForInStep.yield (accZ.set! (64 * x + z) v) := by
                  dsimp only [bodyZ] at hstep
                  rw [bm_run_bind] at hstep
                  cases hpop : Builder.poolPop.run sc with
                  | error _ => rw [hpop] at hstep; cases hstep
                  | ok ppop =>
                    rw [hpop] at hstep; dsimp only at hstep
                    have hSlot : ∀ (rw slot : ℕ) {sm : St}, SafePost lo hi sc sm →
                        (do
                          Builder.place rw slot (c.getD (64 * ((x + 4) % 5) + z) 0)
                          Builder.place rw (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
                          let v ← Builder.produce rw slot
                          pure (ForInStep.yield (accZ.set! (64 * x + z) v))).run sm = .ok pstep →
                        SafePost lo hi sc pstep.2 ∧ ∃ v, hi ≤ v ∧ pstep.1 = ForInStep.yield (accZ.set! (64 * x + z) v) := by
                      intro rw slot sm hspM hS
                      rw [bm_run_bind] at hS
                      cases hpl1 : (Builder.place rw slot (c.getD (64 * ((x + 4) % 5) + z) 0)).run sm with
                      | error _ => rw [hpl1] at hS; cases hS
                      | ok ppl1 =>
                        rw [hpl1] at hS; dsimp only at hS; rw [bm_run_bind] at hS
                        cases hpl2 : (Builder.place rw (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)).run ppl1.2 with
                        | error _ => rw [hpl2] at hS; cases hS
                        | ok ppl2 =>
                          rw [hpl2] at hS; dsimp only at hS; rw [bm_run_bind] at hS
                          cases hpd : (Builder.produce rw slot).run ppl2.2 with
                          | error _ => rw [hpd] at hS; cases hS
                          | ok ppd =>
                            rw [hpd] at hS; simp only [bm_run_pure, Except.ok.injEq] at hS
                            rw [← hS]
                            have hsp1 := safePost_place (hc _ (by omega)) hpl1
                            have hsp2 := safePost_place (hc _ (by omega)) hpl2
                            obtain ⟨hsp3, hv_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hpd
                            have hsp_all := safePost_trans hspM (safePost_trans hsp1 (safePost_trans hsp2 hsp3))
                            have hv_hi : hi ≤ ppd.1 := Nat.le_trans hhiC (Nat.le_trans (safePost_trans hspM (safePost_trans hsp1 hsp2)).prodLe hv_ge)
                            exact ⟨hsp_all, ppd.1, hv_hi, rfl⟩
                    have hsp_pop := safePost_poolPop (lo := lo) (hi := hi) hpop
                    cases hopt : ppop.1 with
                    | some unit =>
                      rw [hopt] at hstep; rw [bm_run_bind, bm_run_pure] at hstep; dsimp only at hstep
                      exact hSlot unit.1 unit.2 hsp_pop hstep
                    | none =>
                      rw [hopt] at hstep
                      rw [bm_run_bind, bm_run_get] at hstep; dsimp only at hstep
                      rw [bm_run_bind] at hstep
                      cases hrw : (Builder.row ppop.2.kd).run ppop.2 with
                      | error _ => rw [hrw] at hstep; cases hstep
                      | ok prw =>
                        rw [hrw] at hstep; dsimp only at hstep; rw [bm_run_bind] at hstep
                        cases hps : (forIn (m := BM) [1:8] () fun u _ => do Builder.poolPush (prw.1, 2 * u); pure (ForInStep.yield ())).run prw.2 with
                        | error _ => rw [hps] at hstep; cases hstep
                        | ok pps =>
                          rw [hps] at hstep; dsimp only at hstep; rw [bm_run_bind, bm_run_pure] at hstep; dsimp only at hstep
                          have hsp_ps : SafePost lo hi prw.2 pps.2 :=
                            (safePost_forIn_range (lo := lo) (hi := hi) [1:8] () _ (fun _ _ => True) (fun u _ sc' sd' r' _ hr' => by
                              rw [bm_run_bind] at hr'; cases hpu : (Builder.poolPush (prw.1, 2 * u)).run sc' with
                              | error _ => rw [hpu] at hr'; cases hr'
                              | ok ppu => rw [hpu] at hr'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'; rcases hr' with ⟨rfl, rfl⟩; exact ⟨safePost_poolPush hpu, trivial⟩) trivial hps).1
                          exact hSlot prw.1 0 (safePost_trans hsp_pop (safePost_trans (safePost_row hrw) hsp_ps)) hstep
                rcases hStep with ⟨hsp_all, v, hv_hi, hyeq⟩
                rw [hyeq] at hrZ
                obtain ⟨hsp_rest, hsz_r, hacc_r⟩ := ihz (z + 1) (accZ.set! (64 * x + z) v) (by omega) (by simp [hszZ])
                  (Nat.le_trans hhiC hsp_all.prodLe) (fun u hu => by
                    by_cases heq : u = 64 * x + z
                    · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv_hi
                    · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact haccZ u (by omega)) hrZ
                exact ⟨safePost_trans hsp_all hsp_rest, hsz_r, hacc_r⟩
          have hrg64 : List.range' ([0:64] : Std.Legacy.Range).start ([0:64] : Std.Legacy.Range).size ([0:64] : Std.Legacy.Range).step = List.range' 0 64 1 := by
            apply congrArg (fun n => List.range' 0 n 1); decide
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg64] at hIn
          obtain ⟨hsp1, hsz1, hacc1⟩ := hInner 64 0 acc rfl hsz hhiA (by simpa using hacc) hIn
          obtain ⟨hsp2, hsz2, hacc2⟩ := ih (x + 1) pIn.1 (by omega) hsz1 (Nat.le_trans hhiA hsp1.prodLe) (fun u hu => hacc1 u (by omega)) hr
          exact ⟨safePost_trans hsp1 hsp2, hsz2, hacc2⟩
    have hrg5 : List.range' ([0:5] : Std.Legacy.Range).start ([0:5] : Std.Legacy.Range).size ([0:5] : Std.Legacy.Range).step = List.range' 0 5 1 := by
      apply congrArg (fun n => List.range' 0 n 1); decide
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg5] at hL
    exact hOuter 5 0 (Array.replicate 320 0) rfl (by simp) hhi (fun _ hu => by omega) hL

/-- Helper: Steps 2-4 (plane 0 produce, planes `1..planesJ`, optional `dMix`) of one round `j` of
`Builder.permute`. Reused by both `safePost_permute` and round 0 of `seed_unique_fwd`. -/
private theorem safePost_permute_round_tail {lo hi j : ℕ} {rounds : Array (Array ℕ × Array (Array ℕ))}
    {c d : Array Val} {trA trC trD : Array (Array Val)} {trP : Array (Array (Array Val))}
    {s s' : St} {res : ForInStep (Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))}
    (hhi : hi ≤ s.producer.size)
    (hpl_le : 1 + (rounds.getD j default).2.size ≤ 5)
    (hpl : j < 23 → 1 + (rounds.getD j default).2.size = 5)
    (h : (do
        let rc := keccakRC.getD j 0
        let (k0, k1) := rounds.getD j default
        let planesJ := 1 + k1.size
        let mut out : Array Val := Array.replicate 1600 NONE
        let mut p : Array Val := Array.replicate 320 NONE
        for z in [0:64] do
          let rw := k0.getD z 0
          if rc >>> z.toUInt64 &&& 1 == 1 then
            Builder.setKappa rw 0 1
            Builder.setKappa rw 5 1
          for x in [0:5] do
            out := out.set! (64 * x + z) (← Builder.produce rw x)
            if planesJ > 1 then
              p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
        let mut planes : Array (Array Val) := #[p]
        for yp in [1:planesJ] do
          for z in [0:64] do
            let rw := (k1.getD (yp - 1) #[]).getD z 0
            for x in [0:5] do
              Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
            for x in [0:5] do
              out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
              p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
          planes := planes.push p
        let trP := trP.push planes
        let a := out
        let trA := trA.push a
        if j < 23 then
          let c := p
          let trC := trC.push c
          let d ← Builder.dMix c
          let trD := trD.push d
          pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
        else
          pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))).run s = .ok (res, s')) :
    SafePost lo hi s s' ∧
    match res with
    | .done _ => False
    | .yield st' =>
      st'.1.size = 1600 ∧
      (∀ i < 1600, st'.1.getD i NONE ≠ NONE → hi ≤ st'.1.getD i NONE) ∧
      (1 + (rounds.getD j default).2.size = 5 → ∀ i < 1600, hi ≤ st'.1.getD i 0) ∧
      (j < 23 → (∀ i < 1600, hi ≤ st'.1.getD i 0) ∧ (∀ u < 320, hi ≤ st'.2.2.2.2.1.getD u 0)) := by
  rw [bm_run_bind] at h
  cases hP0 : (forIn (m := BM) [0:64] (Array.replicate 1600 NONE, Array.replicate 320 NONE) _).run s with
  | error _ => rw [hP0] at h; cases h
  | ok pP0 =>
    rw [hP0] at h; dsimp only at h
    set planesJ := 1 + (rounds.getD j default).2.size
    have hP0_sp : SafePost lo hi s pP0.2 ∧ pP0.1.1.size = 1600 ∧ pP0.1.2.size = 320 ∧
        (∀ i < 1600, pP0.1.1.getD i NONE ≠ NONE → hi ≤ pP0.1.1.getD i NONE) ∧
        (∀ x < 5, ∀ z < 64, hi ≤ pP0.1.1.getD (64 * x + z) 0) ∧
        (planesJ > 1 → ∀ u < 320, hi ≤ pP0.1.2.getD u 0) := by
      let bodyZ0 : ℕ → Array Val × Array Val → BM (ForInStep (Array Val × Array Val)) := fun z' st => do
        let rw := (rounds.getD j default).1.getD z' 0
        if keccakRC.getD j 0 >>> z'.toUInt64 &&& 1 == 1 then
          Builder.setKappa rw 0 1
          Builder.setKappa rw 5 1
        let st ← forIn (m := BM) [0:5] st fun x st => do
          let v1 ← Builder.produce rw x
          let out := st.1.set! (64 * x + z') v1
          if planesJ > 1 then
            let v2 ← Builder.produce rw (5 + x)
            pure (ForInStep.yield (out, st.2.set! (64 * x + z') v2))
          else
            pure (ForInStep.yield (out, st.2))
        pure (ForInStep.yield st)
      have hAux0 : ∀ (rem z : ℕ) (acc : Array Val × Array Val) {sa sb : St} {res' : Array Val × Array Val},
          z + rem = 64 → acc.1.size = 1600 → acc.2.size = 320 → hi ≤ sa.producer.size →
          (∀ i < 1600, acc.1.getD i NONE ≠ NONE → hi ≤ acc.1.getD i NONE) →
          (∀ x < 5, ∀ z' < z, hi ≤ acc.1.getD (64 * x + z') 0) →
          (planesJ > 1 → ∀ x < 5, ∀ z' < z, hi ≤ acc.2.getD (64 * x + z') 0) →
          (forIn (m := BM) (List.range' z rem 1) acc bodyZ0).run sa = .ok (res', sb) →
          SafePost lo hi sa sb ∧ res'.1.size = 1600 ∧ res'.2.size = 320 ∧
          (∀ i < 1600, res'.1.getD i NONE ≠ NONE → hi ≤ res'.1.getD i NONE) ∧
          (∀ x < 5, ∀ z' < 64, hi ≤ res'.1.getD (64 * x + z') 0) ∧
          (planesJ > 1 → ∀ u < 320, hi ≤ res'.2.getD u 0) := by
        intro rem; induction rem with
        | zero =>
          intro z acc sa sb res' hz hs1 hs2 _ hnn h1 h2 hr
          have hzeq : z = 64 := by omega
          subst hzeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl⟩
          exact ⟨safePost_refl _ _ _, hs1, hs2, hnn, h1, fun hp u hu => by
            have hux : u = 64 * (u / 64) + u % 64 := by omega
            rw [hux]; exact h2 hp (u / 64) (by omega) (u % 64) (by omega)⟩
        | succ rem ih =>
          intro z acc sa sb res' hz hs1 hs2 hhiA hnn h1 h2 hr
          rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hr
          cases hstep : (bodyZ0 z acc).run sa with
          | error _ => rw [hstep] at hr; cases hr
          | ok pstep =>
            rw [hstep] at hr; dsimp only at hr
            have hStep : SafePost lo hi sa pstep.2 ∧ ∃ next, pstep.1 = ForInStep.yield next ∧
                next.1.size = 1600 ∧ next.2.size = 320 ∧
                (∀ i < 1600, next.1.getD i NONE ≠ NONE → hi ≤ next.1.getD i NONE) ∧
                (∀ x < 5, ∀ z' < z + 1, hi ≤ next.1.getD (64 * x + z') 0) ∧
                (planesJ > 1 → ∀ x < 5, ∀ z' < z + 1, hi ≤ next.2.getD (64 * x + z') 0) := by
              dsimp only [bodyZ0] at hstep
              have hAfterSk : ∀ {sm : St}, SafePost lo hi sa sm →
                  (do
                    let st ← forIn (m := BM) [0:5] acc fun x st => do
                      let v1 ← Builder.produce ((rounds.getD j default).1.getD z 0) x
                      let out := st.1.set! (64 * x + z) v1
                      if planesJ > 1 then
                        let v2 ← Builder.produce ((rounds.getD j default).1.getD z 0) (5 + x)
                        pure (ForInStep.yield (out, st.2.set! (64 * x + z) v2))
                      else pure (ForInStep.yield (out, st.2))
                    pure (ForInStep.yield st)).run sm = .ok pstep →
                  SafePost lo hi sa pstep.2 ∧ ∃ next, pstep.1 = ForInStep.yield next ∧
                    next.1.size = 1600 ∧ next.2.size = 320 ∧
                    (∀ i < 1600, next.1.getD i NONE ≠ NONE → hi ≤ next.1.getD i NONE) ∧
                    (∀ x < 5, ∀ z' < z + 1, hi ≤ next.1.getD (64 * x + z') 0) ∧
                    (planesJ > 1 → ∀ x < 5, ∀ z' < z + 1, hi ≤ next.2.getD (64 * x + z') 0) := by
                intro sm hsp_sk hr'
                rw [bm_run_bind] at hr'
                cases hx : (forIn (m := BM) [0:5] acc _).run sm with
                | error _ => rw [hx] at hr'; cases hr'
                | ok px =>
                  rw [hx] at hr'; simp only [bm_run_pure, Except.ok.injEq] at hr'; rw [← hr']
                  have hrg5 : List.range' ([0:5] : Std.Legacy.Range).start ([0:5] : Std.Legacy.Range).size ([0:5] : Std.Legacy.Range).step = List.range' 0 5 1 := by
                    apply congrArg (fun n => List.range' 0 n 1); decide
                  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg5] at hx
                  have hX : ∀ (rx x : ℕ) (accX : Array Val × Array Val) {sc sd : St} {rX : Array Val × Array Val},
                      x + rx = 5 → accX.1.size = 1600 → accX.2.size = 320 → hi ≤ sc.producer.size →
                      (∀ i < 1600, accX.1.getD i NONE ≠ NONE → hi ≤ accX.1.getD i NONE) →
                      (∀ x' < 5, ∀ z' < z, hi ≤ accX.1.getD (64 * x' + z') 0) →
                      (∀ x' < x, hi ≤ accX.1.getD (64 * x' + z) 0) →
                      (planesJ > 1 → ∀ x' < 5, ∀ z' < z, hi ≤ accX.2.getD (64 * x' + z') 0) →
                      (planesJ > 1 → ∀ x' < x, hi ≤ accX.2.getD (64 * x' + z) 0) →
                      (forIn (m := BM) (List.range' x rx 1) accX fun x' st => do
                        let v1 ← Builder.produce ((rounds.getD j default).1.getD z 0) x'
                        let out := st.1.set! (64 * x' + z) v1
                        if planesJ > 1 then
                          let v2 ← Builder.produce ((rounds.getD j default).1.getD z 0) (5 + x')
                          pure (ForInStep.yield (out, st.2.set! (64 * x' + z) v2))
                        else pure (ForInStep.yield (out, st.2))).run sc = .ok (rX, sd) →
                      SafePost lo hi sc sd ∧ rX.1.size = 1600 ∧ rX.2.size = 320 ∧
                      (∀ i < 1600, rX.1.getD i NONE ≠ NONE → hi ≤ rX.1.getD i NONE) ∧
                      (∀ x' < 5, ∀ z' < z + 1, hi ≤ rX.1.getD (64 * x' + z') 0) ∧
                      (planesJ > 1 → ∀ x' < 5, ∀ z' < z + 1, hi ≤ rX.2.getD (64 * x' + z') 0) := by
                    intro rx; induction rx with
                    | zero =>
                      intro x accX sc sd rX hx5 h1s h2s _ hnn' hprev hcur hp2 hc2 h'
                      have hxe : x = 5 := by omega
                      subst hxe; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'
                      rcases h' with ⟨rfl, rfl⟩
                      exact ⟨safePost_refl _ _ _, h1s, h2s, hnn',
                        fun x' hx' z' hz' => if hzlt : z' < z then hprev x' hx' z' hzlt else by have heq : z' = z := (by omega); subst heq; exact hcur x' hx',
                        fun hp x' hx' z' hz' => if hzlt : z' < z then hp2 hp x' hx' z' hzlt else by have heq : z' = z := (by omega); subst heq; exact hc2 hp x' hx'⟩
                    | succ rx ihx =>
                      intro x accX sc sd rX hx5 h1s h2s hhiC hnn' hprev hcur hp2 hc2 h'
                      rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                      cases hp1 : (Builder.produce _ x).run sc with
                      | error _ => rw [hp1] at h'; cases h'
                      | ok pp1 =>
                        rw [hp1] at h'; dsimp only at h'
                        obtain ⟨hsp_1, hv1_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp1
                        have hv1_hi : hi ≤ pp1.1 := Nat.le_trans hhiC hv1_ge
                        by_cases hgt : planesJ > 1
                        · have hif : (if planesJ > 1 then (do
                              let v2 ← Builder.produce ((rounds.getD j default).1.getD z 0) (5 + x)
                              pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2.set! (64 * x + z) v2)))
                            else pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2))) =
                            (do let v2 ← Builder.produce ((rounds.getD j default).1.getD z 0) (5 + x)
                                pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2.set! (64 * x + z) v2))) := by simp [hgt]
                          rw [hif, bm_run_bind] at h'
                          cases hp2' : (Builder.produce _ (5 + x)).run pp1.2 with
                          | error _ => rw [hp2'] at h'; cases h'
                          | ok pp2' =>
                            rw [hp2'] at h'; simp only [bm_run_pure] at h'
                            obtain ⟨hsp_2, hv2_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp2'
                            have hv2_hi : hi ≤ pp2'.1 := Nat.le_trans hhiC (Nat.le_trans hsp_1.prodLe hv2_ge)
                            have hsp12 := safePost_trans hsp_1 hsp_2
                            obtain ⟨hspR, a1, a2, a3, a4, a5⟩ := ihx (x + 1) (accX.1.set! (64 * x + z) pp1.1, accX.2.set! (64 * x + z) pp2'.1)
                              (by omega) (by simp [h1s]) (by simp [h2s]) (Nat.le_trans hhiC hsp12.prodLe)
                              (fun i hi' hne => by
                                by_cases heq : i = 64 * x + z
                                · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                                · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne ⊢; exact hnn' i hi' hne)
                              (fun x' hx' z' hz' => by rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hprev x' hx' z' hz')
                              (fun x' hx' => by
                                by_cases heq : x' = x
                                · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                                · rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hcur x' (by omega))
                              (fun hp x' hx' z' hz' => by rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hp2 hp x' hx' z' hz')
                              (fun hp x' hx' => by
                                by_cases heq : x' = x
                                · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv2_hi
                                · rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hc2 hp x' (by omega)) h'
                            exact ⟨safePost_trans hsp12 hspR, a1, a2, a3, a4, a5⟩
                        · have hif : (if planesJ > 1 then (do
                              let v2 ← Builder.produce ((rounds.getD j default).1.getD z 0) (5 + x)
                              pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2.set! (64 * x + z) v2)))
                            else pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2))) =
                            pure (ForInStep.yield (accX.1.set! (64 * x + z) pp1.1, accX.2)) := by simp [hgt]
                          rw [hif, bm_run_pure] at h'
                          obtain ⟨hspR, a1, a2, a3, a4, a5⟩ := ihx (x + 1) (accX.1.set! (64 * x + z) pp1.1, accX.2)
                            (by omega) (by simp [h1s]) h2s (Nat.le_trans hhiC hsp_1.prodLe)
                            (fun i hi' hne => by
                              by_cases heq : i = 64 * x + z
                              · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                              · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne ⊢; exact hnn' i hi' hne)
                            (fun x' hx' z' hz' => by rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hprev x' hx' z' hz')
                            (fun x' hx' => by
                              by_cases heq : x' = x
                              · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                              · rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hcur x' (by omega))
                            (fun hp => absurd hp hgt) (fun hp => absurd hp hgt) h'
                          exact ⟨safePost_trans hsp_1 hspR, a1, a2, a3, a4, a5⟩
                  obtain ⟨hsp_x, h1s, h2s, hnn_x, h1_x, h2_x⟩ := hX 5 0 acc rfl hs1 hs2 (Nat.le_trans hhiA hsp_sk.prodLe) hnn h1 (fun _ hx' => by omega) h2 (fun _ _ hx' => by omega) hx
                  exact ⟨safePost_trans hsp_sk hsp_x, px.1, rfl, h1s, h2s, hnn_x, h1_x, h2_x⟩
              by_cases hrc : (keccakRC.getD j 0 >>> z.toUInt64 &&& 1 == 1) = true
              · simp only [hrc, ↓reduceIte] at hstep
                rw [bm_run_bind] at hstep
                cases ha : (Builder.setKappa ((rounds.getD j default).1.getD z 0) 0 1).run sa with
                | error _ => rw [ha] at hstep; cases hstep
                | ok pa =>
                  rw [ha] at hstep; dsimp only at hstep; rw [bm_run_bind] at hstep
                  cases hb' : (Builder.setKappa ((rounds.getD j default).1.getD z 0) 5 1).run pa.2 with
                  | error _ => rw [hb'] at hstep; cases hstep
                  | ok pb =>
                    rw [hb'] at hstep; dsimp only at hstep
                    exact hAfterSk (safePost_trans (safePost_setKappa ha) (safePost_setKappa hb')) hstep
              · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hstep
                exact hAfterSk (safePost_refl _ _ _) hstep
            rcases hStep with ⟨hsp_step, next, hyeq, h1s, h2s, hnn_x, h1_x, h2_x⟩
            rw [hyeq] at hr
            obtain ⟨hsp_r, b1, b2, b3, b4, b5⟩ := ih (z + 1) next (by omega) h1s h2s (Nat.le_trans hhiA hsp_step.prodLe) hnn_x h1_x h2_x hr
            exact ⟨safePost_trans hsp_step hsp_r, b1, b2, b3, b4, b5⟩
      have hrg64 : List.range' ([0:64] : Std.Legacy.Range).start ([0:64] : Std.Legacy.Range).size ([0:64] : Std.Legacy.Range).step = List.range' 0 64 1 := by
        apply congrArg (fun n => List.range' 0 n 1); decide
      rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg64] at hP0
      exact hAux0 64 0 (Array.replicate 1600 NONE, Array.replicate 320 NONE) rfl (by simp) (by simp) hhi
        (fun i hi' hne => by simp [Array.getD, hi'] at hne) (fun _ _ _ hz => by omega) (fun _ _ _ _ hz => by omega) hP0
    rcases hP0_sp with ⟨hsp2, hs_out0, hs_p0, hnn_out0, hp0_all, hp0_p⟩
    rw [bm_run_bind] at h
    cases hPy : (forIn (m := BM) [1:planesJ] (pP0.1.1, pP0.1.2, #[pP0.1.2]) _).run pP0.2 with
    | error _ => rw [hPy] at h; cases h
    | ok pPy =>
      rw [hPy] at h; dsimp only at h
      have hhi2 : hi ≤ pP0.2.producer.size := Nat.le_trans hhi hsp2.prodLe
      have hPy_sp : SafePost lo hi pP0.2 pPy.2 ∧ pPy.1.1.size = 1600 ∧ pPy.1.2.1.size = 320 ∧
          (∀ i < 1600, pPy.1.1.getD i NONE ≠ NONE → hi ≤ pPy.1.1.getD i NONE) ∧
          (∀ yp < planesJ, ∀ x < 5, ∀ z < 64, hi ≤ pPy.1.1.getD (64 * (x + 5 * yp) + z) 0) ∧
          (planesJ > 1 → ∀ u < 320, hi ≤ pPy.1.2.1.getD u 0) := by
        have hAuxY : ∀ (ry yp : ℕ) (accY : Array Val × Array Val × Array (Array Val)) {sa sb : St} {rY : Array Val × Array Val × Array (Array Val)},
            1 ≤ yp → yp + ry = planesJ → accY.1.size = 1600 → accY.2.1.size = 320 → hi ≤ sa.producer.size →
            (∀ i < 1600, accY.1.getD i NONE ≠ NONE → hi ≤ accY.1.getD i NONE) →
            (∀ yp' < yp, ∀ x < 5, ∀ z < 64, hi ≤ accY.1.getD (64 * (x + 5 * yp') + z) 0) →
            (planesJ > 1 → ∀ u < 320, hi ≤ accY.2.1.getD u 0) →
            (forIn (m := BM) (List.range' yp ry 1) accY fun yp' st => do
              let st' ← forIn (m := BM) [0:64] (st.1, st.2.1) fun z st' => do
                let rw := ((rounds.getD j default).2.getD (yp' - 1) #[]).getD z 0
                for x in [0:5] do Builder.place rw (10 + x) (st'.2.getD (64 * x + z) 0)
                let st' ← forIn (m := BM) [0:5] st' fun x st' => do
                  let v1 ← Builder.produce rw x
                  let v2 ← Builder.produce rw (10 + x)
                  pure (ForInStep.yield (st'.1.set! (64 * (x + 5 * yp') + z) v1, st'.2.set! (64 * x + z) v2))
                pure (ForInStep.yield st')
              pure (ForInStep.yield (st'.1, st'.2, st.2.2.push st'.2))).run sa = .ok (rY, sb) →
            SafePost lo hi sa sb ∧ rY.1.size = 1600 ∧ rY.2.1.size = 320 ∧
            (∀ i < 1600, rY.1.getD i NONE ≠ NONE → hi ≤ rY.1.getD i NONE) ∧
            (∀ yp' < planesJ, ∀ x < 5, ∀ z < 64, hi ≤ rY.1.getD (64 * (x + 5 * yp') + z) 0) ∧
            (planesJ > 1 → ∀ u < 320, hi ≤ rY.2.1.getD u 0) := by
          intro ry; induction ry with
          | zero =>
            intro yp accY sa sb rY _ hyp hs1 hs2 _ hnn hy hp hr
            have hyeq : yp = planesJ := by omega
            subst hyeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, hs1, hs2, hnn, hy, hp⟩
          | succ ry ihy =>
            intro yp accY sa sb rY hyp1 hyp hs1 hs2 hhiA hnn hy hp hr
            have hgt1 : planesJ > 1 := by omega
            have hyp5 : yp < 5 := by omega
            rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
            cases hzLoop : (forIn (m := BM) [0:64] (accY.1, accY.2.1) _).run sa with
            | error _ => rw [hzLoop] at hr; cases hr
            | ok pzLoop =>
              rw [hzLoop] at hr; simp only [bm_run_pure] at hr
              have hZ : ∀ (rz z : ℕ) (accZ : Array Val × Array Val) {sc sd : St} {rZ : Array Val × Array Val},
                  z + rz = 64 → accZ.1.size = 1600 → accZ.2.size = 320 → hi ≤ sc.producer.size →
                  (∀ i < 1600, accZ.1.getD i NONE ≠ NONE → hi ≤ accZ.1.getD i NONE) →
                  (∀ yp' < yp, ∀ x < 5, ∀ z' < 64, hi ≤ accZ.1.getD (64 * (x + 5 * yp') + z') 0) →
                  (∀ x < 5, ∀ z' < z, hi ≤ accZ.1.getD (64 * (x + 5 * yp) + z') 0) →
                  (∀ u < 320, hi ≤ accZ.2.getD u 0) →
                  (forIn (m := BM) (List.range' z rz 1) accZ fun z' st' => do
                    let rw := ((rounds.getD j default).2.getD (yp - 1) #[]).getD z' 0
                    for x in [0:5] do Builder.place rw (10 + x) (st'.2.getD (64 * x + z') 0)
                    let st' ← forIn (m := BM) [0:5] st' fun x st' => do
                      let v1 ← Builder.produce rw x
                      let v2 ← Builder.produce rw (10 + x)
                      pure (ForInStep.yield (st'.1.set! (64 * (x + 5 * yp) + z') v1, st'.2.set! (64 * x + z') v2))
                    pure (ForInStep.yield st')).run sc = .ok (rZ, sd) →
                  SafePost lo hi sc sd ∧ rZ.1.size = 1600 ∧ rZ.2.size = 320 ∧
                  (∀ i < 1600, rZ.1.getD i NONE ≠ NONE → hi ≤ rZ.1.getD i NONE) ∧
                  (∀ yp' < yp + 1, ∀ x < 5, ∀ z' < 64, hi ≤ rZ.1.getD (64 * (x + 5 * yp') + z') 0) ∧
                  (∀ u < 320, hi ≤ rZ.2.getD u 0) := by
                intro rz; induction rz with
                | zero =>
                  intro z accZ sc sd rZ hz hs1' hs2' _ hnn' hy' hcur' hp' hr'
                  have hzeq : z = 64 := by omega
                  subst hzeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr'
                  rcases hr' with ⟨rfl, rfl⟩
                  exact ⟨safePost_refl _ _ _, hs1', hs2', hnn', fun yp' hyp' x hx z' hz' =>
                    if hlt : yp' < yp then hy' yp' hlt x hx z' hz' else by have heq : yp' = yp := (by omega); subst heq; exact hcur' x hx z' hz', hp'⟩
                | succ rz ihz =>
                  intro z accZ sc sd rZ hz hs1' hs2' hhiC hnn' hy' hcur' hp' hr'
                  rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr'
                  cases hplx : (forIn (m := BM) [0:5] () fun x _ => do
                      Builder.place (((rounds.getD j default).2.getD (yp - 1) #[]).getD z 0) (10 + x) (accZ.2.getD (64 * x + z) 0)
                      pure (ForInStep.yield ())).run sc with
                  | error _ => rw [hplx] at hr'; cases hr'
                  | ok pplx =>
                    rw [hplx] at hr'; dsimp only at hr'; rw [bm_run_bind] at hr'
                    have hsp_plx : SafePost lo hi sc pplx.2 := by
                      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hplx
                      exact (safePost_forIn_list _ () _ (fun _ _ => True) (fun x hx _ se sf _ _ h' => by
                        have hx5 : x < 5 := by rw [List.mem_range'] at hx; rcases hx with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                        rw [bm_run_bind] at h'; cases h1 : (Builder.place _ _ _).run se with
                        | error _ => rw [h1] at h'; cases h'
                        | ok p1 => rw [h1] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                   exact ⟨safePost_place (outside_of_ge (hp' _ (by omega))) h1, trivial⟩) trivial hplx).1
                    cases hpdx : (forIn (m := BM) [0:5] accZ _).run pplx.2 with
                    | error _ => rw [hpdx] at hr'; cases hr'
                    | ok ppdx =>
                      rw [hpdx] at hr'; simp only [bm_run_pure] at hr'
                      have hrg5 : List.range' ([0:5] : Std.Legacy.Range).start ([0:5] : Std.Legacy.Range).size ([0:5] : Std.Legacy.Range).step = List.range' 0 5 1 := by
                        apply congrArg (fun n => List.range' 0 n 1); decide
                      rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg5] at hpdx
                      have hX2 : ∀ (rx x : ℕ) (accX : Array Val × Array Val) {se sf : St} {rX : Array Val × Array Val},
                          x + rx = 5 → accX.1.size = 1600 → accX.2.size = 320 → hi ≤ se.producer.size →
                          (∀ i < 1600, accX.1.getD i NONE ≠ NONE → hi ≤ accX.1.getD i NONE) →
                          (∀ yp' < yp, ∀ x' < 5, ∀ z' < 64, hi ≤ accX.1.getD (64 * (x' + 5 * yp') + z') 0) →
                          (∀ x' < 5, ∀ z' < z, hi ≤ accX.1.getD (64 * (x' + 5 * yp) + z') 0) →
                          (∀ x' < x, hi ≤ accX.1.getD (64 * (x' + 5 * yp) + z) 0) →
                          (∀ u < 320, hi ≤ accX.2.getD u 0) →
                          (forIn (m := BM) (List.range' x rx 1) accX fun x' st' => do
                            let v1 ← Builder.produce (((rounds.getD j default).2.getD (yp - 1) #[]).getD z 0) x'
                            let v2 ← Builder.produce (((rounds.getD j default).2.getD (yp - 1) #[]).getD z 0) (10 + x')
                            pure (ForInStep.yield (st'.1.set! (64 * (x' + 5 * yp) + z) v1, st'.2.set! (64 * x' + z) v2))).run se = .ok (rX, sf) →
                          SafePost lo hi se sf ∧ rX.1.size = 1600 ∧ rX.2.size = 320 ∧
                          (∀ i < 1600, rX.1.getD i NONE ≠ NONE → hi ≤ rX.1.getD i NONE) ∧
                          (∀ yp' < yp, ∀ x' < 5, ∀ z' < 64, hi ≤ rX.1.getD (64 * (x' + 5 * yp') + z') 0) ∧
                          (∀ x' < 5, ∀ z' < z + 1, hi ≤ rX.1.getD (64 * (x' + 5 * yp) + z') 0) ∧
                          (∀ u < 320, hi ≤ rX.2.getD u 0) := by
                        intro rx; induction rx with
                        | zero =>
                          intro x accX se sf rX hx5 s1 s2 _ hnn2 hy2 hcz hcx hp2 h'
                          have hxe : x = 5 := by omega
                          subst hxe; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'
                          rcases h' with ⟨rfl, rfl⟩
                          exact ⟨safePost_refl _ _ _, s1, s2, hnn2, hy2,
                            fun x' hx' z' hz' => if hlt : z' < z then hcz x' hx' z' hlt else by have heq : z' = z := (by omega); subst heq; exact hcx x' hx', hp2⟩
                        | succ rx ihx =>
                          intro x accX se sf rX hx5 s1 s2 hhiE hnn2 hy2 hcz hcx hp2 h'
                          rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                          cases hp1 : (Builder.produce _ x).run se with
                          | error _ => rw [hp1] at h'; cases h'
                          | ok pp1 =>
                            rw [hp1] at h'; dsimp only at h'; rw [bm_run_bind] at h'
                            cases hp2' : (Builder.produce _ (10 + x)).run pp1.2 with
                            | error _ => rw [hp2'] at h'; cases h'
                            | ok pp2' =>
                              rw [hp2'] at h'; simp only [bm_run_pure] at h'
                              obtain ⟨hsp1, hv1_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp1
                              obtain ⟨hsp2', hv2_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hp2'
                              have hv1_hi : hi ≤ pp1.1 := Nat.le_trans hhiE hv1_ge
                              have hv2_hi : hi ≤ pp2'.1 := Nat.le_trans hhiE (Nat.le_trans hsp1.prodLe hv2_ge)
                              have hsp12 := safePost_trans hsp1 hsp2'
                              obtain ⟨hspR, b1, b2, b3, b4, b5, b6⟩ := ihx (x + 1) (accX.1.set! (64 * (x + 5 * yp) + z) pp1.1, accX.2.set! (64 * x + z) pp2'.1)
                                (by omega) (by simp [s1]) (by simp [s2]) (Nat.le_trans hhiE hsp12.prodLe)
                                (fun i hi' hne => by
                                  by_cases heq : i = 64 * (x + 5 * yp) + z
                                  · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                                  · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne ⊢; exact hnn2 i hi' hne)
                                (fun yp' hyp' x' hx' z' hz' => by rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hy2 yp' hyp' x' hx' z' hz')
                                (fun x' hx' z' hz' => by rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hcz x' hx' z' hz')
                                (fun x' hx' => by
                                  by_cases heq : x' = x
                                  · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv1_hi
                                  · rw [array_getD_set!_ne _ _ _ _ _ (by omega)]; exact hcx x' (by omega))
                                (fun u hu => by
                                  by_cases heq : u = 64 * x + z
                                  · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv2_hi
                                  · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hp2 u hu) h'
                              exact ⟨safePost_trans hsp12 hspR, b1, b2, b3, b4, b5, b6⟩
                      obtain ⟨hsp_pdx, c1, c2, c3, c4, c5, c6⟩ := hX2 5 0 accZ rfl hs1' hs2' (Nat.le_trans hhiC hsp_plx.prodLe) hnn' hy' hcur' (fun _ hx' => by omega) hp' hpdx
                      have hsp_z := safePost_trans hsp_plx hsp_pdx
                      obtain ⟨hsp_r, d1, d2, d3, d4, d5⟩ := ihz (z + 1) ppdx.1 (by omega) c1 c2 (Nat.le_trans hhiC hsp_z.prodLe) c3 c4 c5 c6 hr'
                      exact ⟨safePost_trans hsp_z hsp_r, d1, d2, d3, d4, d5⟩
              have hrg64 : List.range' ([0:64] : Std.Legacy.Range).start ([0:64] : Std.Legacy.Range).size ([0:64] : Std.Legacy.Range).step = List.range' 0 64 1 := by
                apply congrArg (fun n => List.range' 0 n 1); decide
              rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg64] at hzLoop
              obtain ⟨hsp_zl, e1, e2, e3, e4, e5⟩ := hZ 64 0 (accY.1, accY.2.1) rfl hs1 hs2 hhiA hnn hy (fun _ _ _ hz => by omega) (hp hgt1) hzLoop
              obtain ⟨hsp_yr, f1, f2, f3, f4, f5⟩ := ihy (yp + 1) (pzLoop.1.1, pzLoop.1.2, accY.2.2.push pzLoop.1.2)
                (by omega) (by omega) e1 e2 (Nat.le_trans hhiA hsp_zl.prodLe) e3 e4 (fun _ => e5) hr
              exact ⟨safePost_trans hsp_zl hsp_yr, f1, f2, f3, f4, f5⟩
        have hrgY : List.range' ([1:planesJ] : Std.Legacy.Range).start ([1:planesJ] : Std.Legacy.Range).size ([1:planesJ] : Std.Legacy.Range).step = List.range' 1 (planesJ - 1) 1 := by
          simp [Std.Legacy.Range.size]
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hrgY] at hPy
        exact hAuxY (planesJ - 1) 1 (pP0.1.1, pP0.1.2, #[pP0.1.2]) (Nat.le_refl _) (by omega) hs_out0 hs_p0 hhi2 hnn_out0
          (fun yp' hyp' x hx z hz => by have heq : yp' = 0 := (by omega); subst heq; simpa using hp0_all x hx z hz) hp0_p hPy
      have hAll5 : 1 + (rounds.getD j default).2.size = 5 → ∀ i < 1600, hi ≤ pPy.1.1.getD i 0 := by
        intro h5 i hi'
        have heq : i = 64 * ((i / 64) % 5 + 5 * ((i / 64) / 5)) + i % 64 := by omega
        rw [heq]; exact hPy_sp.2.2.2.2.1 ((i / 64) / 5) (by omega) ((i / 64) % 5) (by omega) (i % 64) (by omega)
      split_ifs at h with hj23
      · rw [bm_run_bind] at h
        cases hdm : (Builder.dMix pPy.1.2.1).run pPy.2 with
        | error _ => rw [hdm] at h; cases h
        | ok pdm =>
          rw [hdm] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hpl5 := hpl hj23
          obtain ⟨hsp_d, _, hd_hi⟩ := safePost_dMix (lo := lo) (hi := hi) (Nat.le_trans hhi2 hPy_sp.1.prodLe)
            (fun u hu => outside_of_ge (hPy_sp.2.2.2.2.2 (by omega) u hu)) hdm
          exact ⟨safePost_trans hsp2 (safePost_trans hPy_sp.1 hsp_d), hPy_sp.2.1, hPy_sp.2.2.2.1, hAll5, fun _ => ⟨hAll5 hpl5, hd_hi⟩⟩
      · simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨safePost_trans hsp2 hPy_sp.1, hPy_sp.2.1, hPy_sp.2.2.2.1, hAll5, fun h' => absurd h' hj23⟩

theorem safePost_permute {lo hi lanes : ℕ} {input : Array Bit} {s s' : St} {out : Array Val}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size)
    (hinp : ∀ i < input.size, ∀ v, input.getD i .zero = .v v → Outside lo hi v)
    (h : (Builder.permute input lanes).run s = .ok (out, s')) :
    SafePost lo hi s s' ∧ out.size = 1600 ∧
    (∀ i < 1600, out.getD i NONE ≠ NONE → hi ≤ out.getD i NONE) ∧
    (lanes = 25 → ∀ i < 1600, hi ≤ out.getD i 0) := by
  unfold Builder.permute at h
  rw [bm_run_bind, bm_run_need] at h
  cases hsz : (input.size == 1600) <;> simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  · rw [bm_run_bind, bm_run_need] at h
    cases hln : (decide (1 ≤ lanes) && decide (lanes ≤ 25)) <;> simp only [hln, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · have hln_le : (lanes + 4) / 5 ≤ 5 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hln; omega
      have hln_pos : 1 ≤ (lanes + 4) / 5 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hln; omega
      rw [bm_run_bind] at h
      cases hrds : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s with
      | error _ => rw [hrds] at h; cases h
      | ok prds =>
        rw [hrds] at h; dsimp only at h
        have hrds_sp : SafePost lo hi s prds.2 ∧ prds.1.size = 24 ∧
            (∀ j < 24, 1 + (prds.1.getD j default).2.size ≤ 5) ∧
            (∀ j < 23, 1 + (prds.1.getD j default).2.size = 5) ∧
            (lanes = 25 → 1 + (prds.1.getD 23 default).2.size = 5) := by
          have hAuxR : ∀ (rem j : ℕ) (acc : Array (Array ℕ × Array (Array ℕ))) {sa sb : St} {r : Array (Array ℕ × Array (Array ℕ))},
              j + rem = 24 → acc.size = j →
              (∀ j' < j, 1 + (acc.getD j' default).2.size ≤ 5) →
              (∀ j' < j, j' < 23 → 1 + (acc.getD j' default).2.size = 5) →
              (∀ j' < j, lanes = 25 → 1 + (acc.getD j' default).2.size = 5) →
              (forIn (m := BM) (List.range' j rem 1) acc fun j' rounds => do
                let r' ← Builder.roundRows (if j' == 23 then (lanes + 4) / 5 else 5)
                pure (ForInStep.yield (rounds.push r'))).run sa = .ok (r, sb) →
              SafePost lo hi sa sb ∧ r.size = 24 ∧
              (∀ j' < 24, 1 + (r.getD j' default).2.size ≤ 5) ∧
              (∀ j' < 23, 1 + (r.getD j' default).2.size = 5) ∧
              (lanes = 25 → 1 + (r.getD 23 default).2.size = 5) := by
            intro rem; induction rem with
            | zero =>
              intro j acc sa sb r hj hs h1 h2 h3 hr
              have hjeq : j = 24 := by omega
              subst hjeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, hs, h1, fun j' hj' => h2 j' (by omega) hj', h3 23 (by decide)⟩
            | succ rem ih =>
              intro j acc sa sb r hj hs h1 h2 h3 hr
              rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
              cases hrr : (Builder.roundRows (if j == 23 then (lanes + 4) / 5 else 5)).run sa with
              | error _ => rw [hrr] at hr; cases hr
              | ok prr =>
                rw [hrr] at hr; simp only [bm_run_pure] at hr
                have hsp1 := (safePost_roundRows (lo := lo) (hi := hi) hrr).1
                have hk1sz : prr.1.2.size = (if j == 23 then (lanes + 4) / 5 else 5) - 1 := by
                  unfold Builder.roundRows at hrr
                  rw [bm_run_bind, bm_run_get] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                  cases hk0 : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with
                  | error _ => rw [hk0] at hrr; cases hrr
                  | ok pk0 =>
                    rw [hk0] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                    cases hk1 : (forIn (m := BM) [1:_] (#[] : Array (Array ℕ)) _).run pk0.2 with
                    | error _ => rw [hk1] at hrr; cases hrr
                    | ok pk1 =>
                      rw [hk1] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                      cases hpp : (forIn (m := BM) pk0.1 () _).run pk1.2 with
                      | error _ => rw [hpp] at hrr; cases hrr
                      | ok ppp =>
                        rw [hpp] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                        cases hof : (forIn (m := BM) pk1.1 () _).run ppp.2 with
                        | error _ => rw [hof] at hrr; cases hrr
                        | ok pof =>
                          rw [hof] at hrr; simp only [bm_run_pure, Except.ok.injEq] at hrr; rcases hrr with ⟨rfl, _⟩
                          have hSz : ∀ (xs : List ℕ) (acc' : Array (Array ℕ)) {sc sd : St} {res : Array (Array ℕ)},
                              (forIn (m := BM) xs acc' fun _ k1 => do
                                let pl ← forIn (m := BM) [0:64] (#[] : Array ℕ) fun _ plane => do let r ← Builder.row sa.k1; pure (ForInStep.yield (plane.push r))
                                pure (ForInStep.yield (k1.push pl))).run sc = .ok (res, sd) →
                              res.size = acc'.size + xs.length := by
                            intro xs; induction xs with
                            | nil => intro acc' sc sd res h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, _⟩; simp
                            | cons _ xs' ihx =>
                              intro acc' sc sd res h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                              cases hin : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sc with
                              | error _ => rw [hin] at h'; cases h'
                              | ok pin => rw [hin] at h'; simp only [bm_run_pure] at h'; have := ihx (acc'.push pin.1) h'; simp at this ⊢; omega
                          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk1
                          simpa [Std.Legacy.Range.size] using hSz _ #[] hk1
                obtain ⟨hsp2, hs2, h12, h22, h32⟩ := ih (j + 1) (acc.push prr.1) (by omega) (by simp [hs])
                  (fun j' hj' => by
                    by_cases heq : j' = j
                    · subst heq; rw [← hs, array_getD_push_eq, hk1sz]; split_ifs <;> omega
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact h1 j' (by omega))
                  (fun j' hj' hj23 => by
                    by_cases heq : j' = j
                    · subst heq; rw [← hs, array_getD_push_eq, hk1sz]; have : (j' == 23) = false := beq_false_of_ne (by omega); simp [this]
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact h2 j' (by omega) hj23)
                  (fun j' hj' hl25 => by
                    by_cases heq : j' = j
                    · subst heq; rw [← hs, array_getD_push_eq, hk1sz, hl25]; split_ifs <;> decide
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact h3 j' (by omega) hl25) hr
                exact ⟨safePost_trans hsp1 hsp2, hs2, h12, h22, h32⟩
          have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by
            apply congrArg (fun n => List.range' 0 n 1); decide
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg24] at hrds
          exact hAuxR 24 0 #[] rfl rfl (fun _ hj => by omega) (fun _ hj => by omega) (fun _ hj => by omega) hrds
        rcases hrds_sp with ⟨hsp_r, _, hpl_le, hpl_5, hpl_25⟩
        rw [bm_run_bind] at h
        cases ha0 : (forIn (m := BM) input (#[] : Array Val) _).run prds.2 with
        | error _ => rw [ha0] at h; cases h
        | ok pa0 =>
          rw [ha0] at h; dsimp only at h
          have ha0_sp : SafePost lo hi prds.2 pa0.2 ∧ pa0.1.size = 1600 ∧ ∀ i < 1600, Outside lo hi (pa0.1.getD i 0) := by
            have hAuxA : ∀ (xs : List Bit) (acc : Array Val) {sa sb : St} {r : Array Val},
                sa.logWidth = 4 → hi ≤ sa.producer.size →
                (∀ x ∈ xs, ∀ v, x = .v v → Outside lo hi v) →
                (∀ i < acc.size, Outside lo hi (acc.getD i 0)) →
                (forIn (m := BM) xs acc fun x a => do
                  let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
                  pure (ForInStep.yield (a.push v))).run sa = .ok (r, sb) →
                SafePost lo hi sa sb ∧ r.size = acc.size + xs.length ∧ ∀ i < r.size, Outside lo hi (r.getD i 0) := by
              intro xs; induction xs with
              | nil =>
                intro acc sa sb r _ _ _ hacc hr
                simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                exact ⟨safePost_refl _ _ _, by simp, hacc⟩
              | cons x xs ih =>
                intro acc sa sb r hlogA hhiA hxs hacc hr
                rw [List.forIn_cons, bm_run_bind] at hr
                cases hx : x with
                | v v =>
                  rw [hx] at hr; simp only [bm_run_bind, bm_run_pure] at hr
                  obtain ⟨hsp', hsz', ho'⟩ := ih (acc.push v) hlogA hhiA (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                    (fun i hi' => by
                      simp only [Array.size_push] at hi'
                      by_cases hlt : i < acc.size
                      · rw [array_getD_push_lt _ _ _ _ hlt]; exact hacc i hlt
                      · have heq : i = acc.size := (by omega); subst heq; rw [array_getD_push_eq]; exact hxs (.v v) (hx ▸ List.mem_cons_self) v rfl) hr
                  exact ⟨hsp', by rw [hsz']; simp; omega, ho'⟩
                | zero =>
                  rw [hx] at hr; rw [bm_run_bind] at hr; cases hf : (Builder.fresh 0).run sa with
                  | error _ => rw [hf] at hr; cases hr
                  | ok pf =>
                    rw [hf] at hr; simp only [bm_run_pure] at hr
                    obtain ⟨hsp1, hfv, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hlogA hf
                    obtain ⟨hsp2, hsz', ho'⟩ := ih (acc.push pf.1) (hsp1.logEq.trans hlogA) (Nat.le_trans hhiA hsp1.prodLe)
                      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                      (fun i hi' => by
                        simp only [Array.size_push] at hi'
                        by_cases hlt : i < acc.size
                        · rw [array_getD_push_lt _ _ _ _ hlt]; exact hacc i hlt
                        · have heq : i = acc.size := (by omega); subst heq; rw [array_getD_push_eq]; exact outside_of_ge (Nat.le_trans hhiA hfv)) hr
                    exact ⟨safePost_trans hsp1 hsp2, by rw [hsz']; simp; omega, ho'⟩
                | one =>
                  rw [hx] at hr; rw [bm_run_bind] at hr; cases hf : (Builder.fresh 1).run sa with
                  | error _ => rw [hf] at hr; cases hr
                  | ok pf =>
                    rw [hf] at hr; simp only [bm_run_pure] at hr
                    obtain ⟨hsp1, hfv, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hlogA hf
                    obtain ⟨hsp2, hsz', ho'⟩ := ih (acc.push pf.1) (hsp1.logEq.trans hlogA) (Nat.le_trans hhiA hsp1.prodLe)
                      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                      (fun i hi' => by
                        simp only [Array.size_push] at hi'
                        by_cases hlt : i < acc.size
                        · rw [array_getD_push_lt _ _ _ _ hlt]; exact hacc i hlt
                        · have heq : i = acc.size := (by omega); subst heq; rw [array_getD_push_eq]; exact outside_of_ge (Nat.le_trans hhiA hfv)) hr
                    exact ⟨safePost_trans hsp1 hsp2, by rw [hsz']; simp; omega, ho'⟩
            rw [← Array.forIn_toList] at ha0
            have hinp_sz : input.size = 1600 := by simpa [beq_iff_eq] using hsz
            obtain ⟨hspA, hszA, hoA⟩ := hAuxA input.toList #[] (hsp_r.logEq.trans hlog) (Nat.le_trans hhi hsp_r.prodLe)
              (fun x hx v hv => by
                rw [Array.mem_toList_iff] at hx
                obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hx
                exact hinp i hi' v (by simp [Array.getD, hi', hv]))
              (fun _ hi' => by simp at hi') ha0
            exact ⟨hspA, by simpa [hinp_sz] using hszA, fun i hi' => hoA i (by rw [hszA]; simpa [hinp_sz] using hi')⟩
          rcases ha0_sp with ⟨hsp_a0, _, ha0_out⟩
          rw [bm_run_bind] at h
          cases hc0 : (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) _).run pa0.2 with
          | error _ => rw [hc0] at h; cases h
          | ok pc0 =>
            rw [hc0] at h; dsimp only at h
            have hhi_a0 : hi ≤ pa0.2.producer.size := Nat.le_trans hhi (safePost_trans hsp_r hsp_a0).prodLe
            have hc0_sp : SafePost lo hi pa0.2 pc0.2 ∧ ∀ u < 320, hi ≤ pc0.1.1.getD u 0 := by
              let bodyC : ℕ → Array Val × ℕ → BM (ForInStep (Array Val × ℕ)) := fun u' st => do
                let (x, z) := (u' % 5, u' / 5)
                let rw ← if u' % 2 == 0 then do
                    let rw ← Builder.row (← get).kprep
                    Builder.poolPush (rw, 12)
                    Builder.poolPush (rw, 14)
                    pure rw
                  else pure st.2
                let base := 6 * (u' % 2)
                for y in [0:5] do Builder.place rw (base + y) (pa0.1.getD (64 * (x + 5 * y) + z) 0)
                let v ← Builder.produce rw (base + 5)
                pure (ForInStep.yield (st.1.set! (64 * x + z) v, rw))
              have hAuxC : ∀ (rem u : ℕ) (acc : Array Val × ℕ) {sa sb : St} {r : Array Val × ℕ},
                  u + rem = 320 → acc.1.size = 320 → hi ≤ sa.producer.size →
                  (∀ u' < u, hi ≤ acc.1.getD (64 * (u' % 5) + u' / 5) 0) →
                  (forIn (m := BM) (List.range' u rem 1) acc bodyC).run sa = .ok (r, sb) →
                  SafePost lo hi sa sb ∧ ∀ k < 320, hi ≤ r.1.getD k 0 := by
                intro rem; induction rem with
                | zero =>
                  intro u acc sa sb r hu _ _ hacc hr
                  have hueq : u = 320 := by omega
                  subst hueq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, rfl⟩
                  refine ⟨safePost_refl _ _ _, fun k hk => ?_⟩
                  have h1 := hacc (5 * (k % 64) + k / 64) (by omega)
                  have heq : 64 * ((5 * (k % 64) + k / 64) % 5) + (5 * (k % 64) + k / 64) / 5 = k := by omega
                  rwa [heq] at h1
                | succ rem ih =>
                  intro u acc sa sb r hu hs hhiA hacc hr
                  rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hr
                  cases hstep : (bodyC u acc).run sa with
                  | error _ => rw [hstep] at hr; cases hr
                  | ok pstep =>
                    rw [hstep] at hr; dsimp only at hr
                    have hStep : SafePost lo hi sa pstep.2 ∧ ∃ v rw, hi ≤ v ∧ pstep.1 = ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw) := by
                      dsimp only [bodyC] at hstep
                      have hAfterRw : ∀ (rw : ℕ) {sm : St}, SafePost lo hi sa sm →
                          (do
                            for y in [0:5] do Builder.place rw (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                            let v ← Builder.produce rw (6 * (u % 2) + 5)
                            pure (ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw))).run sm = .ok pstep →
                          SafePost lo hi sa pstep.2 ∧ ∃ v rw', hi ≤ v ∧ pstep.1 = ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw') := by
                        intro rw sm hsp_rw hr'
                        rw [bm_run_bind] at hr'
                        cases hpy : (forIn (m := BM) [0:5] () fun y _ => do
                            Builder.place rw (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                            pure (ForInStep.yield ())).run sm with
                        | error _ => rw [hpy] at hr'; cases hr'
                        | ok ppy =>
                          rw [hpy] at hr'; dsimp only at hr'; rw [bm_run_bind] at hr'
                          have hsp_py : SafePost lo hi sm ppy.2 := by
                            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hpy
                            exact (safePost_forIn_list (lo := lo) (hi := hi) _ () _ (fun _ _ => True) (fun y hy _ sc sd _ _ h' => by
                              have hy5 : y < 5 := by rw [List.mem_range'] at hy; rcases hy with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                              rw [bm_run_bind] at h'; cases h1 : (Builder.place _ _ _).run sc with
                              | error _ => rw [h1] at h'; cases h'
                              | ok p1 => rw [h1] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                         exact ⟨safePost_place (ha0_out _ (by omega)) h1, trivial⟩) trivial hpy).1
                          cases hpd : (Builder.produce rw (6 * (u % 2) + 5)).run ppy.2 with
                          | error _ => rw [hpd] at hr'; cases hr'
                          | ok ppd =>
                            rw [hpd] at hr'; simp only [bm_run_pure, Except.ok.injEq] at hr'; rw [← hr']
                            obtain ⟨hsp_pd, hv_ge, _⟩ := safePost_produce (lo := lo) (hi := hi) hpd
                            have hsp1 := safePost_trans hsp_rw (safePost_trans hsp_py hsp_pd)
                            have hv_hi : hi ≤ ppd.1 := Nat.le_trans hhiA (Nat.le_trans (safePost_trans hsp_rw hsp_py).prodLe hv_ge)
                            exact ⟨hsp1, ppd.1, rw, hv_hi, rfl⟩
                      by_cases hev : (u % 2 == 0) = true
                      · simp only [hev, ↓reduceIte] at hstep
                        rw [bm_run_bind, bm_run_get] at hstep; dsimp only at hstep; rw [bm_run_bind] at hstep
                        cases h1 : (Builder.row sa.kprep).run sa with
                        | error _ => rw [h1] at hstep; cases hstep
                        | ok p1 =>
                          rw [h1] at hstep; dsimp only at hstep
                          rw [bm_run_bind] at hstep; simp only [Builder.poolPush, bm_run_modify] at hstep
                          rw [bm_run_bind] at hstep; simp only [bm_run_modify] at hstep
                          rw [bm_run_bind, bm_run_pure] at hstep; dsimp only at hstep
                          exact hAfterRw p1.1 (safePost_trans (safePost_row h1) (safePost_of_eq (s' := { p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) }) rfl rfl rfl rfl rfl rfl)) hstep
                      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hstep
                        rw [bm_run_bind, bm_run_pure] at hstep
                        exact hAfterRw acc.2 (safePost_refl _ _ _) hstep
                    rcases hStep with ⟨hsp1, v, rw', hv_hi, hyeq⟩
                    rw [hyeq] at hr
                    obtain ⟨hsp2, hfin⟩ := ih (u + 1) (acc.1.set! (64 * (u % 5) + u / 5) v, rw') (by omega) (by simp [hs]) (Nat.le_trans hhiA hsp1.prodLe)
                      (fun u' hu' => by
                        by_cases heq : u' = u
                        · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv_hi
                        · have hne' : 64 * (u' % 5) + u' / 5 ≠ 64 * (u % 5) + u / 5 := by omega
                          rw [array_getD_set!_ne _ _ _ _ _ hne']; exact hacc u' (by omega)) hr
                    exact ⟨safePost_trans hsp1 hsp2, hfin⟩
              have hrg320 : List.range' ([0:320] : Std.Legacy.Range).start ([0:320] : Std.Legacy.Range).size ([0:320] : Std.Legacy.Range).step = List.range' 0 320 1 := by
                apply congrArg (fun n => List.range' 0 n 1); decide
              rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg320] at hc0
              exact hAuxC 320 0 (Array.replicate 320 0, 0) rfl (by simp) hhi_a0 (fun _ hu => by omega) hc0
            rcases hc0_sp with ⟨hsp_c0, hc0_hi⟩
            rw [bm_run_bind] at h
            cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with
            | error _ => rw [hd0] at h; cases h
            | ok pd0 =>
              rw [hd0] at h; dsimp only at h
              obtain ⟨hsp_d0, _, hd0_hi⟩ := safePost_dMix (lo := lo) (hi := hi) (Nat.le_trans hhi_a0 hsp_c0.prodLe)
                (fun u hu => outside_of_ge (hc0_hi u hu)) hd0
              rw [bm_run_bind] at h
              cases hJ : (forIn (m := BM) [0:24] (pa0.1, #[pa0.1], pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], #[]) _).run pd0.2 with
              | error _ => rw [hJ] at h; cases h
              | ok pJ =>
                rw [hJ] at h; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hhi_d0 : hi ≤ pd0.2.producer.size := Nat.le_trans hhi_a0 (safePost_trans hsp_c0 hsp_d0).prodLe
                have hJ_sp : SafePost lo hi pd0.2 pJ.2 ∧ pJ.1.1.size = 1600 ∧
                    (∀ i < 1600, pJ.1.1.getD i NONE ≠ NONE → hi ≤ pJ.1.1.getD i NONE) ∧
                    (lanes = 25 → ∀ i < 1600, hi ≤ pJ.1.1.getD i 0) := by
                  have hAuxJ : ∀ (rem j : ℕ) (st0 : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))
                      {sa sb : St} {res : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val))},
                      j + rem = 24 → hi ≤ sa.producer.size →
                      (∀ i < 1600, Outside lo hi (st0.1.getD i 0)) →
                      (∀ u < 320, Outside lo hi (st0.2.2.2.2.1.getD u 0)) →
                      (j = 24 → st0.1.size = 1600 ∧ (∀ i < 1600, st0.1.getD i NONE ≠ NONE → hi ≤ st0.1.getD i NONE) ∧ (lanes = 25 → ∀ i < 1600, hi ≤ st0.1.getD i 0)) →
                      (forIn (m := BM) (List.range' j rem 1) st0 fun j' st => do
                        let rc := keccakRC.getD j' 0
                        let (k0, k1) := prds.1.getD j' default
                        let planesJ := 1 + k1.size
                        let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
                        for l in [0:25] do
                          let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
                          if yp < planesJ then
                            for z in [0:64] do
                              let rw := rowOf yp ((z + rho l) % 64)
                              Builder.place rw xp (st.1.getD (64 * l + z) 0)
                              Builder.place rw (5 + xp) (st.2.2.2.2.1.getD (64 * (l % 5) + z) 0)
                        let mut out : Array Val := Array.replicate 1600 NONE
                        let mut p : Array Val := Array.replicate 320 NONE
                        for z in [0:64] do
                          let rw := k0.getD z 0
                          if rc >>> z.toUInt64 &&& 1 == 1 then
                            Builder.setKappa rw 0 1
                            Builder.setKappa rw 5 1
                          for x in [0:5] do
                            out := out.set! (64 * x + z) (← Builder.produce rw x)
                            if planesJ > 1 then
                              p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                        let mut planes : Array (Array Val) := #[p]
                        for yp in [1:planesJ] do
                          for z in [0:64] do
                            let rw := (k1.getD (yp - 1) #[]).getD z 0
                            for x in [0:5] do
                              Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                            for x in [0:5] do
                              out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                              p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                          planes := planes.push p
                        let trP := st.2.2.2.2.2.2.push planes
                        let a := out
                        let trA := st.2.1.push a
                        if j' < 23 then
                          let c := p
                          let trC := st.2.2.2.1.push c
                          let d ← Builder.dMix c
                          let trD := st.2.2.2.2.2.1.push d
                          pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                        else
                          pure (ForInStep.yield (a, trA, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, trP))).run sa = .ok (res, sb) →
                      SafePost lo hi sa sb ∧ res.1.size = 1600 ∧
                      (∀ i < 1600, res.1.getD i NONE ≠ NONE → hi ≤ res.1.getD i NONE) ∧
                      (lanes = 25 → ∀ i < 1600, hi ≤ res.1.getD i 0) := by
                    intro rem; induction rem with
                    | zero =>
                      intro j st0 sa sb res hj _ _ _ hend hr
                      have hjeq : j = 24 := by omega
                      subst hjeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                      rcases hr with ⟨rfl, rfl⟩; obtain ⟨h1, h2, h3⟩ := hend rfl; exact ⟨safePost_refl _ _ _, h1, h2, h3⟩
                    | succ rem ih =>
                      intro j st0 sa sb res hj hhiA haA hdA _ hr
                      rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
                      cases hPl : (forIn (m := BM) [0:25] () _).run sa with
                      | error _ => rw [hPl] at hr; cases hr
                      | ok pPl =>
                        rw [hPl] at hr; dsimp only at hr
                        have hsp1 : SafePost lo hi sa pPl.2 := by
                          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hPl
                          exact (safePost_forIn_list (lo := lo) (hi := hi) _ () _ (fun _ _ => True) (fun l hl _ sc sd _ _ h' => by
                            have hl25 : l < 25 := by rw [List.mem_range'] at hl; rcases hl with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                            dsimp only at h'
                            by_cases hyp : Builder.PI l / 5 < 1 + (prds.1.getD j default).2.size
                            · simp only [hyp, ↓reduceIte, bm_run_bind] at h'
                              cases hin : (forIn (m := BM) [0:64] () _).run sc with
                              | error _ => rw [hin] at h'; cases h'
                              | ok pin =>
                                rw [hin] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin
                                exact safePost_forIn_list (lo := lo) (hi := hi) _ () _ (fun _ _ => True) (fun z hz _ se sf _ _ h'' => by
                                  have hz64 : z < 64 := by rw [List.mem_range'] at hz; rcases hz with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                                  rw [bm_run_bind] at h''; cases h1 : (Builder.place _ _ _).run se with
                                  | error _ => rw [h1] at h''; cases h''
                                  | ok p1 =>
                                    rw [h1] at h''; dsimp only at h''; rw [bm_run_bind] at h''
                                    cases h2 : (Builder.place _ _ _).run p1.2 with
                                    | error _ => rw [h2] at h''; cases h''
                                    | ok p2 =>
                                      rw [h2] at h''; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨rfl, rfl⟩
                                      exact ⟨safePost_trans (safePost_place (haA _ (by omega)) h1) (safePost_place (hdA _ (by omega)) h2), trivial⟩) trivial hin
                            · simp only [hyp, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, trivial⟩) trivial hPl).1
                        cases hTail : (do
                            let rc := keccakRC.getD j 0
                            let (k0, k1) := prds.1.getD j default
                            let planesJ := 1 + k1.size
                            let mut out : Array Val := Array.replicate 1600 NONE
                            let mut p : Array Val := Array.replicate 320 NONE
                            for z in [0:64] do
                              let rw := k0.getD z 0
                              if rc >>> z.toUInt64 &&& 1 == 1 then
                                Builder.setKappa rw 0 1
                                Builder.setKappa rw 5 1
                              for x in [0:5] do
                                out := out.set! (64 * x + z) (← Builder.produce rw x)
                                if planesJ > 1 then
                                  p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                            let mut planes : Array (Array Val) := #[p]
                            for yp in [1:planesJ] do
                              for z in [0:64] do
                                let rw := (k1.getD (yp - 1) #[]).getD z 0
                                for x in [0:5] do
                                  Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                                for x in [0:5] do
                                  out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                                  p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                              planes := planes.push p
                            let trP := st0.2.2.2.2.2.2.push planes
                            let a := out
                            let trA := st0.2.1.push a
                            if j < 23 then
                              let c := p
                              let trC := st0.2.2.2.1.push c
                              let d ← Builder.dMix c
                              let trD := st0.2.2.2.2.2.1.push d
                              pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                            else
                              pure (ForInStep.yield (a, trA, st0.2.2.1, st0.2.2.2.1, st0.2.2.2.2.1, st0.2.2.2.2.2.1, trP))).run pPl.2 with
                        | error _ => rw [hTail] at hr; cases hr
                        | ok pTail =>
                          rcases pTail with ⟨stStep, sTail⟩
                          rw [hTail] at hr; dsimp only at hr
                          obtain ⟨hsp2, hres⟩ := safePost_permute_round_tail (lo := lo) (hi := hi) (j := j) (rounds := prds.1)
                            (Nat.le_trans hhiA hsp1.prodLe) (hpl_le j (by omega)) (hpl_5 j) hTail
                          cases stStep with
                          | done _ => exact hres.elim
                          | yield st' =>
                            rcases hres with ⟨hsz', hnn', hall5', h23'⟩
                            have hsp12 := safePost_trans hsp1 hsp2
                            by_cases hj23 : j < 23
                            · obtain ⟨ha', hd'⟩ := h23' hj23
                              obtain ⟨hsp_r, hszR, hnnR, h25R⟩ := ih (j + 1) st' (by omega) (Nat.le_trans hhiA hsp12.prodLe)
                                (fun i hi' => outside_of_ge (ha' i hi')) (fun u hu => outside_of_ge (hd' u hu))
                                (fun h24 => by omega) hr
                              exact ⟨safePost_trans hsp12 hsp_r, hszR, hnnR, h25R⟩
                            · have hjeq : j = 23 := by omega
                              have hrem0 : rem = 0 := by omega
                              subst hjeq; subst hrem0
                              simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                              rcases hr with ⟨rfl, rfl⟩; exact ⟨hsp12, hsz', hnn', fun hl25 => hall5' (hpl_25 hl25)⟩
                  have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by
                    apply congrArg (fun n => List.range' 0 n 1); decide
                  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg24] at hJ
                  exact hAuxJ 24 0 (pa0.1, #[pa0.1], pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], #[]) rfl hhi_d0 ha0_out
                    (fun u hu => outside_of_ge (hd0_hi u hu)) (fun h' => by omega) hJ
                have hsp_end : SafePost lo hi pJ.2 { pJ.2 with keccaks := pJ.2.keccaks.push ⟨pJ.1.2.1, pJ.1.2.2.2.1, pJ.1.2.2.2.2.2.1, pJ.1.2.2.2.2.2.2, (lanes + 4) / 5⟩ } :=
                  safePost_of_eq rfl rfl rfl rfl rfl rfl
                exact ⟨safePost_trans hsp_r (safePost_trans hsp_a0 (safePost_trans hsp_c0 (safePost_trans hsp_d0 (safePost_trans hJ_sp.1 hsp_end)))),
                  hJ_sp.2.1, hJ_sp.2.2⟩

theorem safePost_keccak256Lanes {lo hi lanes : ℕ} {message : Array Bit} {s s' : St} {out : Array Val}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size)
    (hmsg : ∀ i < message.size, ∀ v, message.getD i .zero = .v v → Outside lo hi v)
    (h : (Builder.keccak256Lanes message lanes).run s = .ok (out, s')) :
    SafePost lo hi s s' ∧ ∀ i < out.size, hi ≤ out.getD i NONE := by
  unfold Builder.keccak256Lanes at h
  rw [bm_run_bind, bm_run_need] at h
  cases hln : (decide (4 ≤ lanes) && decide (lanes ≤ 17)) <;> simp only [hln, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  · rw [bm_run_bind, bm_run_need] at h
    cases hmod : (message.size % 8 == 0) <;> simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · rw [bm_run_bind] at h
      set blocks := message.size / Builder.RATE_BITS + 1
      cases hbl : (forIn (m := BM) [0:blocks] ((#[] : Array Val), (#[] : Array ℕ), (#[] : Array (Array Bit))) _).run s with
      | error _ => rw [hbl] at h; cases h
      | ok pbl =>
        rw [hbl] at h; dsimp only at h; rw [bm_run_bind, bm_run_need] at h
        cases hne : (!(pbl.1.1.extract 0 (64 * lanes)).contains NONE) <;> simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hBlocks : SafePost lo hi s pbl.2 ∧ pbl.1.1.size = 1600 ∧
              ∀ i < 1600, pbl.1.1.getD i NONE ≠ NONE → hi ≤ pbl.1.1.getD i NONE := by
            let bodyB : ℕ → Array Val × Array ℕ × Array (Array Bit) → BM (ForInStep (Array Val × Array ℕ × Array (Array Bit))) := fun block st => do
              let input ← forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
                if block == 0 then
                  pure (ForInStep.yield (input.set! i
                    (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
                     else if block * Builder.RATE_BITS + i == message.size ||
                         block * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                     else Bit.zero)))
                else
                  match (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
                     else if block * Builder.RATE_BITS + i == message.size ||
                         block * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                     else Bit.zero) with
                  | .v v => do let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
                  | .zero => do let x ← pure (st.1.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
                  | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
              let input ← if block > 0 then
                  forIn (m := BM) [Builder.RATE_BITS:1600] input fun i input => pure (ForInStep.yield (input.set! i (.v (st.1.getD i 0))))
                else pure input
              let sCur ← get
              let state ← Builder.permute input (if block + 1 == blocks then lanes else 25)
              modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == blocks then lanes else 25) + 4) / 5) }
              pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))
            have hAuxB : ∀ (rem b : ℕ) (st0 : Array Val × Array ℕ × Array (Array Bit)) {sa sb : St} {res : Array Val × Array ℕ × Array (Array Bit)},
                b + rem = blocks → sa.logWidth = 4 → hi ≤ sa.producer.size →
                (0 < b → st0.1.size = 1600 ∧ ∀ i < 1600, hi ≤ st0.1.getD i 0) →
                (b = blocks → st0.1.size = 1600 ∧ ∀ i < 1600, st0.1.getD i NONE ≠ NONE → hi ≤ st0.1.getD i NONE) →
                (forIn (m := BM) (List.range' b rem 1) st0 bodyB).run sa = .ok (res, sb) →
                SafePost lo hi sa sb ∧ res.1.size = 1600 ∧ ∀ i < 1600, res.1.getD i NONE ≠ NONE → hi ≤ res.1.getD i NONE := by
              intro rem; induction rem with
              | zero =>
                intro b st0 sa sb res hb _ _ _ hend hr
                have hbeq : b = blocks := by omega
                subst hbeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                rcases hr with ⟨rfl, rfl⟩; obtain ⟨h1, h2⟩ := hend rfl; exact ⟨safePost_refl _ _ _, h1, h2⟩
              | succ rem ih =>
                intro b st0 sa sb res hb hlogA hhiA hstA _ hr
                rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hr
                cases hstep : (bodyB b st0).run sa with
                | error _ => rw [hstep] at hr; cases hr
                | ok pstep =>
                  rw [hstep] at hr; dsimp only at hr
                  have hStep : SafePost lo hi sa pstep.2 ∧ ∃ next, pstep.1 = ForInStep.yield next ∧
                      next.1.size = 1600 ∧
                      (∀ i < 1600, next.1.getD i NONE ≠ NONE → hi ≤ next.1.getD i NONE) ∧
                      (b + 1 ≠ blocks → ∀ i < 1600, hi ≤ next.1.getD i 0) := by
                    dsimp only [bodyB] at hstep
                    rw [bm_run_bind] at hstep
                    cases hrt : (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) _).run sa with
                    | error _ => rw [hrt] at hstep; cases hstep
                    | ok prt =>
                      rw [hrt] at hstep; dsimp only at hstep
                      have hrt_sp : SafePost lo hi sa prt.2 ∧ ∀ i < prt.1.size, ∀ v, prt.1.getD i .zero = .v v → Outside lo hi v := by
                        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hrt
                        have h1 := safePost_forIn_list (lo := lo) (hi := hi) _ (Array.replicate 1600 Bit.zero) _
                          (fun st acc => st.logWidth = 4 ∧ hi ≤ st.producer.size ∧ ∀ i < acc.size, ∀ v, acc.getD i .zero = .v v → Outside lo hi v)
                          (fun i hi' acc sc sd _ ⟨hlogC, hhiC, haccC⟩ h' => by
                            have hilt : i < 1088 := by rw [List.mem_range'] at hi'; rcases hi' with ⟨k, hk, rfl⟩; simp [Builder.RATE_BITS] at hk ⊢; omega
                            have hset : ∀ (bit : Bit), (∀ v, bit = .v v → Outside lo hi v) →
                                ∀ j < (acc.set! i bit).size, ∀ v, (acc.set! i bit).getD j .zero = .v v → Outside lo hi v := by
                              intro bit hbit j hj v hv
                              by_cases hji : j = i
                              · subst hji; by_cases hlt : j < acc.size
                                · rw [array_getD_set!_eq _ _ _ _ hlt] at hv; exact hbit v hv
                                · simp [Array.getD, hlt] at hv
                              · rw [array_getD_set!_ne _ _ _ _ _ hji] at hv; exact haccC j (by simpa using hj) v hv
                            have hbitOut : ∀ v, (if b * Builder.RATE_BITS + i < message.size then message.getD (b * Builder.RATE_BITS + i) .zero
                                else if b * Builder.RATE_BITS + i == message.size ||
                                    b * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one else Bit.zero) = .v v → Outside lo hi v := by
                              intro v hv
                              by_cases h1' : b * Builder.RATE_BITS + i < message.size
                              · simp only [h1', ↓reduceIte] at hv; exact hmsg _ h1' v hv
                              · simp only [h1', ↓reduceIte] at hv; split_ifs at hv
                            by_cases hb0 : (b == 0) = true
                            · simp only [hb0, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                              exact ⟨safePost_refl _ _ _, hlogC, hhiC, hset _ hbitOut⟩
                            · have hbpos : 0 < b := by simp at hb0; omega
                              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h'
                              cases hbt : (if b * Builder.RATE_BITS + i < message.size then message.getD (b * Builder.RATE_BITS + i) .zero
                                  else if b * Builder.RATE_BITS + i == message.size ||
                                      b * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one else Bit.zero) with
                              | v v =>
                                rw [hbt] at h'; rw [bm_run_bind] at h'
                                cases hx : (Builder.xor (st0.1.getD i 0) v).run sc with
                                | error _ => rw [hx] at h'; cases h'
                                | ok px =>
                                  rw [hx] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                  obtain ⟨hspX, hx_hi⟩ := safePost_xor (lo := lo) (hi := hi) hhiC (outside_of_ge ((hstA hbpos).2 i (by omega))) (hbitOut v hbt) hx
                                  exact ⟨hspX, hspX.logEq.trans hlogC, Nat.le_trans hhiC hspX.prodLe, hset (.v px.1) (fun _ h'' => by cases h''; exact outside_of_ge hx_hi)⟩
                              | zero =>
                                rw [hbt] at h'; simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                exact ⟨safePost_refl _ _ _, hlogC, hhiC, hset (.v (st0.1.getD i 0)) (fun _ h'' => by cases h''; exact outside_of_ge ((hstA hbpos).2 i (by omega)))⟩
                              | one =>
                                rw [hbt] at h'; rw [bm_run_bind] at h'
                                cases hf : (Builder.fresh 1).run sc with
                                | error _ => rw [hf] at h'; cases h'
                                | ok pf =>
                                  rw [hf] at h'; dsimp only at h'; rw [bm_run_bind] at h'
                                  cases hx : (Builder.xor (st0.1.getD i 0) pf.1).run pf.2 with
                                  | error _ => rw [hx] at h'; cases h'
                                  | ok px =>
                                    rw [hx] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                    obtain ⟨hspF, hf_ge, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hlogC hf
                                    obtain ⟨hspX, hx_hi⟩ := safePost_xor (lo := lo) (hi := hi) (Nat.le_trans hhiC hspF.prodLe)
                                      (outside_of_ge ((hstA hbpos).2 i (by omega))) (outside_of_ge (Nat.le_trans hhiC hf_ge)) hx
                                    have hspFX := safePost_trans hspF hspX
                                    exact ⟨hspFX, hspFX.logEq.trans hlogC, Nat.le_trans hhiC hspFX.prodLe, hset (.v px.1) (fun _ h'' => by cases h''; exact outside_of_ge hx_hi)⟩)
                          ⟨hlogA, hhiA, fun i hi' v hv => by simp [Array.getD] at hv⟩ hrt
                        exact ⟨h1.1, h1.2.2.2⟩
                      have hPost : ∀ (inp : Array Bit) {sm : St},
                          SafePost lo hi sa sm → (∀ i < inp.size, ∀ v, inp.getD i .zero = .v v → Outside lo hi v) →
                          (do
                            let sCur ← get
                            let state ← Builder.permute inp (if b + 1 == blocks then lanes else 25)
                            modify fun (s : St) => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if b + 1 == blocks then lanes else 25) + 4) / 5) }
                            pure (ForInStep.yield (state, st0.2.1.push sCur.keccaks.size, st0.2.2.push inp))).run sm = .ok pstep →
                          SafePost lo hi sa pstep.2 ∧ ∃ next, pstep.1 = ForInStep.yield next ∧
                            next.1.size = 1600 ∧
                            (∀ i < 1600, next.1.getD i NONE ≠ NONE → hi ≤ next.1.getD i NONE) ∧
                            (b + 1 ≠ blocks → ∀ i < 1600, hi ≤ next.1.getD i 0) := by
                        intro inp sm hspM hinpM hP
                        rw [bm_run_bind, bm_run_get] at hP; dsimp only at hP; rw [bm_run_bind] at hP
                        cases hp : (Builder.permute inp (if b + 1 == blocks then lanes else 25)).run sm with
                        | error _ => rw [hp] at hP; cases hP
                        | ok pp =>
                          rw [hp] at hP; dsimp only at hP; rw [bm_run_bind, bm_run_modify] at hP; dsimp only at hP
                          simp only [bm_run_pure, Except.ok.injEq] at hP; rw [← hP]
                          obtain ⟨hspP, hszP, hnnP, h25P⟩ := safePost_permute (lo := lo) (hi := hi) (hspM.logEq.trans hlogA) (Nat.le_trans hhiA hspM.prodLe) hinpM hp
                          have hspEnd : SafePost lo hi pp.2 { pp.2 with permutations := pp.2.permutations + 1, planesUnmade := pp.2.planesUnmade + (5 - ((if b + 1 == blocks then lanes else 25) + 4) / 5) } :=
                            safePost_of_eq rfl rfl rfl rfl rfl rfl
                          exact ⟨safePost_trans hspM (safePost_trans hspP hspEnd), _, rfl, hszP, hnnP,
                            fun hne => h25P (by simp [beq_false_of_ne hne])⟩
                      by_cases hbgt : b > 0
                      · simp only [hbgt, ↓reduceIte] at hstep
                        rw [bm_run_bind] at hstep
                        cases hcp : (forIn (m := BM) [Builder.RATE_BITS:1600] prt.1 _).run prt.2 with
                        | error _ => rw [hcp] at hstep; cases hstep
                        | ok pcp =>
                          rw [hcp] at hstep; dsimp only at hstep
                          have hcp_sp : pcp.2 = prt.2 ∧ ∀ i < pcp.1.size, ∀ v, pcp.1.getD i .zero = .v v → Outside lo hi v := by
                            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hcp
                            have hAuxC : ∀ (xs : List ℕ) (acc : Array Bit) {sc sd : St} {r : Array Bit},
                                (∀ i ∈ xs, i < 1600) →
                                (∀ i < acc.size, ∀ v, acc.getD i .zero = .v v → Outside lo hi v) →
                                (forIn (m := BM) xs acc fun i input => pure (ForInStep.yield (input.set! i (.v (st0.1.getD i 0))))).run sc = .ok (r, sd) →
                                sd = sc ∧ ∀ i < r.size, ∀ v, r.getD i .zero = .v v → Outside lo hi v := by
                              intro xs; induction xs with
                              | nil => intro acc sc sd r _ hacc h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩; exact ⟨rfl, hacc⟩
                              | cons i xs ihx =>
                                intro acc sc sd r hxs hacc h'; rw [List.forIn_cons, bm_run_bind, bm_run_pure] at h'
                                refine ihx (acc.set! i (.v (st0.1.getD i 0))) (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) (fun j hj v hv => ?_) h'
                                by_cases hji : j = i
                                · subst hji; by_cases hlt : j < acc.size
                                  · rw [array_getD_set!_eq _ _ _ _ hlt] at hv; cases hv; exact outside_of_ge ((hstA hbgt).2 j (hxs j List.mem_cons_self))
                                  · simp [Array.getD, hlt] at hv
                                · rw [array_getD_set!_ne _ _ _ _ _ hji] at hv; exact hacc j (by simpa using hj) v hv
                            exact hAuxC _ prt.1 (fun i hi' => by rw [List.mem_range'] at hi'; rcases hi' with ⟨k, hk, rfl⟩; simp [Builder.RATE_BITS] at hk ⊢; omega) hrt_sp.2 hcp
                          rw [hcp_sp.1] at hstep
                          exact hPost pcp.1 hrt_sp.1 hcp_sp.2 hstep
                      · simp only [hbgt, ↓reduceIte] at hstep
                        rw [bm_run_bind, bm_run_pure] at hstep
                        exact hPost prt.1 hrt_sp.1 hrt_sp.2 hstep
                  rcases hStep with ⟨hsp1, next, hyeq, hszP, hnnP, h25P⟩
                  rw [hyeq] at hr
                  by_cases hlast : b + 1 = blocks
                  · have hrem0 : rem = 0 := by omega
                    subst hrem0
                    simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                    rcases hr with ⟨rfl, rfl⟩; exact ⟨hsp1, hszP, hnnP⟩
                  · obtain ⟨hsp2, hsz2, hnn2⟩ := ih (b + 1) next (by omega) (hsp1.logEq.trans hlogA) (Nat.le_trans hhiA hsp1.prodLe)
                      (fun _ => ⟨hszP, h25P hlast⟩) (fun h' => by omega) hr
                    exact ⟨safePost_trans hsp1 hsp2, hsz2, hnn2⟩
            have hrgB : List.range' ([0:blocks] : Std.Legacy.Range).start ([0:blocks] : Std.Legacy.Range).size ([0:blocks] : Std.Legacy.Range).step = List.range' 0 blocks 1 := by
              simp [Std.Legacy.Range.size]
            rw [Std.Legacy.Range.forIn_eq_forIn_range', hrgB] at hbl
            exact hAuxB blocks 0 (#[], #[], #[]) (Nat.zero_add _) hlog hhi (fun h' => absurd h' (Nat.lt_irrefl 0)) (fun h' => absurd h' (Nat.succ_ne_zero _).symm) hbl
          have hspEnd : SafePost lo hi pbl.2 { pbl.2 with sponges := pbl.2.sponges.push ⟨message, pbl.1.2.1, pbl.1.2.2, (pbl.1.1.extract 0 (64 * lanes)).extract 0 256, lanes, pbl.1.1.extract 0 (64 * lanes)⟩ } :=
            safePost_of_eq rfl rfl rfl rfl rfl rfl
          refine ⟨safePost_trans hBlocks.1 hspEnd, fun i hi' => ?_⟩
          have hnot : ¬ (pbl.1.1.extract 0 (64 * lanes)).contains NONE := by simpa using hne
          have hilt : i < pbl.1.1.size := by simp only [Array.size_extract] at hi'; omega
          have hget : (pbl.1.1.extract 0 (64 * lanes)).getD i NONE = pbl.1.1.getD i NONE := by
            rw [array_getD_eq_getElem _ NONE hi', array_getD_eq_getElem _ NONE hilt, Array.getElem_extract]; simp
          have hlt1600 : i < 1600 := by rw [← hBlocks.2.1]; exact hilt
          have hneN : pbl.1.1.getD i NONE ≠ NONE := by
            intro heq
            apply hnot
            rw [Array.contains_iff_mem]
            have h1 : (pbl.1.1.extract 0 (64 * lanes))[i]'hi' = NONE := by
              rw [← array_getD_eq_getElem _ NONE hi', hget]; exact heq
            rw [← h1]; exact Array.getElem_mem hi'
          rw [hget]; exact hBlocks.2.2 i hlt1600 hneN

theorem safePost_keccak256 {lo hi : ℕ} {message : Array Bit} {s s' : St} {out : Array Val}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size)
    (hmsg : ∀ i < message.size, ∀ v, message.getD i .zero = .v v → Outside lo hi v)
    (h : (Builder.keccak256 message).run s = .ok (out, s')) :
    SafePost lo hi s s' ∧ ∀ i < out.size, hi ≤ out.getD i NONE :=
  safePost_keccak256Lanes hlog hhi hmsg h

/-! ## `fpos` injectivity from `completeValues` -/

private theorem givenArr_eq_free_mem (c : Compiled) {v e l : ℕ}
    (h : c.givenArr.getD v none = some (.free e l)) :
    e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = v := by
  unfold Compiled.givenArr at h
  -- Step backwards through the 4 loops of `givenArr`!
  -- Loop 4 (`claims`): only writes `some (freeBitGiven ...) = some (.bit _ _) ≠ some (.free _ _)`.
  -- Loop 3 (`freeReads`): writes `some (.free e l)` at `(c.freeReads.getD e default).2.getD l NONE`.
  -- Loop 2 (`bitSelf`): only writes `some (.stream _) ≠ some (.free _ _)`.
  -- Loop 1 (`publicSelf`): only writes `some (.pub _) ≠ some (.free _ _)`.
  have hL4 : ∀ (cls : List ClaimT) (a : Array (Option Compiled.Given)),
      (Id.run (forIn cls a fun cl a => do
        let mut a := a
        for fr in cl.frees do
          for k in [0:192] do
            a := a.set! ((fr.2.1).getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k))
        pure (ForInStep.yield a))).getD v none = some (.free e l) →
      a.getD v none = some (.free e l) := by
    intro cls; induction cls with
    | nil => intro a h'; exact h'
    | cons cl cls ih =>
      intro a h'
      simp only [List.forIn_cons, Id.run_bind] at h'
      have h1 := ih _ h'
      have hF : ∀ (frs : List (ℕ × Array Val × Array Val × Array Val)) (b : Array (Option Compiled.Given)),
          (Id.run (forIn frs b fun fr b => do
            let mut b := b
            for k in [0:192] do
              b := b.set! ((fr.2.1).getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k))
            pure (ForInStep.yield b))).getD v none = some (.free e l) →
          b.getD v none = some (.free e l) := by
        intro frs; induction frs with
        | nil => intro b hb; exact hb
        | cons fr frs ihf =>
          intro b hb; simp only [List.forIn_cons, Id.run_bind] at hb
          have hb1 := ihf _ hb
          have hK : ∀ (ks : List ℕ) (d : Array (Option Compiled.Given)),
              (Id.run (forIn ks d fun k d =>
                pure (ForInStep.yield (d.set! ((fr.2.1).getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k)))))).getD v none = some (.free e l) →
              d.getD v none = some (.free e l) := by
            intro ks; induction ks with
            | nil => intro d hd; exact hd
            | cons k ks ihk =>
              intro d hd; simp only [List.forIn_cons, Id.run_bind] at hd
              have hd1 := ihk _ hd
              by_cases hv : v = (fr.2.1).getD k NONE
              · rw [hv] at hd1
                by_cases hlt : (fr.2.1).getD k NONE < d.size
                · rw [array_getD_set!_eq _ _ _ _ hlt] at hd1; cases hd1
                · rw [array_getD_set!_oob _ _ _ _ hlt] at hd1; cases hd1
              · rwa [array_getD_set!_ne _ _ _ _ _ hv] at hd1
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hb1
          exact hK _ b hb1
      rw [← Array.forIn_toList] at h1
      exact hF cl.frees.toList a h1
  have hL3 : ∀ (es : List ℕ) (a : Array (Option Compiled.Given)),
      (∀ e' ∈ es, e' < c.freeReads.size) →
      (Id.run (forIn es a fun e' a => do
        let mut a := a
        for l' in [0:3] do
          a := a.set! ((c.freeReads.getD e' default).2.getD l' NONE) (some (.free e' l'))
        pure (ForInStep.yield a))).getD v none = some (.free e l) →
      a.getD v none = some (.free e l) ∨ (e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = v) := by
    intro es; induction es with
    | nil => intro a _ h'; exact Or.inl h'
    | cons e' es ih =>
      intro a hes h'
      simp only [List.forIn_cons, Id.run_bind] at h'
      rcases ih _ (fun x hx => hes x (List.mem_cons_of_mem _ hx)) h' with h1 | h2
      · have hL : ∀ (ls : List ℕ) (b : Array (Option Compiled.Given)),
            (∀ l' ∈ ls, l' < 3) →
            (Id.run (forIn ls b fun l' b =>
              pure (ForInStep.yield (b.set! ((c.freeReads.getD e' default).2.getD l' NONE) (some (.free e' l')))))).getD v none = some (.free e l) →
            b.getD v none = some (.free e l) ∨ (e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = v) := by
          intro ls; induction ls with
          | nil => intro b _ hb; exact Or.inl hb
          | cons l' ls ihl =>
            intro b hls hb; simp only [List.forIn_cons, Id.run_bind] at hb
            rcases ihl _ (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hb with hb1 | hb2
            · by_cases hv : v = (c.freeReads.getD e' default).2.getD l' NONE
              · rw [hv] at hb1
                by_cases hlt : (c.freeReads.getD e' default).2.getD l' NONE < b.size
                · rw [array_getD_set!_eq _ _ _ _ hlt] at hb1; cases hb1
                  exact Or.inr ⟨hes e List.mem_cons_self, hls l List.mem_cons_self, hv.symm⟩
                · rw [array_getD_set!_oob _ _ _ _ hlt] at hb1; cases hb1
              · rw [array_getD_set!_ne _ _ _ _ _ hv] at hb1; exact Or.inl hb1
            · exact Or.inr hb2
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
        exact hL _ a (fun l' hl' => by rw [List.mem_range'] at hl'; rcases hl' with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk) h1
      · exact Or.inr h2
  have hL2 : ∀ (is : List ℕ) (a : Array (Option Compiled.Given)),
      (Id.run (forIn is a fun i a =>
        match c.bitSelf.getD i none with
        | some u => pure (ForInStep.yield (a.set! u (some (.stream i))))
        | none => pure (ForInStep.yield a))).getD v none = some (.free e l) →
      a.getD v none = some (.free e l) := by
    intro is; induction is with
    | nil => intro a h'; exact h'
    | cons i is ih =>
      intro a h'; simp only [List.forIn_cons, Id.run_bind] at h'
      cases hb : c.bitSelf.getD i none with
      | none => rw [hb] at h'; exact ih _ h'
      | some u =>
        rw [hb] at h'; have h1 := ih _ h'
        by_cases hv : v = u
        · rw [hv] at h1; by_cases hlt : u < a.size
          · rw [array_getD_set!_eq _ _ _ _ hlt] at h1; cases h1
          · simp [Array.getD, hlt] at h1
        · rwa [array_getD_set!_ne _ _ _ _ _ hv] at h1
  have hL1 : ∀ (ks : List ℕ) (a : Array (Option Compiled.Given)),
      (Id.run (forIn ks a fun k a =>
        pure (ForInStep.yield (a.set! (c.publicSelf.getD k NONE) (some (.pub k)))))).getD v none = some (.free e l) →
      a.getD v none = some (.free e l) := by
    intro ks; induction ks with
    | nil => intro a h'; exact h'
    | cons k ks ih =>
      intro a h'; simp only [List.forIn_cons, Id.run_bind] at h'
      have h1 := ih _ h'
      by_cases hv : v = c.publicSelf.getD k NONE
      · rw [hv] at h1; by_cases hlt : c.publicSelf.getD k NONE < a.size
        · rw [array_getD_set!_eq _ _ _ _ hlt] at h1; cases h1
        · rw [array_getD_set!_oob _ _ _ _ hlt] at h1; cases h1
      · rwa [array_getD_set!_ne _ _ _ _ _ hv] at h1
  simp only [Id.run_bind] at h
  rw [← Array.forIn_toList] at h
  have h3 := hL4 c.claims.toList _ h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  rcases hL3 _ _ (fun e' he' => by rw [List.mem_range'] at he'; rcases he' with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk) h3 with h2 | hres
  · rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h2
    have h1 := hL2 _ _ h2
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
    have h0 := hL1 _ _ h1
    by_cases hlt : v < c.view.producerF.size <;> simp [Array.getD, hlt] at h0
  · exact hres

theorem allBelow_true {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) : ∀ i < n, f i = true := by
  have hGo : ∀ (k : ℕ), allBelow.go n f k = true → ∀ i, k ≤ i → i < n → f i = true := by
    intro k
    have hRec : ∀ (rem k : ℕ), n - k = rem → allBelow.go n f k = true → ∀ i, k ≤ i → i < n → f i = true := by
      intro rem; induction rem with
      | zero => intro k hrem _ i h1 h2; omega
      | succ rem ih =>
        intro k hrem hg i h1 h2
        unfold allBelow.go at hg
        have hklt : k < n := by omega
        simp only [hklt, ↓reduceIte, Bool.and_eq_true] at hg
        by_cases heq : i = k
        · subst heq; exact hg.1
        · exact ih (k + 1) (by omega) hg.2 i (by omega) h2
    exact hRec (n - k) k rfl
  intro i hi; exact hGo 0 h i (Nat.zero_le _) hi

/-- `fpos` is injective on `{ p < rows * 16 | s.produced[p] ≠ NONE }` directly from `c.completeValues`,
`KLive.prodBi`, and `freeReads` never appearing in `c.st.produced`. -/
theorem fpos_inj_of_completeValues {c : Compiled}
    (hK : KLive c.st)
    (hPSize : c.st.produced.size = c.st.rowRegion.size * 16)
    (hVpf : c.view.producerF = c.st.producer.map (fun p => if p == NONE then NONE else c.view.rowMap.getD (p / 16) 0 * 16 + p % 16))
    (hNoFree : ∀ e < c.freeReads.size, ∀ l < 3, ∀ q < c.st.produced.size, c.st.produced.getD q 0 ≠ (c.freeReads.getD e default).2.getD l NONE)
    (hCV : c.completeValues = true) :
    ∀ p1 p2, p1 < c.st.rowRegion.size * 16 → p2 < c.st.rowRegion.size * 16 →
      c.st.produced.getD p1 0 ≠ NONE → c.st.produced.getD p2 0 ≠ NONE →
      c.view.rowMap.getD (p1 / 16) 0 * 16 + p1 % 16 = c.view.rowMap.getD (p2 / 16) 0 * 16 + p2 % 16 → p1 = p2 := by
  set fpos := fun p => c.view.rowMap.getD (p / 16) 0 * 16 + p % 16
  unfold Compiled.completeValues at hCV
  simp only [Bool.and_eq_true] at hCV
  have hall := allBelow_true hCV.2
  have hStep : ∀ p, p < c.st.rowRegion.size * 16 → c.st.produced.getD p 0 ≠ NONE →
      c.prodArr.getD (fpos p) NONE = c.st.produced.getD p 0 := by
    intro p hp hne
    set v := c.st.produced.getD p 0
    obtain ⟨hv_lt, hv_prod⟩ := hK.prodBi p (hPSize ▸ hp) hne
    have hv_ltF : v < c.view.producerF.size := by rw [hVpf, Array.size_map]; exact hv_lt
    have hvOk := hall v hv_ltF
    unfold Ctx.valueOk at hvOk
    by_cases hpn : c.ctx.prod v = NONE
    · have hpn' : (c.ctx.prod v == NONE) = true := beq_iff_eq.mpr hpn
      simp only [hpn', ↓reduceIte, Bool.and_eq_true] at hvOk
      cases hg : c.givenArr.getD v none with
      | none => simp [hg] at hvOk
      | some g =>
        cases g with
        | free e l =>
          obtain ⟨he, hl, heq⟩ := givenArr_eq_free_mem c hg
          exact absurd heq.symm (hNoFree e he l hl p (hPSize ▸ hp))
        | _ => simp [hg] at hvOk
    · have hpn' : (c.ctx.prod v == NONE) = false := beq_false_of_ne hpn
      simp only [hpn', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hvOk
      have hprod_eq : c.ctx.prod v = fpos p := by
        change c.view.producerF.getD v NONE = fpos p
        rw [hVpf]
        have hv_ltM : v < (c.st.producer.map (fun p => if p == NONE then NONE else c.view.rowMap.getD (p / 16) 0 * 16 + p % 16)).size := by
          rw [Array.size_map]; exact hv_lt
        rw [array_getD_eq_getElem _ NONE hv_ltM, Array.getElem_map]
        have hp_eq : c.st.producer[v]'hv_lt = p := by rw [← array_getD_eq_getElem c.st.producer NONE hv_lt]; exact hv_prod
        rw [hp_eq]
        have hp_ne : p ≠ NONE := by
          intro hEq
          apply hpn
          change c.view.producerF.getD v NONE = NONE
          rw [hVpf, array_getD_eq_getElem _ NONE hv_ltM, Array.getElem_map, hp_eq, hEq]; rfl
        simp [beq_false_of_ne hp_ne, fpos]
      rw [← hprod_eq]; exact hvOk.1.2
  intro p1 p2 hp1 hp2 hne1 hne2 hfeq
  have hv1 := hStep p1 hp1 hne1
  have hv2 := hStep p2 hp2 hne2
  dsimp only [fpos] at hv1 hv2
  have hveq : c.st.produced.getD p1 0 = c.st.produced.getD p2 0 := by rw [← hv1, hfeq, hv2]
  have hp1_eq := (hK.prodBi p1 (hPSize ▸ hp1) hne1).2
  have hp2_eq := (hK.prodBi p2 (hPSize ▸ hp2) hne2).2
  rw [← hp1_eq, hveq, hp2_eq]

/-! ## Initializers, pre-seed `bitAndCopy`, and `seed_unique_fwd` -/

theorem initD16_regionsKnown {s : St}
    (h : Builder.initD16.run { logWidth := 4 } = .ok ((), s)) :
    RegionsKnown s ∧ s.packZero = none ∧ (∀ p, s.cell.getD p NONE = NONE) := by
  unfold Builder.initD16 Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_modify, bm_run_pure,
    k0Roles_size, k1Roles_size, kdRoles_size, kprepRoles_size] at h
  simp [List.lookup] at h
  rcases h with ⟨_, rfl⟩
  refine ⟨fun i hi => ?_, rfl, fun p => by simp [Array.getD]⟩
  simp at hi
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem safePost_initXors {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initXors.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initXors Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr : (Builder.region "xor" (Builder.xorRoles 16)).run s with
  | error _ => rw [hr] at h; cases h
  | ok pr =>
    rw [hr] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    have hK : KnownRoles (Builder.xorRoles 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨_, h2, h3, _⟩ := region_meta hr
    exact ⟨safePost_trans (safePost_region hK hr) (safePost_of_eq rfl rfl rfl rfl rfl rfl), h2, h3⟩

theorem safePost_initBools {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initBools.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initBools Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr : (Builder.region "bit+copy" (Builder.bitRoles 16)).run s with
  | error _ => rw [hr] at h; cases h
  | ok pr =>
    rw [hr] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    have hK : KnownRoles (Builder.bitRoles 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    obtain ⟨_, h2, h3, _⟩ := region_meta hr
    exact ⟨safePost_trans (safePost_region hK hr) (safePost_of_eq rfl rfl rfl rfl rfl rfl), h2, h3⟩

theorem safePost_initCopies {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initCopies.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initCopies Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr : (Builder.region "copy" (Builder.copyRoles 16)).run s with
  | error _ => rw [hr] at h; cases h
  | ok pr =>
    rw [hr] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    have hK : KnownRoles (Builder.copyRoles 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    obtain ⟨_, h2, h3, _⟩ := region_meta hr
    exact ⟨safePost_trans (safePost_region hK hr) (safePost_of_eq rfl rfl rfl rfl rfl rfl), h2, h3⟩

theorem safePost_initPacker {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initPacker.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initPacker Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr1 : (Builder.region "pack" (Builder.packRoles 16)).run s with
  | error _ => rw [hr1] at h; cases h
  | ok pr1 =>
    rw [hr1] at h; dsimp only at h
    cases hr2 : (Builder.region "pack-top4" (Builder.topRoles 16)).run pr1.2 with
    | error _ => rw [hr2] at h; cases h
    | ok pr2 =>
      rw [hr2] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hK1 : KnownRoles (Builder.packRoles 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hK2 : KnownRoles (Builder.topRoles 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      obtain ⟨_, hm1, hc1, _⟩ := region_meta hr1; obtain ⟨_, hm2, hc2, _⟩ := region_meta hr2
      exact ⟨safePost_trans (safePost_region hK1 hr1) (safePost_trans (safePost_region hK2 hr2) (safePost_of_eq rfl rfl rfl rfl rfl rfl)),
        hm2.trans hm1, hc2.trans hc1⟩

theorem safePost_initPorts {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initPorts.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initPorts Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr1 : (Builder.region "port3" (Builder.portRoles 16 3)).run s with
  | error _ => rw [hr1] at h; cases h
  | ok pr1 =>
    rw [hr1] at h; dsimp only at h
    cases hr2 : (Builder.region "port4" (Builder.portRoles 16 4)).run pr1.2 with
    | error _ => rw [hr2] at h; cases h
    | ok pr2 =>
      rw [hr2] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hK1 : KnownRoles (Builder.portRoles 16 3) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      have hK2 : KnownRoles (Builder.portRoles 16 4) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      obtain ⟨_, hm1, hc1, _⟩ := region_meta hr1; obtain ⟨_, hm2, hc2, _⟩ := region_meta hr2
      exact ⟨safePost_trans (safePost_region hK1 hr1) (safePost_trans (safePost_region hK2 hr2) (safePost_of_eq rfl rfl rfl rfl rfl rfl)),
        hm2.trans hm1, hc2.trans hc1⟩

theorem safePost_initArith {lo hi : ℕ} {s s' : St} (hlog : s.logWidth = 4)
    (h : Builder.initArith.run s = .ok ((), s')) : SafePost lo hi s s' ∧ s'.packZero = s.packZero ∧ s'.cell = s.cell := by
  unfold Builder.initArith Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
  have hw : 2 ^ s.logWidth = 16 := by rw [hlog]; decide
  rw [hw] at h
  cases hr1 : (Builder.region "e-mul" (Builder.endedRoles .mul 16)).run s with
  | error _ => rw [hr1] at h; cases h
  | ok pr1 =>
    rw [hr1] at h; dsimp only at h
    cases hr2 : (Builder.region "e-add" (Builder.endedRoles .add 16)).run pr1.2 with
    | error _ => rw [hr2] at h; cases h
    | ok pr2 =>
      rw [hr2] at h; dsimp only at h
      cases hr3 : (Builder.region "e-mul-fwd" (Builder.forwardedRoles .mul 16)).run pr2.2 with
      | error _ => rw [hr3] at h; cases h
      | ok pr3 =>
        rw [hr3] at h; dsimp only at h
        cases hr4 : (Builder.region "e-add-fwd" (Builder.forwardedRoles .add 16)).run pr3.2 with
        | error _ => rw [hr4] at h; cases h
        | ok pr4 =>
          rw [hr4] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          have hK1 : KnownRoles (Builder.endedRoles .mul 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
          have hK2 : KnownRoles (Builder.endedRoles .add 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
          have hK3 : KnownRoles (Builder.forwardedRoles .mul 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
          have hK4 : KnownRoles (Builder.forwardedRoles .add 16) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
          obtain ⟨_, hm1, hc1, _⟩ := region_meta hr1; obtain ⟨_, hm2, hc2, _⟩ := region_meta hr2
          obtain ⟨_, hm3, hc3, _⟩ := region_meta hr3; obtain ⟨_, hm4, hc4, _⟩ := region_meta hr4
          exact ⟨safePost_trans (safePost_region hK1 hr1) (safePost_trans (safePost_region hK2 hr2)
            (safePost_trans (safePost_region hK3 hr3) (safePost_trans (safePost_region hK4 hr4) (safePost_of_eq rfl rfl rfl rfl rfl rfl)))),
            hm4.trans (hm3.trans (hm2.trans hm1)), hc4.trans (hc3.trans (hc2.trans hc1))⟩

/-- Pre-seed `bitAndCopy`: keeps `regions`/`packZero` unchanged, returns values `< s'.producer.size`,
and keeps all placed `cell` values `< s'.producer.size`. -/
theorem bitAndCopy_pre_spec {s s' : St} {vc : Val × Val}
    (hCell : ∀ p, s.cell.getD p NONE ≠ NONE → s.cell.getD p NONE < s.producer.size)
    (h : Builder.bitAndCopy.run s = .ok (vc, s')) :
    s'.regions = s.regions ∧ s'.packZero = s.packZero ∧ s.producer.size ≤ s'.producer.size ∧
    vc.1 < s'.producer.size ∧ vc.2 < s'.producer.size ∧
    (∀ p, s'.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE < s'.producer.size) := by
  unfold Builder.bitAndCopy at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
  cases hn : s.bitUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩; rw [hn] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h; rw [bm_run_bind] at h
    have hUn : sm.regions = s.regions ∧ sm.packZero = s.packZero ∧ sm.producer.size = s.producer.size ∧
        ∀ p, sm.cell.getD p NONE = s.cell.getD p NONE := by
      unfold Units.next at hn
      cases heq : (s.bitUnits.used == s.bitUnits.perRow)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
      · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
        cases hr : (Builder.row s.bitUnits.region).run s with
        | error _ => rw [hr] at hn; cases hn
        | ok pr =>
          rw [hr] at hn; dsimp only at hn; simp only [Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
          simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩
          exact ⟨rfl, rfl, rfl, fun p => cell_append_replicate_none s.cell (2 ^ s.logWidth) p⟩
    cases hp1 : (Builder.produce rw base).run { sm with bitUnits := u } with
    | error _ => rw [hp1] at h; cases h
    | ok pp1 =>
      rw [hp1] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨hv1, hp1_eq⟩ := produce_meta hp1
      cases hpl : (Builder.place rw base pp1.1).run pp1.2 with
      | error _ => rw [hpl] at h; cases h
      | ok ppl =>
        rw [hpl] at h; dsimp only at h; rw [bm_run_bind] at h
        obtain ⟨hpl_eq, hpl_lt⟩ := place_meta hpl
        cases hp2 : (Builder.produce rw (base + 1)).run ppl.2 with
        | error _ => rw [hp2] at h; cases h
        | ok pp2 =>
          rw [hp2] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hv2, hp2_eq⟩ := produce_meta hp2
          rw [hp2_eq, hpl_eq, hp1_eq]
          refine ⟨hUn.1, hUn.2.1, by dsimp only; simp only [Array.size_push, hUn.2.2.1]; omega,
            by rw [hv1]; dsimp only; simp only [Array.size_push]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _),
            by rw [hv2, hpl_eq, hp1_eq]; dsimp only; simp only [Array.size_push]; exact Nat.lt_succ_self _, fun p hp => ?_⟩
          dsimp only at hp ⊢
          by_cases hpeq : p = rw * 2 ^ sm.logWidth + base
          · rw [hpeq] at hp ⊢
            by_cases hlt : rw * 2 ^ sm.logWidth + base < sm.cell.size
            · rw [array_getD_set!_eq _ _ _ _ hlt]; simp [hv1]
            · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hp
              simp [hlt] at hp
          · rw [array_getD_set!_ne _ _ _ _ _ hpeq] at hp ⊢
            rw [hUn.2.2.2] at hp ⊢
            have := hCell p hp; simp only [Array.size_push]; omega

set_option maxHeartbeats 1600000 in
/-- After `keccak256` on the seed message (`NAME ++ onesIv ++ publicCopy`), `RegionsKnown` and
`PackZeroOut` hold, every output bit is `≥ hi`, and each IV constant `lo + j` (`j < 256`) appears in
at most one `.forward` slot in `cell`. -/
theorem seed_unique_fwd {publicCopy : Array Val} {s1 s1' : St} {out : Array Val}
    (hI : Inv [] s1) (hRK : RegionsKnown s1) (hPZ : s1.packZero = none)
    (hCellLt : ∀ p, s1.cell.getD p NONE ≠ NONE → s1.cell.getD p NONE < s1.producer.size)
    (hpub : publicCopy.size = 256) (hpubLt : ∀ i < 256, publicCopy.getD i 0 < s1.producer.size)
    (h1 : (Builder.keccak256 (Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v)).run s1 = .ok (out, s1'))
    (hlt : s1'.producer.size < NONE) :
    let lo := s1.producer.size + 128
    let hi := s1.producer.size + 384
    RegionsKnown s1' ∧ PackZeroOut lo hi s1' ∧ hi ≤ s1'.producer.size ∧
    (∀ i < out.size, hi ≤ out.getD i NONE) ∧
    (∀ j < 256, ∃ p0, ∀ p < s1'.rowRegion.size * 16,
      s1'.cell.getD p 0 = lo + j → s1'.formulaAtRaw p = .forward → p = p0) := by
  intro lo hi
  have hNameLen : NAME.length = 16 := by decide +kernel
  have hcb_sz : ∀ (bs : List UInt8), (Builder.constantBits bs).size = 8 * bs.length := fun bs => by simp [Builder.constantBits]
  set msg1 := Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v
  have hsz1 : msg1.size = 640 := by simp [msg1, hcb_sz, hNameLen, hpub]
  -- Unpack 1-block `keccak256` to `(Builder.permute inp1 4).run s1`
  unfold Builder.keccak256 Builder.keccak256Lanes at h1
  simp only [hsz1, Builder.RATE_BITS] at h1
  have hneed1 : (decide (4 ≤ 4) && decide (4 ≤ 17)) = true := by decide
  have hneed2 : (640 % 8 == 0) = true := by decide
  rw [bm_run_bind, bm_run_need] at h1; simp only [hneed1, ↓reduceIte] at h1
  rw [bm_run_bind, bm_run_need] at h1; simp only [hneed2, ↓reduceIte] at h1
  rw [StateT.run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  have hrange1 : List.range' ([0:640 / 1088 + 1] : Std.Legacy.Range).start ([0:640 / 1088 + 1] : Std.Legacy.Range).size ([0:640 / 1088 + 1] : Std.Legacy.Range).step = [0] := by decide
  rw [hrange1] at h1; simp only [List.forIn_cons, List.forIn_nil] at h1
  rw [StateT.run_bind, StateT.run_bind] at h1; simp only [beq_self_eq_true, ↓reduceIte] at h1
  obtain ⟨inp1, hinp1_run, hinp1_sz, hinp1_get⟩ := block0_loop_pure msg1 s1
  simp only [Builder.RATE_BITS, hsz1] at hinp1_run
  have hfor_eq : (forIn (m := BM) [0:1088] (Array.replicate 1600 Bit.zero) fun i input =>
      pure (ForInStep.yield (input.set! i
        (if 0 * 1088 + i < 640 then msg1.getD (0 * 1088 + i) .zero
         else if 0 * 1088 + i == 640 || 0 * 1088 + i == (640 / 1088 + 1) * 1088 - 1 then Bit.one else Bit.zero)))) =
      (forIn (m := BM) [0:1088] (Array.replicate 1600 Bit.zero) fun i input =>
      pure (ForInStep.yield (input.set! i
        (if 0 * 1088 + i < 640 then msg1.getD (0 * 1088 + i) .zero
         else if 0 * 1088 + i == 640 || 0 * 1088 + i == (640 / 1088 + 1) * 1088 - 1 then Bit.one else Bit.zero)))) := rfl
  rw [hinp1_run, except_bind_ok] at h1; dsimp only at h1
  simp only [Nat.not_lt_zero, ↓reduceIte, StateT.run_bind, bm_run_get, except_bind_ok] at h1
  cases hp : (Builder.permute inp1 4).run s1 with
  | error _ => rw [hp, except_bind_error, except_bind_error, except_bind_error] at h1; cases h1
  | ok pp =>
    rcases pp with ⟨pp1, pp2⟩
    rw [hp, except_bind_ok] at h1
    simp only [bm_run_modify, except_bind_ok, bm_run_pure, bm_run_need] at h1
    cases hne : (!(pp1.extract 0 (64 * 4)).contains NONE)
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, except_bind_error] at h1; cases h1
    · simp only [hne, ↓reduceIte, except_bind_ok, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      -- Unpack `Builder.permute inp1 4`
      unfold Builder.permute at hp
      simp only [hinp1_sz, beq_self_eq_true, ↓reduceIte, bm_run_bind, bm_run_need] at hp
      have hln4 : (decide (1 ≤ 4) && decide (4 ≤ 25)) = true := by decide
      simp only [hln4, ↓reduceIte] at hp
      cases hrds : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s1 with
      | error _ => rw [hrds] at hp; cases hp
      | ok prds =>
        rw [hrds] at hp; dsimp only at hp
        -- Track `rounds` properties including `rounds[0]` row regions and sizes
        have hrds_sp : SafePost lo hi s1 prds.2 ∧ prds.2.producer.size = s1.producer.size ∧
            (∀ p, prds.2.cell.getD p NONE = s1.cell.getD p NONE) ∧ prds.2.packZero = none ∧
            (∀ j < 24, 1 + (prds.1.getD j default).2.size ≤ 5) ∧
            (∀ j < 23, 1 + (prds.1.getD j default).2.size = 5) ∧
            (prds.1.getD 0 default).1.size = 64 ∧ (prds.1.getD 0 default).2.size = 4 ∧
            (∀ z < 64, (prds.1.getD 0 default).1.getD z 0 < prds.2.rowRegion.size ∧
              prds.2.rowRegion.getD ((prds.1.getD 0 default).1.getD z 0) 0 = s1.k0) ∧
            (∀ yp < 4, ((prds.1.getD 0 default).2.getD yp #[]).size = 64 ∧
              ∀ z < 64, ((prds.1.getD 0 default).2.getD yp #[]).getD z 0 < prds.2.rowRegion.size ∧
                prds.2.rowRegion.getD (((prds.1.getD 0 default).2.getD yp #[]).getD z 0) 0 = s1.k1) := by
          have hRRsz : ∀ {pl : ℕ} {sa sb : St} {r : Array ℕ × Array (Array ℕ)},
              (Builder.roundRows pl).run sa = .ok (r, sb) →
              r.1.size = 64 ∧ r.2.size = pl - 1 ∧ ∀ p ∈ r.2.toList, p.size = 64 := by
            intro pl sa sb r hrr
            unfold Builder.roundRows at hrr; rw [bm_run_bind, bm_run_get] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
            cases hk0 : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with
            | error _ => rw [hk0] at hrr; cases hrr
            | ok pk0 =>
              rw [hk0] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
              cases hk1 : (forIn (m := BM) [1:pl] (#[] : Array (Array ℕ)) _).run pk0.2 with
              | error _ => rw [hk1] at hrr; cases hrr
              | ok pk1 =>
                rw [hk1] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                cases hpp' : (forIn (m := BM) pk0.1 () _).run pk1.2 with
                | error _ => rw [hpp'] at hrr; cases hrr
                | ok ppp' =>
                  rw [hpp'] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                  cases hof' : (forIn (m := BM) pk1.1 () _).run ppp'.2 with
                  | error _ => rw [hof'] at hrr; cases hrr
                  | ok pof' =>
                    rw [hof'] at hrr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrr; rcases hrr with ⟨rfl, _⟩
                    have hRowSz : ∀ (reg : ℕ) (xs : List ℕ) (acc : Array ℕ) {sc sd : St} {res : Array ℕ},
                        (forIn (m := BM) xs acc fun _ a => do let rw ← Builder.row reg; pure (ForInStep.yield (a.push rw))).run sc = .ok (res, sd) →
                        res.size = acc.size + xs.length := by
                      intro reg xs; induction xs with
                      | nil => intro acc sc sd res h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, _⟩; simp
                      | cons _ xs ihx =>
                        intro acc sc sd res h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                        cases hrw : (Builder.row reg).run sc with
                        | error _ => rw [hrw] at h'; cases h'
                        | ok prw => rw [hrw] at h'; simp only [bm_run_pure] at h'; have := ihx (acc.push prw.1) h'; simp at this ⊢; omega
                    have hK1Sz : ∀ (xs : List ℕ) (acc : Array (Array ℕ)) {sc sd : St} {res : Array (Array ℕ)},
                        (∀ p ∈ acc.toList, p.size = 64) →
                        (forIn (m := BM) xs acc fun _ k1 => do
                          let pl' ← forIn (m := BM) [0:64] (#[] : Array ℕ) fun _ a => do let rw ← Builder.row sa.k1; pure (ForInStep.yield (a.push rw))
                          pure (ForInStep.yield (k1.push pl'))).run sc = .ok (res, sd) →
                        res.size = acc.size + xs.length ∧ ∀ p ∈ res.toList, p.size = 64 := by
                      intro xs; induction xs with
                      | nil => intro acc sc sd res ha h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, _⟩; exact ⟨by simp, ha⟩
                      | cons _ xs ihx =>
                        intro acc sc sd res ha h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                        cases hin : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sc with
                        | error _ => rw [hin] at h'; cases h'
                        | ok pin =>
                          rw [hin] at h'; simp only [bm_run_pure] at h'
                          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin
                          have hpsz : pin.1.size = 64 := by simpa [Std.Legacy.Range.size] using hRowSz sa.k1 _ #[] hin
                          obtain ⟨hs, hall⟩ := ihx (acc.push pin.1) (fun p hp' => by
                            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp'
                            rcases hp' with hm | rfl; exact ha p hm; exact hpsz) h'
                          exact ⟨by simp at hs ⊢; omega, hall⟩
                    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk0 hk1
                    have hsz0 : pk0.1.size = 64 := by simpa [Std.Legacy.Range.size] using hRowSz sa.k0 _ #[] hk0
                    obtain ⟨hsz1', hall1⟩ := hK1Sz _ #[] (fun _ hm => by cases hm) hk1
                    exact ⟨hsz0, by simpa [Std.Legacy.Range.size] using hsz1', hall1⟩
          have hAuxR : ∀ (rem j : ℕ) (acc : Array (Array ℕ × Array (Array ℕ))) {sa sb : St} {r : Array (Array ℕ × Array (Array ℕ))},
              j + rem = 24 → acc.size = j → sa.k0 = s1.k0 → sa.k1 = s1.k1 →
              (∀ j' < j, 1 + (acc.getD j' default).2.size ≤ 5) →
              (∀ j' < j, j' < 23 → 1 + (acc.getD j' default).2.size = 5) →
              (0 < j → (acc.getD 0 default).1.size = 64 ∧ (acc.getD 0 default).2.size = 4 ∧
                (∀ z < 64, (acc.getD 0 default).1.getD z 0 < sa.rowRegion.size ∧ sa.rowRegion.getD ((acc.getD 0 default).1.getD z 0) 0 = s1.k0) ∧
                (∀ yp < 4, ((acc.getD 0 default).2.getD yp #[]).size = 64 ∧
                  ∀ z < 64, ((acc.getD 0 default).2.getD yp #[]).getD z 0 < sa.rowRegion.size ∧ sa.rowRegion.getD (((acc.getD 0 default).2.getD yp #[]).getD z 0) 0 = s1.k1)) →
              (forIn (m := BM) (List.range' j rem 1) acc fun j' rounds => do
                let r' ← Builder.roundRows (if j' == 23 then (4 + 4) / 5 else 5)
                pure (ForInStep.yield (rounds.push r'))).run sa = .ok (r, sb) →
              SafePost lo hi sa sb ∧ sb.producer.size = sa.producer.size ∧
              (∀ p, sb.cell.getD p NONE = sa.cell.getD p NONE) ∧ sb.packZero = sa.packZero ∧
              (∀ j' < 24, 1 + (r.getD j' default).2.size ≤ 5) ∧
              (∀ j' < 23, 1 + (r.getD j' default).2.size = 5) ∧
              (r.getD 0 default).1.size = 64 ∧ (r.getD 0 default).2.size = 4 ∧
              (∀ z < 64, (r.getD 0 default).1.getD z 0 < sb.rowRegion.size ∧ sb.rowRegion.getD ((r.getD 0 default).1.getD z 0) 0 = s1.k0) ∧
              (∀ yp < 4, ((r.getD 0 default).2.getD yp #[]).size = 64 ∧
                ∀ z < 64, ((r.getD 0 default).2.getD yp #[]).getD z 0 < sb.rowRegion.size ∧ sb.rowRegion.getD (((r.getD 0 default).2.getD yp #[]).getD z 0) 0 = s1.k1) := by
            intro rem; induction rem with
            | zero =>
              intro j acc sa sb r hj _ _ _ h1 h2 h0 hr
              have hjeq : j = 24 := by omega
              subst hjeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl⟩
              obtain ⟨a1, a2, a3, a4⟩ := h0 (by decide)
              exact ⟨safePost_refl _ _ _, rfl, fun _ => rfl, rfl, h1, fun j' hj' => h2 j' (by omega) hj', a1, a2, a3, a4⟩
            | succ rem ih =>
              intro j acc sa sb r hj hs hk0eq hk1eq h1 h2 h0 hr
              rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
              cases hrr : (Builder.roundRows (if j == 23 then (4 + 4) / 5 else 5)).run sa with
              | error _ => rw [hrr] at hr; cases hr
              | ok prr =>
                rw [hrr] at hr; simp only [bm_run_pure] at hr
                obtain ⟨hsp1, hpr1, hce1, hpz1, hk0_eq1, hk1_eq1, hk0_1, hk1_1⟩ := safePost_roundRows (lo := lo) (hi := hi) hrr
                obtain ⟨hs0, hs1, hspl⟩ := hRRsz hrr
                obtain ⟨hsp2, hpr2, hce2, hpz2, b1, b2, b3, b4, b5, b6⟩ := ih (j + 1) (acc.push prr.1) (by omega) (by simp [hs])
                  (hk0_eq1.trans hk0eq) (hk1_eq1.trans hk1eq)
                  (fun j' hj' => by
                    by_cases heq : j' = j
                    · subst heq; rw [← hs, array_getD_push_eq, hs1]; split_ifs <;> decide
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact h1 j' (by omega))
                  (fun j' hj' hj23 => by
                    by_cases heq : j' = j
                    · subst heq; rw [← hs, array_getD_push_eq, hs1]; have : (j' == 23) = false := beq_false_of_ne (by omega); simp [this]
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact h2 j' (by omega) hj23)
                  (fun _ => by
                    by_cases hj0 : j = 0
                    · subst hj0
                      rw [show (acc.push prr.1).getD 0 default = prr.1 by rw [← hs]; exact array_getD_push_eq _ _ _]
                      have h5 : (if (0 == 23) = true then (4 + 4) / 5 else 5) - 1 = 4 := by decide
                      refine ⟨hs0, hs1.trans h5, fun z hz => ?_, fun yp hyp => ?_⟩
                      · have hz' : z < prr.1.1.size := by omega
                        have hmem : prr.1.1.getD z 0 ∈ prr.1.1.toList := by
                          simp only [Array.getD, hz', ↓reduceDIte]; exact Array.getElem_mem_toList hz'
                        obtain ⟨x1, x2⟩ := hk0_1 _ hmem; exact ⟨x1, x2.trans hk0eq⟩
                      · have hyp' : yp < prr.1.2.size := by omega
                        have hmemP : prr.1.2.getD yp #[] ∈ prr.1.2.toList := by
                          simp only [Array.getD, hyp', ↓reduceDIte]; exact Array.getElem_mem_toList hyp'
                        have hpsz := hspl _ hmemP
                        refine ⟨hpsz, fun z hz => ?_⟩
                        have hz' : z < (prr.1.2.getD yp #[]).size := by omega
                        have hmemR : (prr.1.2.getD yp #[]).getD z 0 ∈ (prr.1.2.getD yp #[]).toList := by
                          simp only [Array.getD, hz', ↓reduceDIte]; exact Array.getElem_mem_toList hz'
                        obtain ⟨x1, x2⟩ := hk1_1 _ hmemP _ hmemR; exact ⟨x1, x2.trans hk1eq⟩
                    · rw [array_getD_push_lt _ _ _ _ (by omega)]
                      obtain ⟨a1, a2, a3, a4⟩ := h0 (by omega)
                      refine ⟨a1, a2, fun z hz => ?_, fun yp hyp => ?_⟩
                      · obtain ⟨x1, x2⟩ := a3 z hz; exact ⟨Nat.lt_of_lt_of_le x1 hsp1.rrLe, (hsp1.rrEq _ x1).trans x2⟩
                      · obtain ⟨y1, y2⟩ := a4 yp hyp
                        exact ⟨y1, fun z hz => by obtain ⟨x1, x2⟩ := y2 z hz; exact ⟨Nat.lt_of_lt_of_le x1 hsp1.rrLe, (hsp1.rrEq _ x1).trans x2⟩⟩) hr
                exact ⟨safePost_trans hsp1 hsp2, hpr2.trans hpr1, fun p => (hce2 p).trans (hce1 p), hpz2.trans hpz1, b1, b2, b3, b4, b5, b6⟩
          have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by
            apply congrArg (fun n => List.range' 0 n 1); decide
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg24] at hrds
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hAuxR 24 0 #[] rfl rfl rfl rfl (fun _ hj => by omega) (fun _ hj => by omega) (fun h' => by omega) hrds
          exact ⟨a1, a2, a3, a4.trans hPZ, a5, a6, a7, a8, a9, a10⟩
        rcases hrds_sp with ⟨hsp_r, hpr_r, hce_r, hpz_r, hpl_le, hpl_5, hk0_sz, hk1_sz, hk0_reg, hk1_reg⟩
        cases ha0 : (forIn (m := BM) inp1 (#[] : Array Val) _).run prds.2 with
        | error _ => rw [ha0] at hp; cases hp
        | ok pa0 =>
          rw [ha0] at hp; dsimp only at hp
          -- Characterize `pa0.1`: `pa0.1[128 + j] = lo + j` for `j < 256`, and `Outside lo hi` elsewhere!
          have hcb_get : ∀ (bs : List UInt8) (i : ℕ), i < 8 * bs.length →
              (Builder.constantBits bs).getD i .zero = if (bs.getD (i / 8) 0).toNat.testBit (i % 8) then .one else .zero := by
            intro bs i hi'
            unfold Builder.constantBits
            simp [Array.getD, hi']
          have hinp_char : ∀ i < 1600,
              (i < 128 → ∀ v, inp1.getD i .zero ≠ .v v) ∧
              (128 ≤ i → i < 384 → inp1.getD i .zero = .one) ∧
              (384 ≤ i → i < 640 → inp1.getD i .zero = .v (publicCopy.getD (i - 384) 0)) ∧
              (640 ≤ i → ∀ v, inp1.getD i .zero ≠ .v v) := by
            intro i hi'
            rw [hinp1_get i hi']
            refine ⟨fun h128 v => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h640 v => ?_⟩
            · simp only [show i < 1088 by omega, ↓reduceIte, Ctx.padBitOf, hsz1, show i < 640 by omega]
              have heq : msg1.getD i .zero = (Builder.constantBits NAME).getD i .zero := by
                dsimp only [msg1]
                rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
                    array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
              rw [heq, hcb_get NAME i (by rw [hNameLen]; omega)]
              split_ifs <;> exact Bit.noConfusion
            · simp only [show i < 1088 by omega, ↓reduceIte, Ctx.padBitOf, hsz1, show i < 640 by omega]
              have heq : msg1.getD i .zero = (Builder.constantBits (List.replicate 32 0xff)).getD (i - 128) .zero := by
                dsimp only [msg1]
                rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
                    array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
                simp [hcb_sz, hNameLen]
              rw [heq, hcb_get (List.replicate 32 0xff) (i - 128) (by simp; omega)]
              have hff : ((List.replicate 32 (0xff : UInt8)).getD ((i - 128) / 8) 0).toNat.testBit ((i - 128) % 8) = true := by
                have hlt32 : (i - 128) / 8 < 32 := by omega
                have hrp : (List.replicate 32 (0xff : UInt8)).getD ((i - 128) / 8) 0 = 0xff := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt32]
                rw [hrp]; have hm : (i - 128) % 8 < 8 := Nat.mod_lt _ (by decide); interval_cases ((i - 128) % 8) <;> decide
              rw [hff]; rfl
            · simp only [show i < 1088 by omega, ↓reduceIte, Ctx.padBitOf, hsz1, show i < 640 by omega]
              dsimp only [msg1]
              rw [array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
              simp [hcb_sz, hNameLen, Array.getD, show i - 384 < publicCopy.size by omega]
            · by_cases h1088 : i < 1088
              · simp only [h1088, ↓reduceIte, Ctx.padBitOf, hsz1, show ¬ (i < 640) by omega]
                split_ifs <;> exact Bit.noConfusion
              · simp only [h1088, ↓reduceIte]; exact Bit.noConfusion
          have ha0_sp : SafePost lo hi prds.2 pa0.2 ∧ (∀ p, pa0.2.cell.getD p NONE = s1.cell.getD p NONE) ∧
              pa0.2.packZero = none ∧ hi ≤ pa0.2.producer.size ∧ pa0.1.size = 1600 ∧
              (∀ i < 1600, (128 ≤ i ∧ i < 384 → pa0.1.getD i 0 = lo + (i - 128)) ∧
                ((i < 128 ∨ 384 ≤ i) → Outside lo hi (pa0.1.getD i 0))) := by
            have hAuxA : ∀ (rem k : ℕ) (acc : Array Val) {sa sb : St} {r : Array Val},
                k + rem = 1600 → acc.size = k → sa.logWidth = 4 →
                (k ≤ 384 → sa.producer.size = s1.producer.size + k) →
                (384 ≤ k → hi ≤ sa.producer.size) →
                (∀ i < k, (128 ≤ i ∧ i < 384 → acc.getD i 0 = lo + (i - 128)) ∧
                  ((i < 128 ∨ 384 ≤ i) → Outside lo hi (acc.getD i 0))) →
                (forIn (m := BM) (inp1.toList.drop k) acc fun x a => do
                  let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
                  pure (ForInStep.yield (a.push v))).run sa = .ok (r, sb) →
                SafePost lo hi sa sb ∧ (∀ p, sb.cell.getD p NONE = sa.cell.getD p NONE) ∧
                sb.packZero = sa.packZero ∧ hi ≤ sb.producer.size ∧ r.size = 1600 ∧
                (∀ i < 1600, (128 ≤ i ∧ i < 384 → r.getD i 0 = lo + (i - 128)) ∧
                  ((i < 128 ∨ 384 ≤ i) → Outside lo hi (r.getD i 0))) := by
              intro rem; induction rem with
              | zero =>
                intro k acc sa sb r hk hs _ _ hhiA hacc hr
                have hkeq : k = 1600 := by omega
                subst hkeq; have hdrop : inp1.toList.drop 1600 = [] := by rw [List.drop_eq_nil_iff]; simp [hinp1_sz]
                rw [hdrop, List.forIn_nil, bm_run_pure] at hr; rcases hr with ⟨rfl, rfl⟩
                exact ⟨safePost_refl _ _ _, fun _ => rfl, rfl, hhiA (by decide), hs, hacc⟩
              | succ rem ih =>
                intro k acc sa sb r hk hs hlogA hpr_le hpr_ge hacc hr
                have hklt : k < inp1.toList.length := by simp [hinp1_sz]; omega
                have hdrop : inp1.toList.drop k = inp1.getD k .zero :: inp1.toList.drop (k + 1) := by
                  rw [List.drop_eq_getElem_cons hklt]
                  congr 1; simp [Array.getD, show k < inp1.size by omega]
                rw [hdrop, List.forIn_cons, bm_run_bind] at hr
                dsimp only at hr
                have hc := hinp_char k (by omega)
                cases hx : inp1.getD k .zero with
                | v v =>
                  rw [hx] at hr; simp only [bm_run_bind, bm_run_pure] at hr
                  have hk384 : 384 ≤ k ∧ k < 640 := by
                    have h1 : ¬ (k < 128) := fun h' => hc.1 h' v hx
                    have h2 : ¬ (128 ≤ k ∧ k < 384) := fun h' => by have := hc.2.1 h'.1 h'.2; rw [this] at hx; cases hx
                    have h3 : ¬ (640 ≤ k) := fun h' => hc.2.2.2 h' v hx
                    omega
                  have hv_eq : v = publicCopy.getD (k - 384) 0 := by
                    have := hc.2.2.1 hk384.1 hk384.2; rw [this] at hx; cases hx; rfl
                  have hv_out : Outside lo hi v :=
                    outside_of_lt (Nat.lt_of_lt_of_le (hv_eq ▸ hpubLt (k - 384) (by omega)) (Nat.le_add_right _ _))
                  exact ih (k + 1) (acc.push v) (by omega) (by simp [hs]) hlogA (fun h' => by omega) (fun _ => hpr_ge hk384.1)
                    (fun i hi' => by
                      by_cases heq : i = k
                      · subst heq; rw [← hs, array_getD_push_eq]; exact ⟨fun h' => by omega, fun _ => hv_out⟩
                      · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact hacc i (by omega)) hr
                | zero =>
                  rw [hx] at hr; rw [bm_run_bind] at hr; cases hf : (Builder.fresh 0).run sa with
                  | error _ => rw [hf] at hr; cases hr
                  | ok pf =>
                    rw [hf] at hr; simp only [bm_run_pure] at hr
                    obtain ⟨hsp1, _, _, hce1, hpz1⟩ := safePost_fresh (lo := lo) (hi := hi) hlogA hf
                    obtain ⟨hfv, hfsz⟩ := fresh_val_spec hf
                    have hk_not_iv : k < 128 ∨ 640 ≤ k := by
                      have h1 : ¬ (128 ≤ k ∧ k < 384) := fun h' => by have := hc.2.1 h'.1 h'.2; rw [this] at hx; cases hx
                      have h2 : ¬ (384 ≤ k ∧ k < 640) := fun h' => by have := hc.2.2.1 h'.1 h'.2; rw [this] at hx; cases hx
                      omega
                    have hfv_out : Outside lo hi pf.1 := by
                      rcases hk_not_iv with h128 | h640
                      · exact outside_of_lt (by rw [hfv, hpr_le (by omega)]; dsimp only [lo]; omega)
                      · exact outside_of_ge (by rw [hfv]; exact hpr_ge (by omega))
                    obtain ⟨hsp2, hce2, hpz2, hhi2, hsz2, hacc2⟩ := ih (k + 1) (acc.push pf.1) (by omega) (by simp [hs]) (hsp1.logEq.trans hlogA)
                      (fun hk1 => by rw [hfsz, hpr_le (by omega)]; omega)
                      (fun hk1 => by
                        rcases hk_not_iv with h128 | h640
                        · omega
                        · exact Nat.le_trans (hpr_ge (by omega)) hsp1.prodLe)
                      (fun i hi' => by
                        by_cases heq : i = k
                        · subst heq; rw [← hs, array_getD_push_eq]; exact ⟨fun h' => by omega, fun _ => hfv_out⟩
                        · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact hacc i (by omega)) hr
                    exact ⟨safePost_trans hsp1 hsp2, fun p => (hce2 p).trans (hce1 p), hpz2.trans hpz1, hhi2, hsz2, hacc2⟩
                | one =>
                  rw [hx] at hr; rw [bm_run_bind] at hr; cases hf : (Builder.fresh 1).run sa with
                  | error _ => rw [hf] at hr; cases hr
                  | ok pf =>
                    rw [hf] at hr; simp only [bm_run_pure] at hr
                    obtain ⟨hsp1, _, _, hce1, hpz1⟩ := safePost_fresh (lo := lo) (hi := hi) hlogA hf
                    obtain ⟨hfv, hfsz⟩ := fresh_val_spec hf
                    have hk_not_pub : ¬ (384 ≤ k ∧ k < 640) := fun h' => by have := hc.2.2.1 h'.1 h'.2; rw [this] at hx; cases hx
                    obtain ⟨hsp2, hce2, hpz2, hhi2, hsz2, hacc2⟩ := ih (k + 1) (acc.push pf.1) (by omega) (by simp [hs]) (hsp1.logEq.trans hlogA)
                      (fun hk1 => by rw [hfsz, hpr_le (by omega)]; omega)
                      (fun hk1 => by
                        by_cases hk384 : k < 384
                        · rw [hfsz, hpr_le (by omega)]; dsimp only [hi]; omega
                        · exact Nat.le_trans (hpr_ge (by omega)) hsp1.prodLe)
                      (fun i hi' => by
                        by_cases heq : i = k
                        · subst heq
                          rw [show (acc.push pf.1).getD i 0 = pf.1 by rw [← hs]; exact array_getD_push_eq _ _ _]
                          refine ⟨fun h' => by rw [hfv, hpr_le (by omega)]; change s1.producer.size + i = (s1.producer.size + 128) + (i - 128); omega, fun h' => ?_⟩
                          rcases h' with h128 | h384
                          · exact outside_of_lt (by rw [hfv, hpr_le (by omega)]; change s1.producer.size + i < s1.producer.size + 128; omega)
                          · exact outside_of_ge (by rw [hfv]; exact hpr_ge h384)
                        · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact hacc i (by omega)) hr
                    exact ⟨safePost_trans hsp1 hsp2, fun p => (hce2 p).trans (hce1 p), hpz2.trans hpz1, hhi2, hsz2, hacc2⟩
            rw [← Array.forIn_toList] at ha0
            have ha0' : (forIn (m := BM) (inp1.toList.drop 0) (#[] : Array Val) fun x a => do
              let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
              pure (ForInStep.yield (a.push v))).run prds.2 = .ok pa0 := by rw [List.drop_zero]; exact ha0
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hAuxA 1600 0 #[] rfl rfl (hsp_r.logEq.trans hI.logW)
              (fun _ => by rw [hpr_r, Nat.add_zero]) (fun h' => by omega) (fun _ hi' => by omega) ha0'
            exact ⟨a1, fun p => (a2 p).trans (hce_r p), a3.trans hpz_r, a4, a5, a6⟩
          rcases ha0_sp with ⟨hsp_a0, hce_a0, hpz_a0, hhi_a0, _, ha0_char⟩
          -- C_0 loop: places each `lo + j` at most ONCE across all `u < 320, y < 5`!
          cases hc0 : (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) _).run pa0.2 with
          | error _ => rw [hc0] at hp; cases hp
          | ok pc0 =>
            rw [hc0] at hp; dsimp only at hp
            have hRK_a0 : RegionsKnown pa0.2 := regionsKnown_of_safePost (regionsKnown_of_safePost hRK hsp_r) hsp_a0
            have hlog_a0 : pa0.2.logWidth = 4 := hsp_a0.logEq.trans (hsp_r.logEq.trans hI.logW)
            have hc0_sp : pa0.2.producer.size ≤ pc0.2.producer.size ∧ pc0.2.logWidth = 4 ∧
                pa0.2.rowRegion.size ≤ pc0.2.rowRegion.size ∧
                (∀ i < pa0.2.rowRegion.size, pc0.2.rowRegion.getD i 0 = pa0.2.rowRegion.getD i 0) ∧
                pc0.2.regions = pa0.2.regions ∧ pc0.2.packZero = none ∧
                (∀ u < 320, hi ≤ pc0.1.1.getD u 0) ∧
                (∀ j < 256, lo + j ≠ NONE → ∃ p0, ∀ p, pc0.2.cell.getD p NONE = lo + j → p = p0) := by
              -- Prove the structural properties + per-`j` uniqueness!
              let bodyC0 : ℕ → Array Val × ℕ → BM (ForInStep (Array Val × ℕ)) := fun u' st => do
                let (x, z) := (u' % 5, u' / 5)
                let rw ← if u' % 2 == 0 then do
                    let rw ← Builder.row (← get).kprep
                    Builder.poolPush (rw, 12); Builder.poolPush (rw, 14); pure rw
                  else pure st.2
                let base := 6 * (u' % 2)
                for y in [0:5] do Builder.place rw (base + y) (pa0.1.getD (64 * (x + 5 * y) + z) 0)
                let v ← Builder.produce rw (base + 5)
                pure (ForInStep.yield (st.1.set! (64 * x + z) v, rw))
              have hAuxC : ∀ (j0 : ℕ), j0 < 256 →
                  ∀ (rem u : ℕ) (acc : Array Val × ℕ) {sa sb : St} {r : Array Val × ℕ},
                  u + rem = 320 → acc.1.size = 320 → sa.logWidth = 4 → hi ≤ sa.producer.size →
                  (∀ u' < u, hi ≤ acc.1.getD (64 * (u' % 5) + u' / 5) 0) →
                  (lo + j0 ≠ NONE → let i0 := 128 + j0; let u0 := 5 * (i0 % 64) + (i0 / 64) % 5
                   (u ≤ u0 → ∀ p, sa.cell.getD p NONE ≠ lo + j0) ∧
                   (u0 < u → ∃ p0, ∀ p, sa.cell.getD p NONE = lo + j0 → p = p0)) →
                  (forIn (m := BM) (List.range' u rem 1) acc bodyC0).run sa = .ok (r, sb) →
                  sa.producer.size ≤ sb.producer.size ∧ sb.logWidth = 4 ∧
                  sa.rowRegion.size ≤ sb.rowRegion.size ∧
                  (∀ i < sa.rowRegion.size, sb.rowRegion.getD i 0 = sa.rowRegion.getD i 0) ∧
                  sb.regions = sa.regions ∧ sb.packZero = sa.packZero ∧
                  (∀ k < 320, hi ≤ r.1.getD k 0) ∧
                  (lo + j0 ≠ NONE → ∃ p0, ∀ p, sb.cell.getD p NONE = lo + j0 → p = p0) := by
                intro j0 hj0 rem; induction rem with
                | zero =>
                  intro u acc sa sb r hu _ hlogA _ hacc hu0 hr
                  have hueq : u = 320 := by omega
                  subst hueq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, rfl⟩
                  refine ⟨Nat.le_refl _, hlogA, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, fun k hk => ?_, fun hneJ => (hu0 hneJ).2 (by omega)⟩
                  have h1 := hacc (5 * (k % 64) + k / 64) (by omega)
                  have heq : 64 * ((5 * (k % 64) + k / 64) % 5) + (5 * (k % 64) + k / 64) / 5 = k := by omega
                  rwa [heq] at h1
                | succ rem ih =>
                  intro u acc sa sb r hu hs hlogA hhiA hacc hu0 hr
                  rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hr
                  cases hstep : (bodyC0 u acc).run sa with
                  | error _ => rw [hstep] at hr; cases hr
                  | ok pstep =>
                    rw [hstep] at hr; dsimp only at hr
                    set i0 := 128 + j0
                    set u0 := 5 * (i0 % 64) + (i0 / 64) % 5
                    set y0 := (i0 / 64) / 5
                    have hStep : sa.producer.size ≤ pstep.2.producer.size ∧ pstep.2.logWidth = 4 ∧
                        sa.rowRegion.size ≤ pstep.2.rowRegion.size ∧
                        (∀ i < sa.rowRegion.size, pstep.2.rowRegion.getD i 0 = sa.rowRegion.getD i 0) ∧
                        pstep.2.regions = sa.regions ∧ pstep.2.packZero = sa.packZero ∧
                        (lo + j0 ≠ NONE → (u + 1 ≤ u0 → ∀ p, pstep.2.cell.getD p NONE ≠ lo + j0) ∧
                          (u0 < u + 1 → ∃ p0, ∀ p, pstep.2.cell.getD p NONE = lo + j0 → p = p0)) ∧
                        ∃ v rw', hi ≤ v ∧ pstep.1 = ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw') := by
                      dsimp only [bodyC0] at hstep
                      have hAfterRw0 : ∀ (rw : ℕ) {sm : St},
                          sm.producer.size = sa.producer.size ∧ sm.logWidth = 4 ∧
                          sa.rowRegion.size ≤ sm.rowRegion.size ∧
                          (∀ i < sa.rowRegion.size, sm.rowRegion.getD i 0 = sa.rowRegion.getD i 0) ∧
                          sm.regions = sa.regions ∧ sm.packZero = sa.packZero ∧
                          (∀ p, sm.cell.getD p NONE = sa.cell.getD p NONE) →
                          (do
                            for y in [0:5] do Builder.place rw (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                            let v ← Builder.produce rw (6 * (u % 2) + 5)
                            pure (ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw))).run sm = .ok pstep →
                          sa.producer.size ≤ pstep.2.producer.size ∧ pstep.2.logWidth = 4 ∧
                          sa.rowRegion.size ≤ pstep.2.rowRegion.size ∧
                          (∀ i < sa.rowRegion.size, pstep.2.rowRegion.getD i 0 = sa.rowRegion.getD i 0) ∧
                          pstep.2.regions = sa.regions ∧ pstep.2.packZero = sa.packZero ∧
                          (lo + j0 ≠ NONE → (u + 1 ≤ u0 → ∀ p, pstep.2.cell.getD p NONE ≠ lo + j0) ∧
                            (u0 < u + 1 → ∃ p0, ∀ p, pstep.2.cell.getD p NONE = lo + j0 → p = p0)) ∧
                          ∃ v rw', hi ≤ v ∧ pstep.1 = ForInStep.yield (acc.1.set! (64 * (u % 5) + u / 5) v, rw') := by
                        intro rw sm hRw hr'
                        rw [bm_run_bind] at hr'
                        cases hpy : (forIn (m := BM) [0:5] () fun y _ => do
                            Builder.place rw (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                            pure (ForInStep.yield ())).run sm with
                        | error _ => rw [hpy] at hr'; cases hr'
                        | ok ppy =>
                          rw [hpy] at hr'; dsimp only at hr'; rw [bm_run_bind] at hr'
                          have hPy : ppy.2.producer.size = sm.producer.size ∧ ppy.2.logWidth = 4 ∧
                              ppy.2.rowRegion = sm.rowRegion ∧ ppy.2.regions = sm.regions ∧ ppy.2.packZero = sm.packZero ∧
                              (lo + j0 ≠ NONE → (u + 1 ≤ u0 → ∀ p, ppy.2.cell.getD p NONE ≠ lo + j0) ∧
                              (u0 < u + 1 → ∃ p0, ∀ p, ppy.2.cell.getD p NONE = lo + j0 → p = p0)) := by
                            have hPlEq : ∀ {rw' role val : ℕ} {sc sd : St} {u'}, (Builder.place rw' role val).run sc = .ok (u', sd) →
                                sd.producer.size = sc.producer.size ∧ sd.logWidth = sc.logWidth ∧
                                sd.rowRegion = sc.rowRegion ∧ sd.regions = sc.regions ∧ sd.packZero = sc.packZero ∧
                                ∀ p, sd.cell.getD p NONE ≠ sc.cell.getD p NONE → p = rw' * 2 ^ sc.logWidth + role ∧ sd.cell.getD p NONE = val := by
                              intro rw' role val sc sd u' hpl
                              obtain ⟨rfl, _⟩ := place_meta hpl
                              refine ⟨rfl, rfl, rfl, rfl, rfl, fun p hne => ?_⟩
                              dsimp only at hne ⊢
                              by_cases hpeq : p = rw' * 2 ^ sc.logWidth + role
                              · rw [hpeq] at hne ⊢
                                by_cases hlt' : rw' * 2 ^ sc.logWidth + role < sc.cell.size
                                · exact ⟨rfl, array_getD_set!_eq _ _ _ _ hlt'⟩
                                · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hne
                                  simp [hlt', Array.getD_eq_getD_getElem?] at hne
                              · rw [array_getD_set!_ne _ _ _ _ _ hpeq] at hne; exact absurd rfl hne
                            have hValNe : ∀ y < 5, (u ≠ u0 ∨ y ≠ y0) → pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0 ≠ lo + j0 := by
                              intro y hy hne'
                              set idx := 64 * (u % 5 + 5 * y) + u / 5
                              have hu_lt : u < 320 := by omega
                              have hidx_ne : idx ≠ i0 := by
                                intro heq
                                have h1 : idx / 64 = u % 5 + 5 * y := by dsimp only [idx]; omega
                                have h2 : idx % 64 = u / 5 := by dsimp only [idx]; omega
                                have h3 : i0 / 64 = (i0 / 64) % 5 + 5 * y0 := by dsimp only [y0]; omega
                                have h4 : u = 5 * (u / 5) + u % 5 := by omega
                                rw [heq] at h1 h2
                                have hy_eq : y = y0 := by omega
                                have hu_eq : u = u0 := by dsimp only [u0]; omega
                                rcases hne' with hne1 | hne2
                                · exact hne1 hu_eq
                                · exact hne2 hy_eq
                              have hc := ha0_char idx (by omega)
                              by_cases hiv : 128 ≤ idx ∧ idx < 384
                              · rw [hc.1 hiv]; intro hEq; apply hidx_ne
                                have hsub : idx - 128 = j0 := Nat.add_left_cancel hEq
                                dsimp only [i0]; omega
                              · rcases hc.2 (by omega) with hlt' | hge'
                                · intro hEq
                                  exact absurd (hEq ▸ hlt') (Nat.not_lt.mpr (Nat.le_add_right _ _))
                                · intro hEq
                                  have hlt_hi : lo + j0 < hi := by
                                    change (s1.producer.size + 128) + j0 < s1.producer.size + 384
                                    exact Nat.add_lt_add_left (by omega : 128 + j0 < 384) s1.producer.size |> fun h' => by rwa [Nat.add_assoc]
                                  exact absurd (hEq ▸ hge') (Nat.not_le.mpr hlt_hi)
                            have hY : ∀ (ry y : ℕ) {sc sd : St} {u'}, y + ry = 5 → sc.logWidth = 4 →
                                (lo + j0 ≠ NONE → u = u0 → y ≤ y0 → ∀ p, sc.cell.getD p NONE ≠ lo + j0) →
                                (lo + j0 ≠ NONE → u = u0 → y0 < y → ∃ p0, ∀ p, sc.cell.getD p NONE = lo + j0 → p = p0) →
                                (lo + j0 ≠ NONE → u < u0 → ∀ p, sc.cell.getD p NONE ≠ lo + j0) →
                                (lo + j0 ≠ NONE → u0 < u → ∃ p0, ∀ p, sc.cell.getD p NONE = lo + j0 → p = p0) →
                                (forIn (m := BM) (List.range' y ry 1) () fun y' _ => do
                                  Builder.place rw (6 * (u % 2) + y') (pa0.1.getD (64 * (u % 5 + 5 * y') + u / 5) 0)
                                  pure (ForInStep.yield ())).run sc = .ok (u', sd) →
                                sd.producer.size = sc.producer.size ∧ sd.logWidth = 4 ∧
                                sd.rowRegion = sc.rowRegion ∧ sd.regions = sc.regions ∧ sd.packZero = sc.packZero ∧
                                (lo + j0 ≠ NONE → (u + 1 ≤ u0 → ∀ p, sd.cell.getD p NONE ≠ lo + j0) ∧
                                (u0 < u + 1 → ∃ p0, ∀ p, sd.cell.getD p NONE = lo + j0 → p = p0)) := by
                              intro ry; induction ry with
                              | zero =>
                                intro y sc sd u' hy5 hlogC _ hygt hult hugt h'
                                have hye : y = 5 := by omega
                                subst hye; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'
                                rcases h' with ⟨_, rfl⟩
                                refine ⟨rfl, hlogC, rfl, rfl, rfl, fun hneJ => ⟨fun hle => hult hneJ (by omega), fun hgt => ?_⟩⟩
                                by_cases heq : u = u0
                                · exact hygt hneJ heq (by dsimp only [y0, i0]; omega)
                                · exact hugt hneJ (by omega)
                              | succ ry ihy =>
                                intro y sc sd u' hy5 hlogC hyle hygt hult hugt h'
                                rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                                cases hpl : (Builder.place rw (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)).run sc with
                                | error _ => rw [hpl] at h'; cases h'
                                | ok ppl =>
                                  rw [hpl] at h'; simp only [bm_run_pure] at h'
                                  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hPlEq hpl
                                  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ihy (y + 1) (by omega) (m2.trans hlogC)
                                    (fun hneJ huq hle p hp => by
                                      by_cases hchg : ppl.2.cell.getD p NONE = sc.cell.getD p NONE
                                      · exact hyle hneJ huq (by omega) p (hchg ▸ hp)
                                      · exact hValNe y (by omega) (Or.inr (by omega)) ((m6 p hchg).2.symm.trans hp))
                                    (fun hneJ huq hgt => by
                                      by_cases hyq : y = y0
                                      · refine ⟨rw * 2 ^ sc.logWidth + (6 * (u % 2) + y), fun p hp => ?_⟩
                                        by_cases hchg : ppl.2.cell.getD p NONE = sc.cell.getD p NONE
                                        · exact absurd (hchg ▸ hp) (hyle hneJ huq (by omega) p)
                                        · exact (m6 p hchg).1
                                      · obtain ⟨p0, hp0⟩ := hygt hneJ huq (by omega)
                                        refine ⟨p0, fun p hp => ?_⟩
                                        by_cases hchg : ppl.2.cell.getD p NONE = sc.cell.getD p NONE
                                        · exact hp0 p (hchg ▸ hp)
                                        · exact absurd ((m6 p hchg).2.symm.trans hp) (hValNe y (by omega) (Or.inr hyq)))
                                    (fun hneJ hlt' p hp => by
                                      by_cases hchg : ppl.2.cell.getD p NONE = sc.cell.getD p NONE
                                      · exact hult hneJ hlt' p (hchg ▸ hp)
                                      · exact hValNe y (by omega) (Or.inl (by omega)) ((m6 p hchg).2.symm.trans hp))
                                    (fun hneJ hgt' => by
                                      obtain ⟨p0, hp0⟩ := hugt hneJ hgt'
                                      refine ⟨p0, fun p hp => ?_⟩
                                      by_cases hchg : ppl.2.cell.getD p NONE = sc.cell.getD p NONE
                                      · exact hp0 p (hchg ▸ hp)
                                      · exact absurd ((m6 p hchg).2.symm.trans hp) (hValNe y (by omega) (Or.inl (by omega)))) h'
                                  exact ⟨r1.trans m1, r2, r3.trans m3, r4.trans m4, r5.trans m5, r6⟩
                            have hrg5 : List.range' ([0:5] : Std.Legacy.Range).start ([0:5] : Std.Legacy.Range).size ([0:5] : Std.Legacy.Range).step = List.range' 0 5 1 := by
                              apply congrArg (fun n => List.range' 0 n 1); decide
                            rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg5] at hpy
                            exact hY 5 0 rfl hRw.2.1
                              (fun hneJ huq _ p => by rw [hRw.2.2.2.2.2.2]; exact (hu0 hneJ).1 (by omega) p) (fun _ _ h' => by omega)
                              (fun hneJ hlt' p => by rw [hRw.2.2.2.2.2.2]; exact (hu0 hneJ).1 (by omega) p)
                              (fun hneJ hgt' => by obtain ⟨p0, hp0⟩ := (hu0 hneJ).2 hgt'; exact ⟨p0, fun p hp => hp0 p ((hRw.2.2.2.2.2.2 p).symm.trans hp)⟩) hpy
                          cases hpd : (Builder.produce rw (6 * (u % 2) + 5)).run ppy.2 with
                          | error _ => rw [hpd] at hr'; cases hr'
                          | ok ppd =>
                            rw [hpd] at hr'; simp only [bm_run_pure, Except.ok.injEq] at hr'; rw [← hr']
                            obtain ⟨hv_pd, hpd_eq⟩ := produce_meta hpd
                            rw [hpd_eq]
                            refine ⟨by dsimp only; simp only [Array.size_push, hPy.1, hRw.1]; omega,
                              hPy.2.1, by rw [hPy.2.2.1]; exact hRw.2.2.1,
                              fun i hi' => by rw [hPy.2.2.1]; exact hRw.2.2.2.1 i hi',
                              hPy.2.2.2.1.trans hRw.2.2.2.2.1, hPy.2.2.2.2.1.trans hRw.2.2.2.2.2.1,
                              hPy.2.2.2.2.2, ppd.1, rw, by rw [hv_pd, hPy.1, hRw.1]; omega, rfl⟩
                      by_cases hev : (u % 2 == 0) = true
                      · simp only [hev, ↓reduceIte] at hstep
                        rw [bm_run_bind, bm_run_get] at hstep; dsimp only at hstep; rw [bm_run_bind] at hstep
                        cases h1 : (Builder.row sa.kprep).run sa with
                        | error _ => rw [h1] at hstep; cases hstep
                        | ok p1 =>
                          rw [h1] at hstep; dsimp only at hstep
                          rw [bm_run_bind] at hstep; simp only [Builder.poolPush, bm_run_modify] at hstep
                          rw [bm_run_bind] at hstep; simp only [bm_run_modify] at hstep
                          rw [bm_run_bind, bm_run_pure] at hstep; dsimp only at hstep
                          have hRow : ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).producer.size = sa.producer.size ∧
                              ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).logWidth = 4 ∧
                              sa.rowRegion.size ≤ ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).rowRegion.size ∧
                              (∀ i < sa.rowRegion.size, ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).rowRegion.getD i 0 = sa.rowRegion.getD i 0) ∧
                              ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).regions = sa.regions ∧
                              ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).packZero = sa.packZero ∧
                              (∀ p, ({ p1.2 with pool := (p1.2.pool.push (p1.1, 12)).push (p1.1, 14) } : St).cell.getD p NONE = sa.cell.getD p NONE) := by
                            rcases p1 with ⟨rw1, s1r⟩
                            simp [Builder.row, Builder.width] at h1; rcases h1 with ⟨rfl, rfl⟩
                            exact ⟨rfl, hlogA, by simp, fun i hi' => array_getD_push_lt _ _ _ _ hi', rfl, rfl, fun p => cell_append_replicate_none sa.cell (2 ^ sa.logWidth) p⟩
                          exact hAfterRw0 p1.1 hRow hstep
                      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hstep
                        rw [bm_run_bind, bm_run_pure] at hstep
                        exact hAfterRw0 acc.2 ⟨rfl, hlogA, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩ hstep
                    rcases hStep with ⟨e1, e2, e3, e4, e5, e6, e7, v, rw', hv_hi, hyeq⟩
                    rw [hyeq] at hr
                    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := ih (u + 1) (acc.1.set! (64 * (u % 5) + u / 5) v, rw')
                      (by omega) (by simp [hs]) e2 (Nat.le_trans hhiA e1)
                      (fun u' hu' => by
                        by_cases heq : u' = u
                        · subst heq; rw [array_getD_set!_eq _ _ _ _ (by omega)]; exact hv_hi
                        · have hne' : 64 * (u' % 5) + u' / 5 ≠ 64 * (u % 5) + u / 5 := by omega
                          rw [array_getD_set!_ne _ _ _ _ _ hne']; exact hacc u' (by omega))
                      e7 hr
                    exact ⟨Nat.le_trans e1 f1, f2, Nat.le_trans e3 f3,
                      fun i hi' => (f4 i (Nat.lt_of_lt_of_le hi' e3)).trans (e4 i hi'),
                      f5.trans e5, f6.trans e6, f7, f8⟩
              have hrg320 : List.range' ([0:320] : Std.Legacy.Range).start ([0:320] : Std.Legacy.Range).size ([0:320] : Std.Legacy.Range).step = List.range' 0 320 1 := by
                apply congrArg (fun n => List.range' 0 n 1); decide
              rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg320] at hc0
              have h0 := hAuxC 0 (by decide) 320 0 (Array.replicate 320 0, 0) rfl (by simp) hlog_a0 hhi_a0 (fun _ hu => by omega)
                (fun hne0 => ⟨fun _ p hp => by rw [hce_a0] at hp; have := hCellLt p (hp ▸ hne0); dsimp only [lo] at hp; omega, fun h' => by omega⟩) hc0
              refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1.trans hpz_a0, h0.2.2.2.2.2.2.1, fun j hj hneJ => ?_⟩
              exact (hAuxC j hj 320 0 (Array.replicate 320 0, 0) rfl (by simp) hlog_a0 hhi_a0 (fun _ hu => by omega)
                (fun hneJ' => ⟨fun _ p hp => by rw [hce_a0] at hp; have := hCellLt p (hp ▸ hneJ'); dsimp only [lo] at hp; omega, fun h' => by omega⟩) hc0).2.2.2.2.2.2.2 hneJ
            rcases hc0_sp with ⟨hpr_c0, hlog_c0, hrr_le_c0, hrr_eq_c0, hreg_c0, hpz_c0, hc0_hi, hc0_uniq⟩
            -- `dMix pc0.1.1`: `SafePost lo hi`!
            cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with
            | error _ => rw [hd0] at hp; cases hp
            | ok pd0 =>
              rw [hd0] at hp; dsimp only at hp
              obtain ⟨hsp_d0, _, hd0_hi⟩ := safePost_dMix (lo := lo) (hi := hi) (Nat.le_trans hhi_a0 hpr_c0)
                (fun u hu => outside_of_ge (hc0_hi u hu)) hd0
              -- Unpack round 0 + rounds 1..23!
              cases hJ : (forIn (m := BM) [0:24] (pa0.1, #[pa0.1], pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], #[]) _).run pd0.2 with
              | error _ => rw [hJ] at hp; cases hp
              | ok pJ =>
                rw [hJ] at hp; simp only [bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hp
                rcases hp with ⟨rfl, rfl⟩
                have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by
                  apply congrArg (fun n => List.range' 0 n 1); decide
                rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg24, List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hJ
                -- Step 1 of round 0: places `a0` at `(rw, xp)` (`xp < 5`, non-`.forward`!) and `d0` (`≥ hi`)!
                cases hPl0 : (forIn (m := BM) [0:25] () _).run pd0.2 with
                | error _ => rw [hPl0] at hJ; cases hJ
                | ok pPl0 =>
                  rw [hPl0] at hJ; dsimp only at hJ
                  have hreg_pd0 : ∀ i < s1.regions.size, pd0.2.regions.getD i default = s1.regions.getD i default := fun i hi' => by
                    rw [hsp_d0.regEq i (by rw [hreg_c0]; exact Nat.lt_of_lt_of_le hi' (safePost_trans hsp_r hsp_a0).regLe),
                        hreg_c0, (safePost_trans hsp_r hsp_a0).regEq i hi']
                  have hPl0_sp : pd0.2.producer.size ≤ pPl0.2.producer.size ∧ pPl0.2.logWidth = 4 ∧
                      pPl0.2.rowRegion = pd0.2.rowRegion ∧ pPl0.2.regions = pd0.2.regions ∧ pPl0.2.packZero = pd0.2.packZero ∧
                      (∀ j < 256, lo + j ≠ NONE → ∃ p0, ∀ p < pPl0.2.rowRegion.size * 16,
                        pPl0.2.cell.getD p 0 = lo + j → pPl0.2.formulaAtRaw p = .forward → p = p0) := by
                    -- Every `place` in `hPl0` either writes at a non-`.forward` role (`xp < 5` on `k0`/`k1`) or writes `d0 ≥ hi`!
                    have hRowOf : ∀ yp < 5, ∀ z < 64,
                        let rw := if yp == 0 then (prds.1.getD 0 default).1.getD z 0 else ((prds.1.getD 0 default).2.getD (yp - 1) #[]).getD z 0
                        rw < pd0.2.rowRegion.size ∧ (pd0.2.rowRegion.getD rw 0 = s1.k0 ∨ pd0.2.rowRegion.getD rw 0 = s1.k1) := by
                      intro yp hyp z hz
                      by_cases hy0 : yp = 0
                      · subst hy0; simp only [beq_self_eq_true, ↓reduceIte]
                        obtain ⟨x1, x2⟩ := hk0_reg z hz
                        have x1' : (prds.1.getD 0 default).1.getD z 0 < pa0.2.rowRegion.size := Nat.lt_of_lt_of_le x1 hsp_a0.rrLe
                        have x1'' : (prds.1.getD 0 default).1.getD z 0 < pc0.2.rowRegion.size := Nat.lt_of_lt_of_le x1' hrr_le_c0
                        exact ⟨Nat.lt_of_lt_of_le x1'' hsp_d0.rrLe, Or.inl ((hsp_d0.rrEq _ x1'').trans ((hrr_eq_c0 _ x1').trans ((hsp_a0.rrEq _ x1).trans x2)))⟩
                      · have hy0' : (yp == 0) = false := beq_false_of_ne hy0
                        simp only [hy0', Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨_, h2⟩ := hk1_reg (yp - 1) (by omega)
                        obtain ⟨x1, x2⟩ := h2 z hz
                        have x1' : ((prds.1.getD 0 default).2.getD (yp - 1) #[]).getD z 0 < pa0.2.rowRegion.size := Nat.lt_of_lt_of_le x1 hsp_a0.rrLe
                        have x1'' : ((prds.1.getD 0 default).2.getD (yp - 1) #[]).getD z 0 < pc0.2.rowRegion.size := Nat.lt_of_lt_of_le x1' hrr_le_c0
                        exact ⟨Nat.lt_of_lt_of_le x1'' hsp_d0.rrLe, Or.inr ((hsp_d0.rrEq _ x1'').trans ((hrr_eq_c0 _ x1').trans ((hsp_a0.rrEq _ x1).trans x2)))⟩
                    have hPlStep : ∀ {rw role val : ℕ} {sc sd : St} {u'}, (Builder.place rw role val).run sc = .ok (u', sd) →
                        sd.producer.size = sc.producer.size ∧ sd.logWidth = sc.logWidth ∧
                        sd.rowRegion = sc.rowRegion ∧ sd.regions = sc.regions ∧ sd.packZero = sc.packZero ∧
                        ∀ p, sd.cell.getD p NONE ≠ sc.cell.getD p NONE → p = rw * 2 ^ sc.logWidth + role ∧ sd.cell.getD p NONE = val := by
                      intro rw role val sc sd u' hpl
                      obtain ⟨rfl, _⟩ := place_meta hpl
                      refine ⟨rfl, rfl, rfl, rfl, rfl, fun p hne => ?_⟩
                      dsimp only at hne ⊢
                      by_cases hpeq : p = rw * 2 ^ sc.logWidth + role
                      · rw [hpeq] at hne ⊢
                        by_cases hlt' : rw * 2 ^ sc.logWidth + role < sc.cell.size
                        · exact ⟨rfl, array_getD_set!_eq _ _ _ _ hlt'⟩
                        · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hne
                          simp [hlt', Array.getD_eq_getD_getElem?] at hne
                      · rw [array_getD_set!_ne _ _ _ _ _ hpeq] at hne; exact absurd rfl hne
                    -- Induction over `for l in [0:25]` preserving `cell[p] = lo + j → formulaAtRaw p = .forward → p = p0`
                    have hInit : ∀ j < 256, lo + j ≠ NONE → ∃ p0, ∀ p, pd0.2.cell.getD p NONE = lo + j → p = p0 := fun j hj hneJ => by
                      obtain ⟨p0, hp0⟩ := hc0_uniq j hj hneJ
                      refine ⟨p0, fun p hp => hp0 p ?_⟩
                      by_contra hne'
                      rcases hsp_d0.cellOut p (fun h => hne' (h.symm.trans hp)) with h1' | h2' <;> omega
                    have hLoopL : ∀ (xs : List ℕ) {sc sd : St} {u'},
                        (∀ l ∈ xs, l < 25) → sc.logWidth = 4 → sc.rowRegion = pd0.2.rowRegion → sc.regions = pd0.2.regions →
                        (∀ p, sc.formulaAtRaw p = .forward → sc.cell.getD p NONE ≠ pd0.2.cell.getD p NONE → Outside lo hi (sc.cell.getD p NONE)) →
                        (forIn (m := BM) xs () fun l _ => do
                          let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
                          if yp < 1 + (prds.1.getD 0 default).2.size then
                            for z in [0:64] do
                              let rw := if yp == 0 then (prds.1.getD 0 default).1.getD ((z + rho l) % 64) 0
                                else ((prds.1.getD 0 default).2.getD (yp - 1) #[]).getD ((z + rho l) % 64) 0
                              Builder.place rw xp (pa0.1.getD (64 * l + z) 0)
                              Builder.place rw (5 + xp) (pd0.1.getD (64 * (l % 5) + z) 0)
                          pure (ForInStep.yield ())).run sc = .ok (u', sd) →
                        sd.producer.size = sc.producer.size ∧ sd.logWidth = 4 ∧
                        sd.rowRegion = pd0.2.rowRegion ∧ sd.regions = pd0.2.regions ∧ sd.packZero = sc.packZero ∧
                        (∀ p, sd.formulaAtRaw p = .forward → sd.cell.getD p NONE ≠ pd0.2.cell.getD p NONE → Outside lo hi (sd.cell.getD p NONE)) := by
                      intro xs; induction xs with
                      | nil =>
                        intro sc sd u' _ hlogC hrrC hregC hfwdC hr
                        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩
                        exact ⟨rfl, hlogC, hrrC, hregC, rfl, hfwdC⟩
                      | cons l xs ihl =>
                        intro sc sd u' hxs hlogC hrrC hregC hfwdC hr
                        rw [List.forIn_cons, bm_run_bind] at hr
                        dsimp only at hr
                        by_cases hyp : Builder.PI l / 5 < 1 + (prds.1.getD 0 default).2.size
                        · simp only [hyp, ↓reduceIte, bm_run_bind] at hr
                          cases hin : (forIn (m := BM) [0:64] () _).run sc with
                          | error _ => rw [hin] at hr; cases hr
                          | ok pin =>
                            rw [hin] at hr; simp only [bm_run_pure] at hr
                            have hyp5 : Builder.PI l / 5 < 5 := by omega
                            have hIn : ∀ (zs : List ℕ) {se sf : St} {u''}, (∀ z ∈ zs, z < 64) →
                                se.logWidth = 4 → se.rowRegion = pd0.2.rowRegion → se.regions = pd0.2.regions →
                                (∀ p, se.formulaAtRaw p = .forward → se.cell.getD p NONE ≠ pd0.2.cell.getD p NONE → Outside lo hi (se.cell.getD p NONE)) →
                                (forIn (m := BM) zs () fun z _ => do
                                  let rw := if Builder.PI l / 5 == 0 then (prds.1.getD 0 default).1.getD ((z + rho l) % 64) 0
                                    else ((prds.1.getD 0 default).2.getD (Builder.PI l / 5 - 1) #[]).getD ((z + rho l) % 64) 0
                                  Builder.place rw (Builder.PI l % 5) (pa0.1.getD (64 * l + z) 0)
                                  Builder.place rw (5 + Builder.PI l % 5) (pd0.1.getD (64 * (l % 5) + z) 0)
                                  pure (ForInStep.yield ())).run se = .ok (u'', sf) →
                                sf.producer.size = se.producer.size ∧ sf.logWidth = 4 ∧
                                sf.rowRegion = pd0.2.rowRegion ∧ sf.regions = pd0.2.regions ∧ sf.packZero = se.packZero ∧
                                (∀ p, sf.formulaAtRaw p = .forward → sf.cell.getD p NONE ≠ pd0.2.cell.getD p NONE → Outside lo hi (sf.cell.getD p NONE)) := by
                              intro zs; induction zs with
                              | nil =>
                                intro se sf u'' _ hlE hrrE hregE hfwdE h'
                                simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩
                                exact ⟨rfl, hlE, hrrE, hregE, rfl, hfwdE⟩
                              | cons z zs ihz =>
                                intro se sf u'' hzs hlE hrrE hregE hfwdE h'
                                rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                                set rw0 := if Builder.PI l / 5 == 0 then (prds.1.getD 0 default).1.getD ((z + rho l) % 64) 0
                                  else ((prds.1.getD 0 default).2.getD (Builder.PI l / 5 - 1) #[]).getD ((z + rho l) % 64) 0
                                cases h1 : (Builder.place rw0 (Builder.PI l % 5) _).run se with
                                | error _ => rw [h1] at h'; cases h'
                                | ok p1 =>
                                  rw [h1] at h'; dsimp only at h'; rw [bm_run_bind] at h'
                                  cases h2 : (Builder.place rw0 (5 + Builder.PI l % 5) _).run p1.2 with
                                  | error _ => rw [h2] at h'; cases h'
                                  | ok p2 =>
                                    rw [h2] at h'; simp only [bm_run_pure] at h'
                                    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hPlStep h1
                                    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hPlStep h2
                                    have hfwd2 : ∀ p, p2.2.formulaAtRaw p = .forward → p2.2.cell.getD p NONE ≠ pd0.2.cell.getD p NONE → Outside lo hi (p2.2.cell.getD p NONE) := by
                                      intro p hfp hne'
                                      by_cases hc2 : p2.2.cell.getD p NONE = p1.2.cell.getD p NONE
                                      · rw [hc2]
                                        by_cases hc1 : p1.2.cell.getD p NONE = se.cell.getD p NONE
                                        · rw [hc1]; exact hfwdE p (by simpa only [St.formulaAtRaw, b2, a2, b3, a3, b4, a4] using hfp) (hc1 ▸ hc2 ▸ hne')
                                        · exfalso
                                          have hpeq := (a6 p hc1).1
                                          have hw16 : 2 ^ se.logWidth = 16 := by rw [hlE]; decide
                                          have hxp5 : Builder.PI l % 5 < 5 := Nat.mod_lt _ (by decide)
                                          rw [St.formulaAtRaw, b2, a2, hw16, b3, a3, hrrE, b4, a4, hregE, hpeq, hw16] at hfp
                                          have hdiv : (rw0 * 16 + Builder.PI l % 5) / 16 = rw0 := by omega
                                          have hmod : (rw0 * 16 + Builder.PI l % 5) % 16 = Builder.PI l % 5 := by omega
                                          rw [hdiv, hmod] at hfp
                                          rcases (hRowOf (Builder.PI l / 5) hyp5 ((z + rho l) % 64) (Nat.mod_lt _ (by decide))).2 with hk0' | hk1'
                                          · rw [hk0', hreg_pd0 s1.k0 hI.k0Ok.1, hI.k0Ok.2] at hfp
                                            exact (k0_k1_low5_ne_fwd hxp5).1 hfp
                                          · rw [hk1', hreg_pd0 s1.k1 hI.k1Ok.1, hI.k1Ok.2] at hfp
                                            exact (k0_k1_low5_ne_fwd hxp5).2 hfp
                                      · rw [(b6 p hc2).2]; exact outside_of_ge (hd0_hi _ (by have := hzs z List.mem_cons_self; omega))
                                    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ihz (fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz')) (b2.trans (a2.trans hlE)) (b3.trans (a3.trans hrrE)) (b4.trans (a4.trans hregE)) hfwd2 h'
                                    exact ⟨c1.trans (b1.trans a1), c2, c3, c4, c5.trans (b5.trans a5), c6⟩
                            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin
                            obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hIn _ (fun z hz => by rw [List.mem_range'] at hz; rcases hz with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk) hlogC hrrC hregC hfwdC hin
                            obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ihl (fun l' hl' => hxs l' (List.mem_cons_of_mem _ hl')) d2 d3 d4 d6 hr
                            exact ⟨e1.trans d1, e2, e3, e4, e5.trans d5, e6⟩
                        · simp only [hyp, ↓reduceIte, bm_run_pure] at hr
                          exact ihl (fun l' hl' => hxs l' (List.mem_cons_of_mem _ hl')) hlogC hrrC hregC hfwdC hr
                    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hPl0
                    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hLoopL _ (fun l hl => by rw [List.mem_range'] at hl; rcases hl with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk)
                      (hsp_d0.logEq.trans hlog_c0) rfl rfl (fun _ _ hne' => absurd rfl hne') hPl0
                    refine ⟨by omega, f2, f3, f4, f5, fun j hj hneJ => ?_⟩
                    obtain ⟨p0, hp0⟩ := hInit j hj hneJ
                    refine ⟨p0, fun p hp hcel hfm => ?_⟩
                    have hcelN : pPl0.2.cell.getD p NONE = lo + j := by
                      by_cases hlt' : p < pPl0.2.cell.size
                      · simp only [Array.getD, hlt', ↓reduceDIte] at hcel ⊢; exact hcel
                      · simp only [Array.getD, hlt', ↓reduceDIte] at hcel; dsimp only [lo] at hcel; omega
                    have hsame : pPl0.2.cell.getD p NONE = pd0.2.cell.getD p NONE := by
                      by_contra hne'
                      rcases f6 p hfm hne' with hlt' | hge'
                      · rw [hcelN] at hlt'; omega
                      · rw [hcelN] at hge'; dsimp only [lo, hi] at hge'; omega
                    exact hp0 p (hsame.symm.trans hcelN)
                  rcases hPl0_sp with ⟨hpr_pl0, hlog_pl0, hrr_pl0, hreg_pl0, hpz_pl0, huniq_pl0⟩
                  -- Steps 2-4 of round 0 + rounds 1..23 are ALL `SafePost lo hi`!
                  cases hTail0 : (do
                      let rc := keccakRC.getD 0 0
                      let (k0, k1) := prds.1.getD 0 default
                      let planesJ := 1 + k1.size
                      let mut out : Array Val := Array.replicate 1600 NONE
                      let mut p : Array Val := Array.replicate 320 NONE
                      for z in [0:64] do
                        let rw := k0.getD z 0
                        if rc >>> z.toUInt64 &&& 1 == 1 then
                          Builder.setKappa rw 0 1
                          Builder.setKappa rw 5 1
                        for x in [0:5] do
                          out := out.set! (64 * x + z) (← Builder.produce rw x)
                          if planesJ > 1 then
                            p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                      let mut planes : Array (Array Val) := #[p]
                      for yp in [1:planesJ] do
                        for z in [0:64] do
                          let rw := (k1.getD (yp - 1) #[]).getD z 0
                          for x in [0:5] do
                            Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                          for x in [0:5] do
                            out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                            p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                        planes := planes.push p
                      let trP := (#[] : Array (Array (Array Val))).push planes
                      let a := out
                      let trA := #[pa0.1].push a
                      if 0 < 23 then
                        let c := p
                        let trC := #[pc0.1.1].push c
                        let d ← Builder.dMix c
                        let trD := #[pd0.1].push d
                        pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                      else
                        pure (ForInStep.yield (a, trA, pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], trP))).run pPl0.2 with
                  | error _ => rw [hTail0] at hJ; cases hJ
                  | ok pTail0 =>
                    rcases pTail0 with ⟨st0Step, sTail0⟩
                    rw [hTail0] at hJ; dsimp only at hJ
                    have hhi_pl0 : hi ≤ pPl0.2.producer.size := Nat.le_trans hhi_a0 (Nat.le_trans hpr_c0 (Nat.le_trans hsp_d0.prodLe hpr_pl0))
                    obtain ⟨hsp_t0, ht0_res⟩ := safePost_permute_round_tail (lo := lo) (hi := hi) (j := 0) (rounds := prds.1)
                      hhi_pl0 (hpl_le 0 (by decide)) (hpl_5 0) hTail0
                    cases st0Step with
                    | done _ => exact ht0_res.elim
                    | yield st1 =>
                      obtain ⟨ha1_hi, hd1_hi⟩ := ht0_res.2.2.2 (by decide)
                      -- Rounds 1..23: `SafePost lo hi`!
                      have hJ1 : SafePost lo hi sTail0 { pJ.2 with keccaks := pJ.2.keccaks.push ⟨pJ.1.2.1, pJ.1.2.2.2.1, pJ.1.2.2.2.2.2.1, pJ.1.2.2.2.2.2.2, (4 + 4) / 5⟩ } ∧
                          pJ.1.1.size = 1600 ∧ ∀ i < 1600, pJ.1.1.getD i NONE ≠ NONE → hi ≤ pJ.1.1.getD i NONE := by
                        have hAuxJ : ∀ (rem j : ℕ) (st0 : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))
                            {sa sb : St} {res : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val))},
                            j + rem = 24 → hi ≤ sa.producer.size →
                            (∀ i < 1600, Outside lo hi (st0.1.getD i 0)) →
                            (∀ u < 320, Outside lo hi (st0.2.2.2.2.1.getD u 0)) →
                            (j = 24 → st0.1.size = 1600 ∧ ∀ i < 1600, st0.1.getD i NONE ≠ NONE → hi ≤ st0.1.getD i NONE) →
                            (forIn (m := BM) (List.range' j rem 1) st0 fun j' st => do
                              let rc := keccakRC.getD j' 0
                              let (k0, k1) := prds.1.getD j' default
                              let planesJ := 1 + k1.size
                              let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
                              for l in [0:25] do
                                let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
                                if yp < planesJ then
                                  for z in [0:64] do
                                    let rw := rowOf yp ((z + rho l) % 64)
                                    Builder.place rw xp (st.1.getD (64 * l + z) 0)
                                    Builder.place rw (5 + xp) (st.2.2.2.2.1.getD (64 * (l % 5) + z) 0)
                              let mut out : Array Val := Array.replicate 1600 NONE
                              let mut p : Array Val := Array.replicate 320 NONE
                              for z in [0:64] do
                                let rw := k0.getD z 0
                                if rc >>> z.toUInt64 &&& 1 == 1 then
                                  Builder.setKappa rw 0 1
                                  Builder.setKappa rw 5 1
                                for x in [0:5] do
                                  out := out.set! (64 * x + z) (← Builder.produce rw x)
                                  if planesJ > 1 then
                                    p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                              let mut planes : Array (Array Val) := #[p]
                              for yp in [1:planesJ] do
                                for z in [0:64] do
                                  let rw := (k1.getD (yp - 1) #[]).getD z 0
                                  for x in [0:5] do
                                    Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                                  for x in [0:5] do
                                    out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                                    p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                                planes := planes.push p
                              let trP := st.2.2.2.2.2.2.push planes
                              let a := out
                              let trA := st.2.1.push a
                              if j' < 23 then
                                let c := p
                                let trC := st.2.2.2.1.push c
                                let d ← Builder.dMix c
                                let trD := st.2.2.2.2.2.1.push d
                                pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                              else
                                pure (ForInStep.yield (a, trA, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, trP))).run sa = .ok (res, sb) →
                            SafePost lo hi sa sb ∧ res.1.size = 1600 ∧ ∀ i < 1600, res.1.getD i NONE ≠ NONE → hi ≤ res.1.getD i NONE := by
                          intro rem; induction rem with
                          | zero =>
                            intro j st0 sa sb res hj _ _ _ hend hr
                            have hjeq : j = 24 := by omega
                            subst hjeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                            rcases hr with ⟨rfl, rfl⟩; obtain ⟨h1, h2⟩ := hend rfl; exact ⟨safePost_refl _ _ _, h1, h2⟩
                          | succ rem ih =>
                            intro j st0 sa sb res hj hhiA haA hdA _ hr
                            rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at hr
                            cases hPl : (forIn (m := BM) [0:25] () _).run sa with
                            | error _ => rw [hPl] at hr; cases hr
                            | ok pPl =>
                              rw [hPl] at hr; dsimp only at hr
                              have hsp1 : SafePost lo hi sa pPl.2 := by
                                rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hPl
                                exact (safePost_forIn_list (lo := lo) (hi := hi) _ () _ (fun _ _ => True) (fun l hl _ sc sd _ _ h' => by
                                  have hl25 : l < 25 := by rw [List.mem_range'] at hl; rcases hl with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                                  dsimp only at h'
                                  by_cases hyp : Builder.PI l / 5 < 1 + (prds.1.getD j default).2.size
                                  · simp only [hyp, ↓reduceIte, bm_run_bind] at h'
                                    cases hin : (forIn (m := BM) [0:64] () _).run sc with
                                    | error _ => rw [hin] at h'; cases h'
                                    | ok pin =>
                                      rw [hin] at h'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩
                                      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hin
                                      exact safePost_forIn_list (lo := lo) (hi := hi) _ () _ (fun _ _ => True) (fun z hz _ se sf _ _ h'' => by
                                        have hz64 : z < 64 := by rw [List.mem_range'] at hz; rcases hz with ⟨k, hk, rfl⟩; simp at hk ⊢; exact hk
                                        rw [bm_run_bind] at h''; cases h1 : (Builder.place _ _ _).run se with
                                        | error _ => rw [h1] at h''; cases h''
                                        | ok p1 =>
                                          rw [h1] at h''; dsimp only at h''; rw [bm_run_bind] at h''
                                          cases h2 : (Builder.place _ _ _).run p1.2 with
                                          | error _ => rw [h2] at h''; cases h''
                                          | ok p2 =>
                                            rw [h2] at h''; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨rfl, rfl⟩
                                            exact ⟨safePost_trans (safePost_place (haA _ (by omega)) h1) (safePost_place (hdA _ (by omega)) h2), trivial⟩) trivial hin
                                  · simp only [hyp, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl⟩; exact ⟨safePost_refl _ _ _, trivial⟩) trivial hPl).1
                              cases hTail : (do
                                  let rc := keccakRC.getD j 0
                                  let (k0, k1) := prds.1.getD j default
                                  let planesJ := 1 + k1.size
                                  let mut out : Array Val := Array.replicate 1600 NONE
                                  let mut p : Array Val := Array.replicate 320 NONE
                                  for z in [0:64] do
                                    let rw := k0.getD z 0
                                    if rc >>> z.toUInt64 &&& 1 == 1 then
                                      Builder.setKappa rw 0 1
                                      Builder.setKappa rw 5 1
                                    for x in [0:5] do
                                      out := out.set! (64 * x + z) (← Builder.produce rw x)
                                      if planesJ > 1 then
                                        p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                                  let mut planes : Array (Array Val) := #[p]
                                  for yp in [1:planesJ] do
                                    for z in [0:64] do
                                      let rw := (k1.getD (yp - 1) #[]).getD z 0
                                      for x in [0:5] do
                                        Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                                      for x in [0:5] do
                                        out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                                        p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                                    planes := planes.push p
                                  let trP := st0.2.2.2.2.2.2.push planes
                                  let a := out
                                  let trA := st0.2.1.push a
                                  if j < 23 then
                                    let c := p
                                    let trC := st0.2.2.2.1.push c
                                    let d ← Builder.dMix c
                                    let trD := st0.2.2.2.2.2.1.push d
                                    pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                                  else
                                    pure (ForInStep.yield (a, trA, st0.2.2.1, st0.2.2.2.1, st0.2.2.2.2.1, st0.2.2.2.2.2.1, trP))).run pPl.2 with
                              | error _ => rw [hTail] at hr; cases hr
                              | ok pTail =>
                                rcases pTail with ⟨stStep, sTail⟩
                                rw [hTail] at hr; dsimp only at hr
                                obtain ⟨hsp2, hres⟩ := safePost_permute_round_tail (lo := lo) (hi := hi) (j := j) (rounds := prds.1)
                                  (Nat.le_trans hhiA hsp1.prodLe) (hpl_le j (by omega)) (hpl_5 j) hTail
                                cases stStep with
                                | done _ => exact hres.elim
                                | yield st' =>
                                  have hsp12 := safePost_trans hsp1 hsp2
                                  by_cases hj23 : j < 23
                                  · obtain ⟨ha', hd'⟩ := hres.2.2.2 hj23
                                    obtain ⟨hsp_r', hszR, hnnR⟩ := ih (j + 1) st' (by omega) (Nat.le_trans hhiA hsp12.prodLe)
                                      (fun i hi' => outside_of_ge (ha' i hi')) (fun u hu => outside_of_ge (hd' u hu)) (fun h24 => by omega) hr
                                    exact ⟨safePost_trans hsp12 hsp_r', hszR, hnnR⟩
                                  · have hrem0 : rem = 0 := by omega
                                    subst hrem0
                                    simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
                                    rcases hr with ⟨rfl, rfl⟩; exact ⟨hsp12, hres.1, hres.2.1⟩
                        obtain ⟨a1, a2, a3⟩ := hAuxJ 23 1 st1 (by decide) (Nat.le_trans hhi_pl0 hsp_t0.prodLe)
                          (fun i hi' => outside_of_ge (ha1_hi i hi')) (fun u hu => outside_of_ge (hd1_hi u hu)) (fun h' => by omega) hJ
                        exact ⟨safePost_trans a1 (safePost_of_eq rfl rfl rfl rfl rfl rfl), a2, a3⟩
                      -- Combine `SafePost` from `pPl0.2` through `pJ.2` and final `keccak256` modify!
                      set pp2 := { pJ.2 with keccaks := pJ.2.keccaks.push ⟨pJ.1.2.1, pJ.1.2.2.2.1, pJ.1.2.2.2.2.2.1, pJ.1.2.2.2.2.2.2, (4 + 4) / 5⟩ }
                      have hsp_post : SafePost lo hi pPl0.2 { pp2 with permutations := pp2.permutations + 1, planesUnmade := pp2.planesUnmade + (5 - (4 + 4) / 5), sponges := pp2.sponges.push ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pJ.1.1.extract 0 (64 * 4)).extract 0 256, 4, pJ.1.1.extract 0 (64 * 4)⟩ } :=
                        safePost_trans hsp_t0 (safePost_trans hJ1.1 (safePost_of_eq rfl rfl rfl rfl rfl rfl))
                      have hRK_pl0 : RegionsKnown pPl0.2 := by
                        rw [RegionsKnown, hreg_pl0]
                        exact regionsKnown_of_safePost (by rw [RegionsKnown, hreg_c0]; exact hRK_a0) hsp_d0
                      have hpz_pl0' : PackZeroOut lo hi pPl0.2 := by
                        rw [PackZeroOut, hpz_pl0]
                        exact hsp_d0.pzOut (fun z hz => by rw [hpz_c0] at hz; cases hz)
                      -- Need `Inv [] pPl0.2` (`cSize` & `regSize`) for `unique_fwd_of_safePost`!
                      have hInv_pl0 : Inv [] pPl0.2 := by
                        have hlt_pl0 : pPl0.2.producer.size < NONE := Nat.lt_of_le_of_lt hsp_post.prodLe hlt
                        have hlt_d0 : pd0.2.producer.size < NONE := Nat.lt_of_le_of_lt hpr_pl0 hlt_pl0
                        have hlt_c0 : pc0.2.producer.size < NONE := Nat.lt_of_le_of_lt hsp_d0.prodLe hlt_d0
                        have hlt_a0 : pa0.2.producer.size < NONE := Nat.lt_of_le_of_lt hpr_c0 hlt_c0
                        have hlt_rds : prds.2.producer.size < NONE := Nat.lt_of_le_of_lt hsp_a0.prodLe hlt_a0
                        have hP_rds : Preserves (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
                            let r ← Builder.roundRows (if j == 23 then (4 + 4) / 5 else 5)
                            pure (ForInStep.yield (rounds.push r))) :=
                          preserves_forIn_range _ _ _ fun _ _ => preserves_bind (roundRows_spec _).1 fun _ => preserves_pure _
                        have hI_rds : Inv [] prds.2 := (hP_rds.sim hI (stRel_nil_refl s1) hrds hlt_rds).choose_spec.2.1
                        have hP_a0 : Preserves (forIn (m := BM) inp1 (#[] : Array Val) fun x a =>
                            match x with
                            | .v v => do let v' ← pure v; pure (ForInStep.yield (a.push v'))
                            | .zero => do let v' ← Builder.fresh 0; pure (ForInStep.yield (a.push v'))
                            | .one => do let v' ← Builder.fresh 1; pure (ForInStep.yield (a.push v'))) :=
                          preserves_forIn_array _ _ _ fun x _ _ => by
                            cases x with
                            | v v => exact preserves_bind (preserves_pure v) fun _ => preserves_pure _
                            | zero => exact preserves_bind (preserves_fresh 0) fun _ => preserves_pure _
                            | one => exact preserves_bind (preserves_fresh 1) fun _ => preserves_pure _
                        have hI_a0 : Inv [] pa0.2 := (hP_a0.sim hI_rds (stRel_nil_refl _) ha0 hlt_a0).choose_spec.2.1
                        have hP_c0 : Preserves (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) fun u st => do
                            let (x, z) := (u % 5, u / 5)
                            let r ← if u % 2 == 0 then do
                                let rw ← Builder.row (← get).kprep
                                Builder.poolPush (rw, 12)
                                Builder.poolPush (rw, 14)
                                pure rw
                              else pure st.2
                            let base := 6 * (u % 2)
                            for y in [0:5] do Builder.place r (base + y) (pa0.1.getD (64 * (x + 5 * y) + z) 0)
                            let v ← Builder.produce r (base + 5)
                            pure (ForInStep.yield (st.1.set! (64 * x + z) v, r))) :=
                          preserves_forIn_range _ _ _ fun u st => by
                            dsimp only
                            have hTail : ∀ r, Preserves (do
                                for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                                let v ← Builder.produce r (6 * (u % 2) + 5)
                                pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) v, r))) := fun r =>
                              preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                              preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
                            by_cases h2 : (u % 2 == 0) = true
                            · simp only [h2, ↓reduceIte]
                              refine preserves_get_bind_at (fun s => do
                                  let rw ← Builder.row s.kprep
                                  Builder.poolPush (rw, 12)
                                  Builder.poolPush (rw, 14)
                                  let r ← pure rw
                                  for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                                  let v ← Builder.produce r (6 * (u % 2) + 5)
                                  pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) v, r)))
                                (fun s1 s2 h => by rw [skel_kprep h])
                                (fun {sa sb a'} h => by
                                  rw [bm_run_bind] at h; cases h1 : (Builder.row sa.kprep).run sa with
                                  | error _ => rw [h1] at h; cases h
                                  | ok p1 =>
                                    rw [h1] at h; dsimp only at h
                                    have hP2 : Preserves (do
                                        Builder.poolPush (p1.1, 12)
                                        Builder.poolPush (p1.1, 14)
                                        let r ← pure p1.1
                                        for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                                        let v ← Builder.produce r (6 * (u % 2) + 5)
                                        pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) v, r))) :=
                                      preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ =>
                                      preserves_bind (preserves_pure p1.1) hTail
                                    obtain ⟨m1, p1', c1', s1', s1eq⟩ := (preserves_row_in _).1 h1
                                    exact ⟨Nat.le_trans m1 (hP2.mono h),
                                      fun v hv => (hP2.prodStable h v (Nat.lt_of_lt_of_le hv m1)).trans (p1' v hv),
                                      fun p hp => (hP2.cellStable h p ((c1' p hp).symm ▸ hp)).trans (c1' p hp),
                                      Nat.le_trans s1' (hP2.spongeStable h).1,
                                      fun i hi => ((hP2.spongeStable h).2 i (Nat.lt_of_lt_of_le hi s1')).trans (s1eq i hi)⟩)
                                (fun {Z sa sb sa' a'} hI' hR' h hlt' => by
                                  rw [bm_run_bind] at h ⊢; cases h1 : (Builder.row sa.kprep).run sa with
                                  | error _ => rw [h1] at h; cases h
                                  | ok p1 =>
                                    rw [h1] at h; dsimp only at h
                                    obtain ⟨s2r, hr2, hIr, hRr⟩ := (preserves_row_in _).2 hI' hR' hI'.kprepOk h1
                                    rw [hr2]; dsimp only
                                    have hP2 : Preserves (do
                                        Builder.poolPush (p1.1, 12)
                                        Builder.poolPush (p1.1, 14)
                                        let r ← pure p1.1
                                        for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa0.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                                        let v ← Builder.produce r (6 * (u % 2) + 5)
                                        pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) v, r))) :=
                                      preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ =>
                                      preserves_bind (preserves_pure p1.1) hTail
                                    exact hP2.sim hIr hRr h hlt')
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              exact preserves_bind (preserves_pure st.2) hTail
                        have hI_c0 : Inv [] pc0.2 := (hP_c0.sim hI_a0 (stRel_nil_refl _) hc0 hlt_c0).choose_spec.2.1
                        have hI_d0 : Inv [] pd0.2 := ((preserves_dMix pc0.1.1).1.sim hI_c0 (stRel_nil_refl _) hd0 hlt_d0).choose_spec.2.1
                        have hP_pl0 : Preserves (forIn (m := BM) [0:25] () fun l _ => do
                            let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
                            if yp < 1 + (prds.1.getD 0 default).2.size then
                              for z in [0:64] do
                                let rw := (fun (plane z : ℕ) => if plane == 0 then (prds.1.getD 0 default).1.getD z 0 else ((prds.1.getD 0 default).2.getD (plane - 1) #[]).getD z 0) yp ((z + rho l) % 64)
                                Builder.place rw xp (pa0.1.getD (64 * l + z) 0)
                                Builder.place rw (5 + xp) (pd0.1.getD (64 * (l % 5) + z) 0)
                            pure (ForInStep.yield ())) :=
                          preserves_forIn_range _ _ _ fun l _ => by
                            dsimp only
                            by_cases hyp : Builder.PI l / 5 < 1 + (prds.1.getD 0 default).2.size
                            · simp only [hyp, ↓reduceIte]
                              exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
                                preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
                            · simp only [hyp, ↓reduceIte]
                              exact preserves_pure _
                        exact (hP_pl0.sim hI_d0 (stRel_nil_refl _) hPl0 hlt_pl0).choose_spec.2.1
                      refine ⟨regionsKnown_of_safePost hRK_pl0 hsp_post, hsp_post.pzOut hpz_pl0', Nat.le_trans hhi_pl0 hsp_post.prodLe, ?_, ?_⟩
                      · intro i hi'
                        have hnot : ¬ (pJ.1.1.extract 0 (64 * 4)).contains NONE := by simpa using hne
                        have hilt : i < pJ.1.1.size := by simp only [Array.size_extract] at hi'; omega
                        have hget : (pJ.1.1.extract 0 (64 * 4)).getD i NONE = pJ.1.1.getD i NONE := by
                          rw [array_getD_eq_getElem _ NONE hi', array_getD_eq_getElem _ NONE hilt, Array.getElem_extract]; simp
                        have hlt1600 : i < 1600 := by rw [← hJ1.2.1]; exact hilt
                        have hneN : pJ.1.1.getD i NONE ≠ NONE := by
                          intro heq; apply hnot; rw [Array.contains_iff_mem]
                          have h1' : (pJ.1.1.extract 0 (64 * 4))[i]'hi' = NONE := by rw [← array_getD_eq_getElem _ NONE hi', hget]; exact heq
                          rw [← h1']; exact Array.getElem_mem hi'
                        rw [hget]; exact hJ1.2.2 i hlt1600 hneN
                      · intro j hj
                        have hne_j : lo + j ≠ NONE := by
                          have : hi ≤ pp2.producer.size := Nat.le_trans hhi_pl0 hsp_post.prodLe
                          dsimp only [lo, hi] at this ⊢; dsimp only at hlt; omega
                        obtain ⟨p0, hp0⟩ := huniq_pl0 j hj hne_j
                        refine ⟨p0, ?_⟩
                        have hw_pl0 : 2 ^ pPl0.2.logWidth = 16 := by rw [hlog_pl0]; decide
                        have hw_end : 2 ^ ({ pp2 with permutations := pp2.permutations + 1, planesUnmade := pp2.planesUnmade + (5 - (4 + 4) / 5), sponges := pp2.sponges.push ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pJ.1.1.extract 0 (64 * 4)).extract 0 256, 4, pJ.1.1.extract 0 (64 * 4)⟩ } : St).logWidth = 16 := by
                          rw [hsp_post.logEq, hlog_pl0]; decide
                        have hlo_pos : 0 < lo := by dsimp only [lo]; omega
                        simpa only [hw_end] using unique_fwd_of_safePost hlo_pos (by omega) (by dsimp only [lo, hi]; omega) hne_j
                          (by rw [hw_pl0]; exact hInv_pl0.cSize) hInv_pl0.regSize hsp_post (by simpa only [hw_pl0] using hp0)

end IvSim

end RecCircuit