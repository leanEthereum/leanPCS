-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimKeccak
import RecCircuit.IvQSort

/-!
# `KLive` invariant, `ProducedMono`, and relational simulation of `RecCircuit.finish`

1. `KLive s`: every raw slot with `kappa[p] ≠ 0` is an expression slot with `produced[p] ≠ NONE` or
   `cell[p] ≠ NONE`, and every `produced[p] ≠ NONE` bijects with `producer[produced[p]] = p`.
2. `ProducedMono s s'`: every newly produced value in `s'` has index `≥ s.producer.size`.
3. `KPreserves m`: proved for all `Builder` primitives, templates, `permute`, `keccak256Lanes`, `keccak256`,
   and `freeElement`.
4. `sim_finish_raw` & `finish_kappa_patch`: relational simulation of `RecCircuit.finish`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

/-! ## `Inv` helpers, `KLive`, and `ProducedMono` -/

theorem Inv.toEmpty {Z : List ℕ} {s : St} (hI : Inv Z s) : Inv [] s :=
  { hI with zProt := fun _ hp => by cases hp }

theorem stRel_nil_refl (s : St) : StRel [] s s :=
  ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => .inr rfl⟩

/-- Every nonzero `κ` slot is an expression slot with either a producer or a placed cell,
and every produced slot points to its value in `producer`. -/
structure KLive (s : St) : Prop where
  kLive : ∀ p < s.kappa.size, s.kappa.getD p 0 ≠ 0 →
    Builder.isExpr (s.formulaAtRaw p) = true ∧ (s.produced.getD p 0 ≠ NONE ∨ s.cell.getD p 0 ≠ NONE)
  prodBi : ∀ p < s.produced.size, s.produced.getD p 0 ≠ NONE →
    s.produced.getD p 0 < s.producer.size ∧ s.producer.getD (s.produced.getD p 0) NONE = p

/-- Every newly produced value in `s'` has index `≥ s.producer.size`. -/
def ProducedMono (s s' : St) : Prop :=
  s.producer.size ≤ s'.producer.size ∧
  ∀ p < s'.produced.size, s'.produced.getD p 0 ≠ NONE →
    (p < s.produced.size ∧ s'.produced.getD p 0 = s.produced.getD p 0) ∨ s.producer.size ≤ s'.produced.getD p 0

theorem producedMono_refl (s : St) : ProducedMono s s :=
  ⟨Nat.le_refl _, fun _ hp _ => .inl ⟨hp, rfl⟩⟩

theorem producedMono_trans {s1 s2 s3 : St} (h1 : ProducedMono s1 s2) (h2 : ProducedMono s2 s3) :
    ProducedMono s1 s3 :=
  ⟨Nat.le_trans h1.1 h2.1, fun p hp hne => by
    rcases h2.2 p hp hne with ⟨hp2, heq⟩ | hge
    · rcases h1.2 p hp2 (heq ▸ hne) with ⟨hp1, heq1⟩ | hge1
      · exact .inl ⟨hp1, heq.trans heq1⟩
      · exact .inr (heq ▸ hge1)
    · exact .inr (Nat.le_trans h1.1 hge)⟩

/-- `KLive` + `ProducedMono` preservation for a `BM` action. -/
structure KPreserves {α : Type} (m : BM α) : Prop where
  klive : ∀ {s s' : St} {a : α}, Inv [] s → KLive s → m.run s = .ok (a, s') → s'.producer.size < NONE → KLive s'
  pmono : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') → ProducedMono s s'

theorem kpres_pure {α : Type} (a : α) : KPreserves (pure a : BM α) where
  klive _ hK h _ := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hK
  pmono h := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact producedMono_refl _

theorem kpres_throw {α : Type} (msg : String) : KPreserves (throw msg : BM α) where
  klive _ _ h _ := by change Except.error msg = Except.ok _ at h; cases h
  pmono h := by change Except.error msg = Except.ok _ at h; cases h

theorem kpres_need (b : Bool) (msg : String) : KPreserves (need b msg) := by
  unfold need; split
  · exact kpres_pure ()
  · exact kpres_throw msg

theorem kpres_bind {α β : Type} {m : BM α} {f : α → BM β}
    (hPm : Preserves m) (hm : KPreserves m) (hf : ∀ a, KPreserves (f a)) :
    KPreserves (m >>= f) where
  klive hI hK h hlt := by
    rw [bm_run_bind] at h
    cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h
      have hlt1 : p.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hf p.1).pmono h).1 hlt
      have hK1 := hm.klive hI hK h1 hlt1
      obtain ⟨_, _, hI1, _⟩ := hPm.sim hI (stRel_nil_refl _) h1 hlt1
      exact (hf p.1).klive hI1 hK1 h hlt
  pmono h := by
    rw [bm_run_bind] at h
    cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p => rw [h1] at h; exact producedMono_trans (hm.pmono h1) ((hf p.1).pmono h)

theorem kpres_get_bind {α : Type} (f : St → BM α) (hf : ∀ s, KPreserves (f s)) :
    KPreserves (get >>= f) where
  klive hI hK h hlt := by rw [bm_run_bind, bm_run_get] at h; exact (hf _).klive hI hK h hlt
  pmono h := by rw [bm_run_bind, bm_run_get] at h; exact (hf _).pmono h

theorem kpres_forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β))
    (hP : ∀ x ∈ xs, ∀ b, Preserves (f x b))
    (hK : ∀ x ∈ xs, ∀ b, KPreserves (f x b)) :
    KPreserves (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    refine ⟨fun _ hk h _ => by rw [List.forIn_nil, bm_run_pure] at h; rcases h with ⟨_, rfl⟩; exact hk,
            fun h => by rw [List.forIn_nil, bm_run_pure] at h; rcases h with ⟨_, rfl⟩; exact producedMono_refl _⟩
  | cons x xs ih =>
    have hP1 := hP x List.mem_cons_self init
    have hK1 := hK x List.mem_cons_self init
    have hPrest : ∀ b, Preserves (forIn xs b f) := fun b =>
      preserves_forIn_list xs b f fun y hy b' => hP y (List.mem_cons_of_mem x hy) b'
    have hKrest : ∀ b, KPreserves (forIn xs b f) := fun b =>
      ih b (fun y hy => hP y (List.mem_cons_of_mem x hy)) (fun y hy => hK y (List.mem_cons_of_mem x hy))
    refine ⟨?_, ?_⟩
    · intro s s' b hI hk h hlt
      rw [List.forIn_cons, bm_run_bind] at h
      cases h1 : (f x init).run s with
      | error _ => rw [h1] at h; cases h
      | ok p =>
        rw [h1] at h; dsimp only at h
        cases hp : p.1 with
        | done b' =>
          rw [hp, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
          exact hK1.klive hI hk h1 hlt
        | yield b' =>
          rw [hp] at h
          have hlt1 : p.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hPrest b').mono h) hlt
          obtain ⟨_, _, hI1, _⟩ := hP1.sim hI (stRel_nil_refl _) h1 hlt1
          exact (hKrest b').klive hI1 (hK1.klive hI hk h1 hlt1) h hlt
    · intro s s' b h
      rw [List.forIn_cons, bm_run_bind] at h
      cases h1 : (f x init).run s with
      | error _ => rw [h1] at h; cases h
      | ok p =>
        rw [h1] at h; dsimp only at h
        cases hp : p.1 with
        | done b' => rw [hp, bm_run_pure] at h; rcases h with ⟨_, rfl⟩; exact hK1.pmono h1
        | yield b' => rw [hp] at h; exact producedMono_trans (hK1.pmono h1) ((hKrest b').pmono h)

theorem kpres_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → BM (ForInStep β))
    (hP : ∀ i b, Preserves (f i b)) (hK : ∀ i b, KPreserves (f i b)) :
    KPreserves (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact kpres_forIn_list _ init f (fun i _ b => hP i b) (fun i _ b => hK i b)

theorem kpres_modify_meta (upd : St → St)
    (hlog : ∀ s, (upd s).logWidth = s.logWidth)
    (hreg : ∀ s, (upd s).regions = s.regions)
    (hrr : ∀ s, (upd s).rowRegion = s.rowRegion)
    (hcell : ∀ s, (upd s).cell = s.cell)
    (hpd : ∀ s, (upd s).produced = s.produced)
    (hkap : ∀ s, (upd s).kappa = s.kappa)
    (hpr : ∀ s, (upd s).producer = s.producer) :
    KPreserves (modify upd) where
  klive {s s' a} _ hK h _ := by
    rw [bm_run_modify] at h; rcases h with ⟨_, rfl⟩
    refine ⟨fun p hp hne => ?_, fun p hp hne => ?_⟩
    · have hfm : (upd s).formulaAtRaw p = s.formulaAtRaw p := by
        unfold St.formulaAtRaw; rw [hlog, hreg, hrr]
      rw [hfm, hpd, hcell]; exact hK.kLive p (by rwa [hkap] at hp) (by rwa [hkap] at hne)
    · rw [hpd, hpr]; exact hK.prodBi p (by rwa [hpd] at hp) (by rwa [hpd] at hne)
  pmono {s s' a} h := by
    rw [bm_run_modify] at h; rcases h with ⟨_, rfl⟩
    exact ⟨by rw [hpr], fun p hp _ => .inl ⟨by rwa [hpd] at hp, by rw [hpd]⟩⟩

/-! ## `KLive` for `initD16` and primitives -/

theorem kLive_initD16 {s : St} (h : Builder.initD16.run { logWidth := 4 } = .ok ((), s)) : KLive s := by
  unfold Builder.initD16 Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_modify, bm_run_pure,
    k0Roles_size, k1Roles_size, kdRoles_size, kprepRoles_size] at h
  simp [List.lookup] at h
  rcases h with ⟨_, rfl⟩
  exact ⟨fun _ hp => by simp at hp, fun _ hp => by simp at hp⟩

theorem kpres_width : KPreserves Builder.width :=
  kpres_get_bind _ fun _ => kpres_pure _

theorem kpres_pos (rw role : ℕ) : KPreserves (Builder.pos rw role) := by
  unfold Builder.pos; exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_pure _

theorem kpres_formula (rw role : ℕ) : KPreserves (Builder.formula rw role) :=
  kpres_get_bind _ fun _ => kpres_pure _

theorem kpres_forIn_array {α β : Type} (xs : Array α) (init : β) (f : α → β → BM (ForInStep β))
    (hP : ∀ x ∈ xs.toList, ∀ b, Preserves (f x b))
    (hK : ∀ x ∈ xs.toList, ∀ b, KPreserves (f x b)) :
    KPreserves (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact kpres_forIn_list xs.toList init f hP hK

private theorem unitsNext_regions_eq {u : Units} {s s' : St} {res : Units × ℕ × ℕ}
    (h : u.next.run s = .ok (res, s')) : s'.regions = s.regions := by
  unfold Units.next at h; split at h
  · rw [bm_run_bind] at h; cases hr : (Builder.row u.region).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h; simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; rfl
  · cases h; rfl

theorem kpres_region (name : String) (roles : Array Formula) : KPreserves (Builder.region name roles) where
  klive {s s' a} hI hK h _ := by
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
        · rw [heq] at h; rcases h with ⟨_, rfl⟩; exact hK
      | none =>
        rw [hlk] at h; rcases h with ⟨_, rfl⟩
        refine ⟨fun p hp hne => ?_, hK.prodBi⟩
        dsimp only at hp hne ⊢
        have hdiv : p / 2 ^ s.logWidth < s.rowRegion.size := by
          have hlw := hI.logW; have hks := hI.kSize; rw [hlw] at *; omega
        have hfm : St.formulaAtRaw { s with regions := s.regions.push { name := name, roles := roles }, regionIndex := (name, s.regions.size) :: s.regionIndex, readByRow := s.readByRow.push (roles.foldl (fun acc f => f.reads.foldl (fun a c => a.set! c true) acc) (Array.replicate (2 ^ s.logWidth) false)) } p = s.formulaAtRaw p := by
          unfold St.formulaAtRaw; dsimp only
          rw [array_getD_push_lt _ _ _ _ (hI.regSize _ hdiv)]
        rw [hfm]; exact hK.kLive p hp hne
  pmono {s s' a} h := by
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
        · rw [heq] at h; rcases h with ⟨_, rfl⟩; exact producedMono_refl _
      | none => rw [hlk] at h; rcases h with ⟨_, rfl⟩; exact producedMono_refl _

theorem kpres_row (reg : ℕ) : KPreserves (Builder.row reg) where
  klive {s s' a} hI hK h _ := by
    simp only [Builder.row, Builder.width, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    refine ⟨fun p hp hne => ?_, fun p hp hne => ?_⟩
    · by_cases hlt : p < s.kappa.size
      · have hk' : (s.kappa ++ Array.replicate (2 ^ s.logWidth) 0).getD p 0 = s.kappa.getD p 0 :=
          array_getD_append_lt _ _ _ _ hlt
        have hp' : p < s.produced.size := by rw [hI.pSize, ← hI.kSize]; exact hlt
        have hc' : p < s.cell.size := by rw [hI.cSize, ← hI.kSize]; exact hlt
        have hfm : ({ s with rowRegion := s.rowRegion.push reg, cell := s.cell ++ Array.replicate (2 ^ s.logWidth) NONE, produced := s.produced ++ Array.replicate (2 ^ s.logWidth) NONE, kappa := s.kappa ++ Array.replicate (2 ^ s.logWidth) 0 } : St).formulaAtRaw p = s.formulaAtRaw p := by
          unfold St.formulaAtRaw; dsimp only
          have hdiv : p / 2 ^ s.logWidth < s.rowRegion.size := by
            have hlw := hI.logW; have hks := hI.kSize; rw [hlw] at *; omega
          rw [array_getD_push_lt _ _ _ _ hdiv]
        have hres := hK.kLive p hlt (hk' ▸ hne)
        rw [hfm, array_getD_append_lt _ _ _ _ hp', array_getD_append_lt _ _ _ _ hc']
        exact hres
      · rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)] at hne
        simp [Array.getD] at hne
    · by_cases hlt : p < s.produced.size
      · rw [array_getD_append_lt _ _ _ _ hlt] at hne ⊢
        exact hK.prodBi p hlt hne
      · have hlt' : p - s.produced.size < 2 ^ s.logWidth := by simp [Array.size_append] at hp; omega
        rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)] at hne
        simp [Array.getD, hlt'] at hne
  pmono {s s' a} h := by
    simp only [Builder.row, Builder.width, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    refine ⟨Nat.le_refl _, fun p hp hne => ?_⟩
    by_cases hlt : p < s.produced.size
    · exact .inl ⟨hlt, array_getD_append_lt _ _ _ _ hlt⟩
    · have hlt' : p - s.produced.size < 2 ^ s.logWidth := by simp [Array.size_append] at hp; omega
      rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)] at hne
      simp [Array.getD, hlt'] at hne

theorem kpres_place (rw role : ℕ) (v : Val) : KPreserves (Builder.place rw role v) where
  klive {s s' a} _ hK h hlt := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases hrole : role < 2 ^ s.logWidth
    · simp only [hrole, ↓reduceIte] at h
      cases hc : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [hc] at h; simp only [↓reduceIte] at h
        cases hv : decide (v < s.producer.size)
        · rw [hv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
        · rw [hv] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hvlt : v < s.producer.size := of_decide_eq_true hv
          have hvne : v ≠ NONE := Nat.ne_of_lt (Nat.lt_trans hvlt hlt)
          refine ⟨fun p hp hne => ?_, hK.prodBi⟩
          obtain ⟨he, hpc⟩ := hK.kLive p hp hne
          refine ⟨he, hpc.imp id fun hcn => ?_⟩
          by_cases heq : p = rw * 2 ^ s.logWidth + role
          · subst heq
            have hltc : rw * 2 ^ s.logWidth + role < s.cell.size := by
              by_contra hge; simp [Array.getD, hge] at hc; exact absurd hc (by decide)
            rw [array_getD_set!_eq _ _ _ _ hltc]; exact hvne
          · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hcn
    · simp only [hrole, ↓reduceIte] at h; cases h
  pmono {s s' a} h := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases hrole : role < 2 ^ s.logWidth
    · simp only [hrole, ↓reduceIte] at h
      cases hc : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [hc] at h; simp only [↓reduceIte] at h
        cases hv : decide (v < s.producer.size)
        · rw [hv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
        · rw [hv] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact producedMono_refl _
    · simp only [hrole, ↓reduceIte] at h; cases h

theorem kpres_free : KPreserves Builder.free where
  klive {s s' a} _ hK h _ := by
    simp only [Builder.free, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    refine ⟨hK.kLive, fun p hp hne => ?_⟩
    dsimp only at hp hne ⊢
    obtain ⟨hlt, heq⟩ := hK.prodBi p hp hne
    exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hlt, by rw [array_getD_push_lt _ _ _ _ hlt]; exact heq⟩
  pmono {s s' a} h := by
    simp only [Builder.free, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨by simp [Array.size_push], fun _ hp _ => .inl ⟨hp, rfl⟩⟩

theorem kpres_produce (rw role : ℕ) : KPreserves (Builder.produce rw role) where
  klive {s s' a} hI hK h hlt := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases hrole : role < 2 ^ s.logWidth
    · simp only [hrole, ↓reduceIte] at h
      cases he : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [he, ↓reduceIte] at h
        cases hpd : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hpd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          set pos := rw * 2 ^ s.logWidth + role
          have hpos_lt : pos < s.produced.size := by
            by_contra hge; simp [Array.getD, hge] at hpd; exact absurd hpd (by decide)
          have hsz_ne : s.producer.size ≠ NONE := by simp at hlt; omega
          refine ⟨fun p hp hne => ?_, fun p hp hne => ?_⟩
          · obtain ⟨hf, hpc⟩ := hK.kLive p hp hne
            refine ⟨hf, ?_⟩
            by_cases heq : p = pos
            · subst heq; left; rw [array_getD_set!_eq _ _ _ _ hpos_lt]; exact hsz_ne
            · rcases hpc with h1 | h2
              · left; rw [array_getD_set!_ne _ _ _ _ _ heq]; exact h1
              · exact .inr h2
          · dsimp only at hp hne ⊢
            simp only [Array.size_set!] at hp
            by_cases heq : p = pos
            · subst heq
              rw [array_getD_set!_eq _ _ _ _ hpos_lt]
              exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_self _, array_getD_push_eq _ _ _⟩
            · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne ⊢
              obtain ⟨hlt1, heq1⟩ := hK.prodBi p hp hne
              exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hlt1, by rw [array_getD_push_lt _ _ _ _ hlt1]; exact heq1⟩
    · simp only [hrole, ↓reduceIte] at h; cases h
  pmono {s s' a} h := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases hrole : role < 2 ^ s.logWidth
    · simp only [hrole, ↓reduceIte] at h
      cases he : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [he, ↓reduceIte] at h
        cases hpd : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hpd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          set pos := rw * 2 ^ s.logWidth + role
          have hpos_lt : pos < s.produced.size := by
            by_contra hge; simp [Array.getD, hge] at hpd; exact absurd hpd (by decide)
          refine ⟨by simp [Array.size_push], fun p hp _ => ?_⟩
          simp only [Array.size_set!] at hp
          by_cases heq : p = pos
          · subst heq; right; rw [array_getD_set!_eq _ _ _ _ hpos_lt]
          · exact .inl ⟨hp, array_getD_set!_ne _ _ _ _ _ heq⟩
    · simp only [hrole, ↓reduceIte] at h; cases h

theorem kpres_port (rw role : ℕ) (source : Source) : KPreserves (Builder.port rw role source) := by
  unfold Builder.port
  exact kpres_bind (preserves_pos _ _) (kpres_pos _ _) fun _ =>
    kpres_bind (preserves_formula _ _) (kpres_formula _ _) fun _ =>
      kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
        kpres_get_bind _ fun _ =>
          kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
            kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_poolPush (slot : ℕ × ℕ) : KPreserves (Builder.poolPush slot) :=
  kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_offer (rw role : ℕ) : KPreserves (Builder.offer rw role) :=
  kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_unitsNext (u : Units) : KPreserves u.next := by
  unfold Units.next
  split
  · refine ⟨fun {s s' a} hI hK h hlt => ?_, fun {s s' a} h => ?_⟩
    · rw [bm_run_bind] at h
      cases hr : (Builder.row u.region).run s with
      | error _ => rw [hr] at h; cases h
      | ok p => rw [hr] at h; simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact (kpres_row u.region).klive hI hK hr hlt
    · rw [bm_run_bind] at h
      cases hr : (Builder.row u.region).run s with
      | error _ => rw [hr] at h; cases h
      | ok p => rw [hr] at h; simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact (kpres_row u.region).pmono hr
  · exact kpres_pure _

theorem kpres_poolPop : KPreserves Builder.poolPop := by
  unfold Builder.poolPop
  refine kpres_get_bind _ fun s => ?_
  split
  · exact kpres_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ => rfl) (fun _ => rfl))
      (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      fun _ => kpres_pure _
  · exact kpres_pure _

/-- `setKappa` followed immediately by `produce` preserves `KLive` and `ProducedMono`. -/
private theorem kpres_setKappa_produce (rw role : ℕ) (k : K) :
    KPreserves (do Builder.setKappa rw role k; Builder.produce rw role) where
  klive {s s' a} hI hK h hlt := by
    rw [bm_run_bind] at h
    unfold Builder.setKappa at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at h
    by_cases hrole : role < 2 ^ s.logWidth
    · simp only [hrole, ↓reduceIte] at h
      cases he : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [he, ↓reduceIte] at h
        cases hk0 : (k != 0)
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte, bm_run_pure] at h
          exact (kpres_produce rw role).klive hI hK h hlt
        · simp only [hk0, ↓reduceIte, bm_run_modify] at h
          unfold Builder.produce Builder.newValue at h
          simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure, hrole, he, ↓reduceIte] at h
          cases hpd : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
          · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hpd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            set pos := rw * 2 ^ s.logWidth + role
            have hpos_lt : pos < s.produced.size := by
              by_contra hge; simp [Array.getD, hge] at hpd; exact absurd hpd (by decide)
            have hsz_ne : s.producer.size ≠ NONE := by simp at hlt; omega
            refine ⟨fun p hp hne => ?_, fun p hp hne => ?_⟩
            · dsimp only at hp hne ⊢
              simp only [Array.size_set!] at hp
              by_cases heq : p = pos
              · subst heq
                have hfm : s.formulaAtRaw pos = (s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward := by
                  unfold St.formulaAtRaw; dsimp only
                  have hw : 0 < 2 ^ s.logWidth := Nat.two_pow_pos _
                  have hdiv : pos / 2 ^ s.logWidth = rw := by dsimp only [pos]; rw [Nat.mul_comm rw, Nat.mul_add_div hw, Nat.div_eq_of_lt hrole, Nat.add_zero]
                  have hmod : pos % 2 ^ s.logWidth = role := by dsimp only [pos]; rw [Nat.mul_comm rw, Nat.mul_add_mod, Nat.mod_eq_of_lt hrole]
                  rw [hdiv, hmod]
                refine ⟨by change Builder.isExpr (s.formulaAtRaw pos) = true; rw [hfm]; exact he, .inl ?_⟩
                rw [array_getD_set!_eq _ _ _ _ hpos_lt]; exact hsz_ne
              · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne
                obtain ⟨hf, hpc⟩ := hK.kLive p hp hne
                refine ⟨hf, ?_⟩
                rcases hpc with h1 | h2
                · left; rw [array_getD_set!_ne _ _ _ _ _ heq]; exact h1
                · exact .inr h2
            · dsimp only at hp hne ⊢
              simp only [Array.size_set!] at hp
              by_cases heq : p = pos
              · subst heq; rw [array_getD_set!_eq _ _ _ _ hpos_lt]
                exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_self _, array_getD_push_eq _ _ _⟩
              · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne ⊢
                obtain ⟨hlt1, heq1⟩ := hK.prodBi p hp hne
                exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hlt1, by rw [array_getD_push_lt _ _ _ _ hlt1]; exact heq1⟩
    · simp only [hrole, ↓reduceIte] at h; cases h
  pmono {s s' a} h := by
    rw [bm_run_bind] at h
    cases hk : (Builder.setKappa rw role k).run s with
    | error _ => rw [hk] at h; cases h
    | ok pk =>
      rw [hk] at h
      have hpm1 : ProducedMono s pk.2 := by
        unfold Builder.setKappa at hk
        simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at hk
        by_cases hrole : role < 2 ^ s.logWidth
        · simp only [hrole, ↓reduceIte] at hk
          cases he : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hk; cases hk
          · simp only [he, ↓reduceIte] at hk
            cases hk0 : (k != 0)
            · simp only [hk0, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq] at hk; rcases hk with ⟨_, rfl⟩; exact producedMono_refl _
            · simp only [hk0, ↓reduceIte, bm_run_modify, Except.ok.injEq] at hk; rcases hk with ⟨_, rfl⟩; exact producedMono_refl _
        · simp only [hrole, ↓reduceIte] at hk; cases hk
      exact producedMono_trans hpm1 ((kpres_produce rw role).pmono h)

/-- `setKappa` when `cell[pos] ≠ NONE` preserves `KLive` and `ProducedMono`. -/
private theorem kpres_setKappa_of_cell {rw role : ℕ} {k : K} {s s' : St}
    (hK : KLive s) (hcell : s.cell.getD (rw * 2 ^ s.logWidth + role) 0 ≠ NONE)
    (h : (Builder.setKappa rw role k).run s = .ok ((), s')) :
    KLive s' ∧ ProducedMono s s' := by
  unfold Builder.setKappa at h
  simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at h
  by_cases hrole : role < 2 ^ s.logWidth
  · simp only [hrole, ↓reduceIte] at h
    cases he : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [he, ↓reduceIte] at h
      cases hk0 : (k != 0)
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨hK, producedMono_refl _⟩
      · simp only [hk0, ↓reduceIte, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        refine ⟨⟨fun p hp hne => ?_, hK.prodBi⟩, producedMono_refl _⟩
        simp only [Array.size_set!] at hp
        by_cases heq : p = rw * 2 ^ s.logWidth + role
        · subst heq
          have hfm : s.formulaAtRaw (rw * 2 ^ s.logWidth + role) =
              (s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward := by
            unfold St.formulaAtRaw; dsimp only
            have hw : 0 < 2 ^ s.logWidth := Nat.two_pow_pos _
            rw [Nat.mul_comm rw, Nat.mul_add_div hw, Nat.div_eq_of_lt hrole, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hrole]
          exact ⟨by change Builder.isExpr (s.formulaAtRaw _) = true; rw [hfm]; exact he, .inr hcell⟩
        · rw [array_getD_set!_ne _ _ _ _ _ heq] at hne
          exact hK.kLive p hp hne
  · simp only [hrole, ↓reduceIte] at h; cases h

theorem kpres_fresh (k : K) : KPreserves (Builder.fresh k) where
  klive {s s' a} hI hK h hlt := by
    unfold Builder.fresh at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h
    have hI0 : Inv [] { s with constMade := s.constMade + 1 } := { hI with }
    have hK0 : KLive { s with constMade := s.constMade + 1 } := ⟨hK.kLive, hK.prodBi⟩
    cases hbk : s.spare.back? with
    | some slot =>
      rw [hbk] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
      have hI1 : Inv [] { s with constMade := s.constMade + 1, spare := s.spare.pop } :=
        { hI0 with spareOk := fun sl hsl => hI.spareOk sl (by rw [Array.toList_pop] at hsl; exact List.dropLast_subset _ hsl) }
      have hK1 : KLive { s with constMade := s.constMade + 1, spare := s.spare.pop } := ⟨hK.kLive, hK.prodBi⟩
      exact (kpres_setKappa_produce slot.1 slot.2 k).klive hI1 hK1 h hlt
    | none =>
      rw [hbk] at h
      have hTailK : ∀ {sa : St} (u : Units), Inv [] sa → KLive sa →
          (u.region < sa.regions.size ∧ u.size = 1 ∧ u.perRow = 16 ∧ u.used ≤ u.perRow ∧
            (u.used < u.perRow → u.row < sa.rowRegion.size ∧ sa.rowRegion.getD u.row 0 = u.region) ∧
            (sa.regions.getD u.region default).roles = Array.replicate 16 Builder.spare) →
          (do
            let __x ← u.next
            modify fun (st : St) => { st with constUnits := some __x.1 }
            if (__x.2.2 == 0) = true then do
              modify fun (st : St) => { st with constOwnRows := st.constOwnRows + 1 }
              let __x ← pure (__x.2.1, __x.2.2)
              Builder.setKappa __x.1 __x.2 k
              Builder.produce __x.1 __x.2
            else do
              let __x ← pure (__x.2.1, __x.2.2)
              Builder.setKappa __x.1 __x.2 k
              Builder.produce __x.1 __x.2).run sa = .ok (a, s') → KLive s' := by
        intro sa u hIa hKa hcuSpec h1
        obtain ⟨hreg, hsz1, hpr16, hule, hurow, hroles⟩ := hcuSpec
        rw [bm_run_bind] at h1; cases hn : u.next.run sa with
        | error _ => rw [hn] at h1; cases h1
        | ok pn =>
          rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h1; dsimp only at h1
          rw [bm_run_bind, bm_run_modify] at h1; dsimp only at h1
          obtain ⟨_, _, hI1, _, _, _, _⟩ := (preserves_unitsNext u).2 hIa (stRel_nil_refl _) hreg hn
          obtain ⟨hregEq, hsz', hpr', hule', hurow', _, _, _⟩ := unitsNext_const_spec hsz1 hpr16 hule hurow hn
          have hregSm : u'.region < sm.regions.size := by rw [hregEq, unitsNext_regions_eq hn]; exact hreg
          have hrolesSm : (sm.regions.getD u'.region default).roles = Array.replicate 16 Builder.spare := by
            rw [hregEq, unitsNext_regions_eq hn]; exact hroles
          have hI1u : Inv [] { sm with constUnits := some u' } :=
            { hI1 with constOk := fun v hv => by cases hv; exact ⟨hregSm, hsz', hpr', hule', hurow', hrolesSm⟩ }
          cases hrz : (role == 0)
          · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h1
            rw [bm_run_bind, bm_run_pure] at h1; dsimp only at h1
            have hlt1 : sm.producer.size < NONE :=
              Nat.lt_of_le_of_lt ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u' }) h1).1 hlt
            have hK1 := (kpres_unitsNext u).klive hIa hKa hn hlt1
            exact (kpres_setKappa_produce rw role k).klive hI1u ⟨hK1.kLive, hK1.prodBi⟩ h1 hlt
          · simp only [hrz, ↓reduceIte] at h1
            rw [bm_run_bind, bm_run_modify] at h1; dsimp only at h1
            rw [bm_run_bind, bm_run_pure] at h1; dsimp only at h1
            have hlt1 : sm.producer.size < NONE :=
              Nat.lt_of_le_of_lt ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) h1).1 hlt
            have hK1 := (kpres_unitsNext u).klive hIa hKa hn hlt1
            have hI1u' : Inv [] { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 } := { hI1u with }
            exact (kpres_setKappa_produce rw role k).klive hI1u' ⟨hK1.kLive, hK1.prodBi⟩ h1 hlt
      cases hcu : s.constUnits with
      | some u =>
        rw [hcu] at h; dsimp only at h
        rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
        have hI0' : Inv [] { s with constUnits := some u, constMade := s.constMade + 1 } :=
          { hI0 with constOk := fun v hv => by cases hv; exact hI.constOk u hcu }
        have hK0' : KLive { s with constUnits := some u, constMade := s.constMade + 1 } := ⟨hK.kLive, hK.prodBi⟩
        exact hTailK u hI0' hK0' (hI.constOk u hcu) h
      | none =>
        rw [hcu] at h; dsimp only at h
        rw [bm_run_bind, Builder.width, bm_run_bind, bm_run_get] at h; dsimp only at h
        rw [bm_run_pure] at h; dsimp only at h
        rw [bm_run_bind] at h
        have hI0' : Inv [] { s with constUnits := none, constMade := s.constMade + 1 } :=
          { hI0 with constOk := fun _ hv => by cases hv }
        have hK0' : KLive { s with constUnits := none, constMade := s.constMade + 1 } := ⟨hK.kLive, hK.prodBi⟩
        cases hr : (Builder.region "const" (Array.replicate (2 ^ s.logWidth) Builder.spare)).run { s with constUnits := none, constMade := s.constMade + 1 } with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rcases pr with ⟨r, sr⟩; rw [hr] at h; dsimp only at h
          rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          have hlt_r : sr.producer.size < NONE := by
            rw [bm_run_bind] at h; cases hn : (Units.new r 1 (2 ^ s.logWidth)).next.run sr with
            | error _ => rw [hn] at h; cases h
            | ok pn =>
              rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
              rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
              have hm1 := ((kpres_unitsNext _).pmono hn).1
              cases hrz : (role == 0)
              · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h
                rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
                have hm2 := ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u' }) h).1
                dsimp only at hm2; omega
              · simp only [hrz, ↓reduceIte] at h
                rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
                rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
                have hm2 := ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) h).1
                dsimp only at hm2; omega
          obtain ⟨_, _, hIr, _⟩ := (preserves_region _ _).sim hI0' (stRel_nil_refl _) hr hlt_r
          have hKr := (kpres_region _ _).klive hI0' hK0' hr hlt_r
          have hregR := region_lt hr
          have hw16 : 2 ^ s.logWidth = 16 := by rw [hI.logW]; decide
          have hSpec : (Units.new r 1 (2 ^ s.logWidth)).region < sr.regions.size ∧
              (Units.new r 1 (2 ^ s.logWidth)).size = 1 ∧
              (Units.new r 1 (2 ^ s.logWidth)).perRow = 16 ∧
              (Units.new r 1 (2 ^ s.logWidth)).used ≤ (Units.new r 1 (2 ^ s.logWidth)).perRow ∧
              ((Units.new r 1 (2 ^ s.logWidth)).used < (Units.new r 1 (2 ^ s.logWidth)).perRow →
                (Units.new r 1 (2 ^ s.logWidth)).row < sr.rowRegion.size ∧ sr.rowRegion.getD (Units.new r 1 (2 ^ s.logWidth)).row 0 = (Units.new r 1 (2 ^ s.logWidth)).region) ∧
              (sr.regions.getD (Units.new r 1 (2 ^ s.logWidth)).region default).roles = Array.replicate 16 Builder.spare := by
            simp only [Units.new, hw16]
            refine ⟨hregR.1, trivial, by decide, by decide, fun hlt => by omega, ?_⟩
            rw [hregR.2.2, hw16]
          exact hTailK (Units.new r 1 (2 ^ s.logWidth)) hIr hKr hSpec h
  pmono {s s' a} h := by
    unfold Builder.fresh at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h
    cases hbk : s.spare.back? with
    | some slot =>
      rw [hbk] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
      exact (kpres_setKappa_produce slot.1 slot.2 k).pmono (s := { s with constMade := s.constMade + 1, spare := s.spare.pop }) h
    | none =>
      rw [hbk] at h
      have hTailM : ∀ {sa : St} (u : Units),
          (do
            let __x ← u.next
            modify fun (st : St) => { st with constUnits := some __x.1 }
            if (__x.2.2 == 0) = true then do
              modify fun (st : St) => { st with constOwnRows := st.constOwnRows + 1 }
              let __x ← pure (__x.2.1, __x.2.2)
              Builder.setKappa __x.1 __x.2 k
              Builder.produce __x.1 __x.2
            else do
              let __x ← pure (__x.2.1, __x.2.2)
              Builder.setKappa __x.1 __x.2 k
              Builder.produce __x.1 __x.2).run sa = .ok (a, s') → ProducedMono sa s' := by
        intro sa u h1
        rw [bm_run_bind] at h1; cases hn : u.next.run sa with
        | error _ => rw [hn] at h1; cases h1
        | ok pn =>
          rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h1; dsimp only at h1
          rw [bm_run_bind, bm_run_modify] at h1; dsimp only at h1
          have hm1 := (kpres_unitsNext u).pmono hn
          cases hrz : (role == 0)
          · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h1
            rw [bm_run_bind, bm_run_pure] at h1; dsimp only at h1
            exact producedMono_trans hm1 ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u' }) h1)
          · simp only [hrz, ↓reduceIte] at h1
            rw [bm_run_bind, bm_run_modify] at h1; dsimp only at h1
            rw [bm_run_bind, bm_run_pure] at h1; dsimp only at h1
            exact producedMono_trans hm1 ((kpres_setKappa_produce rw role k).pmono (s := { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 }) h1)
      cases hcu : s.constUnits with
      | some u =>
        rw [hcu] at h; dsimp only at h; rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
        exact hTailM (sa := { s with constUnits := some u, constMade := s.constMade + 1 }) u h
      | none =>
        rw [hcu] at h; dsimp only at h
        rw [bm_run_bind, Builder.width, bm_run_bind, bm_run_get] at h; dsimp only at h
        rw [bm_run_pure] at h; dsimp only at h
        rw [bm_run_bind] at h
        cases hr : (Builder.region "const" (Array.replicate (2 ^ s.logWidth) Builder.spare)).run { s with constUnits := none, constMade := s.constMade + 1 } with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rcases pr with ⟨r, sr⟩; rw [hr] at h; dsimp only at h; rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          exact producedMono_trans ((kpres_region _ _).pmono (s := { s with constUnits := none, constMade := s.constMade + 1 }) hr) (hTailM _ h)

/-! ## `KPreserves` for unit initializers and templates -/

/-- Helper: `(u (← get)).next` + metadata `modify` + `body` preserves `Preserves`. -/
private theorem preserves_get_unitsNext_modify {α : Type} (u : St → Units)
    (hu_skel : ∀ {s1 s2}, s1.skel = s2.skel → u s1 = u s2)
    (hu_inv : ∀ {Z s}, Inv Z s → (u s).region < s.regions.size)
    (upd : Units → St → St) (body : ℕ → ℕ → BM α)
    (hpr : ∀ u' s, (upd u' s).producer = s.producer)
    (hcell : ∀ u' s, (upd u' s).cell = s.cell)
    (hsp : ∀ u' s, (upd u' s).sponges = s.sponges)
    (hkap : ∀ u' s, (upd u' s).kappa = s.kappa)
    (hskel : ∀ u' s1 s2, s1.skel = s2.skel → (upd u' s1).skel = (upd u' s2).skel)
    (hInvUpd : ∀ {Z} u' s0 s, Inv Z s → u'.region = (u s0).region → (u s0).region < s.regions.size → Inv Z (upd u' s))
    (hPb : ∀ rw role, Preserves (body rw role)) :
    Preserves (do let (u', rw, role) ← (u (← get)).next; modify (upd u'); body rw role) where
  mono {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have h1 := ((preserves_unitsNext (u s)).1 hn).1
      have h2 := (hPb rw role).mono h; rw [hpr] at h2; omega
  prodStable {s s' a} h v hv := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have h1 := ((preserves_unitsNext (u s)).1 hn).1
      have hv1 : v < sm.producer.size := Nat.lt_of_lt_of_le hv h1
      have h2 := (hPb rw role).prodStable h v (by rw [hpr]; exact hv1)
      rw [h2, hpr, ((preserves_unitsNext (u s)).1 hn).2.1 v hv]
  cellStable {s s' a} h q hq := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have hq1 := ((preserves_unitsNext (u s)).1 hn).2.2.1 q hq
      have hq2 := (hPb rw role).cellStable h q (by rw [hcell, hq1]; exact hq)
      rw [hq2, hcell, hq1]
  spongeStable {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      obtain ⟨s1_le, s1_eq⟩ := ((preserves_unitsNext (u s)).1 hn).2.2.2
      obtain ⟨s2_le, s2_eq⟩ := (hPb rw role).spongeStable h
      rw [hsp] at s2_le
      refine ⟨Nat.le_trans s1_le s2_le, fun i hi => ?_⟩
      have hi1 : i < (upd u' sm).sponges.size := by rw [hsp]; exact Nat.lt_of_lt_of_le hi s1_le
      rw [s2_eq i hi1, hsp, s1_eq i hi]
  sim {Z s1 s2 s1' a} hI hR h hlt := by
    rw [bm_run_bind, bm_run_get] at h ⊢; dsimp only at h ⊢; rw [bm_run_bind] at h ⊢
    cases hn : (u s1).next.run s1 with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm1⟩; rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have hreg := hu_inv hI
      obtain ⟨sm2, hn2, hI1, hR1, hureg, _, _⟩ := (preserves_unitsNext (u s1)).2 hI hR hreg hn
      rw [← hu_skel hR.skel, hn2]; dsimp only; rw [bm_run_bind, bm_run_modify]; dsimp only
      have hreg' : (u s1).region < sm1.regions.size := by rw [unitsNext_regions_eq hn]; exact hreg
      have hI2 := hInvUpd u' s1 sm1 hI1 hureg hreg'
      have hR2 : StRel Z (upd u' sm1) (upd u' sm2) :=
        ⟨hskel u' _ _ hR1.skel, by rw [hkap, hkap]; exact hR1.klen,
         fun q => by rw [hkap, hkap]; exact hR1.kval q,
         by rw [hsp, hsp]; exact hR1.slen,
         fun i hi1 hi2 => by
           have hi1' : i < sm1.sponges.size := by rwa [hsp] at hi1
           have hi2' : i < sm2.sponges.size := by rwa [hsp] at hi2
           simpa [hsp] using hR1.sval i hi1' hi2'⟩
      exact (hPb rw role).sim hI2 hR2 h hlt

/-- Helper: `(u (← get)).next` + metadata `modify` + `body` preserves `KLive` and `ProducedMono`. -/
private theorem kpres_get_unitsNext_modify {α : Type} (u : St → Units) (upd : Units → St → St) (body : ℕ → ℕ → BM α)
    (hlog : ∀ u' s, (upd u' s).logWidth = s.logWidth)
    (hreg : ∀ u' s, (upd u' s).regions = s.regions)
    (hrr : ∀ u' s, (upd u' s).rowRegion = s.rowRegion)
    (hcell : ∀ u' s, (upd u' s).cell = s.cell)
    (hpd : ∀ u' s, (upd u' s).produced = s.produced)
    (hkap : ∀ u' s, (upd u' s).kappa = s.kappa)
    (hpr : ∀ u' s, (upd u' s).producer = s.producer)
    (hRegLt : ∀ s, Inv [] s → (u s).region < s.regions.size)
    (hInvUpd : ∀ u' s0 s, Inv [] s → u'.region = (u s0).region → (u s0).region < s.regions.size → Inv [] (upd u' s))
    (hPb : ∀ rw role, Preserves (body rw role))
    (hKb : ∀ rw role, KPreserves (body rw role)) :
    KPreserves (do let (u', rw, role) ← (u (← get)).next; modify (upd u'); body rw role) where
  klive {s s' a} hI hK h hlt := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩
      rw [hn] at h; dsimp only at h
      rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have hmo_b := (hPb rw role).mono h
      have hlt1 : sm.producer.size < NONE := by rw [hpr] at hmo_b; omega
      have hK1 := (kpres_unitsNext (u s)).klive hI hK hn hlt1
      have hreg_u := hRegLt s hI
      obtain ⟨_, _, hI1, _, hureg, _, _⟩ := (preserves_unitsNext (u s)).2 hI (stRel_nil_refl _) hreg_u hn
      have hreg_u' : (u s).region < sm.regions.size := by
        rw [unitsNext_regions_eq hn]; exact hreg_u
      have hK2 : KLive (upd u' sm) :=
        (kpres_modify_meta (upd u') (hlog u') (hreg u') (hrr u') (hcell u') (hpd u') (hkap u') (hpr u')).klive
          hI1 hK1 rfl (by rw [hpr]; exact hlt1)
      exact (hKb rw role).klive (hInvUpd u' s sm hI1 hureg hreg_u') hK2 h hlt
  pmono {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hn : (u s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, role⟩, sm⟩
      rw [hn] at h; dsimp only at h; rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
      have hm1 := (kpres_unitsNext (u s)).pmono hn
      have hm2 : ProducedMono sm (upd u' sm) :=
        (kpres_modify_meta (upd u') (hlog u') (hreg u') (hrr u') (hcell u') (hpd u') (hkap u') (hpr u')).pmono rfl
      exact producedMono_trans hm1 (producedMono_trans hm2 ((hKb rw role).pmono h))

theorem kpres_initXors : KPreserves Builder.initXors := by
  unfold Builder.initXors
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_initBools : KPreserves Builder.initBools := by
  unfold Builder.initBools
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_initCopies : KPreserves Builder.initCopies := by
  unfold Builder.initCopies
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_initPacker : KPreserves Builder.initPacker := by
  unfold Builder.initPacker
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
        kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_initArith : KPreserves Builder.initArith := by
  unfold Builder.initArith
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
        kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
          kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
            kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_initPorts : KPreserves Builder.initPorts := by
  unfold Builder.initPorts
  exact kpres_bind preserves_width kpres_width fun _ =>
    kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
      kpres_bind (preserves_region _ _) (kpres_region _ _) fun _ =>
        kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem kpres_xor (a b : Val) : KPreserves (Builder.xor a b) := by
  unfold Builder.xor
  exact kpres_get_unitsNext_modify St.xorUnits (fun u st => { st with xorUnits := u })
    (fun rw base => do Builder.place rw base a; Builder.place rw (base + 1) b; Builder.produce rw base)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hI => hI.xorOk)
    (fun u' _ _ hI hureg hlt => { hI with xorOk := hureg.symm ▸ hlt })
    (fun rw base => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_produce _ _)
    (fun rw base => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
      kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_produce _ _)

theorem kpres_bitAndCopy : KPreserves Builder.bitAndCopy := by
  unfold Builder.bitAndCopy
  exact kpres_get_unitsNext_modify St.bitUnits (fun u st => { st with bitUnits := u })
    (fun r role => do let v ← Builder.produce r role; Builder.place r role v; let c ← Builder.produce r (role + 1); pure (v, c))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hI => hI.bitOk)
    (fun u' _ _ hI hureg hlt => { hI with bitOk := hureg.symm ▸ hlt })
    (fun r role => preserves_bind (preserves_produce _ _) fun v => preserves_bind (preserves_place _ _ _) fun _ =>
      preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
    (fun r role => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun v =>
      kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
        kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _)

theorem kpres_copy (v : Val) : KPreserves (Builder.copy v) := by
  unfold Builder.copy
  exact kpres_get_unitsNext_modify St.copyUnits (fun u st => { st with copyUnits := u })
    (fun r base => do Builder.place r (base + 1) v; Builder.produce r base)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hI => hI.copyOk)
    (fun u' _ _ hI hureg hlt => { hI with copyOk := hureg.symm ▸ hlt })
    (fun r base => preserves_bind (preserves_place _ _ _) fun _ => preserves_produce _ _)
    (fun r base => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_produce _ _)

private theorem kpres_pack_zero_branch {α : Type} (c : Bool) (jp : Unit → BM α)
    (hjp : ∀ u, KPreserves (jp u)) :
    KPreserves (if c then (do let z ← Builder.fresh 0; let r ← modify fun s => { s with packZero := some z }; jp r) else jp ()) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hjp ()
  · simp only [↓reduceIte]
    exact kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun z =>
      kpres_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ => rfl) (fun _ => rfl))
        (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        hjp

private theorem preserves_pack_slot_branch' {α : Type} (acc : Option Val) (isTop : Bool)
    (jp : ℕ × ℕ × ℕ × Option Val → BM α) (hjp : ∀ x, Preserves (jp x)) :
    Preserves (match acc with
      | none =>
        if isTop then do
          let (u, r, base) ← (← get).packTop.next
          modify fun s => { s with packTop := u }
          let x ← pure (r, base, base + Builder.TOP, none)
          jp x
        else do
          let (u, r, base) ← (← get).packNext.next
          modify fun s => { s with packNext := u }
          let z ← Builder.fresh 0
          Builder.place r (base + 15) z
          let x ← pure (r, base, base + 15, some z)
          jp x
      | some prev => do
        let (u, r, base) ← (← get).packNext.next
        modify fun s => { s with packNext := u }
        Builder.place r (base + 15) prev
        let x ← pure (r, base, base + 15, some prev)
        jp x) := by
  cases acc with
  | none =>
    cases isTop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact preserves_get_unitsNext_modify St.packNext skel_packNext (fun hI => hI.packNextOk)
        (fun u st => { st with packNext := u })
        (fun r base => do let z ← Builder.fresh 0; Builder.place r (base + 15) z; let x ← pure (r, base, base + 15, some z); jp x)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ _ _ hI hureg hlt => { hI with packNextOk := hureg.symm ▸ hlt })
        (fun r base => preserves_bind (preserves_fresh 0) fun z =>
          preserves_bind (preserves_place r (base + 15) z) fun _ => preserves_bind (preserves_pure _) hjp)
    · simp only [↓reduceIte]
      exact preserves_get_unitsNext_modify St.packTop skel_packTop (fun hI => hI.packTopOk)
        (fun u st => { st with packTop := u })
        (fun r base => do let x ← pure (r, base, base + Builder.TOP, none); jp x)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ _ _ hI hureg hlt => { hI with packTopOk := hureg.symm ▸ hlt })
        (fun _ _ => preserves_bind (preserves_pure _) hjp)
  | some prev =>
    exact preserves_get_unitsNext_modify St.packNext skel_packNext (fun hI => hI.packNextOk)
      (fun u st => { st with packNext := u })
      (fun r base => do Builder.place r (base + 15) prev; let x ← pure (r, base, base + 15, some prev); jp x)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
      (fun _ _ _ hI hureg hlt => { hI with packNextOk := hureg.symm ▸ hlt })
      (fun r base => preserves_bind (preserves_place r (base + 15) prev) fun _ => preserves_bind (preserves_pure _) hjp)

private theorem kpres_pack_slot_branch {α : Type} (acc : Option Val) (isTop : Bool)
    (jp : ℕ × ℕ × ℕ × Option Val → BM α)
    (hjpP : ∀ x, Preserves (jp x)) (hjpK : ∀ x, KPreserves (jp x)) :
    KPreserves (match acc with
      | none =>
        if isTop then do
          let (u, r, base) ← (← get).packTop.next
          modify fun s => { s with packTop := u }
          let x ← pure (r, base, base + Builder.TOP, none)
          jp x
        else do
          let (u, r, base) ← (← get).packNext.next
          modify fun s => { s with packNext := u }
          let z ← Builder.fresh 0
          Builder.place r (base + 15) z
          let x ← pure (r, base, base + 15, some z)
          jp x
      | some prev => do
        let (u, r, base) ← (← get).packNext.next
        modify fun s => { s with packNext := u }
        Builder.place r (base + 15) prev
        let x ← pure (r, base, base + 15, some prev)
        jp x) := by
  cases acc with
  | none =>
    cases isTop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact kpres_get_unitsNext_modify St.packNext (fun u st => { st with packNext := u })
        (fun r base => do let z ← Builder.fresh 0; Builder.place r (base + 15) z; let x ← pure (r, base, base + 15, some z); jp x)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ hI => hI.packNextOk) (fun u' _ _ hI hureg hlt => { hI with packNextOk := hureg.symm ▸ hlt })
        (fun r base => preserves_bind (preserves_fresh 0) fun z =>
          preserves_bind (preserves_place r (base + 15) z) fun _ => preserves_bind (preserves_pure _) hjpP)
        (fun r base => kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun z =>
          kpres_bind (preserves_place r (base + 15) z) (kpres_place r (base + 15) z) fun _ =>
            kpres_bind (preserves_pure _) (kpres_pure _) hjpK)
    · simp only [↓reduceIte]
      exact kpres_get_unitsNext_modify St.packTop (fun u st => { st with packTop := u })
        (fun r base => do let x ← pure (r, base, base + Builder.TOP, none); jp x)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ hI => hI.packTopOk) (fun u' _ _ hI hureg hlt => { hI with packTopOk := hureg.symm ▸ hlt })
        (fun _ _ => preserves_bind (preserves_pure _) hjpP)
        (fun _ _ => kpres_bind (preserves_pure _) (kpres_pure _) hjpK)
  | some prev =>
    exact kpres_get_unitsNext_modify St.packNext (fun u st => { st with packNext := u })
      (fun r base => do Builder.place r (base + 15) prev; let x ← pure (r, base, base + 15, some prev); jp x)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ hI => hI.packNextOk) (fun u' _ _ hI hureg hlt => { hI with packNextOk := hureg.symm ▸ hlt })
      (fun r base => preserves_bind (preserves_place r (base + 15) prev) fun _ => preserves_bind (preserves_pure _) hjpP)
      (fun r base => kpres_bind (preserves_place r (base + 15) prev) (kpres_place r (base + 15) prev) fun _ =>
        kpres_bind (preserves_pure _) (kpres_pure _) hjpK)

theorem kpres_pack (bits : List (ℕ × Val)) : KPreserves (Builder.pack bits) := by
  unfold Builder.pack
  have hModPacks : ∀ (p : PackT), Preserves (modify fun s => { s with packs := s.packs.push p }) := fun _ =>
    preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl)
  refine kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => ?_
  refine kpres_bind
    (preserves_forIn_list bits _ _ fun _ _ _ => preserves_bind (preserves_need _ _) fun _ => preserves_pure _)
    (kpres_forIn_list bits _ _ (fun _ _ _ => preserves_bind (preserves_need _ _) fun _ => preserves_pure _)
      (fun _ _ _ => kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_pure _))
    fun at_ => ?_
  refine kpres_get_bind _ fun _ => ?_
  refine kpres_pack_zero_branch _ _ fun _ => ?_
  refine kpres_bind
    (preserves_forIn_range _ _ _ fun t' st =>
      preserves_get_bind _ (fun s1 s2 h => by rw [skel_packZero h]) fun s =>
        preserves_bind (preserves_forIn_range _ _ _ fun i _ => by
          cases (at_.getD _ none).orElse (fun _ => s.packZero) with
          | some _ => exact preserves_pure _
          | none => exact preserves_throw _) fun cells =>
          preserves_pack_slot_branch' st.1 _ _ fun ⟨r, base, accRole, _⟩ =>
            preserves_bind (preserves_forIn_range _ _ _ fun i _ => preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _) fun _ =>
              preserves_bind (preserves_produce r accRole) fun _ => preserves_pure _)
    (kpres_forIn_range _ _ _
      (fun t' st =>
        preserves_get_bind _ (fun s1 s2 h => by rw [skel_packZero h]) fun s =>
          preserves_bind (preserves_forIn_range _ _ _ fun i _ => by
            cases (at_.getD _ none).orElse (fun _ => s.packZero) with
            | some _ => exact preserves_pure _
            | none => exact preserves_throw _) fun cells =>
            preserves_pack_slot_branch' st.1 _ _ fun ⟨r, base, accRole, _⟩ =>
              preserves_bind (preserves_forIn_range _ _ _ fun i _ => preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _) fun _ =>
                preserves_bind (preserves_produce r accRole) fun _ => preserves_pure _)
      (fun t' st =>
        kpres_get_bind _ fun s =>
          kpres_bind
            (preserves_forIn_range _ _ _ fun i _ => by
              cases (at_.getD _ none).orElse (fun _ => s.packZero) with
              | some _ => exact preserves_pure _
              | none => exact preserves_throw _)
            (kpres_forIn_range _ _ _
              (fun i _ => by
                cases (at_.getD _ none).orElse (fun _ => s.packZero) with
                | some _ => exact preserves_pure _
                | none => exact preserves_throw _)
              (fun i _ => by
                cases (at_.getD _ none).orElse (fun _ => s.packZero) with
                | some _ => exact kpres_pure _
                | none => exact kpres_throw _))
            fun cells =>
              kpres_pack_slot_branch st.1 _ _
                (fun ⟨r, base, accRole, _⟩ =>
                  preserves_bind (preserves_forIn_range _ _ _ fun i _ => preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _) fun _ =>
                    preserves_bind (preserves_produce r accRole) fun _ => preserves_pure _)
                (fun ⟨r, base, accRole, _⟩ =>
                  kpres_bind
                    (preserves_forIn_range _ _ _ fun i _ => preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _)
                    (kpres_forIn_range _ _ _
                      (fun i _ => preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _)
                      (fun i _ => kpres_bind (preserves_place r (base + i) (cells.getD i 0)) (kpres_place r (base + i) (cells.getD i 0)) fun _ => kpres_pure _))
                    fun _ => kpres_bind (preserves_produce r accRole) (kpres_produce r accRole) fun _ => kpres_pure _)))
    fun p => by
      cases p.1 with
      | none => exact kpres_throw _
      | some out =>
        exact kpres_bind (hModPacks _)
          (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
          fun _ => kpres_pure out

theorem kpres_arith (op : Op) (a b : Array Val) (endA : Bool) : KPreserves (Builder.arith op a b endA) := by
  unfold Builder.arith
  have hModCnt : Preserves (modify fun s => { s with arithCounts := s.arithCounts.modify (Builder.opIndex op) fun c => c.modify (if endA then 0 else 1) (· + 1) }) :=
    preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl)
  refine kpres_bind hModCnt
    (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    fun _ => ?_
  have hBody : ∀ (k slots : ℕ) (b' : Array Val),
      KPreserves (do
        let s ← get
        let u := if endA then s.ended.getD k default else s.forwarded.getD k default
        let (u, r, base) ← u.next
        modify fun s => if endA then { s with ended := s.ended.set! k u } else { s with forwarded := s.forwarded.set! k u }
        for l in [0:3] do
          Builder.place r (base + l) (a.getD l 0)
          Builder.place r (base + 3 + l) (b'.getD l 0)
        let mut out : Array Val := #[]
        for l in [0:3] do out := out.push (← Builder.produce r (base + slots + l))
        pure out) := fun k slots b' =>
    kpres_get_unitsNext_modify (fun s => if endA then s.ended.getD k default else s.forwarded.getD k default)
      (fun u' st => if endA then { st with ended := st.ended.set! k u' } else { st with forwarded := st.forwarded.set! k u' })
      (fun r base => do
        for l in [0:3] do
          Builder.place r (base + l) (a.getD l 0)
          Builder.place r (base + 3 + l) (b'.getD l 0)
        let mut out : Array Val := #[]
        for l in [0:3] do out := out.push (← Builder.produce r (base + slots + l))
        pure out)
      (fun _ _ => by cases endA <;> rfl) (fun _ _ => by cases endA <;> rfl) (fun _ _ => by cases endA <;> rfl)
      (fun _ _ => by cases endA <;> rfl) (fun _ _ => by cases endA <;> rfl) (fun _ _ => by cases endA <;> rfl) (fun _ _ => by cases endA <;> rfl)
      (fun st hI => by
        cases endA
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hk : k < st.forwarded.size
          · exact hI.fwdOk k hk
          · simp [Array.getD, hk]; exact hI.zeroReg
        · simp only [↓reduceIte]
          by_cases hk : k < st.ended.size
          · exact hI.endedOk k hk
          · simp [Array.getD, hk]; exact hI.zeroReg)
      (fun u' _ st hI hureg hlt => by
        cases endA
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine { hI with fwdOk := fun i hi => ?_ }
          simp only [Array.size_set!] at hi
          by_cases heq : i = k
          · subst heq; rw [array_getD_set!_eq _ _ _ _ hi, hureg]; exact hlt
          · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.fwdOk i hi
        · simp only [↓reduceIte]
          refine { hI with endedOk := fun i hi => ?_ }
          simp only [Array.size_set!] at hi
          by_cases heq : i = k
          · subst heq; rw [array_getD_set!_eq _ _ _ _ hi, hureg]; exact hlt
          · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.endedOk i hi)
      (fun r base =>
        preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
          preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
      (fun r base =>
        kpres_bind
          (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
          (kpres_forIn_range _ _ _
            (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
            (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
          fun _ =>
            kpres_bind
              (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
              (kpres_forIn_range _ _ _
                (fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
                (fun _ _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _))
              fun _ => kpres_pure _)
  cases op <;> cases endA <;> exact hBody _ _ _

theorem kpres_portOf (limbs : Array Val) (source : Source) : KPreserves (Builder.portOf limbs source) := by
  unfold Builder.portOf
  refine kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
    kpres_bind preserves_width kpres_width fun w => ?_
  set k := limbs.size - 3
  exact kpres_get_unitsNext_modify (fun s => s.portUnits.getD k default)
    (fun u' st => { st with portUnits := st.portUnits.set! k u' })
    (fun r _ => do
      for l in [0:limbs.size] do Builder.place r l (limbs.getD l 0)
      Builder.port r (w - 1) source)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun st hI => by
      by_cases hk : k < st.portUnits.size
      · exact hI.portOk k hk
      · simp [Array.getD, hk]; exact hI.zeroReg)
    (fun u' _ st hI hureg hlt => { hI with portOk := (fun i hi => by
      simp only [Array.size_set!] at hi
      by_cases heq : i = k
      · subst heq; rw [array_getD_set!_eq _ _ _ _ hi, hureg]; exact hlt
      · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.portOk i hi) })
    (fun r _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_port _ _ _)
    (fun r _ => kpres_bind
      (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
      (kpres_forIn_range _ _ _
        (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
        (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
      fun _ => kpres_port _ _ _)

theorem preserves_freeElement (l : Array Val) (id : ℕ) (message : Array Bit) :
    Preserves (Builder.freeElement l id message) := by
  unfold Builder.freeElement
  refine preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
      preserves_bind preserves_bitAndCopy fun _ => preserves_pure _) fun _ => preserves_pure _) fun _ =>
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
      preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ =>
      preserves_bind (preserves_arith _ _ _ _) fun _ =>
        preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _

theorem kpres_freeElement (l : Array Val) (id : ℕ) (message : Array Bit) :
    KPreserves (Builder.freeElement l id message) := by
  unfold Builder.freeElement
  refine kpres_bind
    (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _) fun _ => preserves_pure _)
    (kpres_forIn_range _ _ _
      (fun _ _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _) fun _ => preserves_pure _)
      (fun _ _ => kpres_bind
        (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _)
        (kpres_forIn_range _ _ _
          (fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _)
          (fun _ _ => kpres_bind preserves_bitAndCopy kpres_bitAndCopy fun _ => kpres_pure _))
        fun _ => kpres_pure _))
    fun _ =>
      kpres_bind
        (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
        (kpres_forIn_range _ _ _
          (fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
          (fun _ _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_pure _))
        fun _ =>
          kpres_bind (preserves_arith _ _ _ _) (kpres_arith _ _ _ _) fun _ =>
            kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _

/-! ## `KPreserves` for Keccak-f (`roundRows`, `dMix`, `permute`, `keccak256Lanes`, `keccak256`) -/

private theorem kpres_row_forIn_const (reg : ℕ) {s s' : St} {r : ℕ}
    (hI : Inv [] s) (hK : KLive s) (hreg : reg < s.regions.size)
    (h : (Builder.row reg).run s = .ok (r, s')) :
    Inv [] s' ∧ KLive s' ∧ ProducedMono s s' ∧ s'.regions = s.regions := by
  obtain ⟨_, _, hI1, _⟩ := (preserves_row_in reg).2 hI (stRel_nil_refl _) hreg h
  have hreg_eq : s'.regions = s.regions := by
    simp [Builder.row, Builder.width] at h; rcases h with ⟨_, rfl⟩; rfl
  have hK1 : KLive s' := by
    simp only [Builder.row, Builder.width, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    refine ⟨fun p hp hne => ?_, fun p hp hne => ?_⟩
    · by_cases hlt : p < s.kappa.size
      · have hk' := array_getD_append_lt s.kappa (Array.replicate (2 ^ s.logWidth) 0) 0 p hlt
        have hp' : p < s.produced.size := by rw [hI.pSize, ← hI.kSize]; exact hlt
        have hc' : p < s.cell.size := by rw [hI.cSize, ← hI.kSize]; exact hlt
        have hfm : ({ s with rowRegion := s.rowRegion.push reg, cell := s.cell ++ Array.replicate (2 ^ s.logWidth) NONE, produced := s.produced ++ Array.replicate (2 ^ s.logWidth) NONE, kappa := s.kappa ++ Array.replicate (2 ^ s.logWidth) 0 } : St).formulaAtRaw p = s.formulaAtRaw p := by
          unfold St.formulaAtRaw; dsimp only
          have hdiv : p / 2 ^ s.logWidth < s.rowRegion.size := by have hlw := hI.logW; have hks := hI.kSize; rw [hlw] at *; omega
          rw [array_getD_push_lt _ _ _ _ hdiv]
        have hres := hK.kLive p hlt (hk' ▸ hne)
        rw [hfm, array_getD_append_lt _ _ _ _ hp', array_getD_append_lt _ _ _ _ hc']; exact hres
      · rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)] at hne; simp [Array.getD] at hne
    · by_cases hlt : p < s.produced.size
      · rw [array_getD_append_lt _ _ _ _ hlt] at hne ⊢; exact hK.prodBi p hlt hne
      · have hlt' : p - s.produced.size < 2 ^ s.logWidth := by simp [Array.size_append] at hp; omega
        rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)] at hne
        simp [Array.getD, hlt'] at hne
  exact ⟨hI1, hK1, (kpres_row reg).pmono h, hreg_eq⟩

private theorem roundRows_post_klive_pmono (k0 : Array ℕ) (k1 : Array (Array ℕ)) {s s' : St} {res : Array ℕ × Array (Array ℕ)}
    (h : (do
        for r in k0 do for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
        for plane in k1 do for r in plane do Builder.offer r 15
        pure (k0, k1)).run s = .ok (res, s')) :
    (KLive s → KLive s') ∧ ProducedMono s s' := by
  have h1 : ∀ (xs : List ℕ) {sa sb : St} {u : Unit},
      (forIn (m := BM) xs () fun r _ => do
        for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
        pure (ForInStep.yield ())).run sa = .ok (u, sb) →
      (KLive sa → KLive sb) ∧ ProducedMono sa sb := by
    intro xs; induction xs with
    | nil => intro sa sb _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact ⟨id, producedMono_refl _⟩
    | cons x xs ih =>
      intro sa sb _ h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
      have h3 : ∀ (rem k : ℕ) {sc sd : St} {u : Unit},
          (forIn (m := BM) (List.range' k rem 1) () fun u _ => do Builder.poolPush (x, 10 + 2 * u); pure (ForInStep.yield ())).run sc = .ok (u, sd) →
          (KLive sc → KLive sd) ∧ ProducedMono sc sd := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ h2; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact ⟨id, producedMono_refl _⟩
        | succ rem ih' =>
          intro k sc sd _ h2
          rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind, Builder.poolPush, bm_run_modify] at h2
          dsimp only at h2; rw [bm_run_pure] at h2; dsimp only at h2
          obtain ⟨a, b⟩ := ih' (k + 1) (sc := { sc with pool := sc.pool.push (x, 10 + 2 * k) }) h2
          exact ⟨fun hK => a ⟨hK.kLive, hK.prodBi⟩, b⟩
      cases h2 : (forIn (m := BM) [0:3] () _).run sa with | error _ => rw [h2] at h'; cases h' | ok p2 =>
        rw [h2] at h'; dsimp only at h'; rw [bm_run_pure] at h'; dsimp only at h'
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h2
        obtain ⟨a1, b1⟩ := h3 _ _ h2; obtain ⟨a2, b2⟩ := ih h'
        exact ⟨a2 ∘ a1, producedMono_trans b1 b2⟩
  have h2 : ∀ (xs : List (Array ℕ)) {sa sb : St} {u : Unit},
      (forIn (m := BM) xs () fun plane _ => do
        for r in plane do Builder.offer r 15
        pure (ForInStep.yield ())).run sa = .ok (u, sb) →
      (KLive sa → KLive sb) ∧ ProducedMono sa sb := by
    intro xs; induction xs with
    | nil => intro sa sb _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact ⟨id, producedMono_refl _⟩
    | cons pl xs ih =>
      intro sa sb _ h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
      have hP : ∀ (ys : List ℕ) {sc sd : St} {u : Unit},
          (forIn (m := BM) ys () fun r _ => do Builder.offer r 15; pure (ForInStep.yield ())).run sc = .ok (u, sd) →
          (KLive sc → KLive sd) ∧ ProducedMono sc sd := by
        intro ys; induction ys with
        | nil => intro sc sd _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact ⟨id, producedMono_refl _⟩
        | cons r ys ih' =>
          intro sc sd _ h'
          rw [List.forIn_cons, bm_run_bind, bm_run_bind, Builder.offer, bm_run_modify] at h'
          dsimp only at h'; rw [bm_run_pure] at h'; dsimp only at h'
          obtain ⟨a, b⟩ := ih' (sc := { sc with spare := sc.spare.push (r, 15) }) h'
          exact ⟨fun hK => a ⟨hK.kLive, hK.prodBi⟩, b⟩
      cases h'2 : (forIn (m := BM) pl () _).run sa with | error _ => rw [h'2] at h'; cases h' | ok p2 =>
        rw [h'2] at h'; dsimp only at h'; rw [bm_run_pure] at h'; dsimp only at h'
        rw [← Array.forIn_toList] at h'2
        obtain ⟨a1, b1⟩ := hP _ h'2; obtain ⟨a2, b2⟩ := ih h'
        exact ⟨a2 ∘ a1, producedMono_trans b1 b2⟩
  rw [bm_run_bind] at h
  cases ha : (forIn (m := BM) k0 () _).run s with | error _ => rw [ha] at h; cases h | ok pa =>
    rw [ha] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hb : (forIn (m := BM) k1 () _).run pa.2 with | error _ => rw [hb] at h; cases h | ok pb =>
      rw [hb] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      rw [← Array.forIn_toList] at ha hb
      obtain ⟨a1, b1⟩ := h1 _ ha; obtain ⟨a2, b2⟩ := h2 _ hb
      exact ⟨a2 ∘ a1, producedMono_trans b1 b2⟩

theorem kpres_roundRows (planes : ℕ) : KPreserves (Builder.roundRows planes) where
  klive {s s' a} hI hK h hlt := by
    unfold Builder.roundRows at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hk0 : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run s with
    | error _ => rw [hk0] at h; cases h
    | ok pk0 =>
      rw [hk0] at h; dsimp only at h; rw [bm_run_bind] at h
      have hK0 : Inv [] pk0.2 ∧ KLive pk0.2 ∧ ProducedMono s pk0.2 ∧ pk0.2.regions = s.regions := by
        have hAux : ∀ (rem k : ℕ) (a0 : Array ℕ) {sa sb : St} {r0 : Array ℕ},
            Inv [] sa → KLive sa → s.k0 < sa.regions.size →
            (forIn (m := BM) (List.range' k rem 1) a0 fun _ a => do let r ← Builder.row s.k0; pure (ForInStep.yield (a.push r))).run sa = .ok (r0, sb) →
            Inv [] sb ∧ KLive sb ∧ ProducedMono sa sb ∧ sb.regions = sa.regions := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ _ h1 h2 _ h3; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact ⟨h1, h2, producedMono_refl _, rfl⟩
          | succ rem ih =>
            intro k a0 sa sb r0 h1 h2 h3 h4
            rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h4
            cases hr : (Builder.row s.k0).run sa with | error _ => rw [hr] at h4; cases h4 | ok pr =>
              rw [hr] at h4; dsimp only at h4; rw [bm_run_pure] at h4; dsimp only at h4
              obtain ⟨ha, hb, hc, hd⟩ := kpres_row_forIn_const s.k0 h1 h2 h3 hr
              obtain ⟨ha', hb', hc', hd'⟩ := ih (k + 1) _ ha hb (hd.symm ▸ h3) h4
              exact ⟨ha', hb', producedMono_trans hc hc', hd'.trans hd⟩
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk0; exact hAux _ _ _ hI hK hI.k0Ok.1 hk0
      obtain ⟨hI1, hK1, _, hreg1⟩ := hK0
      cases hk1 : (forIn (m := BM) [1:planes] (#[] : Array (Array ℕ)) _).run pk0.2 with
      | error _ => rw [hk1] at h; cases h
      | ok pk1 =>
        rw [hk1] at h; dsimp only at h
        have hK1' : Inv [] pk1.2 ∧ KLive pk1.2 := by
          have hIn : ∀ (rem k : ℕ) (a0 : Array ℕ) {sa sb : St} {r0 : Array ℕ},
              Inv [] sa → KLive sa → s.k1 < sa.regions.size →
              (forIn (m := BM) (List.range' k rem 1) a0 fun _ a => do let r ← Builder.row s.k1; pure (ForInStep.yield (a.push r))).run sa = .ok (r0, sb) →
              Inv [] sb ∧ KLive sb ∧ sb.regions = sa.regions := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ _ h1 h2 _ h3; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact ⟨h1, h2, rfl⟩
            | succ rem ih =>
              intro k a0 sa sb r0 h1 h2 h3 h4
              rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h4
              cases hr : (Builder.row s.k1).run sa with | error _ => rw [hr] at h4; cases h4 | ok pr =>
                rw [hr] at h4; dsimp only at h4; rw [bm_run_pure] at h4; dsimp only at h4
                obtain ⟨ha, hb, _, hd⟩ := kpres_row_forIn_const s.k1 h1 h2 h3 hr
                obtain ⟨ha', hb', hd'⟩ := ih (k + 1) _ ha hb (hd.symm ▸ h3) h4
                exact ⟨ha', hb', hd'.trans hd⟩
          have hOut : ∀ (rem k : ℕ) (a0 : Array (Array ℕ)) {sa sb : St} {r0 : Array (Array ℕ)},
              Inv [] sa → KLive sa → s.k1 < sa.regions.size →
              (forIn (m := BM) (List.range' k rem 1) a0 fun _ k1 => do
                let plane ← forIn [0:64] (#[] : Array ℕ) fun _ pl => do let r ← Builder.row s.k1; pure (ForInStep.yield (pl.push r))
                pure (ForInStep.yield (k1.push plane))).run sa = .ok (r0, sb) →
              Inv [] sb ∧ KLive sb := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ _ h1 h2 _ h3; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact ⟨h1, h2⟩
            | succ rem ih =>
              intro k a0 sa sb r0 h1 h2 h3 h4
              rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h4
              cases hp' : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with | error _ => rw [hp'] at h4; cases h4 | ok pp' =>
                rw [hp'] at h4; dsimp only at h4; rw [bm_run_pure] at h4; dsimp only at h4
                rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hp'
                obtain ⟨ha, hb, hd⟩ := hIn _ _ _ h1 h2 h3 hp'
                exact ih (k + 1) _ ha hb (hd.symm ▸ h3) h4
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk1
          exact hOut _ _ _ hI1 hK1 (hreg1.symm ▸ hI.k1Ok.1) hk1
        exact (roundRows_post_klive_pmono pk0.1 pk1.1 h).1 hK1'.2
  pmono {s s' a} h := by
    unfold Builder.roundRows at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    have hRowM : ∀ (reg : ℕ) (rem k : ℕ) (a0 : Array ℕ) {sa sb : St} {r0 : Array ℕ},
        (forIn (m := BM) (List.range' k rem 1) a0 fun _ a => do let r ← Builder.row reg; pure (ForInStep.yield (a.push r))).run sa = .ok (r0, sb) → ProducedMono sa sb := by
      intro reg rem; induction rem with
      | zero => intro _ _ _ _ _ h1; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact producedMono_refl _
      | succ rem ih =>
        intro k a0 sa sb r0 h1; rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h1
        cases hr : (Builder.row reg).run sa with | error _ => rw [hr] at h1; cases h1 | ok pr =>
          rw [hr] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1; exact producedMono_trans ((kpres_row reg).pmono hr) (ih (k + 1) _ h1)
    cases hk0 : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run s with | error _ => rw [hk0] at h; cases h | ok pk0 =>
      rw [hk0] at h; dsimp only at h; rw [bm_run_bind] at h
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk0
      have hm0 := hRowM _ _ _ _ hk0
      cases hk1 : (forIn (m := BM) [1:planes] (#[] : Array (Array ℕ)) _).run pk0.2 with | error _ => rw [hk1] at h; cases h | ok pk1 =>
        rw [hk1] at h; dsimp only at h
        have hm1 : ProducedMono pk0.2 pk1.2 := by
          have hOut : ∀ (rem k : ℕ) (a0 : Array (Array ℕ)) {sa sb : St} {r0 : Array (Array ℕ)},
              (forIn (m := BM) (List.range' k rem 1) a0 fun _ k1 => do
                let plane ← forIn [0:64] (#[] : Array ℕ) fun _ pl => do let r ← Builder.row s.k1; pure (ForInStep.yield (pl.push r))
                pure (ForInStep.yield (k1.push plane))).run sa = .ok (r0, sb) → ProducedMono sa sb := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ _ h1; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact producedMono_refl _
            | succ rem ih =>
              intro k a0 sa sb r0 h1; rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h1
              cases hp' : (forIn (m := BM) [0:64] (#[] : Array ℕ) _).run sa with | error _ => rw [hp'] at h1; cases h1 | ok pp' =>
                rw [hp'] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hp'
                exact producedMono_trans (hRowM _ _ _ _ hp') (ih (k + 1) _ h1)
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hk1; exact hOut _ _ _ hk1
        exact producedMono_trans hm0 (producedMono_trans hm1 (roundRows_post_klive_pmono pk0.1 pk1.1 h).2)

private theorem preserves_get_row_bind {α : Type} (f : St → ℕ)
    (hf_skel : ∀ {s1 s2}, s1.skel = s2.skel → f s1 = f s2)
    (hf_inv : ∀ {Z s}, Inv Z s → f s < s.regions.size)
    (k : ℕ → BM α) (hk : ∀ r, Preserves (k r)) :
    Preserves (do let r ← Builder.row (f (← get)); k r) where
  mono {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr => rw [hr] at h; exact Nat.le_trans ((preserves_row_in _).1 hr).1 ((hk pr.1).mono h)
  prodStable {s s' a} h v hv := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h
      have h1 := ((preserves_row_in _).1 hr).1
      rw [(hk pr.1).prodStable h v (Nat.lt_of_lt_of_le hv h1), ((preserves_row_in _).1 hr).2.1 v hv]
  cellStable {s s' a} h q hq := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h
      have hq1 := ((preserves_row_in _).1 hr).2.2.1 q hq
      rw [(hk pr.1).cellStable h q (hq1 ▸ hq), hq1]
  spongeStable {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h
      obtain ⟨s1_le, s1_eq⟩ := ((preserves_row_in _).1 hr).2.2.2
      obtain ⟨s2_le, s2_eq⟩ := (hk pr.1).spongeStable h
      exact ⟨Nat.le_trans s1_le s2_le, fun i hi => by rw [s2_eq i (Nat.lt_of_lt_of_le hi s1_le), s1_eq i hi]⟩
  sim {Z s1 s2 s1' a} hI hR h hlt := by
    rw [bm_run_bind, bm_run_get] at h ⊢; dsimp only at h ⊢; rw [bm_run_bind] at h ⊢
    cases hr : (Builder.row (f s1)).run s1 with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h
      obtain ⟨s2m, hr2, hI1, hR1⟩ := (preserves_row_in _).2 hI hR (hf_inv hI) hr
      rw [← hf_skel hR.skel, hr2]; dsimp only
      exact (hk pr.1).sim hI1 hR1 h hlt

private theorem kpres_get_row_bind {α : Type} (f : St → ℕ)
    (hf_inv : ∀ {s}, Inv [] s → f s < s.regions.size)
    (k : ℕ → BM α) (hk : ∀ r, KPreserves (k r)) :
    KPreserves (do let r ← Builder.row (f (← get)); k r) where
  klive {s s' a} hI hK h hlt := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h
      obtain ⟨hI1, hK1, _, _⟩ := kpres_row_forIn_const _ hI hK (hf_inv hI) hr
      exact (hk pr.1).klive hI1 hK1 h hlt
  pmono {s s' a} h := by
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h; rw [bm_run_bind] at h
    cases hr : (Builder.row (f s)).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr => rw [hr] at h; exact producedMono_trans ((kpres_row _).pmono hr) ((hk pr.1).pmono h)

theorem kpres_dMix (c : Array Val) : KPreserves (Builder.dMix c) := by
  unfold Builder.dMix
  have hInnerP : ∀ (x z : ℕ) (d : Array Val), Preserves (do
      let (r, slot) ← match ← Builder.poolPop with
        | some unit => pure unit
        | none => do
          let r ← Builder.row (← get).kd
          for u in [1:8] do Builder.poolPush (r, 2 * u)
          pure (r, 0)
      Builder.place r slot (c.getD (64 * ((x + 4) % 5) + z) 0)
      Builder.place r (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
      pure (ForInStep.yield (d.set! (64 * x + z) (← Builder.produce r slot)))) := fun x z d =>
    preserves_bind preserves_poolPop fun opt => by
      cases opt with
      | some u =>
        exact preserves_bind (preserves_pure u) fun ⟨r, slot⟩ =>
          preserves_bind (preserves_place _ _ _) fun _ =>
            preserves_bind (preserves_place _ _ _) fun _ =>
              preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
      | none =>
        exact preserves_get_row_bind St.kd skel_kd (fun hI => hI.kdOk) _ fun r =>
          preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_poolPush _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_pure (r, 0)) fun ⟨r, slot⟩ =>
              preserves_bind (preserves_place _ _ _) fun _ =>
                preserves_bind (preserves_place _ _ _) fun _ =>
                  preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
  have hInnerK : ∀ (x z : ℕ) (d : Array Val), KPreserves (do
      let (r, slot) ← match ← Builder.poolPop with
        | some unit => pure unit
        | none => do
          let r ← Builder.row (← get).kd
          for u in [1:8] do Builder.poolPush (r, 2 * u)
          pure (r, 0)
      Builder.place r slot (c.getD (64 * ((x + 4) % 5) + z) 0)
      Builder.place r (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
      pure (ForInStep.yield (d.set! (64 * x + z) (← Builder.produce r slot)))) := fun x z d =>
    kpres_bind preserves_poolPop kpres_poolPop fun opt => by
      cases opt with
      | some u =>
        exact kpres_bind (preserves_pure u) (kpres_pure u) fun ⟨r, slot⟩ =>
          kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
            kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
              kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _
      | none =>
        exact kpres_get_row_bind St.kd (fun hI => hI.kdOk) _ fun r =>
          kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_poolPush _) fun _ => preserves_pure _)
            (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_poolPush _) fun _ => preserves_pure _)
              (fun _ _ => kpres_bind (preserves_poolPush _) (kpres_poolPush _) fun _ => kpres_pure _))
            fun _ => kpres_bind (preserves_pure (r, 0)) (kpres_pure (r, 0)) fun ⟨r, slot⟩ =>
              kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
                kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ =>
                  kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _
  exact kpres_bind
    (preserves_forIn_range _ _ _ fun x d => preserves_bind (preserves_forIn_range _ _ _ fun z d => hInnerP x z d) fun _ => preserves_pure _)
    (kpres_forIn_range _ _ _
      (fun x d => preserves_bind (preserves_forIn_range _ _ _ fun z d => hInnerP x z d) fun _ => preserves_pure _)
      (fun x d => kpres_bind (preserves_forIn_range _ _ _ fun z d => hInnerP x z d) (kpres_forIn_range _ _ _ (fun z d => hInnerP x z d) (fun z d => hInnerK x z d)) fun _ => kpres_pure _))
    fun _ => kpres_pure _

/-- `Builder.place rw role v` sets `cell[rw * 2^logWidth + role]` in bounds and non-`NONE`, preserving `logWidth` and `producer`. -/
private theorem place_sets_cell {rw role : ℕ} {v : Val} {s s' : St}
    (hlt_pr : s.producer.size < NONE)
    (h : (Builder.place rw role v).run s = .ok ((), s')) :
    rw * 2 ^ s.logWidth + role < s'.cell.size ∧
    s'.cell.getD (rw * 2 ^ s.logWidth + role) NONE ≠ NONE ∧
    s'.cell.size = s.cell.size ∧
    s'.logWidth = s.logWidth ∧
    s'.producer.size = s.producer.size := by
  unfold Builder.place at h
  simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
  by_cases hrole : role < 2 ^ s.logWidth
  · simp only [hrole, ↓reduceIte] at h
    cases hc : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
    · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [hc] at h; simp only [↓reduceIte] at h
      cases hv : decide (v < s.producer.size)
      · rw [hv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [hv] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hlt : rw * 2 ^ s.logWidth + role < s.cell.size := by
          by_contra hge; simp [Array.getD, hge] at hc; exact absurd hc (by decide)
        have hvlt : v < s.producer.size := of_decide_eq_true hv
        refine ⟨by simp [hlt], ?_, by simp, rfl, rfl⟩
        rw [array_getD_set!_eq _ _ _ _ hlt]; exact Nat.ne_of_lt (Nat.lt_trans hvlt hlt_pr)
  · simp only [hrole, ↓reduceIte] at h; cases h

private theorem k0Roles_0_ne_spare : Builder.k0Roles.getD 0 .forward ≠ Builder.spare := by
  simp only [Builder.k0Roles, Builder.spare, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range', Pure.pure]
  decide

private theorem k0Roles_5_ne_spare : Builder.k0Roles.getD 5 .forward ≠ Builder.spare := by
  simp only [Builder.k0Roles, Builder.spare, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range', Pure.pure]
  decide

/-- Phase 2 (`for z in [0:64]`) of a Keccak round preserves `Inv []`, `KLive`, `ProducedMono`, and `RowMono`. -/
private theorem kpres_permute_zLoop (k0 : Array ℕ) (rc : UInt64) (planesJ : ℕ)
    {sa sb : St} {res : Array Val × Array Val}
    (hIa : Inv [] sa) (hKa : KLive sa) (hltb : sb.producer.size < NONE)
    (hk0a : ∀ z < 64, k0.getD z 0 < sa.rowRegion.size ∧ sa.rowRegion.getD (k0.getD z 0) 0 = sa.k0)
    (hcells : ∀ z < 64, sa.cell.getD (k0.getD z 0 * 2 ^ sa.logWidth + 0) 0 ≠ NONE ∧
      sa.cell.getD (k0.getD z 0 * 2 ^ sa.logWidth + 5) 0 ≠ NONE)
    (h1 : (forIn (m := BM) [0:64] (Array.replicate 1600 NONE, Array.replicate 320 NONE) fun z st => do
      let rw := k0.getD z 0
      if rc >>> z.toUInt64 &&& 1 == 1 then
        Builder.setKappa rw 0 1
        Builder.setKappa rw 5 1
      let mut out := st.1
      let mut p := st.2
      for x in [0:5] do
        out := out.set! (64 * x + z) (← Builder.produce rw x)
        if planesJ > 1 then
          p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
      pure (ForInStep.yield (out, p))).run sa = .ok (res, sb)) :
    Inv [] sb ∧ KLive sb ∧ ProducedMono sa sb ∧ RowMono sa sb := by
  have hInvSetK : ∀ {rw r' : ℕ} {sA sB : St},
      Inv [] sA → sA.rowRegion.getD rw 0 = sA.k0 → (r' = 0 ∨ r' = 5) →
      (Builder.setKappa rw r' 1).run sA = .ok ((), sB) → Inv [] sB ∧ RowMono sA sB ∧ sB.cell = sA.cell := by
    intro rw r' sA sB hIA hrr hr' hS
    have hrm := rowMono_setKappa hS
    unfold Builder.setKappa at hS; simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at hS
    by_cases hrole : r' < 2 ^ sA.logWidth
    · simp only [hrole, ↓reduceIte] at hS
      cases he : Builder.isExpr ((sA.regions.getD (sA.rowRegion.getD rw 0) default).roles.getD r' .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hS; cases hS
      · simp only [he, ↓reduceIte] at hS
        cases hb : ((1 : K) != 0)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩; exact ⟨hIA, hrm, rfl⟩
        · simp only [hb, ↓reduceIte, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩
          refine ⟨{ hIA with
            kSize := by simp [hIA.kSize]
            zProt := fun _ hp => by cases hp
            spareKappaZero := fun p hpd hfm => by
              by_cases heq : p = rw * 2 ^ sA.logWidth + r'
              · subst heq
                exfalso
                have hw : 0 < 2 ^ sA.logWidth := Nat.two_pow_pos _
                have hfm' : St.formulaAtRaw { sA with kappa := sA.kappa.set! (rw * 2 ^ sA.logWidth + r') 1 } (rw * 2 ^ sA.logWidth + r') = Builder.k0Roles.getD r' .forward := by
                  unfold St.formulaAtRaw; dsimp only
                  rw [Nat.mul_comm rw, Nat.mul_add_div hw, Nat.div_eq_of_lt hrole, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hrole, hrr, hIA.k0Ok.2]
                rw [hfm'] at hfm
                rcases hr' with rfl | rfl
                · exact k0Roles_0_ne_spare hfm
                · exact k0Roles_5_ne_spare hfm
              · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hIA.spareKappaZero p hpd hfm }, hrm, rfl⟩
    · simp only [hrole, ↓reduceIte] at hS; cases hS
  have hSetKM : ∀ {rw' r' : ℕ} {sA sB : St}, (Builder.setKappa rw' r' 1).run sA = .ok ((), sB) → sA.producer.size = sB.producer.size := by
    intro rw' r' sA sB hS; unfold Builder.setKappa at hS; simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at hS
    by_cases hrole : r' < 2 ^ sA.logWidth
    · simp only [hrole, ↓reduceIte] at hS
      cases he : Builder.isExpr ((sA.regions.getD (sA.rowRegion.getD rw' 0) default).roles.getD r' .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hS; cases hS
      · simp only [he, ↓reduceIte] at hS
        cases hb : ((1 : K) != 0)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩; rfl
        · simp only [hb, ↓reduceIte, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩; rfl
    · simp only [hrole, ↓reduceIte] at hS; cases hS
  have hProdCell : ∀ {rw' r' : ℕ} {sA sB : St} {v : Val}, (Builder.produce rw' r').run sA = .ok (v, sB) → sB.cell = sA.cell := by
    intro rw' r' sA sB v hp; unfold Builder.produce Builder.newValue at hp
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at hp
    by_cases hrole : r' < 2 ^ sA.logWidth
    · simp only [hrole, ↓reduceIte] at hp
      cases he : Builder.isExpr ((sA.regions.getD (sA.rowRegion.getD rw' 0) default).roles.getD r' .forward)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
      · simp only [he, ↓reduceIte] at hp
        cases hpd : (sA.produced.getD (rw' * 2 ^ sA.logWidth + r') 0 == NONE)
        · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        · simp only [hpd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩; rfl
    · simp only [hrole, ↓reduceIte] at hp; cases hp
  have hListM : ∀ (xs : List ℕ) (a0 : Array Val × Array Val) {sA sB : St} {rA : Array Val × Array Val},
      (forIn (m := BM) xs a0 fun z st => do
        let rw := k0.getD z 0
        if rc >>> z.toUInt64 &&& 1 == 1 then
          Builder.setKappa rw 0 1
          Builder.setKappa rw 5 1
        let mut out := st.1
        let mut p := st.2
        for x in [0:5] do
          out := out.set! (64 * x + z) (← Builder.produce rw x)
          if planesJ > 1 then
            p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
        pure (ForInStep.yield (out, p))).run sA = .ok (rA, sB) → sA.producer.size ≤ sB.producer.size := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact Nat.le_refl _
    | cons z zs ih' =>
      intro a0 sA sB rA h'; rw [List.forIn_cons, StateT.run_bind] at h'
      have hxP := preserves_forIn_range [0:5] a0 (fun x st' => do
        let v ← Builder.produce (k0.getD z 0) x
        let out := st'.1.set! (64 * x + z) v
        if planesJ > 1 then
          let pv ← Builder.produce (k0.getD z 0) (5 + x)
          pure (ForInStep.yield (out, st'.2.set! (64 * x + z) pv))
        else pure (ForInStep.yield (out, st'.2)))
        (fun x _ => preserves_bind (preserves_produce _ x) fun _ => by
          by_cases hpj : planesJ > 1
          · simp only [hpj, ↓reduceIte]; exact preserves_bind (preserves_produce _ (5 + x)) fun _ => preserves_pure _
          · simp only [hpj, ↓reduceIte]; exact preserves_pure _)
      by_cases hrc : (rc >>> z.toUInt64 &&& 1 == 1) = true
      · simp only [hrc, ↓reduceIte] at h'
        rw [StateT.run_bind] at h'
        cases hk1 : (Builder.setKappa (k0.getD z 0) 0 1).run sA with
        | error _ => rw [hk1, except_bind_error, except_bind_error] at h'; cases h'
        | ok pk1 =>
          rw [hk1, except_bind_ok] at h'; rw [StateT.run_bind] at h'
          cases hk2 : (Builder.setKappa (k0.getD z 0) 5 1).run pk1.2 with
          | error _ => rw [hk2, except_bind_error, except_bind_error] at h'; cases h'
          | ok pk2 =>
            rw [hk2, except_bind_ok] at h'; rw [StateT.run_bind] at h'
            cases hx : (forIn (m := BM) [0:5] a0 _).run pk2.2 with
            | error _ => rw [hx, except_bind_error, except_bind_error] at h'; cases h'
            | ok px =>
              rw [hx, except_bind_ok] at h'; rw [bm_run_pure, except_bind_ok] at h'; dsimp only at h'
              have h1 := hSetKM hk1; have h2 := hSetKM hk2; have h3 := hxP.mono hx; have h4 := ih' px.1 h'; omega
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h'
        rw [StateT.run_bind] at h'
        cases hx : (forIn (m := BM) [0:5] a0 _).run sA with
        | error _ => rw [hx, except_bind_error, except_bind_error] at h'; cases h'
        | ok px =>
          rw [hx, except_bind_ok] at h'; rw [bm_run_pure, except_bind_ok] at h'; dsimp only at h'
          exact Nat.le_trans (hxP.mono hx) (ih' px.1 h')
  have hAux : ∀ (rem k : ℕ) (acc : Array Val × Array Val) {sc sd : St} {r0 : Array Val × Array Val},
      k + rem = 64 → Inv [] sc → KLive sc → sd.producer.size < NONE →
      (∀ z < 64, k0.getD z 0 < sc.rowRegion.size ∧ sc.rowRegion.getD (k0.getD z 0) 0 = sc.k0) →
      (∀ z < 64, sc.cell.getD (k0.getD z 0 * 2 ^ sc.logWidth + 0) 0 ≠ NONE ∧
        sc.cell.getD (k0.getD z 0 * 2 ^ sc.logWidth + 5) 0 ≠ NONE) →
      (forIn (m := BM) (List.range' k rem 1) acc fun z st => do
        let rw := k0.getD z 0
        if rc >>> z.toUInt64 &&& 1 == 1 then
          Builder.setKappa rw 0 1
          Builder.setKappa rw 5 1
        let mut out := st.1
        let mut p := st.2
        for x in [0:5] do
          out := out.set! (64 * x + z) (← Builder.produce rw x)
          if planesJ > 1 then
            p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
        pure (ForInStep.yield (out, p))).run sc = .ok (r0, sd) →
      Inv [] sd ∧ KLive sd ∧ ProducedMono sc sd ∧ RowMono sc sd := by
    intro rem; induction rem with
    | zero =>
      intro k acc sc sd r0 _ hIc hKc _ _ _ h2
      simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨_, rfl⟩; exact ⟨hIc, hKc, producedMono_refl _, rowMono_refl _⟩
    | succ rem ih =>
      intro k acc sc sd r0 hk hIc hKc hltd hk0c hcellc h2
      rw [List.range'_succ, List.forIn_cons, StateT.run_bind] at h2
      set rw := k0.getD k 0
      have hXLoopP : Preserves (forIn (m := BM) [0:5] acc fun x st => do
          let v ← Builder.produce rw x
          let out := st.1.set! (64 * x + k) v
          if planesJ > 1 then
            let pv ← Builder.produce rw (5 + x)
            pure (ForInStep.yield (out, st.2.set! (64 * x + k) pv))
          else pure (ForInStep.yield (out, st.2))) :=
        preserves_forIn_range _ _ _ fun x _ =>
          preserves_bind (preserves_produce rw x) fun _ => by
            by_cases hpj : planesJ > 1
            · simp only [hpj, ↓reduceIte]; exact preserves_bind (preserves_produce rw (5 + x)) fun _ => preserves_pure _
            · simp only [hpj, ↓reduceIte]; exact preserves_pure _
      have hXLoopK : KPreserves (forIn (m := BM) [0:5] acc fun x st => do
          let v ← Builder.produce rw x
          let out := st.1.set! (64 * x + k) v
          if planesJ > 1 then
            let pv ← Builder.produce rw (5 + x)
            pure (ForInStep.yield (out, st.2.set! (64 * x + k) pv))
          else pure (ForInStep.yield (out, st.2))) :=
        kpres_forIn_range _ _ _
          (fun x _ => preserves_bind (preserves_produce rw x) fun _ => by
            by_cases hpj : planesJ > 1
            · simp only [hpj, ↓reduceIte]; exact preserves_bind (preserves_produce rw (5 + x)) fun _ => preserves_pure _
            · simp only [hpj, ↓reduceIte]; exact preserves_pure _)
          (fun x _ => kpres_bind (preserves_produce rw x) (kpres_produce rw x) fun _ => by
            by_cases hpj : planesJ > 1
            · simp only [hpj, ↓reduceIte]; exact kpres_bind (preserves_produce rw (5 + x)) (kpres_produce rw (5 + x)) fun _ => kpres_pure _
            · simp only [hpj, ↓reduceIte]; exact kpres_pure _)
      have hXMeta : ∀ {se sf : St} {a0 : Array Val × Array Val},
          (forIn (m := BM) [0:5] acc fun x st => do
            let v ← Builder.produce rw x
            let out := st.1.set! (64 * x + k) v
            if planesJ > 1 then
              let pv ← Builder.produce rw (5 + x)
              pure (ForInStep.yield (out, st.2.set! (64 * x + k) pv))
            else pure (ForInStep.yield (out, st.2))).run se = .ok (a0, sf) →
          RowMono se sf ∧ sf.cell = se.cell := by
        intro se sf a0 hx
        have hAuxX : ∀ (rem' x0 : ℕ) (st0 : Array Val × Array Val) {sA sB : St} {rA : Array Val × Array Val},
            (forIn (m := BM) (List.range' x0 rem' 1) st0 fun x st => do
              let v ← Builder.produce rw x
              let out := st.1.set! (64 * x + k) v
              if planesJ > 1 then
                let pv ← Builder.produce rw (5 + x)
                pure (ForInStep.yield (out, st.2.set! (64 * x + k) pv))
              else pure (ForInStep.yield (out, st.2))).run sA = .ok (rA, sB) →
            RowMono sA sB ∧ sB.cell = sA.cell := by
          intro rem'; induction rem' with
          | zero => intro _ _ _ _ _ h'; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact ⟨rowMono_refl _, rfl⟩
          | succ rem' ih' =>
            intro x0 st0 sA sB rA h'; rw [List.range'_succ, List.forIn_cons, StateT.run_bind] at h'
            cases hs : (do
              let v ← Builder.produce rw x0
              let out := st0.1.set! (64 * x0 + k) v
              if planesJ > 1 then
                let pv ← Builder.produce rw (5 + x0)
                pure (ForInStep.yield (out, st0.2.set! (64 * x0 + k) pv))
              else pure (ForInStep.yield (out, st0.2))).run sA with
            | error _ => rw [hs, except_bind_error] at h'; cases h'
            | ok ps =>
              rw [hs, except_bind_ok] at h'; dsimp only at h'
              have hstep : RowMono sA ps.2 ∧ ps.2.cell = sA.cell ∧ ∃ b', ps.1 = .yield b' := by
                rw [bm_run_bind] at hs
                cases hp1 : (Builder.produce rw x0).run sA with | error _ => rw [hp1] at hs; cases hs | ok pp1 =>
                  rw [hp1] at hs; dsimp only at hs
                  have hce1 := hProdCell hp1
                  by_cases hpj : planesJ > 1
                  · simp only [hpj, ↓reduceIte] at hs; rw [bm_run_bind] at hs
                    cases hp2 : (Builder.produce rw (5 + x0)).run pp1.2 with | error _ => rw [hp2] at hs; cases hs | ok pp2 =>
                      rw [hp2] at hs; simp only [bm_run_pure, Except.ok.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                      exact ⟨rowMono_trans (rowMono_produce hp1) (rowMono_produce hp2), (hProdCell hp2).trans hce1, _, rfl⟩
                  · simp only [hpj, ↓reduceIte, bm_run_pure, Except.ok.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                    exact ⟨rowMono_produce hp1, hce1, _, rfl⟩
              obtain ⟨rm1, c1, b', hpy⟩ := hstep
              rw [hpy] at h'
              obtain ⟨rm3, c3⟩ := ih' (x0 + 1) b' h'
              exact ⟨rowMono_trans rm1 rm3, c3.trans c1⟩
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hx; exact hAuxX _ _ _ hx
      have hFinishStep : ∀ {sm : St} {px : (Array Val × Array Val) × St},
          Inv [] sm → KLive sm → ProducedMono sc sm → RowMono sc sm → sm.cell = sc.cell →
          (forIn (m := BM) [0:5] acc fun x st => do
            let v ← Builder.produce rw x
            let out := st.1.set! (64 * x + k) v
            if planesJ > 1 then
              let pv ← Builder.produce rw (5 + x)
              pure (ForInStep.yield (out, st.2.set! (64 * x + k) pv))
            else pure (ForInStep.yield (out, st.2))).run sm = .ok px →
          (forIn (m := BM) (List.range' (k + 1) rem 1) px.1 fun z st => do
            let rw := k0.getD z 0
            if rc >>> z.toUInt64 &&& 1 == 1 then
              Builder.setKappa rw 0 1
              Builder.setKappa rw 5 1
            let mut out := st.1
            let mut p := st.2
            for x in [0:5] do
              out := out.set! (64 * x + z) (← Builder.produce rw x)
              if planesJ > 1 then
                p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
            pure (ForInStep.yield (out, p))).run px.2 = .ok (r0, sd) →
          Inv [] sd ∧ KLive sd ∧ ProducedMono sc sd ∧ RowMono sc sd := by
        intro sm px hI1 hK1 hpm1 hrm1 hc1 hx hrest
        have hltx : px.2.producer.size < NONE := Nat.lt_of_le_of_lt (hListM _ px.1 hrest) hltd
        obtain ⟨_, _, hI2, _⟩ := hXLoopP.sim hI1 (stRel_nil_refl _) hx hltx
        have hK2 := hXLoopK.klive hI1 hK1 hx hltx
        have hpm2 := hXLoopK.pmono hx
        obtain ⟨hrm2, hc2⟩ := hXMeta hx
        have hrm12 := rowMono_trans hrm1 hrm2
        have hk0_2 : ∀ z < 64, k0.getD z 0 < px.2.rowRegion.size ∧ px.2.rowRegion.getD (k0.getD z 0) 0 = px.2.k0 := fun z hz =>
          ⟨Nat.lt_of_lt_of_le (hk0c z hz).1 hrm12.1, by rw [hrm12.2.1 _ (hk0c z hz).1, hrm12.2.2.1]; exact (hk0c z hz).2⟩
        have hcell_2 : ∀ z < 64, px.2.cell.getD (k0.getD z 0 * 2 ^ px.2.logWidth + 0) 0 ≠ NONE ∧
            px.2.cell.getD (k0.getD z 0 * 2 ^ px.2.logWidth + 5) 0 ≠ NONE := fun z hz => by
          rw [hc2, hc1, hrm12.2.2.2.2.2.1]; exact hcellc z hz
        obtain ⟨hI3, hK3, hpm3, hrm3⟩ := ih (k + 1) px.1 (by omega) hI2 hK2 hltd hk0_2 hcell_2 hrest
        exact ⟨hI3, hK3, producedMono_trans hpm1 (producedMono_trans hpm2 hpm3), rowMono_trans hrm12 hrm3⟩
      by_cases hrc : (rc >>> k.toUInt64 &&& 1 == 1) = true
      · simp only [hrc, ↓reduceIte] at h2
        rw [StateT.run_bind] at h2
        cases hk1 : (Builder.setKappa rw 0 1).run sc with
        | error _ => rw [hk1, except_bind_error, except_bind_error] at h2; cases h2
        | ok pk1 =>
          rw [hk1, except_bind_ok] at h2; rw [StateT.run_bind] at h2
          cases hk2 : (Builder.setKappa rw 5 1).run pk1.2 with
          | error _ => rw [hk2, except_bind_error, except_bind_error] at h2; cases h2
          | ok pk2 =>
            rw [hk2, except_bind_ok] at h2; rw [StateT.run_bind] at h2
            cases hx : (forIn (m := BM) [0:5] acc _).run pk2.2 with
            | error _ => rw [hx, except_bind_error, except_bind_error] at h2; cases h2
            | ok px =>
              rw [hx, except_bind_ok] at h2; rw [bm_run_pure, except_bind_ok] at h2; dsimp only at h2
              obtain ⟨hI1, hrm1, hc1⟩ := hInvSetK hIc (hk0c k (by omega)).2 (.inl rfl) hk1
              have hrr1 : pk1.2.rowRegion.getD rw 0 = pk1.2.k0 := by
                rw [hrm1.2.1 rw (hk0c k (by omega)).1, hrm1.2.2.1]; exact (hk0c k (by omega)).2
              obtain ⟨hI2, hrm2, hc2⟩ := hInvSetK hI1 hrr1 (.inr rfl) hk2
              obtain ⟨hK1, hpm1⟩ := kpres_setKappa_of_cell hKc (hcellc k (by omega)).1 hk1
              obtain ⟨hK2, hpm2⟩ := kpres_setKappa_of_cell hK1 (by rw [hc1, hrm1.2.2.2.2.2.1]; exact (hcellc k (by omega)).2) hk2
              exact hFinishStep hI2 hK2 (producedMono_trans hpm1 hpm2) (rowMono_trans hrm1 hrm2) (hc2.trans hc1) hx h2
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h2
        rw [StateT.run_bind] at h2
        cases hx : (forIn (m := BM) [0:5] acc _).run sc with
        | error _ => rw [hx, except_bind_error, except_bind_error] at h2; cases h2
        | ok px =>
          rw [hx, except_bind_ok] at h2; rw [bm_run_pure, except_bind_ok] at h2; dsimp only at h2
          exact hFinishStep hIc hKc (producedMono_refl _) (rowMono_refl _) rfl hx h2
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  have hrg64 : List.range' ([0:64] : Std.Legacy.Range).start ([0:64] : Std.Legacy.Range).size ([0:64] : Std.Legacy.Range).step = List.range' 0 64 1 := by decide
  rw [hrg64] at h1
  exact hAux 64 0 _ rfl hIa hKa hltb hk0a hcells h1

/-- Single round of `Builder.permute` preserves `Inv []`, `KLive`, and `ProducedMono`. -/
private theorem kpres_permute_round (rounds : Array (Array ℕ × Array (Array ℕ))) (j : ℕ)
    (a c d : Array Val) (trA trC trD : Array (Array Val)) (trP : Array (Array (Array Val)))
    {s s' : St} {res : ForInStep (Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))}
    (hI : Inv [] s) (hK : KLive s) (hlt : s'.producer.size < NONE)
    (hk0Rows : ∀ z < 64, (rounds.getD j default).1.getD z 0 < s.rowRegion.size ∧ s.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = s.k0)
    (h : (do
      let rc := LeanVM.Parameters.keccakRC.getD j 0
      let (k0, k1) := rounds.getD j default
      let planesJ := 1 + k1.size
      let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
      for l in [0:25] do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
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
    Inv [] s' ∧ KLive s' ∧ ProducedMono s s' ∧ RowMono s s' := by
  set rc := LeanVM.Parameters.keccakRC.getD j 0
  set k0 := (rounds.getD j default).1
  set k1 := (rounds.getD j default).2
  set planesJ := 1 + k1.size
  set rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
  have hPlaceP : ∀ (l : ℕ), Preserves (if Builder.PI l / 5 < planesJ then
      forIn (m := BM) [0:64] () fun z _ => do
        let rw := rowOf (Builder.PI l / 5) ((z + rho l) % 64)
        Builder.place rw (Builder.PI l % 5) (a.getD (64 * l + z) 0)
        Builder.place rw (5 + Builder.PI l % 5) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())
    else pure ()) := fun l => by
    by_cases hlt' : Builder.PI l / 5 < planesJ
    · simp only [hlt', ↓reduceIte]
      exact preserves_forIn_range _ _ _ fun _ _ =>
        preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _
    · simp only [hlt', ↓reduceIte]; exact preserves_pure _
  have hPlaceK : ∀ (l : ℕ), KPreserves (if Builder.PI l / 5 < planesJ then
      forIn (m := BM) [0:64] () fun z _ => do
        let rw := rowOf (Builder.PI l / 5) ((z + rho l) % 64)
        Builder.place rw (Builder.PI l % 5) (a.getD (64 * l + z) 0)
        Builder.place rw (5 + Builder.PI l % 5) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())
    else pure ()) := fun l => by
    by_cases hlt' : Builder.PI l / 5 < planesJ
    · simp only [hlt', ↓reduceIte]
      exact kpres_forIn_range _ _ _
        (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
        (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _)
    · simp only [hlt', ↓reduceIte]; exact kpres_pure _
  have hPlaceAll : ∀ {sa sb : St} {u : Unit},
      Inv [] sa → KLive sa → sb.producer.size < NONE →
      (forIn (m := BM) [0:25] () fun l _ => do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())).run sa = .ok (u, sb) →
      Inv [] sb ∧ KLive sb ∧ ProducedMono sa sb ∧ RowMono sa sb ∧
      ∀ z < 64, sb.cell.getD (k0.getD z 0 * 2 ^ sb.logWidth + 0) 0 ≠ NONE ∧
        sb.cell.getD (k0.getD z 0 * 2 ^ sb.logWidth + 5) 0 ≠ NONE := by
    intro sa sb u hIa hKa hltb h1
    have hP25 := preserves_forIn_range [0:25] () (fun l _ => do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())) (fun l _ => by
          dsimp only; by_cases hlt' : Builder.PI l / 5 < planesJ
          · simp only [hlt', ↓reduceIte]
            exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
              preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
          · simp only [hlt', ↓reduceIte]; exact preserves_pure _)
    have hK25 := kpres_forIn_range [0:25] () (fun l _ => do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())) (fun l _ => by
          dsimp only; by_cases hlt' : Builder.PI l / 5 < planesJ
          · simp only [hlt', ↓reduceIte]
            exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
              preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
          · simp only [hlt', ↓reduceIte]; exact preserves_pure _)
        (fun l _ => by
          dsimp only; by_cases hlt' : Builder.PI l / 5 < planesJ
          · simp only [hlt', ↓reduceIte]
            exact kpres_bind
              (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
              (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
              fun _ => kpres_pure _
          · simp only [hlt', ↓reduceIte]; exact kpres_pure _)
    have hrm25 : RowMono sa sb :=
      rowMono_forIn_range [0:25] () _ (fun l _ sa' sb' _ h' => by
        dsimp only at h'
        by_cases hlt' : Builder.PI l / 5 < planesJ
        · simp only [hlt', ↓reduceIte] at h'; rw [bm_run_bind] at h'
          cases hz : (forIn (m := BM) [0:64] () _).run sa' with | error _ => rw [hz] at h'; cases h' | ok pz =>
            rw [hz] at h'; dsimp only at h'; rw [bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩
            exact rowMono_forIn_range [0:64] () _ (fun z _ sA sB _ h'' => by
              rw [bm_run_bind] at h''; cases hp1 : (Builder.place _ _ _).run sA with | error _ => rw [hp1] at h''; cases h'' | ok pp1 =>
                rw [hp1] at h''; dsimp only at h''; rw [bm_run_bind] at h''
                cases hp2 : (Builder.place _ _ _).run pp1.2 with | error _ => rw [hp2] at h''; cases h'' | ok pp2 =>
                  rw [hp2] at h''; dsimp only at h''; rw [bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩
                  exact rowMono_trans (rowMono_place hp1) (rowMono_place hp2)) hz
        · simp only [hlt', ↓reduceIte, bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩; exact rowMono_refl _) h1
    obtain ⟨_, _, hIb, _⟩ := hP25.sim hIa (stRel_nil_refl _) h1 hltb
    have hKb := hK25.klive hIa hKa h1 hltb
    have hpmb := hK25.pmono h1
    refine ⟨hIb, hKb, hpmb, hrm25, ?_⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
    have hrg25 : List.range' ([0:25] : Std.Legacy.Range).start ([0:25] : Std.Legacy.Range).size ([0:25] : Std.Legacy.Range).step = 0 :: List.range' 1 24 1 := by decide
    rw [hrg25, List.forIn_cons, bm_run_bind] at h1
    have hpi0 : Builder.PI 0 = 0 := by decide
    have hrho0 : rho 0 = 0 := by decide
    have h0lt : 0 < planesJ := by dsimp only [planesJ]; omega
    dsimp only at h1
    simp only [hpi0, Nat.zero_mod, Nat.zero_div, h0lt, ↓reduceIte, hrho0, Nat.add_zero] at h1
    rw [bm_run_bind] at h1
    cases hl0 : (forIn (m := BM) [0:64] () fun z _ => do
        let rw := rowOf 0 (z % 64)
        Builder.place rw 0 (a.getD (64 * 0 + z) 0)
        Builder.place rw (5 + 0) (d.getD (64 * (0 % 5) + z) 0)
        pure (ForInStep.yield ())).run sa with
    | error _ => rw [hl0] at h1; cases h1
    | ok pl0 =>
      rw [hl0] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1
      have hl0_spec : ∀ (rem k : ℕ) {sc sd : St} {u0 : Unit},
          k + rem = 64 → sc.producer.size < NONE →
          (∀ z < k, k0.getD z 0 * 2 ^ sc.logWidth + 0 < sc.cell.size ∧ sc.cell.getD (k0.getD z 0 * 2 ^ sc.logWidth + 0) NONE ≠ NONE ∧
            k0.getD z 0 * 2 ^ sc.logWidth + 5 < sc.cell.size ∧ sc.cell.getD (k0.getD z 0 * 2 ^ sc.logWidth + 5) NONE ≠ NONE) →
          (forIn (m := BM) (List.range' k rem 1) () fun z _ => do
            let rw := rowOf 0 (z % 64)
            Builder.place rw 0 (a.getD (64 * 0 + z) 0)
            Builder.place rw (5 + 0) (d.getD (64 * (0 % 5) + z) 0)
            pure (ForInStep.yield ())).run sc = .ok (u0, sd) →
          ∀ z < 64, k0.getD z 0 * 2 ^ sd.logWidth + 0 < sd.cell.size ∧ sd.cell.getD (k0.getD z 0 * 2 ^ sd.logWidth + 0) NONE ≠ NONE ∧
            k0.getD z 0 * 2 ^ sd.logWidth + 5 < sd.cell.size ∧ sd.cell.getD (k0.getD z 0 * 2 ^ sd.logWidth + 5) NONE ≠ NONE := by
        intro rem; induction rem with
        | zero =>
          intro k sc sd _ hk _ hprev h2
          have hkeq : k = 64 := by omega
          subst hkeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨_, rfl⟩; exact hprev
        | succ rem ih =>
          intro k sc sd _ hk hltc hprev h2
          rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_bind] at h2
          have hkmod : k % 64 = k := Nat.mod_eq_of_lt (by omega)
          have hrowk : rowOf 0 (k % 64) = k0.getD k 0 := by simp [rowOf, hkmod]
          rw [hrowk] at h2
          cases hp1 : (Builder.place (k0.getD k 0) 0 (a.getD (64 * 0 + k) 0)).run sc with
          | error _ => rw [hp1] at h2; cases h2
          | ok pp1 =>
            rw [hp1] at h2; dsimp only at h2; rw [bm_run_bind] at h2
            cases hp2 : (Builder.place (k0.getD k 0) (5 + 0) (d.getD (64 * (0 % 5) + k) 0)).run pp1.2 with
            | error _ => rw [hp2] at h2; cases h2
            | ok pp2 =>
              rw [hp2] at h2; dsimp only at h2; rw [bm_run_pure] at h2; dsimp only at h2
              obtain ⟨c1_lt, c1_ne, c1_sz, c1_lw, c1_pr⟩ := place_sets_cell hltc hp1
              obtain ⟨c2_lt, c2_ne, c2_sz, c2_lw, c2_pr⟩ := place_sets_cell (c1_pr.symm ▸ hltc) hp2
              have hcs1 := (preserves_place _ _ _).cellStable hp1
              have hcs2 := (preserves_place _ _ _).cellStable hp2
              refine ih (k + 1) (by omega) (by rw [c2_pr, c1_pr]; exact hltc) (fun z hz => ?_) h2
              by_cases heq : z = k
              · subst heq
                have c1_ne' : pp2.2.cell.getD (k0.getD z 0 * 2 ^ pp2.2.logWidth + 0) NONE ≠ NONE := by
                  rw [c2_lw, c1_lw, hcs2 _ (c1_lw ▸ c1_ne)]; exact c1_ne
                exact ⟨by rw [c2_lw, c1_lw, c2_sz]; exact c1_lt, c1_ne', by rw [c2_lw]; exact c2_lt, by rw [c2_lw]; exact c2_ne⟩
              · obtain ⟨a1, a2, a3, a4⟩ := hprev z (by omega)
                have a2' := hcs1 _ a2; have a2'' := hcs2 _ (a2' ▸ a2)
                have a4' := hcs1 _ a4; have a4'' := hcs2 _ (a4' ▸ a4)
                exact ⟨by rw [c2_lw, c1_lw, c2_sz, c1_sz]; exact a1, by rw [c2_lw, c1_lw, a2'', a2']; exact a2,
                       by rw [c2_lw, c1_lw, c2_sz, c1_sz]; exact a3, by rw [c2_lw, c1_lw, a4'', a4']; exact a4⟩
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl0
      have hrg64 : List.range' ([0:64] : Std.Legacy.Range).start ([0:64] : Std.Legacy.Range).size ([0:64] : Std.Legacy.Range).step = List.range' 0 64 1 := by decide
      rw [hrg64] at hl0
      have hlta : sa.producer.size < NONE := Nat.lt_of_le_of_lt hpmb.1 hltb
      have hcell0 := hl0_spec 64 0 rfl hlta (fun _ hz => by omega) hl0
      have hP24 := preserves_forIn_list (List.range' 1 24 1) () (fun l _ => do
          let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
          if yp < planesJ then
            for z in [0:64] do
              let rw := rowOf yp ((z + rho l) % 64)
              Builder.place rw xp (a.getD (64 * l + z) 0)
              Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
          pure (ForInStep.yield ())) (fun l _ _ => by
            dsimp only; by_cases hlt' : Builder.PI l / 5 < planesJ
            · simp only [hlt', ↓reduceIte]
              exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
                preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
            · simp only [hlt', ↓reduceIte]; exact preserves_pure _)
      have hrm24 : RowMono pl0.2 sb :=
        rowMono_forIn_list (List.range' 1 24 1) () _ (fun l _ _ _ _ _ h' => by
          by_cases hlt' : Builder.PI l / 5 < planesJ
          · simp only [hlt', ↓reduceIte] at h'; rw [bm_run_bind] at h'
            cases hz : (forIn (m := BM) [0:64] () _).run _ with | error _ => rw [hz] at h'; cases h' | ok pz =>
              rw [hz] at h'; dsimp only at h'; rw [bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩
              exact rowMono_forIn_range [0:64] () _ (fun z _ sa' sb' _ h'' => by
                rw [bm_run_bind] at h''; cases hp1 : (Builder.place _ _ _).run sa' with | error _ => rw [hp1] at h''; cases h'' | ok pp1 =>
                  rw [hp1] at h''; dsimp only at h''; rw [bm_run_bind] at h''
                  cases hp2 : (Builder.place _ _ _).run pp1.2 with | error _ => rw [hp2] at h''; cases h'' | ok pp2 =>
                    rw [hp2] at h''; dsimp only at h''; rw [bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩
                    exact rowMono_trans (rowMono_place hp1) (rowMono_place hp2)) hz
          · simp only [hlt', ↓reduceIte, bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩; exact rowMono_refl _) h1
      have hlw_eq : sb.logWidth = pl0.2.logWidth := hrm24.2.2.2.2.2.1
      have hcsz_le : pl0.2.cell.size ≤ sb.cell.size := by
        have hIpl : Inv [] pl0.2 := ((preserves_forIn_range [0:64] () _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _).sim hIa (stRel_nil_refl _) (by rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg64]; exact hl0) (Nat.lt_of_le_of_lt (hP24.mono h1) hltb)).choose_spec.2.1
        rw [hIb.cSize, hIpl.cSize]; exact Nat.mul_le_mul_right 16 hrm24.1
      intro z hz
      obtain ⟨c1_lt, c1_ne, c2_lt, c2_ne⟩ := hcell0 z hz
      have h1' : sb.cell.getD (k0.getD z 0 * 2 ^ sb.logWidth + 0) NONE ≠ NONE := by rw [hlw_eq, hP24.cellStable h1 _ c1_ne]; exact c1_ne
      have h2' : sb.cell.getD (k0.getD z 0 * 2 ^ sb.logWidth + 5) NONE ≠ NONE := by rw [hlw_eq, hP24.cellStable h1 _ c2_ne]; exact c2_ne
      have h1lt : k0.getD z 0 * 2 ^ sb.logWidth + 0 < sb.cell.size := by rw [hlw_eq]; exact Nat.lt_of_lt_of_le c1_lt hcsz_le
      have h2lt : k0.getD z 0 * 2 ^ sb.logWidth + 5 < sb.cell.size := by rw [hlw_eq]; exact Nat.lt_of_lt_of_le c2_lt hcsz_le
      simp only [Array.getD, h1lt, h2lt, ↓reduceDIte] at h1' h2' ⊢
      exact ⟨h1', h2'⟩
  -- Phase 2: `for z in [0:64]` preserves `Inv []`, `KLive`, `ProducedMono`, `RowMono`!
  have hZLoop := @kpres_permute_zLoop k0 rc planesJ
  -- Phase 3: `for yp in [1:planesJ]` + optional `dMix`!
  have hPlanesP : ∀ (p0 : Array Val) (out0 : Array Val), Preserves (forIn (m := BM) [1:planesJ] (out0, p0, #[p0]) fun yp st => do
      let mut out := st.1
      let mut p := st.2.1
      for z in [0:64] do
        let rw := (k1.getD (yp - 1) #[]).getD z 0
        for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
        for x in [0:5] do
          out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
          p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
      pure (ForInStep.yield (out, p, st.2.2.push p))) := fun p0 out0 =>
    preserves_forIn_range _ _ _ fun yp _ =>
      preserves_bind (preserves_forIn_range _ _ _ fun z _ =>
        preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
          preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
        fun _ => preserves_pure _
  have hPlanesK : ∀ (p0 : Array Val) (out0 : Array Val), KPreserves (forIn (m := BM) [1:planesJ] (out0, p0, #[p0]) fun yp st => do
      let mut out := st.1
      let mut p := st.2.1
      for z in [0:64] do
        let rw := (k1.getD (yp - 1) #[]).getD z 0
        for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
        for x in [0:5] do
          out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
          p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
      pure (ForInStep.yield (out, p, st.2.2.push p))) := fun p0 out0 =>
    kpres_forIn_range _ _ _
      (fun yp _ => preserves_bind (preserves_forIn_range _ _ _ fun z _ =>
        preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
          preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
        fun _ => preserves_pure _)
      (fun yp _ => kpres_bind
        (preserves_forIn_range _ _ _ fun z _ =>
          preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
        (kpres_forIn_range _ _ _
          (fun z _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
          (fun z _ => kpres_bind
            (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
            (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
              (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
            fun _ => kpres_bind
              (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
              (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
                (fun _ _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _))
              fun _ => kpres_pure _))
        fun _ => kpres_pure _)
  have hPlanesRM : ∀ (p0 : Array Val) (out0 : Array Val) {sa sb : St} {r0 : Array Val × Array Val × Array (Array Val)},
      (forIn (m := BM) [1:planesJ] (out0, p0, #[p0]) fun yp st => do
        let mut out := st.1
        let mut p := st.2.1
        for z in [0:64] do
          let rw := (k1.getD (yp - 1) #[]).getD z 0
          for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
          for x in [0:5] do
            out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
            p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
        pure (ForInStep.yield (out, p, st.2.2.push p))).run sa = .ok (r0, sb) → RowMono sa sb := fun p0 out0 =>
    rowMono_forIn_range _ _ _ fun yp _ sa' sb' _ h' => by
      rw [bm_run_bind] at h'
      cases hz : (forIn (m := BM) [0:64] _ _).run sa' with | error _ => rw [hz] at h'; cases h' | ok pz =>
        rw [hz] at h'; dsimp only at h'; rw [bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩
        exact rowMono_forIn_range [0:64] _ _ (fun z _ sA sB _ h'' => by
          rw [bm_run_bind] at h''
          cases h1' : (forIn (m := BM) [0:5] () _).run sA with | error _ => rw [h1'] at h''; cases h'' | ok p1' =>
            rw [h1'] at h''; dsimp only at h''; rw [bm_run_bind] at h''
            cases h2' : (forIn (m := BM) [0:5] _ _).run p1'.2 with | error _ => rw [h2'] at h''; cases h'' | ok p2' =>
              rw [h2'] at h''; dsimp only at h''; rw [bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩
              have rm1 := rowMono_forIn_range [0:5] () _ (fun _ _ _ _ _ h3 => by
                rw [bm_run_bind] at h3; cases hp' : (Builder.place _ _ _).run _ with | error _ => rw [hp'] at h3; cases h3 | ok pp' =>
                  rw [hp'] at h3; dsimp only at h3; rw [bm_run_pure] at h3; rcases h3 with ⟨_, rfl⟩; exact rowMono_place hp') h1'
              have rm2 := rowMono_forIn_range [0:5] _ _ (fun _ _ _ _ _ h3 => by
                rw [bm_run_bind] at h3; cases hp1 : (Builder.produce _ _).run _ with | error _ => rw [hp1] at h3; cases h3 | ok pp1 =>
                  rw [hp1] at h3; dsimp only at h3; rw [bm_run_bind] at h3
                  cases hp2 : (Builder.produce _ _).run pp1.2 with | error _ => rw [hp2] at h3; cases h3 | ok pp2 =>
                    rw [hp2] at h3; dsimp only at h3; rw [bm_run_pure] at h3; rcases h3 with ⟨_, rfl⟩; exact rowMono_trans (rowMono_produce hp1) (rowMono_produce hp2)) h2'
              exact rowMono_trans rm1 rm2) hz
  -- Now compose Phases 1, 2, 3, and optional `dMix`!
  rw [StateT.run_bind] at h
  cases hp1 : (forIn (m := BM) [0:25] () _).run s with
  | error _ => rw [hp1, except_bind_error] at h; cases h
  | ok pp1 =>
    rw [hp1, except_bind_ok] at h; rw [StateT.run_bind] at h
    cases hp2 : (forIn (m := BM) [0:64] (Array.replicate 1600 NONE, Array.replicate 320 NONE) _).run pp1.2 with
    | error _ => rw [hp2, except_bind_error] at h; cases h
    | ok pp2 =>
      rw [hp2, except_bind_ok] at h; dsimp only at h; rw [StateT.run_bind] at h
      cases hp3 : (forIn (m := BM) [1:planesJ] (pp2.1.1, pp2.1.2, #[pp2.1.2]) _).run pp2.2 with
      | error _ => rw [hp3, except_bind_error] at h; cases h
      | ok pp3 =>
        rw [hp3, except_bind_ok] at h
        have hlt3 : pp3.2.producer.size < NONE := by
          by_cases hj : j < 23
          · simp only [hj, ↓reduceIte, StateT.run_bind] at h
            cases hd : (Builder.dMix pp3.1.2.1).run pp3.2 with | error _ => rw [hd, except_bind_error] at h; cases h | ok pd =>
              rw [hd, except_bind_ok, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
              exact Nat.lt_of_le_of_lt ((preserves_dMix _).1.mono hd) hlt
          · simp only [hj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlt
        have hlt2 : pp2.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hPlanesP pp2.1.2 pp2.1.1).mono hp3) hlt3
        have hlt1 : pp1.2.producer.size < NONE := by
          have hpm2_le : pp1.2.producer.size ≤ pp2.2.producer.size := by
            have hSetKM : ∀ {rw' r' : ℕ} {sA sB : St}, (Builder.setKappa rw' r' 1).run sA = .ok ((), sB) → sA.producer.size = sB.producer.size := by
              intro rw' r' sA sB hS; unfold Builder.setKappa at hS; simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at hS
              by_cases hrole : r' < 2 ^ sA.logWidth
              · simp only [hrole, ↓reduceIte] at hS
                cases he : Builder.isExpr ((sA.regions.getD (sA.rowRegion.getD rw' 0) default).roles.getD r' .forward)
                · simp only [he, Bool.false_eq_true, ↓reduceIte] at hS; cases hS
                · simp only [he, ↓reduceIte] at hS
                  cases hb : ((1 : K) != 0)
                  · simp only [hb, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩; rfl
                  · simp only [hb, ↓reduceIte, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨_, rfl⟩; rfl
              · simp only [hrole, ↓reduceIte] at hS; cases hS
            have hAuxM : ∀ (xs : List ℕ) (acc0 : Array Val × Array Val) {sA sB : St} {rA : Array Val × Array Val},
                (forIn (m := BM) xs acc0 fun z st => do
                  let rw := k0.getD z 0
                  if rc >>> z.toUInt64 &&& 1 == 1 then
                    Builder.setKappa rw 0 1
                    Builder.setKappa rw 5 1
                  let mut out := st.1
                  let mut p := st.2
                  for x in [0:5] do
                    out := out.set! (64 * x + z) (← Builder.produce rw x)
                    if planesJ > 1 then
                      p := p.set! (64 * x + z) (← Builder.produce rw (5 + x))
                  pure (ForInStep.yield (out, p))).run sA = .ok (rA, sB) → sA.producer.size ≤ sB.producer.size := by
              intro xs; induction xs with
              | nil => intro _ _ _ _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact Nat.le_refl _
              | cons z zs ih' =>
                intro a0 sA sB rA h'; rw [List.forIn_cons, StateT.run_bind] at h'
                have hxP := preserves_forIn_range [0:5] a0 (fun x st' => do
                  let v ← Builder.produce (k0.getD z 0) x
                  let out := st'.1.set! (64 * x + z) v
                  if planesJ > 1 then
                    let pv ← Builder.produce (k0.getD z 0) (5 + x)
                    pure (ForInStep.yield (out, st'.2.set! (64 * x + z) pv))
                  else pure (ForInStep.yield (out, st'.2)))
                  (fun x _ => preserves_bind (preserves_produce _ x) fun _ => by
                    by_cases hpj : planesJ > 1
                    · simp only [hpj, ↓reduceIte]; exact preserves_bind (preserves_produce _ (5 + x)) fun _ => preserves_pure _
                    · simp only [hpj, ↓reduceIte]; exact preserves_pure _)
                by_cases hrc : (rc >>> z.toUInt64 &&& 1 == 1) = true
                · simp only [hrc, ↓reduceIte] at h'; rw [StateT.run_bind] at h'
                  cases hk1 : (Builder.setKappa (k0.getD z 0) 0 1).run sA with
                  | error _ => rw [hk1, except_bind_error, except_bind_error] at h'; cases h'
                  | ok pk1 =>
                    rw [hk1, except_bind_ok] at h'; rw [StateT.run_bind] at h'
                    cases hk2 : (Builder.setKappa (k0.getD z 0) 5 1).run pk1.2 with
                    | error _ => rw [hk2, except_bind_error, except_bind_error] at h'; cases h'
                    | ok pk2 =>
                      rw [hk2, except_bind_ok] at h'; rw [StateT.run_bind] at h'
                      cases hx : (forIn (m := BM) [0:5] a0 _).run pk2.2 with
                      | error _ => rw [hx, except_bind_error, except_bind_error] at h'; cases h'
                      | ok px =>
                        rw [hx, except_bind_ok] at h'; rw [bm_run_pure, except_bind_ok] at h'; dsimp only at h'
                        have h1 := hSetKM hk1; have h2 := hSetKM hk2; have h3 := hxP.mono hx; have h4 := ih' px.1 h'; omega
                · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h'; rw [StateT.run_bind] at h'
                  cases hx : (forIn (m := BM) [0:5] a0 _).run sA with
                  | error _ => rw [hx, except_bind_error, except_bind_error] at h'; cases h'
                  | ok px =>
                    rw [hx, except_bind_ok] at h'; rw [bm_run_pure, except_bind_ok] at h'; dsimp only at h'
                    exact Nat.le_trans (hxP.mono hx) (ih' px.1 h')
            have hp2' := hp2; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hp2'
            exact hAuxM _ _ hp2'
          exact Nat.lt_of_le_of_lt hpm2_le hlt2
        obtain ⟨hI1, hK1, hpm1, hrm1, hcells1⟩ := hPlaceAll hI hK hlt1 hp1
        have hk0_1 : ∀ z < 64, k0.getD z 0 < pp1.2.rowRegion.size ∧ pp1.2.rowRegion.getD (k0.getD z 0) 0 = pp1.2.k0 := fun z hz =>
          ⟨Nat.lt_of_lt_of_le (hk0Rows z hz).1 hrm1.1, by rw [hrm1.2.1 _ (hk0Rows z hz).1, hrm1.2.2.1]; exact (hk0Rows z hz).2⟩
        obtain ⟨hI2, hK2, hpm2, hrm2⟩ := hZLoop hI1 hK1 hlt2 hk0_1 hcells1 hp2
        obtain ⟨_, _, hI3, _⟩ := (hPlanesP pp2.1.2 pp2.1.1).sim hI2 (stRel_nil_refl _) hp3 hlt3
        have hK3 := (hPlanesK pp2.1.2 pp2.1.1).klive hI2 hK2 hp3 hlt3
        have hpm3 := (hPlanesK pp2.1.2 pp2.1.1).pmono hp3
        have hrm3 := hPlanesRM pp2.1.2 pp2.1.1 hp3
        by_cases hj : j < 23
        · simp only [hj, ↓reduceIte, StateT.run_bind] at h
          cases hd : (Builder.dMix pp3.1.2.1).run pp3.2 with | error _ => rw [hd, except_bind_error] at h; cases h | ok pd =>
            rw [hd, except_bind_ok, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
            obtain ⟨_, _, hI4, _⟩ := (preserves_dMix _).1.sim hI3 (stRel_nil_refl _) hd hlt
            have hK4 := (kpres_dMix _).klive hI3 hK3 hd hlt
            have hpm4 := (kpres_dMix _).pmono hd
            have hrm4 := (preserves_dMix _).2 hd
            exact ⟨hI4, hK4, producedMono_trans hpm1 (producedMono_trans hpm2 (producedMono_trans hpm3 hpm4)),
              rowMono_trans hrm1 (rowMono_trans hrm2 (rowMono_trans hrm3 hrm4))⟩
        · simp only [hj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact ⟨hI3, hK3, producedMono_trans hpm1 (producedMono_trans hpm2 hpm3), rowMono_trans hrm1 (rowMono_trans hrm2 hrm3)⟩

theorem pmono_forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x b {s s' : St} {r}, (f x b).run s = .ok (r, s') → ProducedMono s s') :
    ∀ {s s' : St} {b' : β}, (forIn (m := BM) xs init f).run s = .ok (b', s') → ProducedMono s s' := by
  induction xs generalizing init with
  | nil => intro s s' b' h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact producedMono_refl _
  | cons x xs ih =>
    intro s s' b' h; rw [List.forIn_cons, StateT.run_bind] at h
    cases h1 : (f x init).run s with
    | error _ => rw [h1, except_bind_error] at h; cases h
    | ok p1 =>
      rw [h1, except_bind_ok] at h
      have hm1 := hf x init h1
      cases hp : p1.1 with
      | done b1 => rw [hp, bm_run_pure] at h; rcases h with ⟨_, rfl⟩; exact hm1
      | yield b1 => rw [hp] at h; exact producedMono_trans hm1 (ih b1 h)

private theorem kpres_permute_round_pmono
    (rounds : Array (Array ℕ × Array (Array ℕ))) (j : ℕ)
    (a c d : Array Val) (trA trC trD : Array (Array Val)) (trP : Array (Array (Array Val)))
    {s s' : St} {res : ForInStep (Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))}
    (h : (do
      let rc := LeanVM.Parameters.keccakRC.getD j 0
      let (k0, k1) := rounds.getD j default
      let planesJ := 1 + k1.size
      let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
      for l in [0:25] do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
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
    ProducedMono s s' := by
  set rc := LeanVM.Parameters.keccakRC.getD j 0
  set k0 := (rounds.getD j default).1
  set k1 := (rounds.getD j default).2
  set planesJ := 1 + k1.size
  rw [StateT.run_bind] at h
  cases ha1 : (forIn (m := BM) [0:25] () _).run s with
  | error _ => rw [ha1, except_bind_error] at h; cases h
  | ok pa1 =>
    rw [ha1, except_bind_ok] at h; rw [StateT.run_bind] at h
    cases ha2 : (forIn (m := BM) [0:64] (Array.replicate 1600 NONE, Array.replicate 320 NONE) _).run pa1.2 with
    | error _ => rw [ha2, except_bind_error] at h; cases h
    | ok pa2 =>
      rw [ha2, except_bind_ok] at h; dsimp only at h; rw [StateT.run_bind] at h
      cases ha3 : (forIn (m := BM) [1:planesJ] (pa2.1.1, pa2.1.2, #[pa2.1.2]) _).run pa2.2 with
      | error _ => rw [ha3, except_bind_error] at h; cases h
      | ok pa3 =>
        rw [ha3, except_bind_ok] at h
        have m1 : ProducedMono s pa1.2 :=
          (kpres_forIn_range [0:25] () _ (fun l _ => by
              dsimp only; by_cases hl : Builder.PI l / 5 < 1 + (rounds.getD j default).2.size
              · simp only [hl, ↓reduceIte]; exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
              · simp only [hl, ↓reduceIte]; exact preserves_pure _)
            (fun l _ => by
              dsimp only; by_cases hl : Builder.PI l / 5 < 1 + (rounds.getD j default).2.size
              · simp only [hl, ↓reduceIte]
                exact kpres_bind
                  (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                  (kpres_forIn_range _ _ _
                    (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                    (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                  fun _ => kpres_pure _
              · simp only [hl, ↓reduceIte]; exact kpres_pure _)).pmono ha1
        have m2 : ProducedMono pa1.2 pa2.2 := by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ha2
          refine pmono_forIn_list _ _ _ (fun z st sc sd rC h'' => ?_) ha2
          have hm_sk : ∀ {r' : ℕ} {sA sB : St}, (Builder.setKappa (k0.getD z 0) r' 1).run sA = .ok ((), sB) → ProducedMono sA sB := by
            intro r' sA sB hS; unfold Builder.setKappa at hS
            simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need] at hS
            by_cases h1 : r' < 2 ^ sA.logWidth
            · simp only [h1, ↓reduceIte] at hS
              cases h2 : Builder.isExpr ((sA.regions.getD (sA.rowRegion.getD (k0.getD z 0) 0) default).roles.getD r' .forward)
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hS; cases hS
              · simp only [h2, ↓reduceIte] at hS
                have h3 : ((1 : K) != 0) = true := by decide
                simp only [h3, ↓reduceIte, bm_run_modify] at hS; rcases hS with ⟨_, rfl⟩; exact producedMono_refl _
            · simp only [h1, ↓reduceIte] at hS; cases hS
          have hmx_step : ∀ {sA sB : St} {rX : Array Val × Array Val}, (forIn (m := BM) [0:5] st fun x st0 => do
              let mut out := st0.1; let mut p := st0.2
              out := out.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
              if planesJ > 1 then p := p.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))
              pure (ForInStep.yield (out, p))).run sA = .ok (rX, sB) → ProducedMono sA sB :=
            (kpres_forIn_range [0:5] st _
              (fun x' _ => preserves_bind (preserves_produce _ x') fun _ => by
                by_cases hpj : planesJ > 1
                · simp only [hpj, ↓reduceIte]; exact preserves_bind (preserves_produce _ (5 + x')) fun _ => preserves_pure _
                · simp only [hpj, ↓reduceIte]; exact preserves_pure _)
              (fun x' _ => kpres_bind (preserves_produce _ x') (kpres_produce _ x') fun _ => by
                by_cases hpj : planesJ > 1
                · simp only [hpj, ↓reduceIte]; exact kpres_bind (preserves_produce _ (5 + x')) (kpres_produce _ (5 + x')) fun _ => kpres_pure _
                · simp only [hpj, ↓reduceIte]; exact kpres_pure _)).pmono
          by_cases hrc : (rc >>> z.toUInt64 &&& 1 == 1) = true
          · simp only [hrc, ↓reduceIte, StateT.run_bind] at h''
            cases hk1 : (Builder.setKappa (k0.getD z 0) 0 1).run sc with | error _ => rw [hk1, except_bind_error] at h''; cases h'' | ok pk1 =>
              rw [hk1, except_bind_ok] at h''
              cases hk2 : (Builder.setKappa (k0.getD z 0) 5 1).run pk1.2 with | error _ => rw [hk2, except_bind_error] at h''; cases h'' | ok pk2 =>
                rw [hk2, except_bind_ok] at h''
                cases hx : (forIn (m := BM) [0:5] st _).run pk2.2 with | error _ => rw [hx, except_bind_error] at h''; cases h'' | ok px =>
                  rw [hx, except_bind_ok, bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩
                  exact producedMono_trans (hm_sk hk1) (producedMono_trans (hm_sk hk2) (hmx_step hx))
          · simp only [hrc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at h''
            cases hx : (forIn (m := BM) [0:5] st _).run sc with | error _ => rw [hx, except_bind_error] at h''; cases h'' | ok px =>
              rw [hx, except_bind_ok, bm_run_pure] at h''; rcases h'' with ⟨_, rfl⟩
              exact hmx_step hx
        have m3 : ProducedMono pa2.2 pa3.2 :=
          (kpres_forIn_range [1:planesJ] (pa2.1.1, pa2.1.2, #[pa2.1.2]) _
            (fun _ _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
              preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
              fun _ => preserves_pure _)
            (fun _ _ => kpres_bind
              (preserves_forIn_range _ _ _ fun _ _ =>
                preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                  preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
              (kpres_forIn_range _ _ _
                (fun _ _ => preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                  preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
                (fun _ _ => kpres_bind
                  (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                  (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                  fun _ => kpres_bind
                    (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
                    (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_produce _ _) fun _ => preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
                      (fun _ _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _))
                    fun _ => kpres_pure _))
              fun _ => kpres_pure _)).pmono ha3
        by_cases hj : j < 23
        · simp only [hj, ↓reduceIte, StateT.run_bind] at h
          cases hd : (Builder.dMix pa3.1.2.1).run pa3.2 with | error _ => rw [hd, except_bind_error] at h; cases h | ok pd =>
            rw [hd, except_bind_ok, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
            exact producedMono_trans m1 (producedMono_trans m2 (producedMono_trans m3 ((kpres_dMix _).pmono hd)))
        · simp only [hj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact producedMono_trans m1 (producedMono_trans m2 m3)

theorem kpres_permute (input : Array Bit) (lanes : ℕ) : KPreserves (Builder.permute input lanes) := by
  have hAux : ∀ {s s' : St} {out : Array Val},
      Inv [] s → KLive s → (Builder.permute input lanes).run s = .ok (out, s') → s'.producer.size < NONE →
      KLive s' ∧ ProducedMono s s' := by
    intro s s' out hI hK h hlt
    unfold Builder.permute at h
    rw [bm_run_bind, bm_run_need] at h
    cases hsz : (input.size == 1600)
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hsz, ↓reduceIte] at h; rw [bm_run_bind, bm_run_need] at h
      cases hln : (decide (1 ≤ lanes) && decide (lanes ≤ 25))
      · simp only [hln, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hln, ↓reduceIte] at h
        set lastPlanes := (lanes + 4) / 5
        -- Step 1: `rounds` loop (`for j in [0:24]`)
        rw [StateT.run_bind] at h
        cases hrds : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s with
        | error _ => rw [hrds, except_bind_error] at h; cases h
        | ok prds =>
          rw [hrds, except_bind_ok] at h
          -- Step 2: `a` loop (`for x in input`)
          rw [StateT.run_bind] at h
          cases ha : (forIn (m := BM) input (#[] : Array Val) _).run prds.2 with
          | error _ => rw [ha, except_bind_error] at h; cases h
          | ok pa =>
            rw [ha, except_bind_ok] at h
            -- Step 3: `C_0` loop (`for u in [0:320]`)
            rw [StateT.run_bind] at h
            cases hc0 : (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) _).run pa.2 with
            | error _ => rw [hc0, except_bind_error] at h; cases h
            | ok pc0 =>
              rw [hc0, except_bind_ok] at h
              -- Step 4: `d ← dMix c`
              rw [StateT.run_bind] at h
              cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with
              | error _ => rw [hd0, except_bind_error] at h; cases h
              | ok pd0 =>
                rw [hd0, except_bind_ok] at h
                -- Step 5: `for j in [0:24]` + final `modify`
                rw [StateT.run_bind] at h
                cases h24 : (forIn (m := BM) [0:24] (pa.1, #[pa.1], pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], (#[] : Array (Array (Array Val)))) _).run pd0.2 with
                | error _ => rw [h24, except_bind_error] at h; cases h
                | ok p24 =>
                  rw [h24, except_bind_ok] at h
                  rw [StateT.run_bind, bm_run_modify, except_bind_ok, bm_run_pure] at h
                  rcases h with ⟨_, rfl⟩
                  -- Producer size bounds backwards via `Preserves` / `permute`
                  have hP_rds := preserves_forIn_range [0:24] (#[] : Array (Array ℕ × Array (Array ℕ)))
                    (fun j rds => do let p ← Builder.roundRows (if j == 23 then lastPlanes else 5); pure (ForInStep.yield (rds.push p)))
                    (fun j _ => preserves_bind (roundRows_spec _).1 fun _ => preserves_pure _)
                  have hK_rds := kpres_forIn_range [0:24] (#[] : Array (Array ℕ × Array (Array ℕ)))
                    (fun j rds => do let p ← Builder.roundRows (if j == 23 then lastPlanes else 5); pure (ForInStep.yield (rds.push p)))
                    (fun j _ => preserves_bind (roundRows_spec _).1 fun _ => preserves_pure _)
                    (fun j _ => kpres_bind (roundRows_spec _).1 (kpres_roundRows _) fun _ => kpres_pure _)
                  have hP_a := preserves_forIn_array input (#[] : Array Val)
                    (fun x a => match x with
                      | .v v => do let v ← pure v; pure (ForInStep.yield (a.push v))
                      | .zero => do let v ← Builder.fresh 0; pure (ForInStep.yield (a.push v))
                      | .one => do let v ← Builder.fresh 1; pure (ForInStep.yield (a.push v)))
                    (fun x _ _ => by cases x with
                      | v v => exact preserves_bind (preserves_pure v) fun _ => preserves_pure _
                      | zero => exact preserves_bind (preserves_fresh 0) fun _ => preserves_pure _
                      | one => exact preserves_bind (preserves_fresh 1) fun _ => preserves_pure _)
                  have hK_a := kpres_forIn_array input (#[] : Array Val)
                    (fun x a => match x with
                      | .v v => do let v ← pure v; pure (ForInStep.yield (a.push v))
                      | .zero => do let v ← Builder.fresh 0; pure (ForInStep.yield (a.push v))
                      | .one => do let v ← Builder.fresh 1; pure (ForInStep.yield (a.push v)))
                    (fun x _ _ => by cases x with
                      | v v => exact preserves_bind (preserves_pure v) fun _ => preserves_pure _
                      | zero => exact preserves_bind (preserves_fresh 0) fun _ => preserves_pure _
                      | one => exact preserves_bind (preserves_fresh 1) fun _ => preserves_pure _)
                    (fun x _ _ => by cases x with
                      | v v => exact kpres_bind (preserves_pure v) (kpres_pure v) fun _ => kpres_pure _
                      | zero => exact kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun _ => kpres_pure _
                      | one => exact kpres_bind (preserves_fresh 1) (kpres_fresh 1) fun _ => kpres_pure _)
                  have hC0StepP : ∀ (u : ℕ) (st : Array Val × ℕ), Preserves (do
                      let r ← if u % 2 == 0 then do
                          let r ← Builder.row (← get).kprep
                          Builder.poolPush (r, 12)
                          Builder.poolPush (r, 14)
                          pure r
                        else pure st.2
                      for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                      pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) (← Builder.produce r (6 * (u % 2) + 5)), r))) := fun u st => by
                    by_cases hev : (u % 2 == 0) = true
                    · simp only [hev, ↓reduceIte]
                      exact preserves_get_row_bind St.kprep skel_kprep (fun hI => hI.kprepOk) _ fun r =>
                        preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ =>
                          preserves_bind (preserves_pure r) fun r =>
                            preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                              preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
                    · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                      exact preserves_bind (preserves_pure st.2) fun r =>
                        preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                          preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
                  have hC0StepK : ∀ (u : ℕ) (st : Array Val × ℕ), KPreserves (do
                      let r ← if u % 2 == 0 then do
                          let r ← Builder.row (← get).kprep
                          Builder.poolPush (r, 12)
                          Builder.poolPush (r, 14)
                          pure r
                        else pure st.2
                      for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                      pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) (← Builder.produce r (6 * (u % 2) + 5)), r))) := fun u st => by
                    by_cases hev : (u % 2 == 0) = true
                    · simp only [hev, ↓reduceIte]
                      exact kpres_get_row_bind St.kprep (fun hI => hI.kprepOk) _ fun r =>
                        kpres_bind (preserves_poolPush _) (kpres_poolPush _) fun _ => kpres_bind (preserves_poolPush _) (kpres_poolPush _) fun _ =>
                          kpres_bind (preserves_pure r) (kpres_pure r) fun r =>
                            kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                              (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                              fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _
                    · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                      exact kpres_bind (preserves_pure st.2) (kpres_pure st.2) fun r =>
                        kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                          (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                          fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _
                  -- `k0` row facts from `hrds`!
                  have hrds_k0 : ∀ j < 24, ∀ z < 64,
                      (prds.1.getD j default).1.getD z 0 < prds.2.rowRegion.size ∧
                      prds.2.rowRegion.getD ((prds.1.getD j default).1.getD z 0) 0 = prds.2.k0 := by
                    have hAuxR : ∀ (rem k : ℕ) (acc : Array (Array ℕ × Array (Array ℕ))) {sa sb : St} {r0 : Array (Array ℕ × Array (Array ℕ))},
                        k + rem = 24 → acc.size = k →
                        (∀ j < k, ∀ z < 64, (acc.getD j default).1.getD z 0 < sa.rowRegion.size ∧ sa.rowRegion.getD ((acc.getD j default).1.getD z 0) 0 = sa.k0) →
                        (forIn (m := BM) (List.range' k rem 1) acc fun j rds => do
                          let p ← Builder.roundRows (if j == 23 then lastPlanes else 5)
                          pure (ForInStep.yield (rds.push p))).run sa = .ok (r0, sb) →
                        ∀ j < 24, ∀ z < 64, (r0.getD j default).1.getD z 0 < sb.rowRegion.size ∧ sb.rowRegion.getD ((r0.getD j default).1.getD z 0) 0 = sb.k0 := by
                      intro rem; induction rem with
                      | zero =>
                        intro k acc sa sb r0 hk _ hprev h1
                        have hkeq : k = 24 := by omega
                        subst hkeq; simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1
                        rcases h1 with ⟨rfl, rfl⟩; exact hprev
                      | succ rem ih =>
                        intro k acc sa sb r0 hk hasz hprev h1
                        rw [List.range'_succ, List.forIn_cons, StateT.run_bind, StateT.run_bind] at h1
                        cases hrr : (Builder.roundRows (if k == 23 then lastPlanes else 5)).run sa with
                        | error _ => rw [hrr, except_bind_error, except_bind_error] at h1; cases h1
                        | ok prr =>
                          rcases prr with ⟨⟨k0r, k1r⟩, srr⟩
                          rw [hrr, except_bind_ok, bm_run_pure, except_bind_ok] at h1; dsimp only at h1
                          obtain ⟨hrm, hk0sz, hk0mem⟩ := (roundRows_spec _).2 hrr
                          refine ih (k + 1) (acc.push (k0r, k1r)) (by omega) (by simp [hasz]) (fun j hj z hz => ?_) h1
                          by_cases heq : j = k
                          · subst heq; rw [← hasz, array_getD_push_eq]
                            have hzlt : z < k0r.size := by omega
                            have hget : k0r.getD z 0 = k0r[z] := by simp [Array.getD, hzlt]
                            rw [hget]; exact hk0mem _ (Array.getElem_mem_toList hzlt)
                          · rw [array_getD_push_lt _ _ _ _ (by omega)]
                            obtain ⟨a1, a2⟩ := hprev j (by omega) z hz
                            exact ⟨Nat.lt_of_lt_of_le a1 hrm.1, by rw [hrm.2.1 _ a1, hrm.2.2.1]; exact a2⟩
                    have hrds' := hrds; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hrds'
                    have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by decide
                    rw [hrg24] at hrds'
                    exact hAuxR 24 0 #[] rfl rfl (fun _ hj => by omega) hrds'
                  -- Producer size monotonicity of `for j in [0:24]`!
                  have h24_aux : ∀ (rem k : ℕ) (acc : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))
                      {sa sb : St} {r0 : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val))},
                      k + rem = 24 → Inv [] sa → KLive sa → sb.producer.size < NONE →
                      (∀ j < 24, ∀ z < 64, (prds.1.getD j default).1.getD z 0 < sa.rowRegion.size ∧ sa.rowRegion.getD ((prds.1.getD j default).1.getD z 0) 0 = sa.k0) →
                      (forIn (m := BM) (List.range' k rem 1) acc fun j st => do
                        let rc := LeanVM.Parameters.keccakRC.getD j 0
                        let (k0, k1) := prds.1.getD j default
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
                            for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                            for x in [0:5] do
                              out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                              p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                          planes := planes.push p
                        let trP := st.2.2.2.2.2.2.push planes
                        let a := out
                        let trA := st.2.1.push a
                        if j < 23 then
                          let c := p
                          let trC := st.2.2.2.1.push c
                          let d ← Builder.dMix c
                          let trD := st.2.2.2.2.2.1.push d
                          pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                        else
                          pure (ForInStep.yield (a, trA, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, trP))).run sa = .ok (r0, sb) →
                      KLive sb ∧ ProducedMono sa sb := by
                    -- First: monotonicity of `for j in xs` in `producer.size` (needed for intermediate `hlt`)
                    have hRoundM : ∀ (j : ℕ) (st : Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))
                        {sA sB : St} {rA : ForInStep (Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val)))},
                        Inv [] sA → KLive sA → sB.producer.size < NONE →
                        (∀ z < 64, (prds.1.getD j default).1.getD z 0 < sA.rowRegion.size ∧ sA.rowRegion.getD ((prds.1.getD j default).1.getD z 0) 0 = sA.k0) →
                        (do
                          let rc := LeanVM.Parameters.keccakRC.getD j 0
                          let (k0, k1) := prds.1.getD j default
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
                              for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                              for x in [0:5] do
                                out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                                p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                            planes := planes.push p
                          let trP := st.2.2.2.2.2.2.push planes
                          let a := out
                          let trA := st.2.1.push a
                          if j < 23 then
                            let c := p
                            let trC := st.2.2.2.1.push c
                            let d ← Builder.dMix c
                            let trD := st.2.2.2.2.2.1.push d
                            pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                          else
                            pure (ForInStep.yield (a, trA, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, trP))).run sA = .ok (rA, sB) →
                        Inv [] sB ∧ KLive sB ∧ ProducedMono sA sB ∧ RowMono sA sB := fun j st {sA sB rA} hIA hKA hltB hk0A h1 =>
                      kpres_permute_round prds.1 j st.1 st.2.2.1 st.2.2.2.2.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2 hIA hKA hltB hk0A h1
                    intro rem; induction rem with
                    | zero =>
                      intro _ _ _ _ _ _ _ hKa _ _ h1
                      simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1
                      rcases h1 with ⟨_, rfl⟩; exact ⟨hKa, producedMono_refl _⟩
                    | succ rem ih =>
                      intro k acc sa sb r0 hk hIa hKa hltb hk0a h1
                      rw [List.range'_succ, List.forIn_cons, StateT.run_bind] at h1
                      cases hs1 : (do
                        let rc := LeanVM.Parameters.keccakRC.getD k 0
                        let (k0, k1) := prds.1.getD k default
                        let planesJ := 1 + k1.size
                        let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
                        for l in [0:25] do
                          let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
                          if yp < planesJ then
                            for z in [0:64] do
                              let rw := rowOf yp ((z + rho l) % 64)
                              Builder.place rw xp (acc.1.getD (64 * l + z) 0)
                              Builder.place rw (5 + xp) (acc.2.2.2.2.1.getD (64 * (l % 5) + z) 0)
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
                            for x in [0:5] do Builder.place rw (10 + x) (p.getD (64 * x + z) 0)
                            for x in [0:5] do
                              out := out.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
                              p := p.set! (64 * x + z) (← Builder.produce rw (10 + x))
                          planes := planes.push p
                        let trP := acc.2.2.2.2.2.2.push planes
                        let a := out
                        let trA := acc.2.1.push a
                        if k < 23 then
                          let c := p
                          let trC := acc.2.2.2.1.push c
                          let d ← Builder.dMix c
                          let trD := acc.2.2.2.2.2.1.push d
                          pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
                        else
                          pure (ForInStep.yield (a, trA, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1, trP))).run sa with
                      | error _ => rw [hs1, except_bind_error] at h1; cases h1
                      | ok ps1 =>
                        rw [hs1, except_bind_ok] at h1; dsimp only at h1
                        have hle_rest : ps1.2.producer.size ≤ sb.producer.size := by
                          cases hp' : ps1.1 with
                          | done b' => rw [hp', bm_run_pure] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
                          | yield b' =>
                            rw [hp'] at h1
                            exact (pmono_forIn_list _ b' _ (fun j st => kpres_permute_round_pmono prds.1 j st.1 st.2.2.1 st.2.2.2.2.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2) h1).1
                        have hlt1 : ps1.2.producer.size < NONE := Nat.lt_of_le_of_lt hle_rest hltb
                        obtain ⟨hI1, hK1, hpm1, hrm1⟩ := hRoundM k acc hIa hKa hlt1 (hk0a k (by omega)) hs1
                        cases hp' : ps1.1 with
                        | done b' => rw [hp', bm_run_pure] at h1; rcases h1 with ⟨_, rfl⟩; exact ⟨hK1, hpm1⟩
                        | yield b' =>
                          rw [hp'] at h1
                          have hk0_1 : ∀ j < 24, ∀ z < 64, (prds.1.getD j default).1.getD z 0 < ps1.2.rowRegion.size ∧ ps1.2.rowRegion.getD ((prds.1.getD j default).1.getD z 0) 0 = ps1.2.k0 :=
                            fun j hj z hz => ⟨Nat.lt_of_lt_of_le (hk0a j hj z hz).1 hrm1.1, by rw [hrm1.2.1 _ (hk0a j hj z hz).1, hrm1.2.2.1]; exact (hk0a j hj z hz).2⟩
                          obtain ⟨hK2, hpm2⟩ := ih (k + 1) b' (by omega) hI1 hK1 hltb hk0_1 h1
                          exact ⟨hK2, producedMono_trans hpm1 hpm2⟩
                  have h24' := h24; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h24'
                  have hrg24 : List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step = List.range' 0 24 1 := by decide
                  rw [hrg24] at h24'
                  have hpm_24 : ProducedMono pd0.2 p24.2 :=
                    pmono_forIn_list _ _ _ (fun j st => kpres_permute_round_pmono prds.1 j st.1 st.2.2.1 st.2.2.2.2.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2) h24'
                  have hlt_pd0 : pd0.2.producer.size < NONE := Nat.lt_of_le_of_lt hpm_24.1 hlt
                  have hlt_pc0 : pc0.2.producer.size < NONE := Nat.lt_of_le_of_lt ((kpres_dMix _).pmono hd0).1 hlt_pd0
                  have hP_c0 := preserves_forIn_range [0:320] (Array.replicate 320 0, 0) _ hC0StepP
                  have hK_c0 := kpres_forIn_range [0:320] (Array.replicate 320 0, 0) _ hC0StepP hC0StepK
                  have hlt_pa : pa.2.producer.size < NONE := Nat.lt_of_le_of_lt (hK_c0.pmono hc0).1 hlt_pc0
                  have hlt_prds : prds.2.producer.size < NONE := Nat.lt_of_le_of_lt (hK_a.pmono ha).1 hlt_pa
                  obtain ⟨_, _, hI_rds, _⟩ := hP_rds.sim hI (stRel_nil_refl _) hrds hlt_prds
                  have hK_rds' := hK_rds.klive hI hK hrds hlt_prds
                  obtain ⟨_, _, hI_a, _⟩ := hP_a.sim hI_rds (stRel_nil_refl _) ha hlt_pa
                  have hK_a' := hK_a.klive hI_rds hK_rds' ha hlt_pa
                  obtain ⟨_, _, hI_c0, _⟩ := hP_c0.sim hI_a (stRel_nil_refl _) hc0 hlt_pc0
                  have hK_c0' := hK_c0.klive hI_a hK_a' hc0 hlt_pc0
                  obtain ⟨_, _, hI_d0, _⟩ := (preserves_dMix _).1.sim hI_c0 (stRel_nil_refl _) hd0 hlt_pd0
                  have hK_d0' := (kpres_dMix _).klive hI_c0 hK_c0' hd0 hlt_pd0
                  -- Transfer `hrds_k0` through `ha`, `hc0`, `hd0` via `RowMono`!
                  have hrm_a : RowMono prds.2 pa.2 :=
                    rowMono_forIn_array input #[]
                      (fun x a => match x with
                        | .v v => do let v ← pure v; pure (ForInStep.yield (a.push v))
                        | .zero => do let v ← Builder.fresh 0; pure (ForInStep.yield (a.push v))
                        | .one => do let v ← Builder.fresh 1; pure (ForInStep.yield (a.push v)))
                      (fun x _ _ sa' sb' _ h' => by
                        cases x with
                        | v v => simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; exact rowMono_refl _
                        | zero => rw [bm_run_bind] at h'; cases hf : (Builder.fresh 0).run sa' with | error _ => rw [hf] at h'; cases h' | ok pf => rw [hf] at h'; dsimp only at h'; rw [bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩; exact rowMono_fresh hf
                        | one => rw [bm_run_bind] at h'; cases hf : (Builder.fresh 1).run sa' with | error _ => rw [hf] at h'; cases h' | ok pf => rw [hf] at h'; dsimp only at h'; rw [bm_run_pure] at h'; rcases h' with ⟨_, rfl⟩; exact rowMono_fresh hf) ha
                  have hrm_c0 : RowMono pa.2 pc0.2 :=
                    rowMono_forIn_range [0:320] _ _ (fun u st sa' sb' _ h' => by
                      have hrm_tail : ∀ (r : ℕ) {sc sd : St} {r1},
                          (do for y in [0:5] do Builder.place r (6 * (u % 2) + y) (pa.1.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
                              pure (ForInStep.yield (st.1.set! (64 * (u % 5) + u / 5) (← Builder.produce r (6 * (u % 2) + 5)), r))).run sc = .ok (r1, sd) → RowMono sc sd := by
                        intro r sc sd r1 ht; rw [bm_run_bind] at ht
                        cases hy : (forIn (m := BM) [0:5] () _).run sc with | error _ => rw [hy] at ht; cases ht | ok py =>
                          rw [hy] at ht; dsimp only at ht; rw [bm_run_bind] at ht
                          cases hp : (Builder.produce r _).run py.2 with | error _ => rw [hp] at ht; cases ht | ok pp =>
                            rw [hp] at ht; dsimp only at ht; rw [bm_run_pure] at ht; rcases ht with ⟨_, rfl⟩
                            have hrm_y := rowMono_forIn_range [0:5] () _ (fun _ _ _ _ _ hy' => by
                              rw [bm_run_bind] at hy'; cases hpl : (Builder.place _ _ _).run _ with | error _ => rw [hpl] at hy'; cases hy' | ok ppl =>
                                rw [hpl] at hy'; dsimp only at hy'; rw [bm_run_pure] at hy'; rcases hy' with ⟨_, rfl⟩; exact rowMono_place hpl) hy
                            exact rowMono_trans hrm_y (rowMono_produce hp)
                      by_cases he : (u % 2 == 0) = true
                      · simp only [he, ↓reduceIte, bm_run_bind, bm_run_get] at h'
                        cases hr : (Builder.row sa'.kprep).run sa' with | error _ => rw [hr] at h'; cases h' | ok pr =>
                          rw [hr] at h'; simp only [Builder.poolPush, bm_run_modify] at h'
                          have hrm_pp : RowMono pr.2 { pr.2 with pool := (pr.2.pool.push (pr.1, 12)).push (pr.1, 14) } := rowMono_refl _
                          exact rowMono_trans (rowMono_trans (rowMono_row hr).1 hrm_pp)
                            (hrm_tail pr.1 (by simp only [bm_run_bind]; exact h'))
                      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h'
                        exact hrm_tail _ h') hc0
                  have hrm_d0 : RowMono pc0.2 pd0.2 := (preserves_dMix _).2 hd0
                  have hrm_pre := rowMono_trans hrm_a (rowMono_trans hrm_c0 hrm_d0)
                  have hk0_d0 : ∀ j < 24, ∀ z < 64, (prds.1.getD j default).1.getD z 0 < pd0.2.rowRegion.size ∧ pd0.2.rowRegion.getD ((prds.1.getD j default).1.getD z 0) 0 = pd0.2.k0 :=
                    fun j hj z hz => ⟨Nat.lt_of_lt_of_le (hrds_k0 j hj z hz).1 hrm_pre.1, by rw [hrm_pre.2.1 _ (hrds_k0 j hj z hz).1, hrm_pre.2.2.1]; exact (hrds_k0 j hj z hz).2⟩
                  have hlt24 : p24.2.producer.size < NONE := hlt
                  obtain ⟨hK_24, _⟩ := h24_aux 24 0 _ rfl hI_d0 hK_d0' hlt24 hk0_d0 h24'
                  exact ⟨⟨hK_24.kLive, hK_24.prodBi⟩, producedMono_trans (hK_rds.pmono hrds) (producedMono_trans (hK_a.pmono ha) (producedMono_trans (hK_c0.pmono hc0) (producedMono_trans ((kpres_dMix _).pmono hd0) hpm_24)))⟩
  refine ⟨fun hI hK h hlt => (hAux hI hK h hlt).1, fun {s s' out} h => ?_⟩
  -- Unconditional `ProducedMono` for `Builder.permute` (same 5 steps, no `Inv`/`KLive`/`hlt` needed!)
  unfold Builder.permute at h
  rw [bm_run_bind, bm_run_need] at h
  cases hsz : (input.size == 1600)
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte] at h; rw [bm_run_bind, bm_run_need] at h
    cases hln : (decide (1 ≤ lanes) && decide (lanes ≤ 25))
    · simp only [hln, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hln, ↓reduceIte] at h; rw [StateT.run_bind] at h
      cases hrds : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s with | error _ => rw [hrds, except_bind_error] at h; cases h | ok prds =>
        rw [hrds, except_bind_ok] at h; rw [StateT.run_bind] at h
        cases ha : (forIn (m := BM) input (#[] : Array Val) _).run prds.2 with | error _ => rw [ha, except_bind_error] at h; cases h | ok pa =>
          rw [ha, except_bind_ok] at h; rw [StateT.run_bind] at h
          cases hc0 : (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) _).run pa.2 with | error _ => rw [hc0, except_bind_error] at h; cases h | ok pc0 =>
            rw [hc0, except_bind_ok] at h; rw [StateT.run_bind] at h
            cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with | error _ => rw [hd0, except_bind_error] at h; cases h | ok pd0 =>
              rw [hd0, except_bind_ok] at h; rw [StateT.run_bind] at h
              cases h24 : (forIn (m := BM) [0:24] (pa.1, #[pa.1], pc0.1.1, #[pc0.1.1], pd0.1, #[pd0.1], (#[] : Array (Array (Array Val)))) _).run pd0.2 with
              | error _ => rw [h24, except_bind_error] at h; cases h
              | ok p24 =>
                rw [h24, except_bind_ok] at h; rw [StateT.run_bind, bm_run_modify, except_bind_ok, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
                have hm_rds : ProducedMono s prds.2 :=
                  (kpres_forIn_range [0:24] _ _ (fun _ _ => preserves_bind (roundRows_spec _).1 fun _ => preserves_pure _)
                    (fun _ _ => kpres_bind (roundRows_spec _).1 (kpres_roundRows _) fun _ => kpres_pure _)).pmono hrds
                have hm_a : ProducedMono prds.2 pa.2 :=
                  (kpres_forIn_array input #[]
                    (fun x a => match x with
                      | .v v => do let v ← pure v; pure (ForInStep.yield (a.push v))
                      | .zero => do let v ← Builder.fresh 0; pure (ForInStep.yield (a.push v))
                      | .one => do let v ← Builder.fresh 1; pure (ForInStep.yield (a.push v)))
                    (fun x _ _ => by cases x with
                      | v v => exact preserves_bind (preserves_pure v) fun _ => preserves_pure _
                      | zero => exact preserves_bind (preserves_fresh 0) fun _ => preserves_pure _
                      | one => exact preserves_bind (preserves_fresh 1) fun _ => preserves_pure _)
                    (fun x _ _ => by cases x with
                      | v v => exact kpres_bind (preserves_pure v) (kpres_pure v) fun _ => kpres_pure _
                      | zero => exact kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun _ => kpres_pure _
                      | one => exact kpres_bind (preserves_fresh 1) (kpres_fresh 1) fun _ => kpres_pure _)).pmono ha
                have hm_c0 : ProducedMono pa.2 pc0.2 :=
                  (kpres_forIn_range [0:320] _ _
                    (fun u st => by
                      by_cases hev : (u % 2 == 0) = true
                      · simp only [hev, ↓reduceIte]
                        exact preserves_get_row_bind St.kprep skel_kprep (fun hI => hI.kprepOk) _ fun r =>
                          preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ =>
                            preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                              preserves_bind (preserves_produce _ _) fun _ => preserves_pure _
                      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                        exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
                          preserves_bind (preserves_produce _ _) fun _ => preserves_pure _)
                    (fun u st => by
                      by_cases hev : (u % 2 == 0) = true
                      · simp only [hev, ↓reduceIte]
                        exact kpres_get_row_bind St.kprep (fun hI => hI.kprepOk) _ fun r =>
                          kpres_bind (preserves_poolPush _) (kpres_poolPush _) fun _ => kpres_bind (preserves_poolPush _) (kpres_poolPush _) fun _ =>
                            kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                              (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                              fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _
                      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                        exact kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _)
                          (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_place _ _ _) (kpres_place _ _ _) fun _ => kpres_pure _))
                          fun _ => kpres_bind (preserves_produce _ _) (kpres_produce _ _) fun _ => kpres_pure _)).pmono hc0
                have hm_d0 : ProducedMono pc0.2 pd0.2 := (kpres_dMix _).pmono hd0
                have hm_24 : ProducedMono pd0.2 p24.2 := by
                  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h24
                  exact pmono_forIn_list _ _ _ (fun j st => kpres_permute_round_pmono prds.1 j st.1 st.2.2.1 st.2.2.2.2.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2) h24
                exact producedMono_trans hm_rds (producedMono_trans hm_a (producedMono_trans hm_c0 (producedMono_trans hm_d0 hm_24)))

theorem kpres_keccak256Lanes (message : Array Bit) (lanes : ℕ) : KPreserves (Builder.keccak256Lanes message lanes) := by
  unfold Builder.keccak256Lanes
  refine kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
    kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => ?_
  have hBlockP : ∀ block (st : Array Val × Array ℕ × Array (Array Bit)), Preserves (do
      let input ← forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
        if block == 0 then
          pure (ForInStep.yield (input.set! i
            (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
             else if block * Builder.RATE_BITS + i == message.size ||
                 block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
             else Bit.zero)))
        else
          match (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
             else if block * Builder.RATE_BITS + i == message.size ||
                 block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
             else Bit.zero) with
          | .v v => do let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
          | .zero => do let x ← pure (st.1.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
          | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
      if block > 0 then do
        let input ← forIn (m := BM) [Builder.RATE_BITS:1600] input fun i input =>
          pure (ForInStep.yield (input.set! i (.v (st.1.getD i 0))))
        let sCur ← get
        let state ← Builder.permute input (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
        modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
        pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))
      else do
        let sCur ← get
        let state ← Builder.permute input (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
        modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
        pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))) := fun block st =>
    preserves_bind (preserves_forIn_range _ _ _ fun i _ => by
      by_cases hb0 : (block == 0) = true
      · simp only [hb0, ↓reduceIte]; exact preserves_pure _
      · simp only [hb0]
        cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
          else if block * Builder.RATE_BITS + i == message.size ||
              block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
          else Bit.zero) with
        | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
        | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
        | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _)
    fun input => by
      have hPost : ∀ inp, Preserves (do
          let sCur ← get
          let state ← Builder.permute inp (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
          modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
          pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push inp))) := fun inp =>
        preserves_get_bind _ (fun _ _ h => by rw [skel_keccaks h]) fun _ =>
          preserves_bind (preserves_permute inp _) fun _ =>
            preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl)) fun _ =>
              preserves_pure _
      by_cases hgt : block > 0
      · simp only [hgt, ↓reduceIte]; exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_pure _) hPost
      · simp only [hgt, ↓reduceIte]; exact hPost input
  have hBlockK : ∀ block (st : Array Val × Array ℕ × Array (Array Bit)), KPreserves (do
      let input ← forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
        if block == 0 then
          pure (ForInStep.yield (input.set! i
            (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
             else if block * Builder.RATE_BITS + i == message.size ||
                 block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
             else Bit.zero)))
        else
          match (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
             else if block * Builder.RATE_BITS + i == message.size ||
                 block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
             else Bit.zero) with
          | .v v => do let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
          | .zero => do let x ← pure (st.1.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
          | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
      if block > 0 then do
        let input ← forIn (m := BM) [Builder.RATE_BITS:1600] input fun i input =>
          pure (ForInStep.yield (input.set! i (.v (st.1.getD i 0))))
        let sCur ← get
        let state ← Builder.permute input (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
        modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
        pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))
      else do
        let sCur ← get
        let state ← Builder.permute input (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
        modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
        pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))) := fun block st =>
    kpres_bind
      (preserves_forIn_range _ _ _ fun i _ => by
        by_cases hb0 : (block == 0) = true
        · simp only [hb0, ↓reduceIte]; exact preserves_pure _
        · simp only [hb0]
          cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
            else if block * Builder.RATE_BITS + i == message.size ||
                block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
            else Bit.zero) with
          | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
          | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
          | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _)
      (kpres_forIn_range _ _ _
        (fun i _ => by
          by_cases hb0 : (block == 0) = true
          · simp only [hb0, ↓reduceIte]; exact preserves_pure _
          · simp only [hb0]
            cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
              else if block * Builder.RATE_BITS + i == message.size ||
                  block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
              else Bit.zero) with
            | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
            | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
            | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _)
        (fun i _ => by
          by_cases hb0 : (block == 0) = true
          · simp only [hb0, ↓reduceIte]; exact kpres_pure _
          · simp only [hb0]
            cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
              else if block * Builder.RATE_BITS + i == message.size ||
                  block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
              else Bit.zero) with
            | v v => exact kpres_bind (preserves_xor _ v) (kpres_xor _ v) fun _ => kpres_pure _
            | zero => exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _
            | one => exact kpres_bind (preserves_fresh 1) (kpres_fresh 1) fun one => kpres_bind (preserves_xor _ one) (kpres_xor _ one) fun _ => kpres_pure _))
      fun input => by
        have hPostK : ∀ inp, KPreserves (do
            let sCur ← get
            let state ← Builder.permute inp (if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25)
            modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25) + 4) / 5) }
            pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push inp))) := fun inp =>
          kpres_get_bind _ fun _ =>
            kpres_bind (preserves_permute inp _) (kpres_permute inp _) fun _ =>
              kpres_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl))
                (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
                fun _ => kpres_pure _
        by_cases hgt : block > 0
        · simp only [hgt, ↓reduceIte]
          exact kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_pure _)
            (kpres_forIn_range _ _ _ (fun _ _ => preserves_pure _) (fun _ _ => kpres_pure _)) hPostK
        · simp only [hgt, ↓reduceIte]; exact hPostK input
  refine kpres_bind (preserves_forIn_range _ _ _ hBlockP) (kpres_forIn_range _ _ _ hBlockP hBlockK) fun ⟨state, perms, inputs⟩ => ?_
  refine kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => ?_
  exact kpres_bind
    { mono := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
      prodStable := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
      cellStable := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
      spongeStable := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by simp, fun i hi => array_getD_push_lt _ _ _ _ hi⟩
      sim := fun {Z s1 s2 s1' a} hI hR h _ => by
        simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        cases a
        refine ⟨_, rfl, { hI with }, ⟨by cases s1; cases s2; simpa [St.skel] using hR.skel, hR.klen, hR.kval, by simp [hR.slen], fun i hi1 hi2 => ?_⟩⟩
        simp only [Array.size_push] at hi1 hi2
        by_cases hlt : i < s1.sponges.size
        · have hlt2 := hR.slen ▸ hlt; simpa [Array.getElem_push_lt, hlt, hlt2] using hR.sval i hlt hlt2
        · have heq1 : i = s1.sponges.size := by omega
          have heq2 : s1.sponges.size = s2.sponges.size := hR.slen
          subst heq1; exact .inr (by simp [Array.getElem_push, heq2]) }
    (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    fun _ => kpres_pure _

theorem kpres_keccak256 (message : Array Bit) : KPreserves (Builder.keccak256 message) :=
  kpres_keccak256Lanes message 4

end IvSim

end RecCircuit
