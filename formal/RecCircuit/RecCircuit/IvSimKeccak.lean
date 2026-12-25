-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimTemplates
import RecCircuit.Check

/-!
# Relational IV simulation of D16v Keccak-f and Keccak-256 sponge (`RecCircuit.Templates`)

Proves `Preserves` for `roundRows`, `dMix`, `permute`, `keccak256Lanes`, and `keccak256`,
together with `sim_permute_seed`, `sim_keccak256_seed`, and post-seed value bounds for
`keccak256Lanes`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder LeanVM.Parameters

namespace IvSim

/-! ## `RowMono`: `rowRegion` is append-only and `k0`/`k1` are unchanged -/

def RowMono (s s' : St) : Prop :=
  s.rowRegion.size ≤ s'.rowRegion.size ∧
  (∀ i < s.rowRegion.size, s'.rowRegion.getD i 0 = s.rowRegion.getD i 0) ∧
  s'.k0 = s.k0 ∧ s'.k1 = s.k1 ∧ s'.keccaks = s.keccaks ∧ s'.logWidth = s.logWidth ∧ s'.sponges = s.sponges

theorem rowMono_refl (s : St) : RowMono s s := ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowMono_trans {a b c : St} (h1 : RowMono a b) (h2 : RowMono b c) : RowMono a c :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun i hi => (h2.2.1 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2.1 i hi),
   h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem rowMono_row {reg r : ℕ} {s s' : St} (h : (Builder.row reg).run s = .ok (r, s')) :
    RowMono s s' ∧ r = s.rowRegion.size ∧ r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = reg := by
  simp [Builder.row, Builder.width] at h; rcases h with ⟨rfl, rfl⟩
  refine ⟨⟨by simp, fun i hi => array_getD_push_lt _ _ _ _ hi, rfl, rfl, rfl, rfl, rfl⟩, rfl, by simp, by simp⟩

theorem rowMono_place {rw role val : ℕ} {s s' : St} {a : Unit}
    (h : (Builder.place rw role val).run s = .ok (a, s')) : RowMono s s' := by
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
        rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  · simp only [h1, ↓reduceIte] at h; cases h

theorem rowMono_produce {rw role : ℕ} {s s' : St} {v : Val}
    (h : (Builder.produce rw role).run s = .ok (v, s')) : RowMono s s' := by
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
        rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  · simp only [h1, ↓reduceIte] at h; cases h

theorem rowMono_setKappa {rw role : ℕ} {k : K} {s s' : St} {a : Unit}
    (h : (Builder.setKappa rw role k).run s = .ok (a, s')) : RowMono s s' := by
  unfold Builder.setKappa at h
  simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_modify, bm_run_pure] at h
  by_cases h1 : role < 2 ^ s.logWidth
  · simp only [h1, ↓reduceIte] at h
    cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h
      cases h3 : (k != 0)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        rcases h with ⟨_, rfl⟩; exact rowMono_refl _
      · rw [h3] at h; simp only [↓reduceIte, Except.ok.injEq] at h
        rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  · simp only [h1, ↓reduceIte] at h; cases h

theorem rowMono_poolPush {u : ℕ × ℕ} {s s' : St} {a : Unit}
    (h : (Builder.poolPush u).run s = .ok (a, s')) : RowMono s s' := by
  simp only [Builder.poolPush, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩; exact rowMono_refl _

theorem rowMono_poolPop {s s' : St} {a : Option (ℕ × ℕ)}
    (h : Builder.poolPop.run s = .ok (a, s')) : RowMono s s' := by
  unfold Builder.poolPop at h
  simp only [bm_run_bind, bm_run_get, bm_run_ite, bm_run_modify, bm_run_pure] at h
  by_cases hlt : s.poolHead < s.pool.size
  · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact rowMono_refl _

theorem rowMono_offer {rw role : ℕ} {s s' : St} {a : Unit}
    (h : (Builder.offer rw role).run s = .ok (a, s')) : RowMono s s' := by
  simp only [Builder.offer, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩; exact rowMono_refl _

theorem rowMono_unitsNext {u : Units} {s s' : St} {a : Units × ℕ × ℕ}
    (h : u.next.run s = .ok (a, s')) : RowMono s s' := by
  unfold Units.next at h
  cases heq : (u.used == u.perRow)
  · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  · rw [heq] at h; simp only [↓reduceIte, bm_run_bind, bm_run_pure] at h
    cases hr : (Builder.row u.region).run s with
    | error _ => rw [hr] at h; cases h
    | ok pr =>
      rw [hr] at h; dsimp only at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact (rowMono_row hr).1

theorem rowMono_region {name : String} {roles : Array Formula} {s s' : St} {r : ℕ}
    (h : (Builder.region name roles).run s = .ok (r, s')) : RowMono s s' := by
  unfold Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_pure] at h
  cases hsz : (roles.size == 2 ^ s.logWidth)
  · rw [hsz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  · rw [hsz] at h; simp only [↓reduceIte] at h
    cases hlk : s.regionIndex.lookup name with
    | some idx =>
      rw [hlk] at h; dsimp only at h
      cases heq : ((s.regions.getD idx default).roles == roles)
      · rw [heq] at h; cases h
      · rw [heq] at h; rcases h with ⟨_, rfl⟩; exact rowMono_refl _
    | none =>
      rw [hlk] at h; rcases h with ⟨_, rfl⟩; exact rowMono_refl _

theorem rowMono_fresh {k : K} {s s' : St} {v : Val}
    (h : (Builder.fresh k).run s = .ok (v, s')) : RowMono s s' := by
  have hTail : ∀ {rw role : ℕ} {sm : St},
      (do Builder.setKappa rw role k; Builder.produce rw role).run sm = .ok (v, s') → RowMono sm s' := by
    intro rw role sm ht
    rw [bm_run_bind] at ht; cases hk : (Builder.setKappa rw role k).run sm with
    | error _ => rw [hk] at ht; cases ht
    | ok pk => rw [hk] at ht; dsimp only at ht; exact rowMono_trans (rowMono_setKappa hk) (rowMono_produce ht)
  unfold Builder.fresh Builder.width at h
  rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h
  have hm0 : RowMono s { s with constMade := s.constMade + 1 } := rowMono_refl _
  cases hbk : s.spare.back? with
  | some slot =>
    rw [hbk] at h; dsimp only at h
    rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
    rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
    have hm0' : RowMono s { s with constMade := s.constMade + 1, spare := s.spare.pop } := rowMono_refl _
    exact rowMono_trans hm0' (hTail h)
  | none =>
    rw [hbk] at h
    cases hcu : s.constUnits with
    | some u =>
      rw [hcu] at h; dsimp only at h
      rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
      rw [bm_run_bind] at h
      cases hn : u.next.run { s with constUnits := some u, constMade := s.constMade + 1 } with
      | error _ => rw [hn] at h; cases h
      | ok pn =>
        rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
        have hm1 : RowMono { s with constMade := s.constMade + 1 } sm := by
          have h0 := rowMono_unitsNext hn
          simpa [hcu] using h0
        rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
        cases hrz : (role == 0)
        · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h
          rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          have hm1' : RowMono { s with constMade := s.constMade + 1 } { sm with constUnits := some u' } := hm1
          exact rowMono_trans hm0 (rowMono_trans hm1' (hTail h))
        · simp only [hrz, ↓reduceIte] at h
          rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
          rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
          have hm1' : RowMono { s with constMade := s.constMade + 1 } { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 } := hm1
          exact rowMono_trans hm0 (rowMono_trans hm1' (hTail h))
    | none =>
      rw [hcu] at h; dsimp only at h
      rw [bm_run_bind, bm_run_bind, bm_run_get] at h; dsimp only at h
      rw [bm_run_pure] at h; dsimp only at h; rw [bm_run_bind] at h
      cases hr : (Builder.region "const" (Array.replicate (2 ^ s.logWidth) Builder.spare)).run { s with constUnits := none, constMade := s.constMade + 1 } with
      | error _ => rw [hr] at h; cases h
      | ok pr =>
        rcases pr with ⟨r, sr⟩; rw [hr] at h; dsimp only at h
        rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
        rw [bm_run_bind] at h
        have hrm_r : RowMono { s with constMade := s.constMade + 1 } sr := by
          have h0 := rowMono_region hr
          simpa [hcu] using h0
        cases hn : (Units.new r 1 (2 ^ s.logWidth)).next.run sr with
        | error _ => rw [hn] at h; cases h
        | ok pn =>
          rcases pn with ⟨⟨u', rw, role⟩, sm⟩; rw [hn] at h; dsimp only at h
          have hm1 := rowMono_unitsNext hn
          rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
          cases hrz : (role == 0)
          · simp only [hrz, Bool.false_eq_true, ↓reduceIte] at h
            rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
            have hm1' : RowMono sr { sm with constUnits := some u' } := hm1
            exact rowMono_trans hm0 (rowMono_trans hrm_r (rowMono_trans hm1' (hTail h)))
          · simp only [hrz, ↓reduceIte] at h
            rw [bm_run_bind, bm_run_modify] at h; dsimp only at h
            rw [bm_run_bind, bm_run_pure] at h; dsimp only at h
            have hm1' : RowMono sr { sm with constUnits := some u', constOwnRows := sm.constOwnRows + 1 } := hm1
            exact rowMono_trans hm0 (rowMono_trans hrm_r (rowMono_trans hm1' (hTail h)))

theorem rowMono_forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x ∈ xs, ∀ b s s' r, (f x b).run s = .ok (r, s') → RowMono s s') :
    ∀ {s s' : St} {b : β}, (forIn xs init f).run s = .ok (b, s') → RowMono s s' := by
  induction xs generalizing init with
  | nil =>
    intro s s' b h; rw [List.forIn_nil, bm_run_pure] at h
    rcases h with ⟨_, rfl⟩; exact rowMono_refl _
  | cons x xs ih =>
    intro s s' b h
    rw [List.forIn_cons, bm_run_bind] at h
    cases h1 : (f x init).run s with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      have hm1 := hf x List.mem_cons_self init s p.2 p.1 h1
      cases hp : p.1 with
      | done b' =>
        rw [hp] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact hm1
      | yield b' =>
        rw [hp] at h
        exact rowMono_trans hm1 (ih b' (fun y hy => hf y (List.mem_cons_of_mem x hy)) h)

theorem rowMono_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → BM (ForInStep β))
    (hf : ∀ i b s s' res, (f i b).run s = .ok (res, s') → RowMono s s') :
    ∀ {s s' : St} {b : β}, (forIn r init f).run s = .ok (b, s') → RowMono s s' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact rowMono_forIn_list _ init f fun i _ => hf i

theorem rowMono_forIn_array {α β : Type} (xs : Array α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x ∈ xs.toList, ∀ b s s' res, (f x b).run s = .ok (res, s') → RowMono s s') :
    ∀ {s s' : St} {b : β}, (forIn xs init f).run s = .ok (b, s') → RowMono s s' := by
  rw [← Array.forIn_toList]
  exact rowMono_forIn_list xs.toList init f hf

/-! ## `dMix` and `roundRows` -/

theorem preserves_dMix (c : Array Val) :
    Preserves (Builder.dMix c) ∧
    (∀ {s s' : St} {a : Array Val}, (Builder.dMix c).run s = .ok (a, s') → RowMono s s') := by
  constructor
  · unfold Builder.dMix
    refine preserves_bind (preserves_forIn_range _ _ _ fun x d => ?_) fun d => preserves_pure d
    refine preserves_bind (preserves_forIn_range _ _ _ fun z d => ?_) fun d => preserves_pure _
    refine preserves_bind preserves_poolPop fun opt => ?_
    have hSlot : ∀ (r slot : ℕ), Preserves (do
        Builder.place r slot (c.getD (64 * ((x + 4) % 5) + z) 0)
        Builder.place r (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
        let v ← Builder.produce r slot
        pure (ForInStep.yield (d.set! (64 * x + z) v))) := fun r slot =>
      preserves_bind (preserves_place _ _ _) fun _ =>
        preserves_bind (preserves_place _ _ _) fun _ =>
          preserves_bind (preserves_produce _ _) fun v => preserves_pure _
    cases opt with
    | some unit =>
      exact preserves_bind (preserves_pure unit) fun u => hSlot u.1 u.2
    | none =>
      refine preserves_get_bind_at _ (fun s1 s2 h => by rw [skel_kd h]) ?_ ?_
      · intro s s' a h
        rw [bm_run_bind] at h; cases hr : (Builder.row s.kd).run s with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; dsimp only at h
          have h1 := (preserves_row_in s.kd).1 hr
          have h2 : Preserves (do
              for u in [1:8] do Builder.poolPush (pr.1, 2 * u)
              let u ← pure (pr.1, 0)
              Builder.place u.1 u.2 (c.getD (64 * ((x + 4) % 5) + z) 0)
              Builder.place u.1 (u.2 + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
              let v ← Builder.produce u.1 u.2
              pure (ForInStep.yield (d.set! (64 * x + z) v))) :=
            preserves_bind (preserves_forIn_range _ _ _ fun u _ =>
              preserves_bind (preserves_poolPush _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_pure _) fun u => hSlot u.1 u.2
          obtain ⟨a1, b1⟩ := h1.2.2.2; obtain ⟨a2, b2⟩ := h2.spongeStable h
          exact ⟨Nat.le_trans h1.1 (h2.mono h),
            fun v hv => by rw [h2.prodStable h v (Nat.lt_of_lt_of_le hv h1.1), h1.2.1 v hv],
            fun p hp => by have hp1 := h1.2.2.1 p hp; rw [h2.cellStable h p (hp1 ▸ hp), hp1],
            Nat.le_trans a1 a2, fun i hi => by rw [b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
      · intro Z s1 s2 s1' a hI hR h hlt
        rw [bm_run_bind] at h ⊢; cases hr : (Builder.row s1.kd).run s1 with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; dsimp only at h
          have h2 : Preserves (do
              for u in [1:8] do Builder.poolPush (pr.1, 2 * u)
              let u ← pure (pr.1, 0)
              Builder.place u.1 u.2 (c.getD (64 * ((x + 4) % 5) + z) 0)
              Builder.place u.1 (u.2 + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
              let v ← Builder.produce u.1 u.2
              pure (ForInStep.yield (d.set! (64 * x + z) v))) :=
            preserves_bind (preserves_forIn_range _ _ _ fun u _ =>
              preserves_bind (preserves_poolPush _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_pure _) fun u => hSlot u.1 u.2
          obtain ⟨s2r, hr2, hIr, hRr⟩ := (preserves_row_in s1.kd).2 hI hR hI.kdOk hr
          obtain ⟨s2', h2', hI', hR'⟩ := h2.sim hIr hRr h hlt
          exact ⟨s2', by rw [hr2]; exact h2', hI', hR'⟩
  · intro s s' a h
    unfold Builder.dMix at h
    rw [bm_run_bind] at h
    cases hL : (forIn (m := BM) [0:5] _ _).run s with
    | error _ => rw [hL] at h; cases h
    | ok pL =>
      rw [hL] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      refine rowMono_forIn_range _ _ _ (fun x d sa sb res h1 => ?_) hL
      rw [bm_run_bind] at h1
      cases h2 : (forIn (m := BM) [0:64] d _).run sa with
      | error _ => rw [h2] at h1; cases h1
      | ok p2 =>
        rw [h2] at h1; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩
        refine rowMono_forIn_range _ _ _ (fun z dz sc sd res2 h3 => ?_) h2
        rw [bm_run_bind] at h3
        cases hp : Builder.poolPop.run sc with
        | error _ => rw [hp] at h3; cases h3
        | ok pp =>
          rw [hp] at h3; dsimp only at h3
          have hSlotM : ∀ {r slot : ℕ} {se : St},
              (do Builder.place r slot (c.getD (64 * ((x + 4) % 5) + z) 0)
                  Builder.place r (slot + 1) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
                  let v ← Builder.produce r slot
                  pure (ForInStep.yield (dz.set! (64 * x + z) v))).run se = .ok (res2, sd) → RowMono se sd := by
            intro r slot se hs
            rw [bm_run_bind] at hs; cases ha : (Builder.place _ _ _).run se with
            | error _ => rw [ha] at hs; cases hs
            | ok pa =>
              rw [ha] at hs; dsimp only at hs; rw [bm_run_bind] at hs
              cases hb : (Builder.place _ _ _).run pa.2 with
              | error _ => rw [hb] at hs; cases hs
              | ok pb =>
                rw [hb] at hs; dsimp only at hs; rw [bm_run_bind] at hs
                cases hc : (Builder.produce _ _).run pb.2 with
                | error _ => rw [hc] at hs; cases hs
                | ok pc =>
                  rw [hc] at hs; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl⟩
                  exact rowMono_trans (rowMono_place ha) (rowMono_trans (rowMono_place hb) (rowMono_produce hc))
          cases hopt : pp.1 with
          | some unit =>
            rw [hopt] at h3; rw [bm_run_bind, bm_run_pure] at h3; dsimp only at h3
            exact rowMono_trans (rowMono_poolPop hp) (hSlotM h3)
          | none =>
            rw [hopt] at h3; rw [bm_run_bind, bm_run_get] at h3; dsimp only at h3; rw [bm_run_bind] at h3
            cases hr : (Builder.row pp.2.kd).run pp.2 with
            | error _ => rw [hr] at h3; cases h3
            | ok pr =>
              rw [hr] at h3; dsimp only at h3; rw [bm_run_bind] at h3
              cases hpl : (forIn (m := BM) [1:8] () _).run pr.2 with
              | error _ => rw [hpl] at h3; cases h3
              | ok ppl =>
                rw [hpl] at h3; dsimp only at h3; rw [bm_run_bind, bm_run_pure] at h3; dsimp only at h3
                have hm_pl : RowMono pr.2 ppl.2 := rowMono_forIn_range _ _ _ (fun u _ sf sg _ hpu => by
                  rw [bm_run_bind] at hpu; cases hpu' : (Builder.poolPush _).run sf with
                  | error _ => rw [hpu'] at hpu; cases hpu
                  | ok ppu => rw [hpu'] at hpu; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hpu; rcases hpu with ⟨_, rfl⟩; exact rowMono_poolPush hpu') hpl
                exact rowMono_trans (rowMono_poolPop hp) (rowMono_trans (rowMono_row hr).1 (rowMono_trans hm_pl (hSlotM h3)))

/-- Loop helper: allocating `n` rows of region `reg` preserves `(Inv Z, StRel Z)` and marks every pushed row. -/
private theorem allocRows_spec (reg : ℕ) (n : ℕ) (init : Array ℕ) :
    (∀ {s s' : St} {a : Array ℕ},
      (forIn [0:n] init fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s = .ok (a, s') →
      RowMono s s' ∧
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
      a.size = init.size + n ∧
      (∀ r ∈ a.toList, r ∈ init.toList ∨ (r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = reg))) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Array ℕ},
      Inv Z s1 → StRel Z s1 s2 → reg < s1.regions.size →
      (forIn [0:n] init fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s1 = .ok (a, s1') →
      ∃ s2', (forIn [0:n] init fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s2 = .ok (a, s2') ∧
        Inv Z s1' ∧ StRel Z s1' s2') := by
  have hList : ∀ (xs : List ℕ) (acc : Array ℕ),
      (∀ {s s' : St} {a : Array ℕ},
        (forIn xs acc fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s = .ok (a, s') →
        RowMono s s' ∧
        s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
        a.size = acc.size + xs.length ∧
        (∀ r ∈ a.toList, r ∈ acc.toList ∨ (r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = reg))) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Array ℕ},
        Inv Z s1 → StRel Z s1 s2 → reg < s1.regions.size →
        (forIn xs acc fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s1 = .ok (a, s1') →
        ∃ s2', (forIn xs acc fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run s2 = .ok (a, s2') ∧
          Inv Z s1' ∧ StRel Z s1' s2') := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      constructor
      · intro s s' a h
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩,
          by simp, fun r hr => .inl hr⟩
      · intro Z s1 s2 s1' a hI hR _ h
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        exact ⟨s2, ⟨rfl, rfl⟩, hI, hR⟩
    | cons x xs ih =>
      intro acc
      constructor
      · intro s s' a h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
        cases hr : (Builder.row reg).run s with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; simp only [bm_run_pure] at h
          have hm1 := rowMono_row hr
          have hp1 := (preserves_row_in reg).1 hr
          obtain ⟨hm2, hmo2, hpr2, hce2, hsp2, hsz2, hmem2⟩ := (ih (acc.push pr.1)).1 h
          refine ⟨rowMono_trans hm1.1 hm2, Nat.le_trans hp1.1 hmo2,
            fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hp1.1), hp1.2.1 v hv],
            fun p hp => by have hp1' := hp1.2.2.1 p hp; rw [hce2 p (hp1' ▸ hp), hp1'],
            ⟨Nat.le_trans hp1.2.2.2.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi hp1.2.2.2.1), hp1.2.2.2.2 i hi]⟩,
            by simp [hsz2]; omega, ?_⟩
          intro r hr_mem
          rcases hmem2 r hr_mem with hr_in | hr_new
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr_in
            rcases hr_in with h1 | rfl
            · exact .inl h1
            · exact .inr ⟨Nat.lt_of_lt_of_le hm1.2.2.1 hm2.1, (hm2.2.1 _ hm1.2.2.1).trans hm1.2.2.2⟩
          · exact .inr hr_new
      · intro Z s1 s2 s1' a hI hR hreg h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h ⊢
        cases hr : (Builder.row reg).run s1 with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; simp only [bm_run_pure] at h
          obtain ⟨s2r, hr2, hIr, hRr⟩ := (preserves_row_in reg).2 hI hR hreg hr
          have hreg' : reg < pr.2.regions.size := by
            simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; exact hreg
          obtain ⟨s2', hrest, hI', hR'⟩ := (ih (acc.push pr.1)).2 hIr hRr hreg' h
          exact ⟨s2', by rw [hr2]; simp only [bm_run_pure]; exact hrest, hI', hR'⟩
  have hlen : (List.range' 0 n).length = n := by simp
  constructor
  · intro s s' a h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
    have res := (hList _ init).1 h
    simpa [hlen] using res
  · intro Z s1 s2 s1' a hI hR hreg h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h ⊢
    exact (hList _ init).2 hI hR hreg h

theorem roundRows_spec (planes : ℕ) :
    Preserves (Builder.roundRows planes) ∧
    (∀ {s s' : St} {k0 : Array ℕ} {k1 : Array (Array ℕ)},
      (Builder.roundRows planes).run s = .ok ((k0, k1), s') →
      RowMono s s' ∧ k0.size = 64 ∧ ∀ r ∈ k0.toList, r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = s'.k0) := by
  -- Helper for the `k1` allocation loop (`for _ in [1:planes]`)
  have hK1 : ∀ (reg : ℕ) (xs : List ℕ) (init : Array (Array ℕ)),
      (∀ {s s' : St} {a : Array (Array ℕ)},
        (forIn xs init fun _ k1 => do
          let plane ← forIn [0:64] (#[] : Array ℕ) fun _ plane => do let r ← Builder.row reg; pure (ForInStep.yield (plane.push r))
          pure (ForInStep.yield (k1.push plane))).run s = .ok (a, s') →
        RowMono s s' ∧
        s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
        (∀ pl ∈ a.toList, pl ∈ init.toList ∨ ∀ r ∈ pl.toList, r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = reg)) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Array (Array ℕ)},
        Inv Z s1 → StRel Z s1 s2 → reg < s1.regions.size →
        (forIn xs init fun _ k1 => do
          let plane ← forIn [0:64] (#[] : Array ℕ) fun _ plane => do let r ← Builder.row reg; pure (ForInStep.yield (plane.push r))
          pure (ForInStep.yield (k1.push plane))).run s1 = .ok (a, s1') →
        ∃ s2', (forIn xs init fun _ k1 => do
          let plane ← forIn [0:64] (#[] : Array ℕ) fun _ plane => do let r ← Builder.row reg; pure (ForInStep.yield (plane.push r))
          pure (ForInStep.yield (k1.push plane))).run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
    intro reg xs
    induction xs with
    | nil =>
      intro init; constructor
      · intro s s' a h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun pl hpl => .inl hpl⟩
      · intro Z s1 s2 s1' a hI hR _ h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩
        exact ⟨s2, ⟨rfl, rfl⟩, hI, hR⟩
    | cons x xs ih =>
      intro init; constructor
      · intro s s' a h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
        cases hp : (forIn (m := BM) [0:64] #[] _).run s with
        | error _ => rw [hp] at h; cases h
        | ok pp =>
          rw [hp] at h; simp only [bm_run_pure] at h
          obtain ⟨hm1, hmo1, hpr1, hce1, hsp1, _, hmem1⟩ := (allocRows_spec reg 64 #[]).1 hp
          obtain ⟨hm2, hmo2, hpr2, hce2, hsp2, hmem2⟩ := (ih (init.push pp.1)).1 h
          refine ⟨rowMono_trans hm1 hm2, Nat.le_trans hmo1 hmo2,
            fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
            fun p hp' => by have h1 := hce1 p hp'; rw [hce2 p (h1 ▸ hp'), h1],
            ⟨Nat.le_trans hsp1.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi hsp1.1), hsp1.2 i hi]⟩, ?_⟩
          intro pl hpl
          rcases hmem2 pl hpl with h_in | h_new
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h_in
            rcases h_in with h1 | rfl
            · exact .inl h1
            · refine .inr fun r hr => ?_
              rcases hmem1 r hr with h_empty | ⟨hrlt, hreq⟩
              · simp at h_empty
              · exact ⟨Nat.lt_of_lt_of_le hrlt hm2.1, (hm2.2.1 _ hrlt).trans hreq⟩
          · exact .inr h_new
      · intro Z s1 s2 s1' a hI hR hreg h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h ⊢
        cases hp : (forIn (m := BM) [0:64] #[] _).run s1 with
        | error _ => rw [hp] at h; cases h
        | ok pp =>
          rw [hp] at h; simp only [bm_run_pure] at h
          obtain ⟨s2p, hp2, hIp, hRp⟩ := (allocRows_spec reg 64 #[]).2 hI hR hreg hp
          -- `allocRows` never changes `regions.size` (Wait: `Inv` already has `hIp`? We need `reg < pp.2.regions.size`!)
          have hreg' : reg < pp.2.regions.size := by
            have hregEq : ∀ (ys : List ℕ) (acc : Array ℕ) (sa sb : St) (out : Array ℕ),
                (forIn ys acc fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run sa = .ok (out, sb) →
                sb.regions.size = sa.regions.size := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
              | cons _ _ ih' =>
                intro acc sa sb out h'; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                cases hr' : (Builder.row reg).run sa with
                | error _ => rw [hr'] at h'; cases h'
                | ok pr' =>
                  rw [hr'] at h'; simp only [bm_run_pure] at h'
                  have he1 : pr'.2.regions.size = sa.regions.size := by simp [Builder.row, Builder.width] at hr'; rcases hr' with ⟨_, rfl⟩; rfl
                  exact (ih' _ _ _ _ h').trans he1
            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hp
            rw [hregEq _ _ _ _ _ hp]; exact hreg
          obtain ⟨s2', hrest, hI', hR'⟩ := (ih (init.push pp.1)).2 hIp hRp hreg' h
          exact ⟨s2', by rw [hp2]; simp only [bm_run_pure]; exact hrest, hI', hR'⟩
  -- Helper for the `offer` loop when all rows in `k1` are in `s.k1`
  have hOfferLoop : ∀ (pls : List (Array ℕ)),
      (∀ {s s' : St} {a : Unit},
        (forIn pls () fun plane _ => do
          for r in plane do Builder.offer r 15
          pure (ForInStep.yield ())).run s = .ok (a, s') →
        RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Unit},
        Inv Z s1 → StRel Z s1 s2 →
        (∀ pl ∈ pls, ∀ r ∈ pl.toList, r < s1.rowRegion.size ∧ s1.rowRegion.getD r 0 = s1.k1) →
        (forIn pls () fun plane _ => do
          for r in plane do Builder.offer r 15
          pure (ForInStep.yield ())).run s1 = .ok (a, s1') →
        ∃ s2', (forIn pls () fun plane _ => do
          for r in plane do Builder.offer r 15
          pure (ForInStep.yield ())).run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
    have hInner : ∀ (rs : List ℕ),
        (∀ {s s' : St} {a : Unit},
          (forIn rs () fun r _ => do Builder.offer r 15; pure (ForInStep.yield ())).run s = .ok (a, s') →
          RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
          (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
          (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
          (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
        (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Unit},
          Inv Z s1 → StRel Z s1 s2 →
          (∀ r ∈ rs, r < s1.rowRegion.size ∧ s1.rowRegion.getD r 0 = s1.k1) →
          (forIn rs () fun r _ => do Builder.offer r 15; pure (ForInStep.yield ())).run s1 = .ok (a, s1') →
          ∃ s2', (forIn rs () fun r _ => do Builder.offer r 15; pure (ForInStep.yield ())).run s2 = .ok (a, s2') ∧
            Inv Z s1' ∧ StRel Z s1' s2') := by
      intro rs; induction rs with
      | nil =>
        constructor
        · intro s s' a h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩
        · intro Z s1 s2 s1' a hI hR _ h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rcases h with ⟨_, rfl⟩; cases a
          exact ⟨s2, ⟨trivial, rfl⟩, hI, hR⟩
      | cons r rs ih =>
        constructor
        · intro s s' a h
          rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
          cases ho : (Builder.offer r 15).run s with
          | error _ => rw [ho] at h; cases h
          | ok po =>
            rw [ho] at h; simp only [bm_run_pure] at h
            have h1 := (preserves_offer_in r 15).1 ho
            obtain ⟨hm2, hmo2, hpr2, hce2, hsp2⟩ := ih.1 h
            exact ⟨rowMono_trans (rowMono_offer ho) hm2, Nat.le_trans h1.1 hmo2,
              fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv h1.1), h1.2.1 v hv],
              fun p hp => by have hp1 := h1.2.2.1 p hp; rw [hce2 p (hp1 ▸ hp), hp1],
              ⟨Nat.le_trans h1.2.2.2.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi h1.2.2.2.1), h1.2.2.2.2 i hi]⟩⟩
        · intro Z s1 s2 s1' a hI hR hall h
          rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h ⊢
          cases ho : (Builder.offer r 15).run s1 with
          | error _ => rw [ho] at h; cases h
          | ok po =>
            rw [ho] at h; simp only [bm_run_pure] at h
            obtain ⟨hrlt, hreq⟩ := hall r List.mem_cons_self
            have hsp : (s1.regions.getD (s1.rowRegion.getD r 0) default).roles.getD 15 .forward = Builder.spare := by
              rw [hreq, hI.k1Ok.2]; exact k1Roles_fifteen_eq_spare
            obtain ⟨s2o, ho2, hIo, hRo⟩ := (preserves_offer_in r 15).2 hI hR hrlt (by decide) hsp ho
            have hm1 := rowMono_offer ho
            have hall' : ∀ r' ∈ rs, r' < po.2.rowRegion.size ∧ po.2.rowRegion.getD r' 0 = po.2.k1 := fun r' hr' => by
              obtain ⟨a1, a2⟩ := hall r' (List.mem_cons_of_mem r hr')
              exact ⟨Nat.lt_of_lt_of_le a1 hm1.1, (hm1.2.1 _ a1).trans (a2.trans hm1.2.2.2.1.symm)⟩
            obtain ⟨s2', hrest, hI', hR'⟩ := ih.2 hIo hRo hall' h
            exact ⟨s2', by rw [ho2]; simp only [bm_run_pure]; exact hrest, hI', hR'⟩
    intro pls; induction pls with
    | nil =>
      constructor
      · intro s s' a h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩
      · intro Z s1 s2 s1' a hI hR _ h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rcases h with ⟨_, rfl⟩; cases a
        exact ⟨s2, ⟨trivial, rfl⟩, hI, hR⟩
    | cons pl pls ih =>
      constructor
      · intro s s' a h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind, ← Array.forIn_toList] at h
        cases hp : (forIn (m := BM) pl.toList () _).run s with
        | error _ => rw [hp] at h; cases h
        | ok pp =>
          rw [hp] at h; simp only [bm_run_pure] at h
          obtain ⟨hm1, hmo1, hpr1, hce1, hsp1⟩ := (hInner pl.toList).1 hp
          obtain ⟨hm2, hmo2, hpr2, hce2, hsp2⟩ := ih.1 h
          exact ⟨rowMono_trans hm1 hm2, Nat.le_trans hmo1 hmo2,
            fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
            fun p hp' => by have h1 := hce1 p hp'; rw [hce2 p (h1 ▸ hp'), h1],
            ⟨Nat.le_trans hsp1.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi hsp1.1), hsp1.2 i hi]⟩⟩
      · intro Z s1 s2 s1' a hI hR hall h
        rw [List.forIn_cons, bm_run_bind, bm_run_bind, ← Array.forIn_toList] at h ⊢
        cases hp : (forIn (m := BM) pl.toList () _).run s1 with
        | error _ => rw [hp] at h; cases h
        | ok pp =>
          rw [hp] at h; simp only [bm_run_pure] at h
          obtain ⟨s2p, hp2, hIp, hRp⟩ := (hInner pl.toList).2 hI hR (hall pl List.mem_cons_self) hp
          have hm1 := ((hInner pl.toList).1 hp).1
          have hall' : ∀ pl' ∈ pls, ∀ r ∈ pl'.toList, r < pp.2.rowRegion.size ∧ pp.2.rowRegion.getD r 0 = pp.2.k1 :=
            fun pl' hpl' r hr => by
              obtain ⟨a1, a2⟩ := hall pl' (List.mem_cons_of_mem pl hpl') r hr
              exact ⟨Nat.lt_of_lt_of_le a1 hm1.1, (hm1.2.1 _ a1).trans (a2.trans hm1.2.2.2.1.symm)⟩
          obtain ⟨s2', hrest, hI', hR'⟩ := ih.2 hIp hRp hall' h
          exact ⟨s2', by rw [hp2]; simp only [bm_run_pure]; exact hrest, hI', hR'⟩
  -- Combine all 4 loops of `roundRows`
  have hPoolLoop : ∀ (k0 : Array ℕ), Preserves (forIn k0 () fun r _ => do
      for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
      pure (ForInStep.yield ())) :=
    fun k0 => preserves_forIn_array k0 () _ fun r _ _ =>
      preserves_bind (preserves_forIn_range _ _ _ fun u _ => preserves_bind (preserves_poolPush _) fun _ => preserves_pure _) fun _ => preserves_pure _
  have hPoolMono : ∀ (k0 : Array ℕ) {s s' : St} {a : Unit},
      (forIn k0 () fun r _ => do
        for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
        pure (ForInStep.yield ())).run s = .ok (a, s') → RowMono s s' :=
    fun k0 => rowMono_forIn_array k0 () _ fun r _ _ sa sb _ h => by
      rw [bm_run_bind] at h; cases h1 : (forIn (m := BM) [0:3] () _).run sa with
      | error _ => rw [h1] at h; cases h
      | ok p1 =>
        rw [h1] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact rowMono_forIn_range _ _ _ (fun u _ sc sd _ h2 => by
          rw [bm_run_bind] at h2; cases h3 : (Builder.poolPush _).run sc with
          | error _ => rw [h3] at h2; cases h2
          | ok p3 => rw [h3] at h2; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact rowMono_poolPush h3) h1
  -- Full step decomposition of `Builder.roundRows planes`
  have hRun : ∀ {s s' : St} {k0 : Array ℕ} {k1 : Array (Array ℕ)},
      (Builder.roundRows planes).run s = .ok ((k0, k1), s') →
      RowMono s s' ∧
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
      k0.size = 64 ∧ (∀ r ∈ k0.toList, r < s'.rowRegion.size ∧ s'.rowRegion.getD r 0 = s'.k0) := by
    intro s s' k0 k1 h
    unfold Builder.roundRows at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h
    rw [bm_run_bind] at h
    cases h1 : (forIn (m := BM) [0:64] #[] _).run s with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      cases h2 : (forIn (m := BM) (List.range' ([1:planes] : Std.Legacy.Range).start ([1:planes] : Std.Legacy.Range).size ([1:planes] : Std.Legacy.Range).step) #[] _).run p1.2 with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
        cases h3 : (forIn (m := BM) p1.1 () _).run p2.2 with
        | error _ => rw [h3] at h; cases h
        | ok p3 =>
          rw [h3] at h; dsimp only at h; rw [bm_run_bind, ← Array.forIn_toList] at h
          cases h4 : (forIn (m := BM) p2.1.toList () _).run p3.2 with
          | error _ => rw [h4] at h; cases h
          | ok p4 =>
            rw [h4] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
            obtain ⟨hm1, hmo1, hpr1, hce1, hsp1, hsz1, hmem1⟩ := (allocRows_spec s.k0 64 #[]).1 h1
            obtain ⟨hm2, hmo2, hpr2, hce2, hsp2, _⟩ := (hK1 s.k1 (List.range' ([1:planes] : Std.Legacy.Range).start ([1:planes] : Std.Legacy.Range).size ([1:planes] : Std.Legacy.Range).step) #[]).1 h2
            have hm3 := hPoolMono p1.1 h3
            have hp3 := hPoolLoop p1.1
            obtain ⟨hm4, hmo4, hpr4, hce4, hsp4⟩ := (hOfferLoop p2.1.toList).1 h4
            have hm24 := rowMono_trans hm2 (rowMono_trans hm3 hm4)
            refine ⟨rowMono_trans hm1 hm24,
              Nat.le_trans hmo1 (Nat.le_trans hmo2 (Nat.le_trans (hp3.mono h3) hmo4)),
              fun v hv => by
                rw [hpr4 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv hmo1) hmo2) (hp3.mono h3)),
                    hp3.prodStable h3 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv hmo1) hmo2),
                    hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
              fun p hp => by
                have c1 := hce1 p hp; have c2 := hce2 p (c1 ▸ hp)
                have c3 := hp3.cellStable h3 p (c2 ▸ c1 ▸ hp)
                rw [hce4 p (c3 ▸ c2 ▸ c1 ▸ hp), c3, c2, c1],
              ⟨Nat.le_trans hsp1.1 (Nat.le_trans hsp2.1 (Nat.le_trans (hp3.spongeStable h3).1 hsp4.1)),
               fun i hi => by
                rw [hsp4.2 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hsp1.1) hsp2.1) (hp3.spongeStable h3).1),
                    (hp3.spongeStable h3).2 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hsp1.1) hsp2.1),
                    hsp2.2 i (Nat.lt_of_lt_of_le hi hsp1.1), hsp1.2 i hi]⟩,
              by simpa using hsz1, ?_⟩
            intro r hr
            rcases hmem1 r hr with he | ⟨hrlt, hreq⟩
            · simp at he
            · exact ⟨Nat.lt_of_lt_of_le hrlt hm24.1, (hm24.2.1 _ hrlt).trans (hreq.trans (rowMono_trans hm1 hm24).2.2.1.symm)⟩
  refine ⟨⟨fun h => (hRun h).2.1, fun h => (hRun h).2.2.1, fun h => (hRun h).2.2.2.1, fun h => (hRun h).2.2.2.2.1, ?_⟩,
    fun h => let r := hRun h; ⟨r.1, r.2.2.2.2.2⟩⟩
  intro Z s1 s2 s1' a hI hR h hlt
  unfold Builder.roundRows at h ⊢
  rw [bm_run_bind, bm_run_get] at h ⊢; dsimp only at h ⊢
  simp only [← skel_k0 hR.skel, ← skel_k1 hR.skel] at h ⊢
  rw [bm_run_bind] at h ⊢
  cases h1 : (forIn (m := BM) [0:64] #[] _).run s1 with
  | error _ => rw [h1] at h; cases h
  | ok p1 =>
    rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
    cases h2 : (forIn (m := BM) (List.range' ([1:planes] : Std.Legacy.Range).start ([1:planes] : Std.Legacy.Range).size ([1:planes] : Std.Legacy.Range).step) #[] _).run p1.2 with
    | error _ => rw [h2] at h; cases h
    | ok p2 =>
      rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h3 : (forIn (m := BM) p1.1 () _).run p2.2 with
      | error _ => rw [h3] at h; cases h
      | ok p3 =>
        rw [h3] at h; dsimp only at h; rw [bm_run_bind, ← Array.forIn_toList] at h
        cases h4 : (forIn (m := BM) p2.1.toList () _).run p3.2 with
        | error _ => rw [h4] at h; cases h
        | ok p4 =>
          rw [h4] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨s2_1, h1', hI1, hR1⟩ := (allocRows_spec s1.k0 64 #[]).2 hI hR hI.k0Ok.1 h1
          have hm1 := ((allocRows_spec s1.k0 64 #[]).1 h1).1
          have hk1_1 : s1.k1 < p1.2.regions.size := by rw [← hm1.2.2.2.1]; exact hI1.k1Ok.1
          obtain ⟨s2_2, h2', hI2, hR2⟩ := (hK1 s1.k1 (List.range' ([1:planes] : Std.Legacy.Range).start ([1:planes] : Std.Legacy.Range).size ([1:planes] : Std.Legacy.Range).step) #[]).2 hI1 hR1 hk1_1 h2
          obtain ⟨hm2, _, _, _, _, hmem2⟩ := (hK1 s1.k1 (List.range' ([1:planes] : Std.Legacy.Range).start ([1:planes] : Std.Legacy.Range).size ([1:planes] : Std.Legacy.Range).step) #[]).1 h2
          have hlt3 : p3.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hOfferLoop p2.1.toList).1 h4).2.1 hlt
          obtain ⟨s2_3, h3', hI3, hR3⟩ := (hPoolLoop p1.1).sim hI2 hR2 h3 hlt3
          have hm3 := hPoolMono p1.1 h3
          have hall_k1 : ∀ pl ∈ p2.1.toList, ∀ r ∈ pl.toList, r < p3.2.rowRegion.size ∧ p3.2.rowRegion.getD r 0 = p3.2.k1 := by
            intro pl hpl r hr
            rcases hmem2 pl hpl with he | hall
            · simp at he
            · obtain ⟨hrlt, hreq⟩ := hall r hr
              exact ⟨Nat.lt_of_lt_of_le hrlt hm3.1, (hm3.2.1 _ hrlt).trans (hreq.trans (rowMono_trans hm1 (rowMono_trans hm2 hm3)).2.2.2.1.symm)⟩
          obtain ⟨s2_4, h4', hI4, hR4⟩ := (hOfferLoop p2.1.toList).2 hI3 hR3 hall_k1 h4
          refine ⟨s2_4, ?_, hI4, hR4⟩
          rw [h1']; dsimp only; rw [bm_run_bind, Std.Legacy.Range.forIn_eq_forIn_range', h2']
          dsimp only; rw [bm_run_bind, h3']; dsimp only; rw [bm_run_bind, ← Array.forIn_toList, h4']
          rfl

/-! ## `permute` (factored into `rounds` + `input` + `permuteTail`) -/

private def permuteTail (rounds : Array (Array ℕ × Array (Array ℕ))) (a0 : Array Val) (lastPlanes : ℕ) : BM (Array Val) := do
  let mut a := a0
  let mut trA : Array (Array Val) := #[a]
  let mut c : Array Val := Array.replicate 320 0
  let mut r := 0
  for u in [0:320] do
    let (x, z) := (u % 5, u / 5)
    if u % 2 == 0 then
      r ← Builder.row (← get).kprep
      Builder.poolPush (r, 12)
      Builder.poolPush (r, 14)
    let base := 6 * (u % 2)
    for y in [0:5] do
      Builder.place r (base + y) (a.getD (64 * (x + 5 * y) + z) 0)
    c := c.set! (64 * x + z) (← Builder.produce r (base + 5))
  let mut trC : Array (Array Val) := #[c]
  let mut d ← Builder.dMix c
  let mut trD : Array (Array Val) := #[d]
  let mut trP : Array (Array (Array Val)) := #[]
  for j in [0:24] do
    let rc := keccakRC.getD j 0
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
    trP := trP.push planes
    a := out
    trA := trA.push a
    if j < 23 then
      c := p
      trC := trC.push c
      d ← Builder.dMix c
      trD := trD.push d
  modify fun s => { s with keccaks := s.keccaks.push ⟨trA, trC, trD, trP, lastPlanes⟩ }
  return a

private theorem permute_eq (input : Array Bit) (lanes : ℕ) :
    Builder.permute input lanes = (do
      need (input.size == 1600) "a permutation's input is 1600 bits"
      need (1 ≤ lanes && lanes ≤ 25) "a permutation's lanes read"
      let lastPlanes := (lanes + 4) / 5
      let mut rounds : Array (Array ℕ × Array (Array ℕ)) := #[]
      for j in [0:24] do rounds := rounds.push (← Builder.roundRows (if j == 23 then lastPlanes else 5))
      let mut a : Array Val := #[]
      for x in input do
        a := a.push (← match x with
          | .v v => pure v
          | .zero => Builder.fresh 0
          | .one => Builder.fresh 1)
      permuteTail rounds a lastPlanes) := rfl

private theorem row_kprep_step {α : Type} (c : Bool) (r0 : ℕ) (jp : ℕ → BM α) (hjp : ∀ r, Preserves (jp r)) :
    Preserves (if c then (do let r ← Builder.row (← get).kprep; Builder.poolPush (r, 12); Builder.poolPush (r, 14); jp r) else jp r0) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hjp r0
  · simp only [↓reduceIte]
    refine preserves_get_bind_at _ (fun s1 s2 h => by rw [skel_kprep h]) ?_ ?_
    · intro s s' a h
      rw [bm_run_bind] at h; cases hr : (Builder.row s.kprep).run s with
      | error _ => rw [hr] at h; cases h
      | ok pr =>
        rw [hr] at h; dsimp only at h
        have h1 := (preserves_row_in s.kprep).1 hr
        have h2 : Preserves (do Builder.poolPush (pr.1, 12); Builder.poolPush (pr.1, 14); jp pr.1) :=
          preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ => hjp pr.1
        obtain ⟨a1, b1⟩ := h1.2.2.2; obtain ⟨a2, b2⟩ := h2.spongeStable h
        exact ⟨Nat.le_trans h1.1 (h2.mono h),
          fun v hv => by rw [h2.prodStable h v (Nat.lt_of_lt_of_le hv h1.1), h1.2.1 v hv],
          fun p hp => by have hp1 := h1.2.2.1 p hp; rw [h2.cellStable h p (hp1 ▸ hp), hp1],
          Nat.le_trans a1 a2, fun i hi => by rw [b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
    · intro Z s1 s2 s1' a hI hR h hlt
      rw [bm_run_bind] at h ⊢; cases hr : (Builder.row s1.kprep).run s1 with
      | error _ => rw [hr] at h; cases h
      | ok pr =>
        rw [hr] at h; dsimp only at h
        have h2 : Preserves (do Builder.poolPush (pr.1, 12); Builder.poolPush (pr.1, 14); jp pr.1) :=
          preserves_bind (preserves_poolPush _) fun _ => preserves_bind (preserves_poolPush _) fun _ => hjp pr.1
        obtain ⟨s2r, hr2, hIr, hRr⟩ := (preserves_row_in s1.kprep).2 hI hR hI.kprepOk hr
        obtain ⟨s2', h2', hI', hR'⟩ := h2.sim hIr hRr h hlt
        exact ⟨s2', by rw [hr2]; exact h2', hI', hR'⟩

private theorem setKappa_k0_pair {rw : ℕ} {Z : List ℕ} {s1 s2 s1' : St} {a : Unit}
    (hI : Inv Z s1) (hR : StRel Z s1 s2)
    (hk0row : rw < s1.rowRegion.size ∧ s1.rowRegion.getD rw 0 = s1.k0)
    (h : (Builder.setKappa rw 0 1 >>= fun _ => Builder.setKappa rw 5 1).run s1 = .ok (a, s1')) :
    ∃ s2', (Builder.setKappa rw 0 1 >>= fun _ => Builder.setKappa rw 5 1).run s2 = .ok (a, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' := by
  have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
  have hne0 : s1.formulaAtRaw (rw * 16 + 0) ≠ Builder.spare := by
    unfold St.formulaAtRaw; rw [hw1]; dsimp only
    have hd : (rw * 16 + 0) / 16 = rw := by omega
    have hm : (rw * 16 + 0) % 16 = 0 := by omega
    rw [hd, hm, hk0row.2, hI.k0Ok.2]; exact k0Roles_zero_ne_spare
  have hnotZ0 : rw * 16 + 0 ∉ Z := fun hm => hne0 (hI.zProt _ hm).2.2
  rw [bm_run_bind] at h ⊢
  cases h1 : (Builder.setKappa rw 0 1).run s1 with
  | error _ => rw [h1] at h; cases h
  | ok p1 =>
    rw [h1] at h; dsimp only at h
    obtain ⟨s2_1, h1', hI1, hR1⟩ := (preserves_setKappa_not_mem rw 0 1).2 hI hR hnotZ0 (.inr hne0) h1
    have hm1 := rowMono_setKappa h1
    have hw1' : 2 ^ p1.2.logWidth = 16 := by rw [hI1.logW]; decide
    have hne5 : p1.2.formulaAtRaw (rw * 16 + 5) ≠ Builder.spare := by
      unfold St.formulaAtRaw; rw [hw1']; dsimp only
      have hd : (rw * 16 + 5) / 16 = rw := by omega
      have hm : (rw * 16 + 5) % 16 = 5 := by omega
      rw [hd, hm, hm1.2.1 _ hk0row.1, hk0row.2, ← hm1.2.2.1, hI1.k0Ok.2]; exact k0Roles_five_ne_spare
    have hnotZ5 : rw * 16 + 5 ∉ Z := fun hm => hne5 (hI1.zProt _ hm).2.2
    obtain ⟨s2', h2', hI', hR'⟩ := (preserves_setKappa_not_mem rw 5 1).2 hI1 hR1 hnotZ5 (.inr hne5) h
    exact ⟨s2', by rw [h1']; exact h2', hI', hR'⟩

/-- `permuteTail` preserves `(Inv Z, StRel Z)` whenever every `rounds[j].1[z]` is a `k0` row,
and pushes a `KeccakT` with `a[0] = a0`. -/
private theorem permuteTail_spec (rounds : Array (Array ℕ × Array (Array ℕ))) (a0 : Array Val) (lastPlanes : ℕ) :
    (∀ {s s' : St} {out : Array Val},
      (permuteTail rounds a0 lastPlanes).run s = .ok (out, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
      s'.keccaks.size = s.keccaks.size + 1 ∧
      (∀ i < s.keccaks.size, s'.keccaks.getD i default = s.keccaks.getD i default) ∧
      (s'.keccaks.getD s.keccaks.size default).a.getD 0 #[] = a0 ∧
      s'.logWidth = s.logWidth ∧ s'.sponges = s.sponges) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {out : Array Val},
      Inv Z s1 → StRel Z s1 s2 →
      (∀ j < 24, ∀ z < 64,
        (rounds.getD j default).1.getD z 0 < s1.rowRegion.size ∧
        s1.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = s1.k0) →
      (permuteTail rounds a0 lastPlanes).run s1 = .ok (out, s1') → s1'.producer.size < NONE →
      ∃ s2', (permuteTail rounds a0 lastPlanes).run s2 = .ok (out, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
  -- Part A: `c0` loop (`for u in [0:320]`)
  have hC0_pres : Preserves (forIn [0:320] ((Array.replicate 320 (0 : Val)), (0 : ℕ)) fun u st => do
      let (c, r) := st
      let (x, z) := (u % 5, u / 5)
      let r ← if u % 2 == 0 then do
          let r ← Builder.row (← get).kprep
          Builder.poolPush (r, 12)
          Builder.poolPush (r, 14)
          pure r
        else pure r
      let base := 6 * (u % 2)
      for y in [0:5] do
        Builder.place r (base + y) (a0.getD (64 * (x + 5 * y) + z) 0)
      let v ← Builder.produce r (base + 5)
      pure (ForInStep.yield (c.set! (64 * x + z) v, r))) ∧
    (∀ {s s' : St} {res : Array Val × ℕ},
      (forIn [0:320] ((Array.replicate 320 (0 : Val)), (0 : ℕ)) fun u st => do
        let (c, r) := st
        let (x, z) := (u % 5, u / 5)
        let r ← if u % 2 == 0 then do
            let r ← Builder.row (← get).kprep
            Builder.poolPush (r, 12)
            Builder.poolPush (r, 14)
            pure r
          else pure r
        let base := 6 * (u % 2)
        for y in [0:5] do
          Builder.place r (base + y) (a0.getD (64 * (x + 5 * y) + z) 0)
        let v ← Builder.produce r (base + 5)
        pure (ForInStep.yield (c.set! (64 * x + z) v, r))).run s = .ok (res, s') → RowMono s s') := by
    constructor
    · refine preserves_forIn_range _ _ _ fun u ⟨c, r⟩ => ?_
      refine row_kprep_step (u % 2 == 0) r (fun r' => do
        let r ← pure r'
        for y in [0:5] do Builder.place r (6 * (u % 2) + y) (a0.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
        let v ← Builder.produce r (6 * (u % 2) + 5)
        pure (ForInStep.yield (c.set! (64 * (u % 5) + u / 5) v, r))) fun r' =>
          preserves_bind (preserves_pure r') fun r =>
            preserves_bind (preserves_forIn_range _ _ _ fun y _ =>
              preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ =>
            preserves_bind (preserves_produce _ _) fun v => preserves_pure _
    · intro s s' res h
      refine rowMono_forIn_range _ _ _ (fun u ⟨c, r⟩ sa sb res' hu => ?_) h
      have hTailM : ∀ {r' : ℕ} {sc : St},
          (do for y in [0:5] do Builder.place r' (6 * (u % 2) + y) (a0.getD (64 * (u % 5 + 5 * y) + u / 5) 0)
              let v ← Builder.produce r' (6 * (u % 2) + 5)
              pure (ForInStep.yield (c.set! (64 * (u % 5) + u / 5) v, r'))).run sc = .ok (res', sb) → RowMono sc sb := by
        intro r' sc ht
        rw [bm_run_bind] at ht; cases hy : (forIn (m := BM) [0:5] () _).run sc with
        | error _ => rw [hy] at ht; cases ht
        | ok py =>
          rw [hy] at ht; dsimp only at ht; rw [bm_run_bind] at ht
          cases hp : (Builder.produce _ _).run py.2 with
          | error _ => rw [hp] at ht; cases ht
          | ok pp =>
            rw [hp] at ht; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at ht; rcases ht with ⟨_, rfl⟩
            have my := rowMono_forIn_range _ _ _ (fun y _ sd se _ hy' => by
              rw [bm_run_bind] at hy'; cases hpl : (Builder.place _ _ _).run sd with
              | error _ => rw [hpl] at hy'; cases hy'
              | ok ppl => rw [hpl] at hy'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hy'; rcases hy' with ⟨_, rfl⟩; exact rowMono_place hpl) hy
            exact rowMono_trans my (rowMono_produce hp)
      cases hev : (u % 2 == 0)
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hu
        rw [bm_run_bind, bm_run_pure] at hu; dsimp only at hu
        exact hTailM hu
      · simp only [hev, ↓reduceIte] at hu
        rw [bm_run_bind, bm_run_get] at hu; dsimp only at hu; rw [bm_run_bind] at hu
        cases hr : (Builder.row sa.kprep).run sa with
        | error _ => rw [hr] at hu; cases hu
        | ok pr =>
          rw [hr] at hu; dsimp only at hu; rw [bm_run_bind] at hu
          cases hp1 : (Builder.poolPush (pr.1, 12)).run pr.2 with
          | error _ => rw [hp1] at hu; cases hu
          | ok pp1 =>
            rw [hp1] at hu; dsimp only at hu; rw [bm_run_bind] at hu
            cases hp2 : (Builder.poolPush (pr.1, 14)).run pp1.2 with
            | error _ => rw [hp2] at hu; cases hu
            | ok pp2 =>
              rw [hp2] at hu; dsimp only at hu; rw [bm_run_bind, bm_run_pure] at hu; dsimp only at hu
              exact rowMono_trans (rowMono_row hr).1 (rowMono_trans (rowMono_poolPush hp1) (rowMono_trans (rowMono_poolPush hp2) (hTailM hu)))
  -- Part B: `for z in [0:64]` with `setKappa` on `k0[z]`
  have hK0SetLoop : ∀ (rc : UInt64) (k0 : Array ℕ) (planesJ : ℕ) (out0 p0 : Array Val),
      (∀ {s s' : St} {res : Array Val × Array Val},
        (forIn [0:64] (out0, p0) fun z st => do
          let rw := k0.getD z 0
          if rc >>> z.toUInt64 &&& 1 == 1 then
            Builder.setKappa rw 0 1
            Builder.setKappa rw 5 1
          let (out, p) ← forIn [0:5] st fun x st => do
            let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
            let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield (out, p))).run s = .ok (res, s') →
        RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {res : Array Val × Array Val},
        Inv Z s1 → StRel Z s1 s2 →
        (∀ z < 64, k0.getD z 0 < s1.rowRegion.size ∧ s1.rowRegion.getD (k0.getD z 0) 0 = s1.k0) →
        (forIn [0:64] (out0, p0) fun z st => do
          let rw := k0.getD z 0
          if rc >>> z.toUInt64 &&& 1 == 1 then
            Builder.setKappa rw 0 1
            Builder.setKappa rw 5 1
          let (out, p) ← forIn [0:5] st fun x st => do
            let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
            let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield (out, p))).run s1 = .ok (res, s1') → s1'.producer.size < NONE →
        ∃ s2', (forIn [0:64] (out0, p0) fun z st => do
          let rw := k0.getD z 0
          if rc >>> z.toUInt64 &&& 1 == 1 then
            Builder.setKappa rw 0 1
            Builder.setKappa rw 5 1
          let (out, p) ← forIn [0:5] st fun x st => do
            let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
            let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield (out, p))).run s2 = .ok (res, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
    intro rc k0 planesJ out0 p0
    have hXLoop : ∀ (rw z : ℕ) (st : Array Val × Array Val),
        Preserves (do
          let p ← forIn [0:5] st fun x st => do
            let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
            let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield p)) ∧
        (∀ {s s' : St} {r : ForInStep (Array Val × Array Val)},
          (do let p ← forIn [0:5] st fun x st => do
                let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
                let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
                pure (ForInStep.yield (out, p))
              pure (ForInStep.yield p)).run s = .ok (r, s') → RowMono s s') := by
      intro rw z st; constructor
      · refine preserves_bind (preserves_forIn_range _ _ _ fun x st' => ?_) fun p => preserves_pure _
        refine preserves_bind (preserves_produce rw x) fun v1 => ?_
        by_cases hgt : planesJ > 1
        · simp only [hgt, ↓reduceIte]
          exact preserves_bind (preserves_produce rw (5 + x)) fun v2 => preserves_bind (preserves_pure _) fun _ => preserves_pure _
        · simp only [hgt, ↓reduceIte]
          exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
      · intro s s' r h
        rw [bm_run_bind] at h; cases h1 : (forIn (m := BM) [0:5] st _).run s with
        | error _ => rw [h1] at h; cases h
        | ok p1 =>
          rw [h1] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          refine rowMono_forIn_range _ _ _ (fun x st' sa sb _ hx => ?_) h1
          rw [bm_run_bind] at hx; cases hp1 : (Builder.produce rw x).run sa with
          | error _ => rw [hp1] at hx; cases hx
          | ok pp1 =>
            rw [hp1] at hx; dsimp only at hx
            by_cases hgt : planesJ > 1
            · simp only [hgt, ↓reduceIte, bm_run_bind] at hx
              cases hp2 : (Builder.produce rw (5 + x)).run pp1.2 with
              | error _ => rw [hp2] at hx; cases hx
              | ok pp2 =>
                rw [hp2] at hx; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨_, rfl⟩
                exact rowMono_trans (rowMono_produce hp1) (rowMono_produce hp2)
            · simp only [hgt, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hx
              rcases hx with ⟨_, rfl⟩; exact rowMono_produce hp1
    -- Induct on `zs : List ℕ` (with `∀ z ∈ zs, z < 64`)
    have hZList : ∀ (zs : List ℕ) (st0 : Array Val × Array Val),
        (∀ {s s' : St} {res : Array Val × Array Val},
          (forIn zs st0 fun z st => do
            let rw := k0.getD z 0
            if rc >>> z.toUInt64 &&& 1 == 1 then
              Builder.setKappa rw 0 1
              Builder.setKappa rw 5 1
            let p ← forIn [0:5] st fun x st => do
              let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
              let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield p)).run s = .ok (res, s') →
          RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
          (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
          (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
          (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
        (∀ {Z : List ℕ} {s1 s2 s1' : St} {res : Array Val × Array Val},
          Inv Z s1 → StRel Z s1 s2 →
          (∀ z ∈ zs, k0.getD z 0 < s1.rowRegion.size ∧ s1.rowRegion.getD (k0.getD z 0) 0 = s1.k0) →
          (forIn zs st0 fun z st => do
            let rw := k0.getD z 0
            if rc >>> z.toUInt64 &&& 1 == 1 then
              Builder.setKappa rw 0 1
              Builder.setKappa rw 5 1
            let p ← forIn [0:5] st fun x st => do
              let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
              let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield p)).run s1 = .ok (res, s1') → s1'.producer.size < NONE →
          ∃ s2', (forIn zs st0 fun z st => do
            let rw := k0.getD z 0
            if rc >>> z.toUInt64 &&& 1 == 1 then
              Builder.setKappa rw 0 1
              Builder.setKappa rw 5 1
            let p ← forIn [0:5] st fun x st => do
              let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
              let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield p)).run s2 = .ok (res, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
      intro zs; induction zs with
      | nil =>
        intro st0; constructor
        · intro s s' res h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩
        · intro Z s1 s2 s1' res hI hR _ h _; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩
          exact ⟨s2, ⟨rfl, rfl⟩, hI, hR⟩
      | cons z zs ih =>
        intro st0
        have hStep : ∀ (s1 : St) (rw : ℕ), rw = k0.getD z 0 →
            (∀ {s' res}, (do
              if rc >>> z.toUInt64 &&& 1 == 1 then Builder.setKappa rw 0 1; Builder.setKappa rw 5 1
              let p ← forIn [0:5] st0 fun x st => do
                let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
                let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
                pure (ForInStep.yield (out, p))
              pure (ForInStep.yield p)).run s1 = .ok (res, s') →
              RowMono s1 s' ∧ s1.producer.size ≤ s'.producer.size ∧
              (∀ v < s1.producer.size, s'.producer.getD v NONE = s1.producer.getD v NONE) ∧
              (∀ p, s1.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s1.cell.getD p NONE) ∧
              (s1.sponges.size ≤ s'.sponges.size ∧ ∀ i < s1.sponges.size, s'.sponges.getD i default = s1.sponges.getD i default)) := by
          intro s1 rw _ s' res hs
          have hx := hXLoop rw z st0
          cases hbit : (rc >>> z.toUInt64 &&& 1 == 1)
          · rw [hbit] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            exact ⟨hx.2 hs, hx.1.mono hs, hx.1.prodStable hs, hx.1.cellStable hs, hx.1.spongeStable hs⟩
          · rw [hbit] at hs; simp only [↓reduceIte] at hs
            rw [bm_run_bind] at hs; cases hk1 : (Builder.setKappa rw 0 1).run s1 with
            | error _ => rw [hk1] at hs; cases hs
            | ok pk1 =>
              rw [hk1] at hs; dsimp only at hs; rw [bm_run_bind] at hs
              cases hk2 : (Builder.setKappa rw 5 1).run pk1.2 with
              | error _ => rw [hk2] at hs; cases hs
              | ok pk2 =>
                rw [hk2] at hs; dsimp only at hs
                have s1p := (preserves_setKappa_not_mem rw 0 1).1 hk1
                have s2p := (preserves_setKappa_not_mem rw 5 1).1 hk2
                obtain ⟨a1, b1⟩ := s1p.2.2.2; obtain ⟨a2, b2⟩ := s2p.2.2.2; obtain ⟨a3, b3⟩ := hx.1.spongeStable hs
                exact ⟨rowMono_trans (rowMono_setKappa hk1) (rowMono_trans (rowMono_setKappa hk2) (hx.2 hs)),
                  Nat.le_trans s1p.1 (Nat.le_trans s2p.1 (hx.1.mono hs)),
                  fun v hv => by rw [hx.1.prodStable hs v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv s1p.1) s2p.1), s2p.2.1 v (Nat.lt_of_lt_of_le hv s1p.1), s1p.2.1 v hv],
                  fun p hp => by have c1 := s1p.2.2.1 p hp; have c2 := s2p.2.2.1 p (c1 ▸ hp); rw [hx.1.cellStable hs p (c2 ▸ c1 ▸ hp), c2, c1],
                  Nat.le_trans a1 (Nat.le_trans a2 a3), fun i hi => by rw [b3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) a2), b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
        constructor
        · intro s s' res h
          rw [List.forIn_cons, bm_run_bind] at h
          cases hs : (do
            if rc >>> z.toUInt64 &&& 1 == 1 then Builder.setKappa (k0.getD z 0) 0 1; Builder.setKappa (k0.getD z 0) 5 1
            let p ← forIn [0:5] st0 fun x st => do
              let out := st.1.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
              let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))) else pure st.2
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield p)).run s with
          | error _ => rw [hs] at h; cases h
          | ok ps =>
            rw [hs] at h; dsimp only at h
            obtain ⟨hm1, hmo1, hpr1, hce1, hsp1⟩ := hStep s (k0.getD z 0) rfl hs
            cases hst : ps.1 with
            | done b =>
              rw [hst] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
              exact ⟨hm1, hmo1, hpr1, hce1, hsp1⟩
            | yield b =>
              rw [hst] at h
              obtain ⟨hm2, hmo2, hpr2, hce2, hsp2⟩ := (ih b).1 h
              exact ⟨rowMono_trans hm1 hm2, Nat.le_trans hmo1 hmo2,
                fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
                fun p hp => by have c1 := hce1 p hp; rw [hce2 p (c1 ▸ hp), c1],
                Nat.le_trans hsp1.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi hsp1.1), hsp1.2 i hi]⟩
        · intro Z s1 s2 s1' res hI hR hall h hlt
          rw [List.forIn_cons, bm_run_bind] at h ⊢
          cases hs : (do
            if rc >>> z.toUInt64 &&& 1 == 1 then Builder.setKappa (k0.getD z 0) 0 1; Builder.setKappa (k0.getD z 0) 5 1
            let p ← forIn [0:5] st0 fun x st => do
              let out := st.1.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
              let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))) else pure st.2
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield p)).run s1 with
          | error _ => rw [hs] at h; cases h
          | ok ps =>
            rw [hs] at h; dsimp only at h
            have hlt1 : ps.2.producer.size < NONE := by
              cases hst : ps.1 with
              | done b => rw [hst] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlt
              | yield b => rw [hst] at h; exact Nat.lt_of_le_of_lt ((ih b).1 h).2.1 hlt
            have hStepSim : ∃ s2s, (do
              if rc >>> z.toUInt64 &&& 1 == 1 then Builder.setKappa (k0.getD z 0) 0 1; Builder.setKappa (k0.getD z 0) 5 1
              let p ← forIn [0:5] st0 fun x st => do
                let out := st.1.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
                let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))) else pure st.2
                pure (ForInStep.yield (out, p))
              pure (ForInStep.yield p)).run s2 = .ok (ps.1, s2s) ∧ Inv Z ps.2 ∧ StRel Z ps.2 s2s := by
              have hx := (hXLoop (k0.getD z 0) z st0).1
              cases hbit : (rc >>> z.toUInt64 &&& 1 == 1)
              · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hs ⊢
                exact hx.sim hI hR hs hlt1
              · simp only [hbit, ↓reduceIte] at hs ⊢
                have hpair : (do
                    Builder.setKappa (k0.getD z 0) 0 1
                    Builder.setKappa (k0.getD z 0) 5 1
                    let p ← forIn [0:5] st0 fun x st => do
                      let out := st.1.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
                      let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))) else pure st.2
                      pure (ForInStep.yield (out, p))
                    pure (ForInStep.yield p)) =
                    ((Builder.setKappa (k0.getD z 0) 0 1 >>= fun _ => Builder.setKappa (k0.getD z 0) 5 1) >>= fun _ =>
                      do let p ← forIn [0:5] st0 fun x st => do
                           let out := st.1.set! (64 * x + z) (← Builder.produce (k0.getD z 0) x)
                           let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce (k0.getD z 0) (5 + x))) else pure st.2
                           pure (ForInStep.yield (out, p))
                         pure (ForInStep.yield p)) := by
                  apply bm_ext; intro s; simp only [bm_run_bind]
                  cases (Builder.setKappa _ 0 1).run s with | error _ => rfl | ok _ => rfl
                rw [hpair, bm_run_bind] at hs ⊢
                cases hkp : (Builder.setKappa (k0.getD z 0) 0 1 >>= fun _ => Builder.setKappa (k0.getD z 0) 5 1).run s1 with
                | error _ => rw [hkp] at hs; cases hs
                | ok pkp =>
                  rw [hkp] at hs; dsimp only at hs
                  obtain ⟨s2k, hkp2, hIk, hRk⟩ := setKappa_k0_pair hI hR (hall z List.mem_cons_self) hkp
                  obtain ⟨s2s, hx2, hIs, hRs⟩ := hx.sim hIk hRk hs hlt1
                  exact ⟨s2s, by rw [hkp2]; exact hx2, hIs, hRs⟩
            obtain ⟨s2s, hs2, hIs, hRs⟩ := hStepSim
            have hm1 := (hStep s1 (k0.getD z 0) rfl hs).1
            cases hst : ps.1 with
            | done b =>
              rw [hst] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨s2s, by rw [hs2, hst]; rfl, hIs, hRs⟩
            | yield b =>
              rw [hst] at h
              have hall' : ∀ z' ∈ zs, k0.getD z' 0 < ps.2.rowRegion.size ∧ ps.2.rowRegion.getD (k0.getD z' 0) 0 = ps.2.k0 :=
                fun z' hz' => by
                  obtain ⟨a1, a2⟩ := hall z' (List.mem_cons_of_mem z hz')
                  exact ⟨Nat.lt_of_lt_of_le a1 hm1.1, (hm1.2.1 _ a1).trans (a2.trans hm1.2.2.1.symm)⟩
              obtain ⟨s2', hrest, hI', hR'⟩ := (ih b).2 hIs hRs hall' h hlt
              exact ⟨s2', by rw [hs2, hst]; exact hrest, hI', hR'⟩
    constructor
    · intro s s' res h; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h; exact (hZList _ _).1 h
    · intro Z s1 s2 s1' res hI hR hall h hlt
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h ⊢
      exact (hZList _ _).2 hI hR (fun z hz => hall z (by simp [List.mem_range'] at hz; omega)) h hlt
  -- Part C: Combine the `for j in [0:24]` loop!
  -- Each round `j` consists of: (1) `for l in [0:25]` (pure `Preserves` + `RowMono`), (2) `hK0SetLoop`, (3) `for yp in [1:planesJ]` (pure `Preserves` + `RowMono`), (4) `if j < 23 then dMix` (pure `Preserves` + `RowMono`)!
  have hL25 : ∀ (a d : Array Val) (k0 : Array ℕ) (k1 : Array (Array ℕ)),
      let planesJ := 1 + k1.size
      let rowOf := fun (plane z : ℕ) => if plane == 0 then k0.getD z 0 else (k1.getD (plane - 1) #[]).getD z 0
      Preserves (forIn [0:25] () fun l _ => do
        let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
        if yp < planesJ then
          for z in [0:64] do
            let rw := rowOf yp ((z + rho l) % 64)
            Builder.place rw xp (a.getD (64 * l + z) 0)
            Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
        pure (ForInStep.yield ())) ∧
      (∀ {s s' : St} {u : Unit},
        (forIn [0:25] () fun l _ => do
          let (xp, yp) := (Builder.PI l % 5, Builder.PI l / 5)
          if yp < planesJ then
            for z in [0:64] do
              let rw := rowOf yp ((z + rho l) % 64)
              Builder.place rw xp (a.getD (64 * l + z) 0)
              Builder.place rw (5 + xp) (d.getD (64 * (l % 5) + z) 0)
          pure (ForInStep.yield ())).run s = .ok (u, s') → RowMono s s') := by
    intro a d k0 k1
    constructor
    · refine preserves_forIn_range _ _ _ fun l _ => ?_
      by_cases hlt : Builder.PI l / 5 < 1 + k1.size
      · simp only [hlt, ↓reduceIte]
        exact preserves_bind (preserves_forIn_range _ _ _ fun z _ =>
          preserves_bind (preserves_place _ _ _) fun _ =>
            preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
      · simp only [hlt, ↓reduceIte]; exact preserves_pure _
    · intro s s' u h
      refine rowMono_forIn_range _ _ _ (fun l _ sa sb _ hl => ?_) h
      by_cases hlt : Builder.PI l / 5 < 1 + k1.size
      · simp only [hlt, ↓reduceIte, bm_run_bind] at hl
        cases hz : (forIn (m := BM) [0:64] () _).run sa with
        | error _ => rw [hz] at hl; cases hl
        | ok pz =>
          rw [hz] at hl; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨_, rfl⟩
          refine rowMono_forIn_range _ _ _ (fun z _ sc sd _ hz' => ?_) hz
          rw [bm_run_bind] at hz'; cases hp1 : (Builder.place _ _ _).run sc with
          | error _ => rw [hp1] at hz'; cases hz'
          | ok pp1 =>
            rw [hp1] at hz'; dsimp only at hz'; rw [bm_run_bind] at hz'
            cases hp2 : (Builder.place _ _ _).run pp1.2 with
            | error _ => rw [hp2] at hz'; cases hz'
            | ok pp2 =>
              rw [hp2] at hz'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hz'; rcases hz' with ⟨_, rfl⟩
              exact rowMono_trans (rowMono_place hp1) (rowMono_place hp2)
      · simp only [hlt, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hl
        rcases hl with ⟨_, rfl⟩; exact rowMono_refl _
  have hYpLoop : ∀ (k1 : Array (Array ℕ)) (out0 p0 : Array Val) (planes0 : Array (Array Val)),
      Preserves (forIn [1:1 + k1.size] (out0, p0, planes0) fun yp st => do
        let (out, p) ← forIn [0:64] (st.1, st.2.1) fun z st' => do
          let rw := (k1.getD (yp - 1) #[]).getD z 0
          for x in [0:5] do Builder.place rw (10 + x) (st'.2.getD (64 * x + z) 0)
          let (out, p) ← forIn [0:5] st' fun x st'' => do
            let out := st''.1.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
            let p := st''.2.set! (64 * x + z) (← Builder.produce rw (10 + x))
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield (out, p))
        pure (ForInStep.yield (out, p, st.2.2.push p))) ∧
      (∀ {s s' : St} {res : Array Val × Array Val × Array (Array Val)},
        (forIn [1:1 + k1.size] (out0, p0, planes0) fun yp st => do
          let (out, p) ← forIn [0:64] (st.1, st.2.1) fun z st' => do
            let rw := (k1.getD (yp - 1) #[]).getD z 0
            for x in [0:5] do Builder.place rw (10 + x) (st'.2.getD (64 * x + z) 0)
            let (out, p) ← forIn [0:5] st' fun x st'' => do
              let out := st''.1.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
              let p := st''.2.set! (64 * x + z) (← Builder.produce rw (10 + x))
              pure (ForInStep.yield (out, p))
            pure (ForInStep.yield (out, p))
          pure (ForInStep.yield (out, p, st.2.2.push p))).run s = .ok (res, s') → RowMono s s') := by
    intro k1 out0 p0 planes0; constructor
    · refine preserves_forIn_range _ _ _ fun yp st => ?_
      refine preserves_bind (preserves_forIn_range _ _ _ fun z st' => ?_) fun p => preserves_pure _
      refine preserves_bind (preserves_forIn_range _ _ _ fun x _ =>
        preserves_bind (preserves_place _ _ _) fun _ => preserves_pure _) fun _ => ?_
      refine preserves_bind (preserves_forIn_range _ _ _ fun x st'' =>
        preserves_bind (preserves_produce _ _) fun v1 =>
          preserves_bind (preserves_produce _ _) fun v2 => preserves_pure _) fun p => preserves_pure _
    · intro s s' res h
      refine rowMono_forIn_range _ _ _ (fun yp st sa sb _ hy => ?_) h
      rw [bm_run_bind] at hy; cases hz : (forIn (m := BM) [0:64] _ _).run sa with
      | error _ => rw [hz] at hy; cases hy
      | ok pz =>
        rw [hz] at hy; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hy; rcases hy with ⟨_, rfl⟩
        refine rowMono_forIn_range _ _ _ (fun z st' sc sd _ hz' => ?_) hz
        rw [bm_run_bind] at hz'; cases hpl : (forIn (m := BM) [0:5] () _).run sc with
        | error _ => rw [hpl] at hz'; cases hz'
        | ok ppl =>
          rw [hpl] at hz'; dsimp only at hz'; rw [bm_run_bind] at hz'
          cases hpr : (forIn (m := BM) [0:5] st' _).run ppl.2 with
          | error _ => rw [hpr] at hz'; cases hz'
          | ok ppr =>
            rw [hpr] at hz'; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hz'; rcases hz' with ⟨_, rfl⟩
            have m1 := rowMono_forIn_range _ _ _ (fun x _ se sf _ hx => by
              rw [bm_run_bind] at hx; cases hp : (Builder.place _ _ _).run se with
              | error _ => rw [hp] at hx; cases hx
              | ok pp => rw [hp] at hx; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨_, rfl⟩; exact rowMono_place hp) hpl
            have m2 := rowMono_forIn_range _ _ _ (fun x _ se sf _ hx => by
              rw [bm_run_bind] at hx; cases hp1 : (Builder.produce _ _).run se with
              | error _ => rw [hp1] at hx; cases hx
              | ok pp1 =>
                rw [hp1] at hx; dsimp only at hx; rw [bm_run_bind] at hx
                cases hp2 : (Builder.produce _ _).run pp1.2 with
                | error _ => rw [hp2] at hx; cases hx
                | ok pp2 =>
                  rw [hp2] at hx; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨_, rfl⟩
                  exact rowMono_trans (rowMono_produce hp1) (rowMono_produce hp2)) hpr
            exact rowMono_trans m1 m2
  -- Part D: `for j in [0:24]` loop body (induction on `js : List ℕ`)
  let RoundSt := Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array Val × Array (Array Val) × Array (Array (Array Val))
  let roundStep : ℕ → RoundSt → BM (ForInStep RoundSt) := fun j st => do
    let (a, trA, c, trC, d, trD, trP) := st
    let rc := keccakRC.getD j 0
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
    let (out, p) ← forIn [0:64] (Array.replicate 1600 NONE, Array.replicate 320 NONE) fun z st => do
      let rw := k0.getD z 0
      if rc >>> z.toUInt64 &&& 1 == 1 then
        Builder.setKappa rw 0 1
        Builder.setKappa rw 5 1
      let p ← forIn [0:5] st fun x st => do
        let out := st.1.set! (64 * x + z) (← Builder.produce rw x)
        let p ← if planesJ > 1 then pure (st.2.set! (64 * x + z) (← Builder.produce rw (5 + x))) else pure st.2
        pure (ForInStep.yield (out, p))
      pure (ForInStep.yield p)
    let (out, p, planes) ← forIn [1:planesJ] (out, p, #[p]) fun yp st => do
      let (out, p) ← forIn [0:64] (st.1, st.2.1) fun z st' => do
        let rw := (k1.getD (yp - 1) #[]).getD z 0
        for x in [0:5] do Builder.place rw (10 + x) (st'.2.getD (64 * x + z) 0)
        let (out, p) ← forIn [0:5] st' fun x st'' => do
          let out := st''.1.set! (64 * (x + 5 * yp) + z) (← Builder.produce rw x)
          let p := st''.2.set! (64 * x + z) (← Builder.produce rw (10 + x))
          pure (ForInStep.yield (out, p))
        pure (ForInStep.yield (out, p))
      pure (ForInStep.yield (out, p, st.2.2.push p))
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
      pure (ForInStep.yield (a, trA, c, trC, d, trD, trP))
  have hStep : ∀ (j : ℕ) (st : RoundSt),
      (∀ {s s' : St} {res : ForInStep RoundSt},
        (roundStep j st).run s = .ok (res, s') →
        RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
        (∀ st', res = .yield st' → 0 < st.2.1.size → st'.2.1.size = st.2.1.size + 1 ∧ st'.2.1.getD 0 #[] = st.2.1.getD 0 #[]) ∧
        (∀ st', res ≠ .done st')) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {res : ForInStep RoundSt},
        Inv Z s1 → StRel Z s1 s2 →
        (∀ z < 64, (rounds.getD j default).1.getD z 0 < s1.rowRegion.size ∧
          s1.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = s1.k0) →
        (roundStep j st).run s1 = .ok (res, s1') → s1'.producer.size < NONE →
        ∃ s2', (roundStep j st).run s2 = .ok (res, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
    intro j ⟨a, trA, c, trC, d, trD, trP⟩
    set k0 := (rounds.getD j default).1
    set k1 := (rounds.getD j default).2
    constructor
    · intro s s' res h
      dsimp only [roundStep] at h
      rw [bm_run_bind] at h; cases h1 : (forIn (m := BM) [0:25] () _).run s with
      | error _ => rw [h1] at h; cases h
      | ok p1 =>
        rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
        cases h2 : (forIn (m := BM) [0:64] _ _).run p1.2 with
        | error _ => rw [h2] at h; cases h
        | ok p2 =>
          rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
          cases h3 : (forIn (m := BM) [1:1 + k1.size] _ _).run p2.2 with
          | error _ => rw [h3] at h; cases h
          | ok p3 =>
            rw [h3] at h; dsimp only at h
            have hl := hL25 a d k0 k1
            have hk := hK0SetLoop (keccakRC.getD j 0) k0 (1 + k1.size) (Array.replicate 1600 NONE) (Array.replicate 320 NONE)
            have hy := hYpLoop k1 p2.1.1 p2.1.2 #[p2.1.2]
            obtain ⟨hm2, hmo2, hpr2, hce2, hsp2⟩ := hk.1 h2
            have hTrA : ∀ (out : Array Val), 0 < trA.size → (trA.push out).size = trA.size + 1 ∧ (trA.push out).getD 0 #[] = trA.getD 0 #[] :=
              fun out hpos => ⟨by simp, array_getD_push_lt _ _ _ _ hpos⟩
            by_cases hltj : j < 23
            · simp only [hltj, ↓reduceIte, bm_run_bind] at h
              cases h4 : (Builder.dMix p3.1.2.1).run p3.2 with
              | error _ => rw [h4] at h; cases h
              | ok p4 =>
                rw [h4] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hd := preserves_dMix p3.1.2.1
                obtain ⟨a1, b1⟩ := hl.1.spongeStable h1; obtain ⟨a3, b3⟩ := hy.1.spongeStable h3; obtain ⟨a4, b4⟩ := hd.1.spongeStable h4
                refine ⟨rowMono_trans (hl.2 h1) (rowMono_trans hm2 (rowMono_trans (hy.2 h3) (hd.2 h4))),
                  Nat.le_trans (hl.1.mono h1) (Nat.le_trans hmo2 (Nat.le_trans (hy.1.mono h3) (hd.1.mono h4))),
                  fun v hv => by
                    rw [hd.1.prodStable h4 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (hl.1.mono h1)) hmo2) (hy.1.mono h3)),
                      hy.1.prodStable h3 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (hl.1.mono h1)) hmo2),
                      hpr2 v (Nat.lt_of_lt_of_le hv (hl.1.mono h1)), hl.1.prodStable h1 v hv],
                  fun p hp => by
                    have c1 := hl.1.cellStable h1 p hp; have c2 := hce2 p (c1 ▸ hp)
                    have c3 := hy.1.cellStable h3 p (c2 ▸ c1 ▸ hp)
                    rw [hd.1.cellStable h4 p (c3 ▸ c2 ▸ c1 ▸ hp), c3, c2, c1],
                  ⟨Nat.le_trans a1 (Nat.le_trans hsp2.1 (Nat.le_trans a3 a4)), fun i hi => by
                    rw [b4 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) hsp2.1) a3),
                      b3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) hsp2.1),
                      hsp2.2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩,
                  fun st' heq hpos => by cases heq; exact hTrA p3.1.1 hpos,
                  fun st' hne => by cases hne⟩
            · simp only [hltj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨a1, b1⟩ := hl.1.spongeStable h1; obtain ⟨a3, b3⟩ := hy.1.spongeStable h3
              refine ⟨rowMono_trans (hl.2 h1) (rowMono_trans hm2 (hy.2 h3)),
                Nat.le_trans (hl.1.mono h1) (Nat.le_trans hmo2 (hy.1.mono h3)),
                fun v hv => by
                  rw [hy.1.prodStable h3 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (hl.1.mono h1)) hmo2),
                    hpr2 v (Nat.lt_of_lt_of_le hv (hl.1.mono h1)), hl.1.prodStable h1 v hv],
                fun p hp => by
                  have c1 := hl.1.cellStable h1 p hp; have c2 := hce2 p (c1 ▸ hp)
                  rw [hy.1.cellStable h3 p (c2 ▸ c1 ▸ hp), c2, c1],
                ⟨Nat.le_trans a1 (Nat.le_trans hsp2.1 a3), fun i hi => by
                  rw [b3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) hsp2.1),
                    hsp2.2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩,
                fun st' heq hpos => by cases heq; exact hTrA p3.1.1 hpos,
                fun st' hne => by cases hne⟩
    · intro Z s1 s2 s1' res hI hR hk0 h hlt
      dsimp only [roundStep] at h ⊢
      rw [bm_run_bind] at h ⊢; cases h1 : (forIn (m := BM) [0:25] () _).run s1 with
      | error _ => rw [h1] at h; cases h
      | ok p1 =>
        rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
        cases h2 : (forIn (m := BM) [0:64] _ _).run p1.2 with
        | error _ => rw [h2] at h; cases h
        | ok p2 =>
          rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
          cases h3 : (forIn (m := BM) [1:1 + k1.size] _ _).run p2.2 with
          | error _ => rw [h3] at h; cases h
          | ok p3 =>
            rw [h3] at h; dsimp only at h
            have hl := hL25 a d k0 k1
            have hk := hK0SetLoop (keccakRC.getD j 0) k0 (1 + k1.size) (Array.replicate 1600 NONE) (Array.replicate 320 NONE)
            have hy := hYpLoop k1 p2.1.1 p2.1.2 #[p2.1.2]
            have hlt3 : p3.2.producer.size < NONE := by
              by_cases hltj : j < 23
              · simp only [hltj, ↓reduceIte, bm_run_bind] at h
                cases h4 : (Builder.dMix p3.1.2.1).run p3.2 with
                | error _ => rw [h4] at h; cases h
                | ok p4 =>
                  rw [h4] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                  exact Nat.lt_of_le_of_lt ((preserves_dMix _).1.mono h4) hlt
              · simp only [hltj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hlt
            have hlt2 : p2.2.producer.size < NONE := Nat.lt_of_le_of_lt (hy.1.mono h3) hlt3
            have hlt1 : p1.2.producer.size < NONE := Nat.lt_of_le_of_lt (hk.1 h2).2.1 hlt2
            obtain ⟨s2_1, h1', hI1, hR1⟩ := hl.1.sim hI hR h1 hlt1
            have hm1 := hl.2 h1
            have hk0_1 : ∀ z < 64, k0.getD z 0 < p1.2.rowRegion.size ∧ p1.2.rowRegion.getD (k0.getD z 0) 0 = p1.2.k0 :=
              fun z hz => by
                obtain ⟨a1, a2⟩ := hk0 z hz
                exact ⟨Nat.lt_of_lt_of_le a1 hm1.1, (hm1.2.1 _ a1).trans (a2.trans hm1.2.2.1.symm)⟩
            obtain ⟨s2_2, h2', hI2, hR2⟩ := hk.2 hI1 hR1 hk0_1 h2 hlt2
            obtain ⟨s2_3, h3', hI3, hR3⟩ := hy.1.sim hI2 hR2 h3 hlt3
            by_cases hltj : j < 23
            · simp only [hltj, ↓reduceIte, bm_run_bind] at h
              cases h4 : (Builder.dMix p3.1.2.1).run p3.2 with
              | error _ => rw [h4] at h; cases h
              | ok p4 =>
                rw [h4] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                obtain ⟨s2_4, h4', hI4, hR4⟩ := (preserves_dMix p3.1.2.1).1.sim hI3 hR3 h4 hlt
                refine ⟨s2_4, ?_, hI4, hR4⟩
                rw [h1']; dsimp only; rw [bm_run_bind, h2']; dsimp only; rw [bm_run_bind, h3']; dsimp only
                simp only [hltj, ↓reduceIte, bm_run_bind, h4', bm_run_pure]
            · simp only [hltj, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨s2_3, ?_, hI3, hR3⟩
              rw [h1']; dsimp only; rw [bm_run_bind, h2']; dsimp only; rw [bm_run_bind, h3']; dsimp only
              simp only [hltj, ↓reduceIte, bm_run_pure]
  have hJList : ∀ (js : List ℕ) (st0 : RoundSt),
      (∀ {s s' : St} {res : RoundSt},
        (forIn js st0 roundStep).run s = .ok (res, s') →
        RowMono s s' ∧ s.producer.size ≤ s'.producer.size ∧
        (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
        (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
        (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
        (0 < st0.2.1.size → 0 < res.2.1.size ∧ res.2.1.getD 0 #[] = st0.2.1.getD 0 #[])) ∧
      (∀ {Z : List ℕ} {s1 s2 s1' : St} {res : RoundSt},
        Inv Z s1 → StRel Z s1 s2 →
        (∀ j ∈ js, ∀ z < 64, (rounds.getD j default).1.getD z 0 < s1.rowRegion.size ∧
          s1.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = s1.k0) →
        (forIn js st0 roundStep).run s1 = .ok (res, s1') → s1'.producer.size < NONE →
        ∃ s2', (forIn js st0 roundStep).run s2 = .ok (res, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
    intro js; induction js with
    | nil =>
      intro st0; constructor
      · intro s s' res h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rowMono_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩⟩
      · intro Z s1 s2 s1' res hI hR _ h _; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩
        exact ⟨s2, ⟨rfl, rfl⟩, hI, hR⟩
    | cons j js ih =>
      intro st0; constructor
      · intro s s' res h
        rw [List.forIn_cons, bm_run_bind] at h
        cases hs : (roundStep j st0).run s with
        | error _ => rw [hs] at h; cases h
        | ok ps =>
          rw [hs] at h; dsimp only at h
          obtain ⟨hm1, hmo1, hpr1, hce1, hsp1, htr1, hnd1⟩ := (hStep j st0).1 hs
          cases hst : ps.1 with
          | done b => exact absurd hst (hnd1 b)
          | yield b =>
            rw [hst] at h
            obtain ⟨hm2, hmo2, hpr2, hce2, hsp2, htr2⟩ := (ih b).1 h
            refine ⟨rowMono_trans hm1 hm2, Nat.le_trans hmo1 hmo2,
              fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
              fun p hp => by have c1 := hce1 p hp; rw [hce2 p (c1 ▸ hp), c1],
              ⟨Nat.le_trans hsp1.1 hsp2.1, fun i hi => by rw [hsp2.2 i (Nat.lt_of_lt_of_le hi hsp1.1), hsp1.2 i hi]⟩,
              fun hpos => ?_⟩
            obtain ⟨hsz1, heq1⟩ := htr1 b hst hpos
            obtain ⟨hpos2, heq2⟩ := htr2 (by omega)
            exact ⟨hpos2, heq2.trans heq1⟩
      · intro Z s1 s2 s1' res hI hR hall h hlt
        rw [List.forIn_cons, bm_run_bind] at h ⊢
        cases hs : (roundStep j st0).run s1 with
        | error _ => rw [hs] at h; cases h
        | ok ps =>
          rw [hs] at h; dsimp only at h
          obtain ⟨hm1, _, _, _, _, _, hnd1⟩ := (hStep j st0).1 hs
          cases hst : ps.1 with
          | done b => exact absurd hst (hnd1 b)
          | yield b =>
            rw [hst] at h
            have hlt1 : ps.2.producer.size < NONE := Nat.lt_of_le_of_lt ((ih b).1 h).2.1 hlt
            obtain ⟨s2s, hs2, hIs, hRs⟩ := (hStep j st0).2 hI hR (hall j List.mem_cons_self) hs hlt1
            have hall' : ∀ j' ∈ js, ∀ z < 64, (rounds.getD j' default).1.getD z 0 < ps.2.rowRegion.size ∧
                ps.2.rowRegion.getD ((rounds.getD j' default).1.getD z 0) 0 = ps.2.k0 :=
              fun j' hj' z hz => by
                obtain ⟨a1, a2⟩ := hall j' (List.mem_cons_of_mem j hj') z hz
                exact ⟨Nat.lt_of_lt_of_le a1 hm1.1, (hm1.2.1 _ a1).trans (a2.trans hm1.2.2.1.symm)⟩
            obtain ⟨s2', hrest, hI', hR'⟩ := (ih b).2 hIs hRs hall' h hlt
            exact ⟨s2', by rw [hs2, hst]; exact hrest, hI', hR'⟩
  -- Link `permuteTail` to `(hC0_pres, dMix, hJList, modify keccaks)`!
  have hTailEq : permuteTail rounds a0 lastPlanes = (do
      let (c, _) ← forIn [0:320] ((Array.replicate 320 (0 : Val)), (0 : ℕ)) fun u st => do
        let (c, r) := st
        let (x, z) := (u % 5, u / 5)
        let r ← if u % 2 == 0 then do
            let r ← Builder.row (← get).kprep
            Builder.poolPush (r, 12)
            Builder.poolPush (r, 14)
            pure r
          else pure r
        let base := 6 * (u % 2)
        for y in [0:5] do
          Builder.place r (base + y) (a0.getD (64 * (x + 5 * y) + z) 0)
        let v ← Builder.produce r (base + 5)
        pure (ForInStep.yield (c.set! (64 * x + z) v, r))
      let d ← Builder.dMix c
      let (a, trA, _, trC, _, trD, trP) ← forIn [0:24] (a0, #[a0], c, #[c], d, #[d], #[]) roundStep
      modify fun s => { s with keccaks := s.keccaks.push ⟨trA, trC, trD, trP, lastPlanes⟩ }
      pure a) := by
    unfold permuteTail
    apply bm_ext; intro s; rfl
  constructor
  · intro s s' out h
    rw [hTailEq, bm_run_bind] at h
    cases hc0 : (forIn (m := BM) [0:320] _ _).run s with
    | error _ => rw [hc0] at h; cases h
    | ok pc0 =>
      rw [hc0] at h; dsimp only at h; rw [bm_run_bind] at h
      cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with
      | error _ => rw [hd0] at h; cases h
      | ok pd0 =>
        rw [hd0] at h; dsimp only at h; rw [bm_run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h
        cases hj : (forIn (m := BM) (List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step) _ roundStep).run pd0.2 with
        | error _ => rw [hj] at h; cases h
        | ok pj =>
          rw [hj] at h; dsimp only at h
          simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hd := preserves_dMix pc0.1.1
          obtain ⟨hmj, hmoj, hprj, hcej, hspj, htrj⟩ := (hJList _ _).1 hj
          have hrm_all := rowMono_trans (hC0_pres.2 hc0) (rowMono_trans (hd.2 hd0) hmj)
          have hkeq : pj.2.keccaks = s.keccaks := hrm_all.2.2.2.2.1
          obtain ⟨a1, b1⟩ := hC0_pres.1.spongeStable hc0; obtain ⟨a2, b2⟩ := hd.1.spongeStable hd0
          refine ⟨Nat.le_trans (hC0_pres.1.mono hc0) (Nat.le_trans (hd.1.mono hd0) hmoj),
            fun v hv => by
              rw [hprj v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (hC0_pres.1.mono hc0)) (hd.1.mono hd0)),
                hd.1.prodStable hd0 v (Nat.lt_of_lt_of_le hv (hC0_pres.1.mono hc0)), hC0_pres.1.prodStable hc0 v hv],
            fun p hp => by
              have c1 := hC0_pres.1.cellStable hc0 p hp; have c2 := hd.1.cellStable hd0 p (c1 ▸ hp)
              rw [hcej p (c2 ▸ c1 ▸ hp), c2, c1],
            ⟨Nat.le_trans a1 (Nat.le_trans a2 hspj.1), fun i hi => by
              rw [hspj.2 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) a2), b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩,
            by simp [hkeq],
            fun i hi => by dsimp only; rw [hkeq]; exact array_getD_push_lt _ _ _ _ hi,
            by dsimp only; rw [hkeq, array_getD_push_eq]; exact (htrj (by simp)).2,
            hrm_all.2.2.2.2.2.1, hrm_all.2.2.2.2.2.2⟩
  · intro Z s1 s2 s1' out hI hR hk0 h hlt
    rw [hTailEq, bm_run_bind] at h ⊢
    cases hc0 : (forIn (m := BM) [0:320] _ _).run s1 with
    | error _ => rw [hc0] at h; cases h
    | ok pc0 =>
      rw [hc0] at h; dsimp only at h; rw [bm_run_bind] at h
      cases hd0 : (Builder.dMix pc0.1.1).run pc0.2 with
      | error _ => rw [hd0] at h; cases h
      | ok pd0 =>
        rw [hd0] at h; dsimp only at h; rw [bm_run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h
        cases hj : (forIn (m := BM) (List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step) _ roundStep).run pd0.2 with
        | error _ => rw [hj] at h; cases h
        | ok pj =>
          rw [hj] at h; dsimp only at h
          simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hd := preserves_dMix pc0.1.1
          have hltj : pj.2.producer.size < NONE := hlt
          have hltd : pd0.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hJList _ _).1 hj).2.1 hltj
          have hltc : pc0.2.producer.size < NONE := Nat.lt_of_le_of_lt (hd.1.mono hd0) hltd
          obtain ⟨s2c, hc2, hIc, hRc⟩ := hC0_pres.1.sim hI hR hc0 hltc
          obtain ⟨s2d, hd2, hId, hRd⟩ := hd.1.sim hIc hRc hd0 hltd
          have hmcd := rowMono_trans (hC0_pres.2 hc0) (hd.2 hd0)
          have hk0_d : ∀ j ∈ List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step, ∀ z < 64,
              (rounds.getD j default).1.getD z 0 < pd0.2.rowRegion.size ∧
              pd0.2.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = pd0.2.k0 :=
            fun j hj' z hz => by
              have hjl : j < 24 := by simp [List.mem_range'] at hj'; omega
              obtain ⟨a1, a2⟩ := hk0 j hjl z hz
              exact ⟨Nat.lt_of_lt_of_le a1 hmcd.1, (hmcd.2.1 _ a1).trans (a2.trans hmcd.2.2.1.symm)⟩
          obtain ⟨s2j, hj2, hIj, hRj⟩ := (hJList _ _).2 hId hRd hk0_d hj hltj
          rcases pj with ⟨pj1, pj2⟩
          refine ⟨{ s2j with keccaks := s2j.keccaks.push ⟨pj1.2.1, pj1.2.2.2.1, pj1.2.2.2.2.2.1, pj1.2.2.2.2.2.2, lastPlanes⟩ },
            ?_, { hIj with }, ⟨?_, hRj.klen, hRj.kval, hRj.slen, hRj.sval⟩⟩
          · rw [hc2]; dsimp only; rw [bm_run_bind, hd2]; dsimp only
            rw [bm_run_bind, Std.Legacy.Range.forIn_eq_forIn_range', hj2]; dsimp only
            simp only [bm_run_bind, bm_run_modify, bm_run_pure]
          · have hs := hRj.skel; cases pj2; cases s2j; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs]

/-! ## `Inv` / `StRel` invariance under `Z` membership equivalence -/

theorem Inv.of_mem_iff {Z1 Z2 : List ℕ} {s : St} (hiff : ∀ p, p ∈ Z1 ↔ p ∈ Z2) (h : Inv Z1 s) : Inv Z2 s :=
  { h with zProt := fun p hp => h.zProt p ((hiff p).mpr hp) }

theorem StRel.of_mem_iff {Z1 Z2 : List ℕ} {s1 s2 : St} (hiff : ∀ p, p ∈ Z1 ↔ p ∈ Z2) (h : StRel Z1 s1 s2) :
    StRel Z2 s1 s2 :=
  { h with kval := (fun p => by
      have hc : Z2.contains p = Z1.contains p := by
        cases h1 : Z1.contains p <;> cases h2 : Z2.contains p
        · rfl
        · exfalso; exact Bool.false_ne_true (h1.symm.trans (List.contains_iff_mem.mpr ((hiff p).mpr (List.contains_iff_mem.mp h2))))
        · exfalso; exact Bool.false_ne_true (h2.symm.trans (List.contains_iff_mem.mpr ((hiff p).mp (List.contains_iff_mem.mp h1))))
        · rfl
      rw [hc]; exact h.kval p) }

/-! ## `permute` preservation, postcondition, and seed-IV simulation -/

private theorem roundsLoop_spec (lastPlanes : ℕ) :
    (∀ {s s' : St} {rounds : Array (Array ℕ × Array (Array ℕ))},
      (forIn [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
        let rr ← Builder.roundRows (if j == 23 then lastPlanes else 5)
        pure (ForInStep.yield (rounds.push rr))).run s = .ok (rounds, s') →
      RowMono s s' ∧
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
      rounds.size = 24 ∧
      (∀ j < 24, ∀ z < 64,
        (rounds.getD j default).1.getD z 0 < s'.rowRegion.size ∧
        s'.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = s'.k0)) ∧
    Preserves (forIn [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
      let rr ← Builder.roundRows (if j == 23 then lastPlanes else 5)
      pure (ForInStep.yield (rounds.push rr))) := by
  have hList : ∀ (js : List ℕ) (acc : Array (Array ℕ × Array (Array ℕ))),
      ∀ {s s' : St} {rounds : Array (Array ℕ × Array (Array ℕ))},
        (forIn js acc fun j rounds => do
          let rr ← Builder.roundRows (if j == 23 then lastPlanes else 5)
          pure (ForInStep.yield (rounds.push rr))).run s = .ok (rounds, s') →
        RowMono s s' ∧
        rounds.size = acc.size + js.length ∧
        (∀ i < acc.size, rounds.getD i default = acc.getD i default) ∧
        (∀ i, acc.size ≤ i → i < rounds.size → ∀ z < 64,
          (rounds.getD i default).1.getD z 0 < s'.rowRegion.size ∧
          s'.rowRegion.getD ((rounds.getD i default).1.getD z 0) 0 = s'.k0) := by
    intro js; induction js with
    | nil =>
      intro acc s s' rounds h
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rowMono_refl _, by simp, fun _ _ => rfl, fun i h1 h2 => by omega⟩
    | cons j js ih =>
      intro acc s s' rounds h
      rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
      cases hr : (Builder.roundRows (if j == 23 then lastPlanes else 5)).run s with
      | error _ => rw [hr] at h; cases h
      | ok pr =>
        rw [hr] at h; simp only [bm_run_pure] at h
        obtain ⟨hm1, hsz1, hmem1⟩ := (roundRows_spec _).2 hr
        obtain ⟨hm2, hsz2, hkeep2, hnew2⟩ := ih (acc.push pr.1) h
        refine ⟨rowMono_trans hm1 hm2, by simp [hsz2]; omega, ?_, ?_⟩
        · intro i hi
          rw [hkeep2 i (by simp; omega), array_getD_push_lt _ _ _ _ hi]
        · intro i hge hlt z hz
          by_cases heq : i = acc.size
          · subst heq
            rw [hkeep2 acc.size (by simp), array_getD_push_eq]
            have hzlt : z < pr.1.1.size := by rw [hsz1]; exact hz
            have hzm : pr.1.1.getD z 0 ∈ pr.1.1.toList := by
              simp only [Array.getD, hzlt, ↓reduceDIte]; exact Array.mem_def.mp (Array.getElem_mem hzlt)
            obtain ⟨rlt, req⟩ := hmem1 _ hzm
            exact ⟨Nat.lt_of_lt_of_le rlt hm2.1, (hm2.2.1 _ rlt).trans (req.trans hm2.2.2.1.symm)⟩
          · exact hnew2 i (by simp; omega) hlt z hz
  have hPres : Preserves (forIn [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
      let rr ← Builder.roundRows (if j == 23 then lastPlanes else 5)
      pure (ForInStep.yield (rounds.push rr))) :=
    preserves_forIn_range _ _ _ fun j rounds =>
      preserves_bind (roundRows_spec _).1 fun rr => preserves_pure _
  refine ⟨?_, hPres⟩
  intro s s' rounds h
  have h' := h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h'
  obtain ⟨hm, hsz, _, hnew⟩ := hList _ #[] h'
  have hlen : (List.range' ([0:24] : Std.Legacy.Range).start ([0:24] : Std.Legacy.Range).size ([0:24] : Std.Legacy.Range).step).length = 24 := by decide
  refine ⟨hm, hPres.mono h, hPres.prodStable h, hPres.cellStable h, hPres.spongeStable h, by simpa [hlen] using hsz, ?_⟩
  intro j hj z hz
  exact hnew j (Nat.zero_le _) (by simpa [hlen, hsz] using hj) z hz

private theorem inputBits_spec (xs : List Bit) (acc : Array Val) :
    (∀ {s s' : St} {a : Array Val},
      (forIn (m := BM) xs acc fun x a => do
        let v ← match x with
          | .v v => pure v
          | .zero => Builder.fresh 0
          | .one => Builder.fresh 1
        pure (ForInStep.yield (a.push v))).run s = .ok (a, s') →
      RowMono s s' ∧
      a.size = acc.size + xs.length ∧
      (∀ i < acc.size, a.getD i NONE = acc.getD i NONE) ∧
      (∀ i (hi : i < xs.length),
        match xs[i] with
        | .v v => a.getD (acc.size + i) NONE = v
        | .zero | .one => s.producer.size ≤ a.getD (acc.size + i) NONE ∧ a.getD (acc.size + i) NONE < s'.producer.size)) ∧
    Preserves (forIn (m := BM) xs acc fun x a => do
      let v ← match x with
        | .v v => pure v
        | .zero => Builder.fresh 0
        | .one => Builder.fresh 1
      pure (ForInStep.yield (a.push v))) := by
  have hPres : ∀ (ys : List Bit) (init : Array Val),
      Preserves (forIn (m := BM) ys init fun x a => do
        let v ← match x with
          | .v v => pure v
          | .zero => Builder.fresh 0
          | .one => Builder.fresh 1
        pure (ForInStep.yield (a.push v))) := fun ys init =>
    preserves_forIn_list ys init _ fun x _ a => by
      cases x with
      | v v => exact preserves_bind (preserves_pure v) fun v => preserves_pure (ForInStep.yield (a.push v))
      | zero => exact preserves_bind (preserves_fresh 0) fun v => preserves_pure (ForInStep.yield (a.push v))
      | one => exact preserves_bind (preserves_fresh 1) fun v => preserves_pure (ForInStep.yield (a.push v))
  refine ⟨?_, hPres xs acc⟩
  induction xs generalizing acc with
  | nil =>
    intro s s' a h
    simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rowMono_refl _, by simp, fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons x xs ih =>
    intro s s' a h
    rw [List.forIn_cons, bm_run_bind] at h
    have hStep : ∀ {v : Val} {sm : St},
        (match x with | .v v => (pure v : BM Val) | .zero => Builder.fresh 0 | .one => Builder.fresh 1).run s = .ok (v, sm) →
        (forIn (m := BM) xs (acc.push v) fun x a => do
          let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
          pure (ForInStep.yield (a.push v))).run sm = .ok (a, s') →
        RowMono s s' ∧
        a.size = acc.size + (x :: xs).length ∧
        (∀ i < acc.size, a.getD i NONE = acc.getD i NONE) ∧
        (∀ i (hi : i < (x :: xs).length),
          match (x :: xs)[i] with
          | .v v => a.getD (acc.size + i) NONE = v
          | .zero | .one => s.producer.size ≤ a.getD (acc.size + i) NONE ∧ a.getD (acc.size + i) NONE < s'.producer.size) := by
      intro v sm h1 h2
      have hStepMono : RowMono s sm ∧ s.producer.size ≤ sm.producer.size ∧
          (match x with | .v u => v = u | .zero | .one => s.producer.size ≤ v ∧ v < sm.producer.size) := by
        cases x with
        | v u => simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨rowMono_refl _, Nat.le_refl _, rfl⟩
        | zero => obtain ⟨rfl, hsz⟩ := fresh_val_spec h1; exact ⟨rowMono_fresh h1, by rw [hsz]; exact Nat.le_succ _, Nat.le_refl _, by rw [hsz]; exact Nat.lt_succ_self _⟩
        | one => obtain ⟨rfl, hsz⟩ := fresh_val_spec h1; exact ⟨rowMono_fresh h1, by rw [hsz]; exact Nat.le_succ _, Nat.le_refl _, by rw [hsz]; exact Nat.lt_succ_self _⟩
      obtain ⟨hm1, hle1, hv1⟩ := hStepMono
      obtain ⟨hm2, hsz2, hkeep2, hnew2⟩ := ih (acc.push v) h2
      have hle2 : sm.producer.size ≤ s'.producer.size := (hPres xs (acc.push v)).mono h2
      refine ⟨rowMono_trans hm1 hm2, by simp [hsz2]; omega, ?_, ?_⟩
      · intro i hi; rw [hkeep2 i (by simp; omega), array_getD_push_lt _ _ _ _ hi]
      · intro i hi
        cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          rw [Nat.add_zero, hkeep2 acc.size (by simp), array_getD_push_eq]
          cases x with
          | v u => exact hv1
          | zero => exact ⟨hv1.1, Nat.lt_of_lt_of_le hv1.2 hle2⟩
          | one => exact ⟨hv1.1, Nat.lt_of_lt_of_le hv1.2 hle2⟩
        | succ i' =>
          have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
          have hadd : acc.size + (i' + 1) = (acc.push v).size + i' := by simp; omega
          dsimp only [List.getElem_cons_succ]
          rw [hadd]
          have hn := hnew2 i' hi'
          cases hxi : xs[i'] with
          | v u => rw [hxi] at hn; exact hn
          | zero => rw [hxi] at hn; exact ⟨Nat.le_trans hle1 hn.1, hn.2⟩
          | one => rw [hxi] at hn; exact ⟨Nat.le_trans hle1 hn.1, hn.2⟩
    cases x with
    | v u =>
      simp only [bm_run_bind, bm_run_pure] at h
      exact hStep (v := u) (sm := s) rfl h
    | zero =>
      dsimp only at h; rw [bm_run_bind] at h
      cases h1 : (Builder.fresh 0).run s with
      | error _ => rw [h1] at h; cases h
      | ok p1 => rw [h1] at h; simp only [bm_run_pure] at h; exact hStep h1 h
    | one =>
      dsimp only at h; rw [bm_run_bind] at h
      cases h1 : (Builder.fresh 1).run s with
      | error _ => rw [h1] at h; cases h
      | ok p1 => rw [h1] at h; simp only [bm_run_pure] at h; exact hStep h1 h

theorem permute_spec (input : Array Bit) (lanes : ℕ) :
    Preserves (Builder.permute input lanes) ∧
    (∀ {s s' : St} {out : Array Val},
      (Builder.permute input lanes).run s = .ok (out, s') →
      s'.keccaks.size = s.keccaks.size + 1 ∧
      (∀ i < s.keccaks.size, s'.keccaks.getD i default = s.keccaks.getD i default) ∧
      s'.logWidth = s.logWidth ∧ s'.sponges = s.sponges ∧
      let a0 := (s'.keccaks.getD s.keccaks.size default).a.getD 0 #[]
      a0.size = input.size ∧
      ∀ i < input.size,
        match input.getD i .zero with
        | .v v => a0.getD i NONE = v
        | .zero | .one => s.producer.size ≤ a0.getD i NONE ∧ a0.getD i NONE < s'.producer.size) := by
  have hDecomp : ∀ {s s' : St} {out : Array Val},
      (Builder.permute input lanes).run s = .ok (out, s') →
      input.size = 1600 ∧ 1 ≤ lanes ∧ lanes ≤ 25 ∧
      ∃ rounds sr a0 sa,
        (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
          let rr ← Builder.roundRows (if j == 23 then (lanes + 4) / 5 else 5)
          pure (ForInStep.yield (rounds.push rr))).run s = .ok (rounds, sr) ∧
        (forIn (m := BM) input.toList (#[] : Array Val) fun x a => do
          let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
          pure (ForInStep.yield (a.push v))).run sr = .ok (a0, sa) ∧
        (permuteTail rounds a0 ((lanes + 4) / 5)).run sa = .ok (out, s') := by
    intro s s' out h
    rw [permute_eq] at h
    rw [bm_run_bind, bm_run_need] at h
    cases hsz : (input.size == 1600)
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hsz, ↓reduceIte] at h
      rw [bm_run_bind, bm_run_need] at h
      cases hln : (decide (1 ≤ lanes) && decide (lanes ≤ 25))
      · simp only [hln, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hln, ↓reduceIte] at h
        rw [bm_run_bind] at h
        cases hr : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) fun j rounds => do
            let rr ← Builder.roundRows (if j == 23 then (lanes + 4) / 5 else 5)
            pure (ForInStep.yield (rounds.push rr))).run s with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; dsimp only at h; rw [bm_run_bind, ← Array.forIn_toList] at h
          cases ha : (forIn (m := BM) input.toList (#[] : Array Val) fun x a => do
              let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
              pure (ForInStep.yield (a.push v))).run pr.2 with
          | error _ => rw [ha] at h; cases h
          | ok pa =>
            rw [ha] at h; dsimp only at h
            simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hsz hln
            exact ⟨hsz, hln.1, hln.2, pr.1, pr.2, pa.1, pa.2, rfl, ha, h⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s s' out h
      obtain ⟨_, _, _, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
      exact Nat.le_trans ((roundsLoop_spec _).2.mono hr) (Nat.le_trans ((inputBits_spec _ _).2.mono ha) ((permuteTail_spec _ _ _).1 ht).1)
    · intro s s' out h v hv
      obtain ⟨_, _, _, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
      have m1 := (roundsLoop_spec _).2.mono hr
      have m2 := (inputBits_spec _ _).2.mono ha
      rw [((permuteTail_spec _ _ _).1 ht).2.1 v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv m1) m2),
        (inputBits_spec _ _).2.prodStable ha v (Nat.lt_of_lt_of_le hv m1),
        (roundsLoop_spec _).2.prodStable hr v hv]
    · intro s s' out h p hp
      obtain ⟨_, _, _, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
      have c1 := (roundsLoop_spec _).2.cellStable hr p hp
      have c2 := (inputBits_spec _ _).2.cellStable ha p (c1 ▸ hp)
      rw [((permuteTail_spec _ _ _).1 ht).2.2.1 p (c2 ▸ c1 ▸ hp), c2, c1]
    · intro s s' out h
      obtain ⟨_, _, _, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
      obtain ⟨a1, b1⟩ := (roundsLoop_spec _).2.spongeStable hr
      obtain ⟨a2, b2⟩ := (inputBits_spec _ _).2.spongeStable ha
      obtain ⟨a3, b3⟩ := ((permuteTail_spec _ _ _).1 ht).2.2.2.1
      exact ⟨Nat.le_trans a1 (Nat.le_trans a2 a3), fun i hi => by
        rw [b3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) a2), b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
    · intro Z s1 s2 s1' out hI hR h hlt
      obtain ⟨hsz, hl1, hl2, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
      have hlt_a : sa.producer.size < NONE := Nat.lt_of_le_of_lt ((permuteTail_spec _ _ _).1 ht).1 hlt
      have hlt_r : sr.producer.size < NONE := Nat.lt_of_le_of_lt ((inputBits_spec _ _).2.mono ha) hlt_a
      obtain ⟨s2r, hr2, hIr, hRr⟩ := (roundsLoop_spec _).2.sim hI hR hr hlt_r
      obtain ⟨s2a, ha2, hIa, hRa⟩ := (inputBits_spec _ _).2.sim hIr hRr ha hlt_a
      have hmr := ((roundsLoop_spec _).1 hr).2.2.2.2.2.2
      have hma := ((inputBits_spec _ _).1 ha).1
      have hk0_a : ∀ j < 24, ∀ z < 64, (rounds.getD j default).1.getD z 0 < sa.rowRegion.size ∧
          sa.rowRegion.getD ((rounds.getD j default).1.getD z 0) 0 = sa.k0 :=
        fun j hj z hz => by
          obtain ⟨a1, a2⟩ := hmr j hj z hz
          exact ⟨Nat.lt_of_lt_of_le a1 hma.1, (hma.2.1 _ a1).trans (a2.trans hma.2.2.1.symm)⟩
      obtain ⟨s2', ht2, hI', hR'⟩ := (permuteTail_spec _ _ _).2 hIa hRa hk0_a ht hlt
      refine ⟨s2', ?_, hI', hR'⟩
      rw [permute_eq, bm_run_bind, bm_run_need]
      have hszb : (input.size == 1600) = true := by simp [hsz]
      have hlnb : (decide (1 ≤ lanes) && decide (lanes ≤ 25)) = true := by simp [hl1, hl2]
      simp only [hszb, ↓reduceIte, bm_run_bind, bm_run_need, hlnb, hr2, ← Array.forIn_toList, ha2, ht2]
  · intro s s' out h
    obtain ⟨_, _, _, rounds, sr, a0, sa, hr, ha, ht⟩ := hDecomp h
    obtain ⟨hmr, hmr_mo, _, _, _, _, _⟩ := (roundsLoop_spec _).1 hr
    obtain ⟨hma, hsz_a, _, hnew_a⟩ := (inputBits_spec _ _).1 ha
    obtain ⟨hmo_t, _, _, _, hksz_t, hkkeep_t, hka0_t, hlog_t, hsp_t⟩ := (permuteTail_spec _ _ _).1 ht
    have hrm_ra := rowMono_trans hmr hma
    have hkeq : sa.keccaks = s.keccaks := hrm_ra.2.2.2.2.1
    refine ⟨by rw [hksz_t, hkeq], fun i hi => by rw [hkkeep_t i (by rw [hkeq]; exact hi), hkeq],
      hlog_t.trans hrm_ra.2.2.2.2.2.1, hsp_t.trans hrm_ra.2.2.2.2.2.2, ?_, ?_⟩
    · rw [← hkeq, hka0_t]; simpa using hsz_a
    · intro i hi
      rw [← hkeq, hka0_t]
      have hi' : i < input.toList.length := by simpa using hi
      have hget : input.getD i .zero = input.toList[i] := by simp [Array.getD, hi]
      rw [hget]
      have hn := hnew_a i hi'
      simp only [Array.size_empty, Nat.zero_add] at hn
      cases hbi : input.toList[i] with
      | v u => rw [hbi] at hn; exact hn
      | zero => rw [hbi] at hn; exact ⟨Nat.le_trans hmr_mo hn.1, Nat.lt_of_lt_of_le hn.2 hmo_t⟩
      | one => rw [hbi] at hn; exact ⟨Nat.le_trans hmr_mo hn.1, Nat.lt_of_lt_of_le hn.2 hmo_t⟩

theorem preserves_permute (input : Array Bit) (lanes : ℕ) : Preserves (Builder.permute input lanes) :=
  (permute_spec input lanes).1

/-- Relational simulation of the `for x in input` loop of `permute` when `xs1` and `xs2` agree
everywhere except on positions where `xs1[i] = .one` and `xs2[i] = .zero`. -/
private theorem sim_inputBits_diff :
    ∀ (xs1 xs2 : List Bit) (acc : Array Val) {Z : List ℕ} {s1 s2 s1' : St} {a : Array Val},
      xs1.length = xs2.length →
      (∀ i (h1 : i < xs1.length) (h2 : i < xs2.length),
        xs1[i] = xs2[i] ∨ (xs1[i] = .one ∧ xs2[i] = .zero)) →
      Inv Z s1 → StRel Z s1 s2 →
      (forIn (m := BM) xs1 acc fun x a => do
        let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
        pure (ForInStep.yield (a.push v))).run s1 = .ok (a, s1') →
      s1'.producer.size < NONE →
      ∃ s2' Z',
        (forIn (m := BM) xs2 acc fun x a => do
          let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
          pure (ForInStep.yield (a.push v))).run s2 = .ok (a, s2') ∧
        Inv Z' s1' ∧ StRel Z' s1' s2' ∧
        (∀ p, p ∈ Z' ↔ p ∈ Z ∨ ∃ (i : ℕ) (h1 : i < xs1.length) (h2 : i < xs2.length),
          xs1[i] = .one ∧ xs2[i] = .zero ∧ p = s1'.producer.getD (a.getD (acc.size + i) NONE) NONE) := by
  intro xs1
  induction xs1 with
  | nil =>
    intro xs2 acc Z s1 s2 s1' a hlen _ hI hR h _
    cases xs2 with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      exact ⟨s2, Z, ⟨rfl, rfl⟩, hI, hR, fun p => by simp⟩
  | cons x1 xs1 ih =>
    intro xs2 acc Z s1 s2 s1' a hlen hdiff hI hR h hlt
    cases xs2 with
    | nil => simp at hlen
    | cons x2 xs2 =>
      have hlen' : xs1.length = xs2.length := by simpa using hlen
      have hdiff' : ∀ i (h1 : i < xs1.length) (h2 : i < xs2.length),
          xs1[i] = xs2[i] ∨ (xs1[i] = .one ∧ xs2[i] = .zero) :=
        fun i h1 h2 => hdiff (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      rw [List.forIn_cons, bm_run_bind] at h ⊢
      rcases hdiff 0 (by simp) (by simp) with heq | ⟨hx1, hx2⟩
      · dsimp only [List.getElem_cons_zero] at heq; subst heq
        have hSame : ∀ {v : Val} {sm : St},
            (match x1 with | .v v => (pure v : BM Val) | .zero => Builder.fresh 0 | .one => Builder.fresh 1).run s1 = .ok (v, sm) →
            (forIn (m := BM) xs1 (acc.push v) fun x a => do
              let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
              pure (ForInStep.yield (a.push v))).run sm = .ok (a, s1') →
            ∃ s2m Z' s2',
              (match x1 with | .v v => (pure v : BM Val) | .zero => Builder.fresh 0 | .one => Builder.fresh 1).run s2 = .ok (v, s2m) ∧
              (forIn (m := BM) xs2 (acc.push v) fun x a => do
                let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
                pure (ForInStep.yield (a.push v))).run s2m = .ok (a, s2') ∧
              Inv Z' s1' ∧ StRel Z' s1' s2' ∧
              (∀ p, p ∈ Z' ↔ p ∈ Z ∨ ∃ (i : ℕ) (h1 : i < (x1 :: xs1).length) (h2 : i < (x1 :: xs2).length),
                (x1 :: xs1)[i] = .one ∧ (x1 :: xs2)[i] = .zero ∧ p = s1'.producer.getD (a.getD (acc.size + i) NONE) NONE) := by
          intro v sm h1 hrest1
          have hlt1 : sm.producer.size < NONE := Nat.lt_of_le_of_lt ((inputBits_spec xs1 (acc.push v)).2.mono hrest1) hlt
          have hP1 : Preserves (match x1 with | .v v => (pure v : BM Val) | .zero => Builder.fresh 0 | .one => Builder.fresh 1) := by
            cases x1 with | v u => exact preserves_pure u | zero => exact preserves_fresh 0 | one => exact preserves_fresh 1
          obtain ⟨s2m, h1', hI1, hR1⟩ := hP1.sim hI hR h1 hlt1
          obtain ⟨s2', Z', hrest2, hI', hR', hZ'⟩ := ih xs2 (acc.push v) hlen' hdiff' hI1 hR1 hrest1 hlt
          refine ⟨s2m, Z', s2', h1', hrest2, hI', hR', fun p => ?_⟩
          rw [hZ' p]; constructor
          · rintro (hp | ⟨i, hi1, hi2, h1i, h2i, hpeq⟩)
            · exact .inl hp
            · refine .inr ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, h1i, h2i, ?_⟩
              simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpeq
          · rintro (hp | ⟨i, hi1, hi2, h1i, h2i, hpeq⟩)
            · exact .inl hp
            · cases i with
              | zero => dsimp only [List.getElem_cons_zero] at h1i h2i; rw [h1i] at h2i; cases h2i
              | succ i' =>
                refine .inr ⟨i', Nat.lt_of_succ_lt_succ hi1, Nat.lt_of_succ_lt_succ hi2, h1i, h2i, ?_⟩
                simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpeq
        cases x1 with
        | v u =>
          simp only [bm_run_bind, bm_run_pure] at h ⊢
          obtain ⟨s2m, Z', s2', h1', hrest2, hI', hR', hZ'⟩ := hSame (v := u) (sm := s1) rfl h
          simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨_, rfl⟩
          exact ⟨s2', Z', hrest2, hI', hR', hZ'⟩
        | zero =>
          dsimp only at h ⊢; rw [bm_run_bind] at h ⊢
          cases h1 : (Builder.fresh 0).run s1 with
          | error _ => rw [h1] at h; cases h
          | ok p1 =>
            rw [h1] at h; simp only [bm_run_pure] at h
            obtain ⟨s2m, Z', s2', h1', hrest2, hI', hR', hZ'⟩ := hSame h1 h
            exact ⟨s2', Z', by rw [h1']; simp only [bm_run_pure]; exact hrest2, hI', hR', hZ'⟩
        | one =>
          dsimp only at h ⊢; rw [bm_run_bind] at h ⊢
          cases h1 : (Builder.fresh 1).run s1 with
          | error _ => rw [h1] at h; cases h
          | ok p1 =>
            rw [h1] at h; simp only [bm_run_pure] at h
            obtain ⟨s2m, Z', s2', h1', hrest2, hI', hR', hZ'⟩ := hSame h1 h
            exact ⟨s2', Z', by rw [h1']; simp only [bm_run_pure]; exact hrest2, hI', hR', hZ'⟩
      · dsimp only [List.getElem_cons_zero] at hx1 hx2; subst hx1; subst hx2
        dsimp only at h ⊢; rw [bm_run_bind] at h ⊢
        cases h1 : (Builder.fresh 1).run s1 with
        | error _ => rw [h1] at h; cases h
        | ok p1 =>
          rw [h1] at h; simp only [bm_run_pure] at h
          have hlt1 : p1.2.producer.size < NONE := Nat.lt_of_le_of_lt ((inputBits_spec xs1 (acc.push p1.1)).2.mono h) hlt
          have hkeep_a : a.getD acc.size NONE = p1.1 := by
            have hk := ((inputBits_spec xs1 (acc.push p1.1)).1 h).2.2.1 acc.size (by simp)
            rw [hk, array_getD_push_eq]
          obtain ⟨s2_1, p0, h1', hv0, hsz0, hp0, _, hI1, hR1⟩ := sim_fresh_one_zero hI hR h1 hlt1
          obtain ⟨s2', Z', hrest, hI', hR', hZ'⟩ := ih xs2 (acc.push p1.1) hlen' hdiff' hI1 hR1 h hlt
          have hp0_end : s1'.producer.getD p1.1 NONE = p0 := by
            have hp1lt : p1.1 < p1.2.producer.size := by rw [hv0, hsz0]; exact Nat.lt_succ_self _
            rw [(inputBits_spec xs1 (acc.push p1.1)).2.prodStable h p1.1 hp1lt, hp0]
          refine ⟨s2', Z', by rw [h1']; simp only [bm_run_pure]; exact hrest, hI', hR', fun p => ?_⟩
          rw [hZ' p]; simp only [List.mem_cons]; constructor
          · rintro ((rfl | hp) | ⟨i, hi1, hi2, h1i, h2i, hpeq⟩)
            · exact .inr ⟨0, by simp, by simp, rfl, rfl, by rw [Nat.add_zero, hkeep_a, hp0_end]⟩
            · exact .inl hp
            · refine .inr ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, h1i, h2i, ?_⟩
              simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpeq
          · rintro (hp | ⟨i, hi1, hi2, h1i, h2i, hpeq⟩)
            · exact .inl (.inr hp)
            · cases i with
              | zero =>
                rw [Nat.add_zero, hkeep_a, hp0_end] at hpeq
                exact .inl (.inl hpeq)
              | succ i' =>
                refine .inr ⟨i', Nat.lt_of_succ_lt_succ hi1, Nat.lt_of_succ_lt_succ hi2, h1i, h2i, ?_⟩
                simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpeq

/-- Counting fresh values in a prefix of `input` when all bits in the prefix are constants (`.zero`/`.one`). -/
private theorem inputBits_const_prefix (xs : List Bit) (acc : Array Val)
    (hconst : ∀ x ∈ xs, ∀ v, x ≠ .v v) {s s' : St} {a : Array Val}
    (h : (forIn (m := BM) xs acc fun x a => do
      let v ← match x with | .v v => pure v | .zero => Builder.fresh 0 | .one => Builder.fresh 1
      pure (ForInStep.yield (a.push v))).run s = .ok (a, s')) :
    s'.producer.size = s.producer.size + xs.length ∧
    ∀ i < xs.length, a.getD (acc.size + i) NONE = s.producer.size + i := by
  induction xs generalizing acc s with
  | nil =>
    simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, fun i hi => by simp at hi⟩
  | cons x xs ih =>
    rw [List.forIn_cons, bm_run_bind] at h
    cases x with
    | v u => exact absurd rfl (hconst _ List.mem_cons_self u)
    | zero =>
      dsimp only at h; rw [bm_run_bind] at h
      cases h1 : (Builder.fresh 0).run s with
      | error _ => rw [h1] at h; cases h
      | ok p1 =>
        rw [h1] at h; simp only [bm_run_pure] at h
        obtain ⟨hv1, hsz1⟩ := fresh_val_spec h1
        obtain ⟨hsz2, hget2⟩ := ih (acc.push p1.1) (fun y hy => hconst y (List.mem_cons_of_mem _ hy)) h
        have hkeep : a.getD acc.size NONE = p1.1 := by
          rw [((inputBits_spec xs (acc.push p1.1)).1 h).2.2.1 acc.size (by simp), array_getD_push_eq]
        refine ⟨by simp [hsz2, hsz1]; omega, fun i hi => ?_⟩
        cases i with
        | zero => rw [Nat.add_zero, hkeep, hv1, Nat.add_zero]
        | succ i' =>
          have hadd : acc.size + (i' + 1) = (acc.push p1.1).size + i' := by simp; omega
          rw [hadd, hget2 i' (Nat.lt_of_succ_lt_succ hi), hsz1]; simp [Nat.add_comm, Nat.add_left_comm]
    | one =>
      dsimp only at h; rw [bm_run_bind] at h
      cases h1 : (Builder.fresh 1).run s with
      | error _ => rw [h1] at h; cases h
      | ok p1 =>
        rw [h1] at h; simp only [bm_run_pure] at h
        obtain ⟨hv1, hsz1⟩ := fresh_val_spec h1
        obtain ⟨hsz2, hget2⟩ := ih (acc.push p1.1) (fun y hy => hconst y (List.mem_cons_of_mem _ hy)) h
        have hkeep : a.getD acc.size NONE = p1.1 := by
          rw [((inputBits_spec xs (acc.push p1.1)).1 h).2.2.1 acc.size (by simp), array_getD_push_eq]
        refine ⟨by simp [hsz2, hsz1]; omega, fun i hi => ?_⟩
        cases i with
        | zero => rw [Nat.add_zero, hkeep, hv1, Nat.add_zero]
        | succ i' =>
          have hadd : acc.size + (i' + 1) = (acc.push p1.1).size + i' := by simp; omega
          rw [hadd, hget2 i' (Nat.lt_of_succ_lt_succ hi), hsz1]; simp [Nat.add_comm, Nat.add_left_comm]

private theorem forIn_append_list {α β : Type} (xs ys : List α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x ∈ xs, ∀ b s s' res, (f x b).run s = .ok (res, s') → ∀ b', res ≠ .done b') :
    ∀ {s s' : St} {b : β}, (forIn (xs ++ ys) init f).run s = .ok (b, s') →
      ∃ bm sm, (forIn xs init f).run s = .ok (bm, sm) ∧ (forIn ys bm f).run sm = .ok (b, s') := by
  induction xs generalizing init with
  | nil =>
    intro s s' b h; exact ⟨init, s, rfl, h⟩
  | cons x xs ih =>
    intro s s' b h
    rw [List.cons_append, List.forIn_cons, bm_run_bind] at h
    cases h1 : (f x init).run s with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only at h
      cases hp1 : p1.1 with
      | done b' => exact absurd hp1 (hf x List.mem_cons_self init s p1.2 p1.1 h1 b')
      | yield b' =>
        rw [hp1] at h
        obtain ⟨bm, sm, hxs, hys⟩ := ih b' (fun y hy => hf y (List.mem_cons_of_mem x hy)) h
        refine ⟨bm, sm, ?_, hys⟩
        rw [List.forIn_cons, bm_run_bind, h1]; dsimp only; rw [hp1]; exact hxs

/-- Relational simulation of the seed sponge's single `permute` call (all-ones IV vs arbitrary 32-byte `iv`). -/
theorem sim_permute_seed {input1 input2 : Array Bit} {lanes : ℕ} {iv : List UInt8}
    {s1 s2 s1' : St} {out : Array Val}
    (hsz1 : input1.size = 1600) (hsz2 : input2.size = 1600)
    (hpre : ∀ i < 128, input1.getD i .zero = input2.getD i .zero ∧ ∀ v, input1.getD i .zero ≠ .v v)
    (hiv : ∀ j < 256, input1.getD (128 + j) .zero = .one ∧
      input2.getD (128 + j) .zero = if (iv.getD (j / 8) 0).toNat.testBit (j % 8) then .one else .zero)
    (hsuf : ∀ i, 384 ≤ i → i < 1600 → input1.getD i .zero = input2.getD i .zero)
    (hpad : ∀ i, 640 ≤ i → i < 1600 → ∀ v, input1.getD i .zero ≠ .v v)
    (hI : Inv [] s1) (hR : StRel [] s1 s2)
    (h1 : (Builder.permute input1 lanes).run s1 = .ok (out, s1')) (hlt : s1'.producer.size < NONE) :
    let a0 := (s1'.keccaks.getD s1.keccaks.size default).a.getD 0 #[]
    let lo := s1.producer.size + 128
    let hi := s1.producer.size + 384
    let Z := ((List.range 256).filter fun j => !(iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
      fun j => s1'.producer.getD (a0.getD (128 + j) NONE) NONE
    ∃ s2', (Builder.permute input2 lanes).run s2 = .ok (out, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧
      s1'.keccaks.size = s1.keccaks.size + 1 ∧
      (∀ i < 128, a0.getD i NONE < lo) ∧
      (∀ j < 256, a0.getD (128 + j) NONE = lo + j) ∧
      (∀ i, 640 ≤ i → i < 1600 → hi ≤ a0.getD i NONE) ∧
      hi ≤ s1'.producer.size := by
  -- Decompose `permute input1 lanes`
  rw [permute_eq] at h1
  rw [bm_run_bind, bm_run_need] at h1
  have hsz1b : (input1.size == 1600) = true := by simp [hsz1]
  have hsz2b : (input2.size == 1600) = true := by simp [hsz2]
  simp only [hsz1b, ↓reduceIte] at h1
  rw [bm_run_bind, bm_run_need] at h1
  cases hln : (decide (1 ≤ lanes) && decide (lanes ≤ 25))
  · simp only [hln, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
  · simp only [hln, ↓reduceIte] at h1
    rw [bm_run_bind] at h1
    cases hr : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s1 with
    | error _ => rw [hr] at h1; cases h1
    | ok pr =>
      rw [hr] at h1; dsimp only at h1; rw [bm_run_bind, ← Array.forIn_toList] at h1
      cases ha : (forIn (m := BM) input1.toList (#[] : Array Val) _).run pr.2 with
      | error _ => rw [ha] at h1; cases h1
      | ok pa =>
        rw [ha] at h1; dsimp only at h1
        have hlt_a : pa.2.producer.size < NONE := Nat.lt_of_le_of_lt ((permuteTail_spec _ _ _).1 h1).1 hlt
        have hlt_r : pr.2.producer.size < NONE := Nat.lt_of_le_of_lt ((inputBits_spec _ _).2.mono ha) hlt_a
        -- `roundsLoop` preserves `producer.size` (since `roundRows` never calls `newValue`)
        have hpr_sz : pr.2.producer.size = s1.producer.size := by
          have hrr_sz : ∀ (pl : ℕ) {s s' : St} {r : Array ℕ × Array (Array ℕ)},
              (Builder.roundRows pl).run s = .ok (r, s') → s'.producer.size = s.producer.size := by
            intro pl s s' r hrr
            have hrow_sz : ∀ {reg r' : ℕ} {sa sb : St}, (Builder.row reg).run sa = .ok (r', sb) → sb.producer.size = sa.producer.size := by
              intro reg r' sa sb h; simp [Builder.row, Builder.width] at h; rcases h with ⟨_, rfl⟩; rfl
            have halloc_sz : ∀ (reg : ℕ) (xs : List ℕ) (acc : Array ℕ) {sa sb : St} {out' : Array ℕ},
                (forIn xs acc fun _ acc => do let r ← Builder.row reg; pure (ForInStep.yield (acc.push r))).run sa = .ok (out', sb) →
                sb.producer.size = sa.producer.size := by
              intro reg xs; induction xs with
              | nil => intro acc sa sb out' h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
              | cons _ _ ih =>
                intro acc sa sb out' h; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
                cases h' : (Builder.row reg).run sa with
                | error _ => rw [h'] at h; cases h
                | ok p => rw [h'] at h; simp only [bm_run_pure] at h; exact (ih _ h).trans (hrow_sz h')
            unfold Builder.roundRows at hrr
            rw [bm_run_bind, bm_run_get] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
            cases h1' : (forIn (m := BM) [0:64] #[] _).run s with
            | error _ => rw [h1'] at hrr; cases hrr
            | ok p1 =>
              rw [h1'] at hrr; dsimp only at hrr; rw [bm_run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at hrr
              cases h2' : (forIn (m := BM) (List.range' ([1:pl] : Std.Legacy.Range).start ([1:pl] : Std.Legacy.Range).size ([1:pl] : Std.Legacy.Range).step) #[] _).run p1.2 with
              | error _ => rw [h2'] at hrr; cases hrr
              | ok p2 =>
                rw [h2'] at hrr; dsimp only at hrr; rw [bm_run_bind] at hrr
                cases h3' : (forIn (m := BM) p1.1 () _).run p2.2 with
                | error _ => rw [h3'] at hrr; cases hrr
                | ok p3 =>
                  rw [h3'] at hrr; dsimp only at hrr; rw [bm_run_bind, ← Array.forIn_toList] at hrr
                  cases h4' : (forIn (m := BM) p2.1.toList () _).run p3.2 with
                  | error _ => rw [h4'] at hrr; cases hrr
                  | ok p4 =>
                    rw [h4'] at hrr; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrr; rcases hrr with ⟨_, rfl⟩
                    have s1e : p1.2.producer.size = s.producer.size := by rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1'; exact halloc_sz s.k0 _ #[] h1'
                    have s2e : p2.2.producer.size = p1.2.producer.size := by
                      have hL : ∀ (ys : List ℕ) (acc : Array (Array ℕ)) {sa sb : St} {o : Array (Array ℕ)},
                          (forIn ys acc fun _ k1 => do
                            let plane ← forIn [0:64] (#[] : Array ℕ) fun _ plane => do let r ← Builder.row s.k1; pure (ForInStep.yield (plane.push r))
                            pure (ForInStep.yield (k1.push plane))).run sa = .ok (o, sb) → sb.producer.size = sa.producer.size := by
                        intro ys; induction ys with
                        | nil => intro acc sa sb o h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
                        | cons _ _ ih =>
                          intro acc sa sb o h; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
                          cases h' : (forIn (m := BM) [0:64] #[] _).run sa with
                          | error _ => rw [h'] at h; cases h
                          | ok p => rw [h'] at h; simp only [bm_run_pure] at h; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h'; exact (ih _ h).trans (halloc_sz s.k1 _ #[] h')
                      exact hL _ #[] h2'
                    have s3e : p3.2.producer.size = p2.2.producer.size := by
                      have hL : ∀ (rs : List ℕ) {sa sb : St} {u : Unit},
                          (forIn (m := BM) rs () fun r _ => do
                            for u in [0:3] do Builder.poolPush (r, 10 + 2 * u)
                            pure (ForInStep.yield ())).run sa = .ok (u, sb) → sb.producer.size = sa.producer.size := by
                        intro rs; induction rs with
                        | nil => intro sa sb u h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
                        | cons r _ ih =>
                          intro sa sb u h; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
                          cases h' : (forIn (m := BM) [0:3] PUnit.unit fun u _ => do Builder.poolPush (r, 10 + 2 * u); pure (ForInStep.yield PUnit.unit)).run sa with
                          | error _ => rw [h'] at h; cases h
                          | ok p =>
                            rw [h'] at h; simp only [bm_run_pure] at h
                            have hi : ∀ (us : List ℕ) {sc sd : St} {v : PUnit},
                                (forIn (m := BM) us PUnit.unit fun u _ => do Builder.poolPush (r, 10 + 2 * u); pure (ForInStep.yield PUnit.unit)).run sc = .ok (v, sd) → sd.producer.size = sc.producer.size := by
                              intro us; induction us with
                              | nil => intro sc sd v h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
                              | cons u us' ih' =>
                                intro sc sd v h'
                                rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                                have hpp : (Builder.poolPush (r, 10 + 2 * u)).run sc = .ok ((), { sc with pool := sc.pool.push (r, 10 + 2 * u) }) := rfl
                                rw [hpp] at h'; dsimp only at h'; rw [bm_run_pure] at h'; dsimp only at h'
                                exact ih' (sc := { sc with pool := sc.pool.push (r, 10 + 2 * u) }) h'
                            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h'
                            exact (ih h).trans (hi _ h')
                      rw [← Array.forIn_toList] at h3'; exact hL _ h3'
                    have s4e : p4.2.producer.size = p3.2.producer.size := by
                      have hL : ∀ (pls : List (Array ℕ)) {sa sb : St} {u : Unit},
                          (forIn (m := BM) pls () fun plane _ => do
                            for r in plane do Builder.offer r 15
                            pure (ForInStep.yield ())).run sa = .ok (u, sb) → sb.producer.size = sa.producer.size := by
                        intro pls; induction pls with
                        | nil => intro sa sb u h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
                        | cons pl _ ih =>
                          intro sa sb u h; rw [List.forIn_cons, bm_run_bind, bm_run_bind, ← Array.forIn_toList] at h
                          cases h' : (forIn (m := BM) pl.toList PUnit.unit fun r _ => do Builder.offer r 15; pure (ForInStep.yield PUnit.unit)).run sa with
                          | error _ => rw [h'] at h; cases h
                          | ok p =>
                            rw [h'] at h; simp only [bm_run_pure] at h
                            have hi : ∀ (rs : List ℕ) {sc sd : St} {v : PUnit},
                                (forIn (m := BM) rs PUnit.unit fun r _ => do Builder.offer r 15; pure (ForInStep.yield PUnit.unit)).run sc = .ok (v, sd) → sd.producer.size = sc.producer.size := by
                              intro rs; induction rs with
                              | nil => intro sc sd v h'; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
                              | cons r rs' ih' =>
                                intro sc sd v h'
                                rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h'
                                have hof : (Builder.offer r 15).run sc = .ok ((), { sc with spare := sc.spare.push (r, 15) }) := rfl
                                rw [hof] at h'; dsimp only at h'; rw [bm_run_pure] at h'; dsimp only at h'
                                exact ih' (sc := { sc with spare := sc.spare.push (r, 15) }) h'
                            exact (ih h).trans (hi _ h')
                      exact hL _ h4'
                    exact s4e.trans (s3e.trans (s2e.trans s1e))
          have hL24 : ∀ (js : List ℕ) (acc : Array (Array ℕ × Array (Array ℕ))) {sa sb : St} {o : Array (Array ℕ × Array (Array ℕ))},
              (forIn js acc fun j rounds => do let rr ← Builder.roundRows (if j == 23 then (lanes + 4) / 5 else 5); pure (ForInStep.yield (rounds.push rr))).run sa = .ok (o, sb) →
              sb.producer.size = sa.producer.size := by
            intro js; induction js with
            | nil => intro acc sa sb o h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
            | cons _ _ ih =>
              intro acc sa sb o h; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h
              cases h' : (Builder.roundRows _).run sa with
              | error _ => rw [h'] at h; cases h
              | ok p => rw [h'] at h; simp only [bm_run_pure] at h; exact (ih _ h).trans (hrr_sz _ h')
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
          exact hL24 _ #[] hr
        -- Simulate `roundsLoop`
        obtain ⟨s2r, hr2, hIr, hRr⟩ := (roundsLoop_spec _).2.sim hI hR hr hlt_r
        -- Simulate `inputBits` via `sim_inputBits_diff`
        have hlen_l : input1.toList.length = input2.toList.length := by simp [hsz1, hsz2]
        have hdiff_l : ∀ i (hi1 : i < input1.toList.length) (hi2 : i < input2.toList.length),
            input1.toList[i] = input2.toList[i] ∨ (input1.toList[i] = .one ∧ input2.toList[i] = .zero) := by
          intro i hi1 hi2
          have hi1' : i < 1600 := by simpa [hsz1] using hi1
          have hg1 : input1.toList[i] = input1.getD i .zero := by simp [Array.getD, hsz1, hi1']
          have hg2 : input2.toList[i] = input2.getD i .zero := by simp [Array.getD, hsz2, hi1']
          rw [hg1, hg2]
          by_cases h128 : i < 128
          · exact .inl (hpre i h128).1
          · by_cases h384 : i < 384
            · have hj : i - 128 < 256 := by omega
              have hadd : 128 + (i - 128) = i := by omega
              obtain ⟨ha1, ha2⟩ := hiv (i - 128) hj
              rw [hadd] at ha1 ha2
              cases hb : (iv.getD ((i - 128) / 8) 0).toNat.testBit ((i - 128) % 8)
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha2; exact .inr ⟨ha1, ha2⟩
              · simp only [hb, ↓reduceIte] at ha2; exact .inl (ha1.trans ha2.symm)
            · exact .inl (hsuf i (by omega) hi1')
        obtain ⟨s2a, Z', ha2, hIa, hRa, hZ'⟩ := sim_inputBits_diff input1.toList input2.toList #[] hlen_l hdiff_l hIr hRr ha hlt_a
        -- Simulate `permuteTail`
        have hmr := ((roundsLoop_spec _).1 hr).2.2.2.2.2.2
        have hma := ((inputBits_spec _ _).1 ha).1
        have hk0_a : ∀ j < 24, ∀ z < 64, (pr.1.getD j default).1.getD z 0 < pa.2.rowRegion.size ∧
            pa.2.rowRegion.getD ((pr.1.getD j default).1.getD z 0) 0 = pa.2.k0 :=
          fun j hj z hz => by
            obtain ⟨a1, a2⟩ := hmr j hj z hz
            exact ⟨Nat.lt_of_lt_of_le a1 hma.1, (hma.2.1 _ a1).trans (a2.trans hma.2.2.1.symm)⟩
        obtain ⟨s2', ht2, hI', hR'⟩ := (permuteTail_spec _ _ _).2 hIa hRa hk0_a h1 hlt
        -- Extract exact `a0` bounds by splitting `input1.toList = take 384 ++ drop 384`
        have hkeq : pa.2.keccaks = s1.keccaks := (rowMono_trans ((roundsLoop_spec _).1 hr).1 hma).2.2.2.2.1
        obtain ⟨hmo_t, hprod_t, _, _, hksz_t, _, hka0_t, _, _⟩ := (permuteTail_spec _ _ _).1 h1
        have ha0_eq : (s1'.keccaks.getD s1.keccaks.size default).a.getD 0 #[] = pa.1 := by
          rw [← hkeq, hka0_t]
        have hsplit : input1.toList = input1.toList.take 384 ++ input1.toList.drop 384 := (List.take_append_drop 384 _).symm
        have ha_sp := ha; rw [hsplit] at ha_sp
        obtain ⟨a_pre, s_pre, hpre_run, hsuf_run⟩ := forIn_append_list (input1.toList.take 384) (input1.toList.drop 384) #[] _
          (fun x _ a s sb res hf b' => by
            cases x with
            | v u => simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, _⟩; exact fun h => by cases h
            | zero =>
              dsimp only at hf; rw [bm_run_bind] at hf
              cases h' : (Builder.fresh 0).run s with
              | error _ => rw [h'] at hf; cases hf
              | ok p => rw [h'] at hf; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, _⟩; exact fun h => by cases h
            | one =>
              dsimp only at hf; rw [bm_run_bind] at hf
              cases h' : (Builder.fresh 1).run s with
              | error _ => rw [h'] at hf; cases hf
              | ok p => rw [h'] at hf; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, _⟩; exact fun h => by cases h)
          ha_sp
        have htake_len : (input1.toList.take 384).length = 384 := by simp [hsz1]
        have htake_const : ∀ x ∈ input1.toList.take 384, ∀ v, x ≠ .v v := by
          intro x hx v
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          rw [List.getElem_take]
          have hi1600 : i < 1600 := by simp [htake_len] at hi; omega
          have hg : input1.toList[i]'(by simp [hsz1]; omega) = input1.getD i .zero := by simp [Array.getD, hsz1, hi1600]
          rw [hg]
          by_cases h128 : i < 128
          · exact (hpre i h128).2 v
          · have hj : i - 128 < 256 := by omega
            have hadd : 128 + (i - 128) = i := by omega
            have hone := (hiv (i - 128) hj).1; rw [hadd] at hone
            rw [hone]; exact Bit.noConfusion
        obtain ⟨hspre_sz, hpre_vals⟩ := inputBits_const_prefix (input1.toList.take 384) #[] htake_const hpre_run
        have hspre_sz' : s_pre.producer.size = s1.producer.size + 384 := by rw [hspre_sz, hpr_sz, htake_len]
        have hapre_sz : a_pre.size = 384 := by
          have := ((inputBits_spec _ #[]).1 hpre_run).2.1; simpa [htake_len] using this
        have hkeep_pre : ∀ i < 384, pa.1.getD i NONE = s1.producer.size + i := by
          intro i hi
          rw [((inputBits_spec _ a_pre).1 hsuf_run).2.2.1 i (by omega)]
          have h := hpre_vals i (by omega); simpa [hpr_sz] using h
        have hsuf_ge : ∀ i, 640 ≤ i → i < 1600 → s1.producer.size + 384 ≤ pa.1.getD i NONE := by
          intro i hge hlt'
          have hi' : i - 384 < (input1.toList.drop 384).length := by simp [hsz1]; omega
          have hadd : a_pre.size + (i - 384) = i := by omega
          have hn := ((inputBits_spec _ a_pre).1 hsuf_run).2.2.2 (i - 384) hi'
          rw [hadd] at hn
          have hget : (input1.toList.drop 384)[i - 384] = input1.getD i .zero := by
            rw [List.getElem_drop]; simp [Array.getD, hsz1, hlt', show 384 + (i - 384) = i by omega]
          rw [hget] at hn
          cases hbi : input1.getD i .zero with
          | v u => exact absurd hbi (hpad i hge hlt' u)
          | zero => rw [hbi] at hn; omega
          | one => rw [hbi] at hn; omega
        have hhi_le : s1.producer.size + 384 ≤ s1'.producer.size := by
          have h1' : s_pre.producer.size ≤ pa.2.producer.size := (inputBits_spec _ a_pre).2.mono hsuf_run
          omega
        -- Rewrite `Z'` to exact `Z` via `Inv.of_mem_iff` and `StRel.of_mem_iff`!
        let Z := ((List.range 256).filter fun j => !(iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
          fun j => s1'.producer.getD (pa.1.getD (128 + j) NONE) NONE
        have hZiff : ∀ p, p ∈ Z' ↔ p ∈ Z := by
          intro p
          rw [hZ' p]
          simp only [List.not_mem_nil, false_or, Z, List.mem_map, List.mem_filter, List.mem_range, Array.size_empty, Nat.zero_add]
          constructor
          · rintro ⟨i, hi1, hi2, h1i, h2i, rfl⟩
            have hi1600 : i < 1600 := by simpa [hsz1] using hi1
            have hg1 : input1.toList[i] = input1.getD i .zero := by simp [Array.getD, hsz1, hi1600]
            have hg2 : input2.toList[i] = input2.getD i .zero := by simp [Array.getD, hsz2, hi1600]
            rw [hg1] at h1i; rw [hg2] at h2i
            have hge128 : 128 ≤ i := by
              by_contra hlt128; push Not at hlt128
              have := (hpre i hlt128).1; rw [h1i, h2i] at this; cases this
            have hlt384 : i < 384 := by
              by_contra hge384; push Not at hge384
              have := hsuf i hge384 hi1600; rw [h1i, h2i] at this; cases this
            refine ⟨i - 128, ⟨by omega, ?_⟩, ?_⟩
            · have ha2' := (hiv (i - 128) (by omega)).2
              rw [show 128 + (i - 128) = i by omega, h2i] at ha2'
              cases hb : (iv.getD ((i - 128) / 8) 0).toNat.testBit ((i - 128) % 8)
              · rfl
              · simp only [hb, ↓reduceIte] at ha2'; cases ha2'
            · have hval_lt : pa.1.getD i NONE < pa.2.producer.size := by
                have hlt1' : s_pre.producer.size ≤ pa.2.producer.size := (inputBits_spec _ a_pre).2.mono hsuf_run
                rw [hkeep_pre i hlt384]
                exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt384 _) (hspre_sz' ▸ hlt1')
              rw [show 128 + (i - 128) = i by omega, hprod_t _ hval_lt]
          · rintro ⟨j, ⟨hj, hbit⟩, rfl⟩
            have h128j : 128 + j < 1600 := by omega
            have hi1 : 128 + j < input1.toList.length := by simpa [hsz1] using h128j
            have hi2 : 128 + j < input2.toList.length := by simpa [hsz2] using h128j
            have hg1 : input1.toList[128 + j] = input1.getD (128 + j) .zero := by simp [Array.getD, hsz1, h128j]
            have hg2 : input2.toList[128 + j] = input2.getD (128 + j) .zero := by simp [Array.getD, hsz2, h128j]
            obtain ⟨ha1, ha2⟩ := hiv j hj
            simp only [Bool.not_eq_true'] at hbit
            simp only [hbit, Bool.false_eq_true, ↓reduceIte] at ha2
            have hval_lt : pa.1.getD (128 + j) NONE < pa.2.producer.size := by
              have hlt1' : s_pre.producer.size ≤ pa.2.producer.size := (inputBits_spec _ a_pre).2.mono hsuf_run
              rw [hkeep_pre (128 + j) (by omega)]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show 128 + j < 384 by omega) _) (hspre_sz' ▸ hlt1')
            exact ⟨128 + j, hi1, hi2, hg1.trans ha1, hg2.trans ha2, hprod_t _ hval_lt⟩
        refine ⟨s2', ?_, ?_, ?_, by rw [hksz_t, hkeq], ?_, ?_, ?_, hhi_le⟩
        · rw [permute_eq, bm_run_bind, bm_run_need]
          simp only [hsz2b, ↓reduceIte, bm_run_bind, bm_run_need, hln, hr2, ← Array.forIn_toList, ha2, ht2]
        · rw [ha0_eq]; exact hI'.of_mem_iff hZiff
        · rw [ha0_eq]; exact hR'.of_mem_iff hZiff
        · intro i hi; rw [ha0_eq, hkeep_pre i (by omega)]; exact Nat.add_lt_add_left hi _
        · intro j hj; rw [ha0_eq, hkeep_pre (128 + j) (by omega)]; exact (Nat.add_assoc _ _ _).symm
        · intro i hge hlt'; rw [ha0_eq]; exact hsuf_ge i hge hlt'

/-! ## `keccak256Lanes` and `keccak256` -/

/-- `keccak256Lanes` with identical `message` and `lanes` preserves `(Inv Z, StRel Z)` and pushes an identical `SpongeT`. -/
theorem preserves_keccak256Lanes (message : Array Bit) (lanes : ℕ) :
    Preserves (Builder.keccak256Lanes message lanes) := by
  unfold Builder.keccak256Lanes
  refine preserves_bind (preserves_need _ _) fun _ => ?_
  refine preserves_bind (preserves_need _ _) fun _ => ?_
  refine preserves_bind (preserves_forIn_range _ _ _ fun block ⟨state, perms, inputs⟩ => ?_) fun ⟨state, perms, inputs⟩ => ?_
  · refine preserves_bind (preserves_forIn_range _ _ _ fun i input => ?_) fun input => ?_
    · by_cases hb0 : (block == 0) = true
      · simp only [hb0, ↓reduceIte]; exact preserves_pure _
      · simp only [hb0]
        cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
          else if block * Builder.RATE_BITS + i == message.size ||
              block * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
          else Bit.zero) with
        | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
        | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
        | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _
    · have hPost : ∀ (inp : Array Bit), Preserves (do
          let ksz := (← get).keccaks.size
          let perms := perms.push ksz
          let read := if block + 1 == message.size / Builder.RATE_BITS + 1 then lanes else 25
          let state ← Builder.permute inp read
          modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - (read + 4) / 5) }
          pure (ForInStep.yield (state, perms, inputs.push inp))) := fun inp =>
        preserves_get_bind _ (fun s1 s2 h => by rw [skel_keccaks h]) fun s =>
          preserves_bind (preserves_permute inp _) fun state' =>
            preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
              (fun _ => rfl) (fun _ => rfl)) fun _ => preserves_pure _
      by_cases hgt : block > 0
      · simp only [hgt, ↓reduceIte]
        exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_pure _) fun inp => hPost inp
      · simp only [hgt, ↓reduceIte]; exact hPost input
  · refine preserves_bind (preserves_need _ _) fun _ => ?_
    let out := state.extract 0 (64 * lanes)
    let digest := out.extract 0 256
    let sp : SpongeT := ⟨message, perms, inputs, digest, lanes, out⟩
    exact preserves_bind
      { mono := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
        prodStable := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
        cellStable := fun h => by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
        spongeStable := fun h => by
          simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact ⟨by simp, fun i hi => array_getD_push_lt _ _ _ _ hi⟩
        sim := fun {Z s1 s2 s1' a} hI hR h _ => by
          simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; cases a
          refine ⟨{ s2 with sponges := s2.sponges.push sp }, rfl, { hI with },
            ⟨by have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; exact hs,
             hR.klen, hR.kval, by simp [hR.slen], fun i hi1 hi2 => ?_⟩⟩
          simp only [Array.size_push] at hi1 hi2
          by_cases hlt : i < s1.sponges.size
          · have hlt2 : i < s2.sponges.size := hR.slen ▸ hlt
            simpa [Array.getElem_push_lt, hlt, hlt2] using hR.sval i hlt hlt2
          · have heq1 : i = s1.sponges.size := by omega
            have heq2 : i = s2.sponges.size := by have := hR.slen; omega
            subst heq1
            have h2e : (s2.sponges.push sp)[s1.sponges.size] = sp := by
              have h' : s1.sponges.size = s2.sponges.size := heq2
              simp [Array.getElem_push, h']
            exact .inr (by dsimp only; rw [Array.getElem_push_eq, h2e]) }
      fun _ => preserves_pure out

theorem preserves_keccak256 (message : Array Bit) : Preserves (Builder.keccak256 message) :=
  preserves_keccak256Lanes message 4

/-- `Builder.xor` always writes `b` into an in-bounds `cell[producer[v] + 1]`. -/
theorem xor_cell_inBounds {a b : Val} {s s' : St} {v : Val}
    (hlog : s.logWidth = 4) (h : (Builder.xor a b).run s = .ok (v, s')) :
    s'.logWidth = 4 ∧ s'.producer.getD v NONE + 1 < s'.cell.size := by
  unfold Builder.xor at h
  simp only [bm_run_bind, bm_run_get] at h
  cases hn : s.xorUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩
    rw [hn] at h; dsimp only at h; simp only [bm_run_modify] at h
    have hlogm : sm.logWidth = 4 := by
      unfold Units.next at hn
      cases heq : (s.xorUnits.used == s.xorUnits.perRow)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, rfl⟩; exact hlog
      · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
        cases hr : (Builder.row s.xorUnits.region).run s with
        | error _ => simp [hr] at hn
        | ok pr =>
          simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
          simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; exact hlog
    set sm' : St := { sm with xorUnits := u }
    have hw : 2 ^ sm'.logWidth = 16 := by change 2 ^ sm.logWidth = 16; rw [hlogm]; decide
    unfold Builder.place Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify, bm_run_formula, bm_run_pure, hw] at h
    by_cases h1 : base < 16
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (sm'.cell.getD (rw * 16 + base) 0 == NONE)
      · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [h2] at h; simp only [↓reduceIte] at h
        cases h3 : decide (a < sm'.producer.size)
        · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
        · rw [h3] at h; simp only [↓reduceIte, hw] at h
          by_cases h4 : base + 1 < 16
          · simp only [h4, ↓reduceIte] at h
            cases h5 : ((sm'.cell.set! (rw * 16 + base) a).getD (rw * 16 + (base + 1)) 0 == NONE)
            · rw [h5] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
            · rw [h5] at h; simp only [↓reduceIte] at h
              cases h6 : decide (b < sm'.producer.size)
              · rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
              · rw [h6] at h; simp only [↓reduceIte, hw, h1] at h
                cases h7 : Builder.isExpr ((sm'.regions.getD (sm'.rowRegion.getD rw 0) default).roles.getD base .forward)
                · rw [h7] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
                · rw [h7] at h; simp only [↓reduceIte] at h
                  cases h8 : (sm'.produced.getD (rw * 16 + base) 0 == NONE)
                  · rw [h8] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
                  · rw [h8] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨hlogm, ?_⟩
                    simp only [beq_iff_eq] at h5
                    have hlt_c : rw * 16 + (base + 1) < sm'.cell.size := by
                      by_contra hge
                      have hge' : ¬ (rw * 16 + (base + 1) < (sm'.cell.set! (rw * 16 + base) a).size) := by simpa using hge
                      simp only [Array.getD, hge', ↓reduceDIte] at h5
                      exact absurd h5 (by decide)
                    dsimp only; rw [array_getD_push_eq]; simp; omega
          · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h; cases h

/-- Pure loop building block 0's 1600-bit input array (`for i in [0:1088]`). -/
theorem block0_loop_pure (message : Array Bit) (s : St) :
    ∃ inp, (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
      pure (ForInStep.yield (input.set! i
        (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
         else if 0 * Builder.RATE_BITS + i == message.size ||
             0 * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
         else Bit.zero)))).run s = .ok (inp, s) ∧
    inp.size = 1600 ∧
    (∀ i < 1600, inp.getD i .zero = if i < 1088 then Ctx.padBitOf message i else .zero) := by
  have hList : ∀ (k : ℕ) (acc : Array Bit), acc.size = 1600 → k ≤ 1088 →
      (∀ i < 1600, acc.getD i .zero = if i < k then Ctx.padBitOf message i else .zero) →
      ∃ inp, (forIn (m := BM) (List.range' k (1088 - k) 1) acc fun i input =>
        pure (ForInStep.yield (input.set! i
          (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
           else if 0 * Builder.RATE_BITS + i == message.size ||
               0 * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
           else Bit.zero)))).run s = .ok (inp, s) ∧
      inp.size = 1600 ∧
      (∀ i < 1600, inp.getD i .zero = if i < 1088 then Ctx.padBitOf message i else .zero) := by
    intro k
    have hAux : ∀ (rem k : ℕ) (acc : Array Bit), k + rem = 1088 → acc.size = 1600 →
        (∀ i < 1600, acc.getD i .zero = if i < k then Ctx.padBitOf message i else .zero) →
        ∃ inp, (forIn (m := BM) (List.range' k rem 1) acc fun i input =>
          pure (ForInStep.yield (input.set! i
            (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
             else if 0 * Builder.RATE_BITS + i == message.size ||
                 0 * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
             else Bit.zero)))).run s = .ok (inp, s) ∧
        inp.size = 1600 ∧
        (∀ i < 1600, inp.getD i .zero = if i < 1088 then Ctx.padBitOf message i else .zero) := by
      intro rem; induction rem with
      | zero =>
        intro k acc hk hsz hacc
        have hkeq : k = 1088 := by omega
        subst hkeq
        exact ⟨acc, rfl, hsz, hacc⟩
      | succ rem ih =>
        intro k acc hk hsz hacc
        rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_pure]
        dsimp only
        have hklt : k < 1600 := by omega
        refine ih (k + 1) _ (by omega) (by simp [hsz]) fun i hi => ?_
        by_cases heq : i = k
        · subst heq
          rw [array_getD_set!_eq _ _ _ _ (by omega)]
          simp [Ctx.padBitOf, Builder.RATE_BITS]
        · rw [array_getD_set!_ne _ _ _ _ _ heq, hacc i hi]
          have h1 : (i < k) ↔ (i < k + 1) := by omega
          simp [h1]
    intro acc hsz hk hacc
    exact hAux (1088 - k) k acc (by omega) hsz hacc
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' ([0:Builder.RATE_BITS] : Std.Legacy.Range).start ([0:Builder.RATE_BITS] : Std.Legacy.Range).size ([0:Builder.RATE_BITS] : Std.Legacy.Range).step = List.range' 0 (1088 - 0) 1 := by
    apply congrArg (fun n => List.range' 0 n 1); decide
  rw [hrg]
  exact hList 0 (Array.replicate 1600 Bit.zero) (by simp) (by decide) fun i hi => by simp [Array.getD, hi]

/-- Pure loop copying capacity bits `[1088:1600]` from `state` (`if block > 0`). -/
theorem cap_loop_pure (_state _inp0 : Array Val → Array Bit) (st : Array Val) (a0 : Array Bit) (s : St)
    (hsz : a0.size = 1600) :
    ∃ inp, (forIn (m := BM) [Builder.RATE_BITS:1600] a0 fun i input =>
      pure (ForInStep.yield (input.set! i (.v (st.getD i 0))))).run s = .ok (inp, s) ∧
    inp.size = 1600 ∧
    (∀ i < 1088, inp.getD i .zero = a0.getD i .zero) := by
  have hAux : ∀ (rem k : ℕ) (acc : Array Bit), 1088 ≤ k → k + rem = 1600 → acc.size = 1600 →
      (∀ i < 1088, acc.getD i .zero = a0.getD i .zero) →
      ∃ inp, (forIn (m := BM) (List.range' k rem 1) acc fun i input =>
        pure (ForInStep.yield (input.set! i (.v (st.getD i 0))))).run s = .ok (inp, s) ∧
      inp.size = 1600 ∧ (∀ i < 1088, inp.getD i .zero = a0.getD i .zero) := by
    intro rem; induction rem with
    | zero => intro k acc _ _ hacc hkeep; exact ⟨acc, rfl, hacc, hkeep⟩
    | succ rem ih =>
      intro k acc hge hk hacc hkeep
      rw [List.range'_succ, List.forIn_cons, bm_run_bind, bm_run_pure]; dsimp only
      refine ih (k + 1) _ (by omega) (by omega) (by simp [hacc]) fun i hi => ?_
      rw [array_getD_set!_ne _ _ _ _ _ (by omega), hkeep i hi]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' ([Builder.RATE_BITS:1600] : Std.Legacy.Range).start ([Builder.RATE_BITS:1600] : Std.Legacy.Range).size ([Builder.RATE_BITS:1600] : Std.Legacy.Range).step = List.range' 1088 (1600 - 1088) 1 := by
    apply congrArg (fun n => List.range' 1088 n 1); decide
  rw [hrg]
  exact hAux (1600 - 1088) 1088 a0 (by decide) (by decide) hsz (fun _ _ => rfl)

end IvSim

end RecCircuit