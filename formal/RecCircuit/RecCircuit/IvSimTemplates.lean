-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSim

/-!
# Relational IV simulation of D16v templates (`RecCircuit.Templates`)

Proves `Preserves` for every non-Keccak unit initializer and builder template in `RecCircuit.Templates`,
together with `sim_fresh_one_zero`, `fresh_val_spec`, and `xor_spec`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

theorem bm_ext {α : Type} {m1 m2 : BM α} (h : ∀ s, m1.run s = m2.run s) : m1 = m2 :=
  funext h

/-! ## Role-array size lemmas & `initD16` -/

theorem k0Roles_size : Builder.k0Roles.size = 16 := by
  simp only [Builder.k0Roles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range']; simp [Pure.pure]

theorem k1Roles_size : Builder.k1Roles.size = 16 := by
  simp only [Builder.k1Roles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range']; simp [Pure.pure]

theorem kdRoles_size : Builder.kdRoles.size = 16 := by
  simp only [Builder.kdRoles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range']; simp [Pure.pure]

theorem kprepRoles_size : Builder.kprepRoles.size = 16 := by
  simp only [Builder.kprepRoles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range']; simp [Pure.pure]

theorem region_lt {name : String} {roles : Array Formula} {s s' : St} {r : ℕ}
    (h : (Builder.region name roles).run s = .ok (r, s')) :
    r < s'.regions.size ∧ s.regions.size ≤ s'.regions.size ∧
    (s'.regions.getD r default).roles = roles := by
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
      · rw [heq] at h; rcases h with ⟨rfl, rfl⟩
        have hroles : (s.regions.getD r default).roles = roles := by simpa [beq_iff_eq] using heq
        by_cases hlt : r < s.regions.size
        · exact ⟨hlt, Nat.le_refl _, hroles⟩
        · have hdef : (s.regions.getD r default).roles = #[] := by
            simp only [Array.getD, hlt, ↓reduceDIte]; rfl
          rw [hdef] at hroles
          have h1 : roles.size = 2 ^ s.logWidth := by simpa [beq_iff_eq] using hsz
          have h2 : 0 = 2 ^ s.logWidth := by simpa [← hroles] using h1
          have h3 : 0 < 2 ^ s.logWidth := Nat.two_pow_pos _
          omega
    | none =>
      rw [hlk] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, by simp⟩

theorem initD16_establishes_inv {s : St}
    (h : Builder.initD16.run { logWidth := 4 } = .ok ((), s)) :
    Inv [] s ∧ StRel [] s s ∧ s.producer.size = 0 ∧ s.sponges.size = 0 := by
  unfold Builder.initD16 Builder.region Builder.width at h
  simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_modify, bm_run_pure,
    k0Roles_size, k1Roles_size, kdRoles_size, kprepRoles_size] at h
  simp [List.lookup] at h
  rcases h with ⟨_, rfl⟩
  refine ⟨?_, ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => .inr rfl⟩, rfl, rfl⟩
  exact
    { logW := rfl
      kSize := rfl
      pSize := rfl
      cSize := rfl
      regSize := fun _ hi => by simp at hi
      zProt := fun _ hp => by cases hp
      spareKappaZero := fun p _ _ => by simp [Array.getD]
      spareOk := fun _ hs => by simp at hs
      constOk := fun _ hu => by cases hu
      k0Ok := ⟨by decide, by simp [Array.getD]⟩
      k1Ok := ⟨by decide, by simp [Array.getD]⟩
      kdOk := by decide
      kprepOk := by decide
      xorOk := by decide
      copyOk := by decide
      bitOk := by decide
      packTopOk := by decide
      packNextOk := by decide
      endedOk := fun _ hi => by simp at hi
      fwdOk := fun _ hi => by simp at hi
      portOk := fun _ hi => by simp at hi
      zeroReg := by decide }

/-! ## Unit initializers -/

private theorem preserves_bind_mod {α : Type} {m : BM α} {upd : α → St → St}
    (hm : Preserves m)
    (hmono : ∀ a s, s.producer.size ≤ (upd a s).producer.size)
    (hprod : ∀ a s v, v < s.producer.size → (upd a s).producer.getD v NONE = s.producer.getD v NONE)
    (hcell : ∀ a s p, s.cell.getD p NONE ≠ NONE → (upd a s).cell.getD p NONE = s.cell.getD p NONE)
    (hinv : ∀ Z a s0 s, Inv Z s0 → m.run s0 = .ok (a, s) → Inv Z s → Inv Z (upd a s))
    (hsk : ∀ a s1 s2, s1.skel = s2.skel → (upd a s1).skel = (upd a s2).skel)
    (hkap : ∀ a s, (upd a s).kappa = s.kappa)
    (hsp : ∀ a s, (upd a s).sponges = s.sponges) :
    Preserves (m >>= fun a => modify (upd a)) where
  mono h := by
    rw [bm_run_bind] at h; cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact Nat.le_trans (hm.mono h1) (hmono _ _)
  prodStable h := by
    rw [bm_run_bind] at h; cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      intro v hv; rw [hprod _ _ v (Nat.lt_of_lt_of_le hv (hm.mono h1)), hm.prodStable h1 v hv]
  cellStable h := by
    rw [bm_run_bind] at h; cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      intro q hq; have hq1 := hm.cellStable h1 q hq; rw [hcell _ _ q (hq1 ▸ hq), hq1]
  spongeStable h := by
    rw [bm_run_bind] at h; cases h1 : m.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      obtain ⟨a1, b1⟩ := hm.spongeStable h1
      exact ⟨by rw [hsp]; exact a1, fun i hi => by rw [hsp]; exact b1 i hi⟩
  sim {Z s1 s2 s1' a} hI hR h hlt := by
    rw [bm_run_bind] at h ⊢; cases h1 : m.run s1 with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨ha, rfl⟩
      have hlt1 : p.2.producer.size < NONE := Nat.lt_of_le_of_lt (hmono _ _) hlt
      obtain ⟨s2m, hm2, hIm, hRm⟩ := hm.sim hI hR h1 hlt1
      cases a
      refine ⟨upd p.1 s2m, by rw [hm2]; rfl,
        hinv _ _ _ _ hI h1 hIm,
        ⟨hsk _ _ _ hRm.skel, by rw [hkap, hkap]; exact hRm.klen,
         fun q => by rw [hkap, hkap]; exact hRm.kval q,
         by rw [hsp, hsp]; exact hRm.slen,
         fun i hi1 hi2 => by
           have hi1' : i < p.2.sponges.size := by rwa [hsp] at hi1
           have hi2' : i < s2m.sponges.size := by rwa [hsp] at hi2
           simpa [hsp] using hRm.sval i hi1' hi2'⟩⟩

theorem preserves_initXors : Preserves Builder.initXors := by
  unfold Builder.initXors
  refine preserves_bind preserves_width fun w => ?_
  refine preserves_bind_mod (preserves_region "xor" (Builder.xorRoles w))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ r _ _ _ hr hI => { hI with xorOk := (region_lt hr).1 })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem preserves_initBools : Preserves Builder.initBools := by
  unfold Builder.initBools
  refine preserves_bind preserves_width fun w => ?_
  refine preserves_bind_mod (preserves_region "bit+copy" (Builder.bitRoles w))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ r _ _ _ hr hI => { hI with bitOk := (region_lt hr).1 })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem preserves_initCopies : Preserves Builder.initCopies := by
  unfold Builder.initCopies
  refine preserves_bind preserves_width fun w => ?_
  refine preserves_bind_mod (preserves_region "copy" (Builder.copyRoles w))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ r _ _ _ hr hI => { hI with copyOk := (region_lt hr).1 })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem preserves_initPacker : Preserves Builder.initPacker := by
  unfold Builder.initPacker
  refine preserves_bind preserves_width fun w => ?_
  let seq : BM (ℕ × ℕ) := do
    let next ← Builder.region "pack" (Builder.packRoles w)
    let top ← Builder.region "pack-top4" (Builder.topRoles w)
    pure (next, top)
  have heq : (do
      let next ← Builder.region "pack" (Builder.packRoles w)
      let top ← Builder.region "pack-top4" (Builder.topRoles w)
      modify fun s => { s with packTop := Units.new top 5 (w / 5), packNext := Units.new next 16 (w / 16) }) =
      (seq >>= fun p => modify fun s => { s with packTop := Units.new p.2 5 (w / 5), packNext := Units.new p.1 16 (w / 16) }) := by
    apply bm_ext; intro s; simp only [seq, bm_run_bind, bm_run_pure]
    cases (Builder.region "pack" _).run s with
    | error _ => rfl
    | ok p1 => dsimp only; cases (Builder.region "pack-top4" _).run p1.2 <;> rfl
  rw [heq]
  refine preserves_bind_mod
    (preserves_bind (preserves_region _ _) fun n => preserves_bind (preserves_region _ _) fun t => preserves_pure (n, t))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro Z p s0 s _ hseq hI
  simp only [seq, bm_run_bind, bm_run_pure] at hseq
  cases r1 : (Builder.region "pack" _).run s0 with
  | error _ => rw [r1] at hseq; cases hseq
  | ok p1 =>
    rw [r1] at hseq; dsimp only at hseq
    cases r2 : (Builder.region "pack-top4" _).run p1.2 with
    | error _ => rw [r2] at hseq; cases hseq
    | ok p2 =>
      rw [r2] at hseq; dsimp only at hseq
      simp only [Except.ok.injEq, Prod.mk.injEq] at hseq; rcases hseq with ⟨rfl, rfl⟩
      obtain ⟨lt1, _, _⟩ := region_lt r1
      obtain ⟨lt2, le2, _⟩ := region_lt r2
      exact { hI with packTopOk := lt2, packNextOk := Nat.lt_of_lt_of_le lt1 le2 }

theorem preserves_initPorts : Preserves Builder.initPorts := by
  unfold Builder.initPorts
  refine preserves_bind preserves_width fun w => ?_
  let seq : BM (ℕ × ℕ) := do
    let p3 ← Builder.region "port3" (Builder.portRoles w 3)
    let p4 ← Builder.region "port4" (Builder.portRoles w 4)
    pure (p3, p4)
  have heq : (do
      let p3 ← Builder.region "port3" (Builder.portRoles w 3)
      let p4 ← Builder.region "port4" (Builder.portRoles w 4)
      modify fun s => { s with portUnits := #[Units.new p3 w 1, Units.new p4 w 1] }) =
      (seq >>= fun p => modify fun s => { s with portUnits := #[Units.new p.1 w 1, Units.new p.2 w 1] }) := by
    apply bm_ext; intro s; simp only [seq, bm_run_bind, bm_run_pure]
    cases (Builder.region "port3" _).run s with
    | error _ => rfl
    | ok p1 => dsimp only; cases (Builder.region "port4" _).run p1.2 <;> rfl
  rw [heq]
  refine preserves_bind_mod
    (preserves_bind (preserves_region _ _) fun p3 => preserves_bind (preserves_region _ _) fun p4 => preserves_pure (p3, p4))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro Z p s0 s _ hseq hI
  simp only [seq, bm_run_bind, bm_run_pure] at hseq
  cases r1 : (Builder.region "port3" _).run s0 with
  | error _ => rw [r1] at hseq; cases hseq
  | ok p1 =>
    rw [r1] at hseq; dsimp only at hseq
    cases r2 : (Builder.region "port4" _).run p1.2 with
    | error _ => rw [r2] at hseq; cases hseq
    | ok p2 =>
      rw [r2] at hseq; dsimp only at hseq
      simp only [Except.ok.injEq, Prod.mk.injEq] at hseq; rcases hseq with ⟨rfl, rfl⟩
      obtain ⟨lt1, _, _⟩ := region_lt r1
      obtain ⟨lt2, le2, _⟩ := region_lt r2
      refine { hI with portOk := ?_ }
      intro i hi; dsimp only at hi ⊢
      match i with
      | 0 => simpa [Array.getD, Units.new] using Nat.lt_of_lt_of_le lt1 le2
      | 1 => simpa [Array.getD, Units.new] using lt2
      | _ + 2 => simp at hi

theorem preserves_initArith : Preserves Builder.initArith := by
  unfold Builder.initArith
  refine preserves_bind preserves_width fun w => ?_
  let seq : BM (ℕ × ℕ × ℕ × ℕ) := do
    let em ← Builder.region "e-mul" (Builder.endedRoles .mul w)
    let ea ← Builder.region "e-add" (Builder.endedRoles .add w)
    let fm ← Builder.region "e-mul-fwd" (Builder.forwardedRoles .mul w)
    let fa ← Builder.region "e-add-fwd" (Builder.forwardedRoles .add w)
    pure (em, ea, fm, fa)
  have heq : (do
      let em ← Builder.region "e-mul" (Builder.endedRoles .mul w)
      let ea ← Builder.region "e-add" (Builder.endedRoles .add w)
      let fm ← Builder.region "e-mul-fwd" (Builder.forwardedRoles .mul w)
      let fa ← Builder.region "e-add-fwd" (Builder.forwardedRoles .add w)
      modify fun s => { s with
        ended := #[Units.new em 6 (w / 6), Units.new ea 6 (w / 6)]
        forwarded := #[Units.new fm 9 (w / 9), Units.new fa 9 (w / 9)] }) =
      (seq >>= fun p => modify fun s => { s with
        ended := #[Units.new p.1 6 (w / 6), Units.new p.2.1 6 (w / 6)]
        forwarded := #[Units.new p.2.2.1 9 (w / 9), Units.new p.2.2.2 9 (w / 9)] }) := by
    apply bm_ext; intro s; simp only [seq, bm_run_bind, bm_run_pure]
    cases (Builder.region "e-mul" _).run s with
    | error _ => rfl
    | ok p1 =>
      dsimp only; cases (Builder.region "e-add" _).run p1.2 with
      | error _ => rfl
      | ok p2 =>
        dsimp only; cases (Builder.region "e-mul-fwd" _).run p2.2 with
        | error _ => rfl
        | ok p3 => dsimp only; cases (Builder.region "e-add-fwd" _).run p3.2 <;> rfl
  rw [heq]
  refine preserves_bind_mod
    (preserves_bind (preserves_region _ _) fun em =>
     preserves_bind (preserves_region _ _) fun ea =>
     preserves_bind (preserves_region _ _) fun fm =>
     preserves_bind (preserves_region _ _) fun fa => preserves_pure (em, ea, fm, fa))
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro Z p s0 s _ hseq hI
  simp only [seq, bm_run_bind, bm_run_pure] at hseq
  cases r1 : (Builder.region "e-mul" _).run s0 with
  | error _ => rw [r1] at hseq; cases hseq
  | ok p1 =>
    rw [r1] at hseq; dsimp only at hseq
    cases r2 : (Builder.region "e-add" _).run p1.2 with
    | error _ => rw [r2] at hseq; cases hseq
    | ok p2 =>
      rw [r2] at hseq; dsimp only at hseq
      cases r3 : (Builder.region "e-mul-fwd" _).run p2.2 with
      | error _ => rw [r3] at hseq; cases hseq
      | ok p3 =>
        rw [r3] at hseq; dsimp only at hseq
        cases r4 : (Builder.region "e-add-fwd" _).run p3.2 with
        | error _ => rw [r4] at hseq; cases hseq
        | ok p4 =>
          rw [r4] at hseq; dsimp only at hseq
          simp only [Except.ok.injEq, Prod.mk.injEq] at hseq; rcases hseq with ⟨rfl, rfl⟩
          obtain ⟨lt1, _, _⟩ := region_lt r1
          obtain ⟨lt2, le2, _⟩ := region_lt r2
          obtain ⟨lt3, le3, _⟩ := region_lt r3
          obtain ⟨lt4, le4, _⟩ := region_lt r4
          refine { hI with endedOk := ?_, fwdOk := ?_ }
          · intro i hi; dsimp only at hi ⊢
            match i with
            | 0 => simpa [Array.getD, Units.new] using (by omega : p1.1 < p4.2.regions.size)
            | 1 => simpa [Array.getD, Units.new] using (by omega : p2.1 < p4.2.regions.size)
            | _ + 2 => simp at hi
          · intro i hi; dsimp only at hi ⊢
            match i with
            | 0 => simpa [Array.getD, Units.new] using (by omega : p3.1 < p4.2.regions.size)
            | 1 => simpa [Array.getD, Units.new] using lt4
            | _ + 2 => simp at hi

/-! ## Constants: `offer`, `fresh`, `sim_fresh_one_zero` -/

theorem preserves_offer_in (rw role : ℕ) :
    (∀ {s s' : St} {a : Unit}, (Builder.offer rw role).run s = .ok (a, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Unit},
      Inv Z s1 → StRel Z s1 s2 →
      rw < s1.rowRegion.size → role < 16 →
      (s1.regions.getD (s1.rowRegion.getD rw 0) default).roles.getD role .forward = Builder.spare →
      (Builder.offer rw role).run s1 = .ok (a, s1') →
      ∃ s2', (Builder.offer rw role).run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
  constructor
  · intro s s' a h
    simp only [Builder.offer, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
  · intro Z s1 s2 s1' a hI hR hrw hrole hsp h
    simp only [Builder.offer, bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; cases a
    refine ⟨{ s2 with spare := s2.spare.push (rw, role) }, rfl, { hI with spareOk := ?_ },
      ⟨?_, hR.klen, hR.kval, hR.slen, hR.sval⟩⟩
    · intro slot hsl
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
      rcases hsl with hsl | rfl
      · exact hI.spareOk slot hsl
      · exact ⟨hrw, hrole, hsp⟩
    · have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs]

private def freshSlotCont (u : Units) : BM (ℕ × ℕ) := do
  let (u, row, role) ← u.next
  modify fun s => { s with constUnits := some u }
  if role == 0 then modify fun s => { s with constOwnRows := s.constOwnRows + 1 }
  pure (row, role)

private def freshSlotTail (s : St) : BM (ℕ × ℕ) :=
  match s.spare.back? with
  | some slot => do
    modify fun s => { s with spare := s.spare.pop }
    pure slot
  | none => do
    let u ← match s.constUnits with
      | some u => pure u
      | none => do
        let w ← Builder.width
        let r ← Builder.region "const" (Array.replicate w Builder.spare)
        pure (Units.new r 1 w)
    freshSlotCont u

private def freshSlot : BM (ℕ × ℕ) := do
  modify fun s => { s with constMade := s.constMade + 1 }
  let s ← get
  freshSlotTail s

private theorem fresh_eq (k : K) :
    Builder.fresh k = (freshSlot >>= fun p => Builder.setKappa p.1 p.2 k >>= fun _ => Builder.produce p.1 p.2) := by
  apply bm_ext; intro s
  unfold Builder.fresh freshSlot freshSlotTail freshSlotCont
  simp only [bm_run_bind, bm_run_modify, bm_run_get]
  cases s.spare.back? with
  | some slot => simp only [bm_run_bind, bm_run_modify, bm_run_pure]
  | none =>
    cases s.constUnits with
    | some u =>
      simp only [bm_run_bind, bm_run_pure]
      cases u.next.run _ with
      | error _ => rfl
      | ok p =>
        simp only [bm_run_bind, bm_run_modify, bm_run_ite, bm_run_pure]
        cases (p.1.2.2 == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    | none =>
      simp only [Builder.width, bm_run_bind, bm_run_get, bm_run_pure]
      cases (Builder.region "const" _).run _ with
      | error _ => rfl
      | ok pr =>
        dsimp only
        cases (Units.new pr.1 1 _).next.run pr.2 with
        | error _ => rfl
        | ok p =>
          simp only [bm_run_bind, bm_run_modify, bm_run_ite, bm_run_pure]
          cases (p.1.2.2 == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]

private theorem freshSlotCont_mono {u : Units} {s s' : St} {a : ℕ × ℕ}
    (h : (freshSlotCont u).run s = .ok (a, s')) :
    s.producer.size = s'.producer.size ∧
    (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
    (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
    (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) := by
  unfold freshSlotCont at h
  rw [bm_run_bind] at h
  cases hn : u.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u', rw, role⟩, sm⟩
    rw [hn] at h; dsimp only at h
    simp only [bm_run_bind, bm_run_modify, bm_run_ite, bm_run_pure] at h
    have hnx := (preserves_unitsNext u).1 hn
    have hsz : s.producer.size = sm.producer.size := by
      unfold Units.next at hn
      cases heq : (u.used == u.perRow)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, rfl⟩; rfl
      · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
        cases hr : (Builder.row u.region).run s with
        | error _ => simp [hr] at hn
        | ok pr =>
          simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
          simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; rfl
    cases hrz : (role == 0)
    · simp only [hrz, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨hsz, hnx.2.1, hnx.2.2.1, hnx.2.2.2⟩
    · simp only [hrz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨hsz, hnx.2.1, hnx.2.2.1, hnx.2.2.2⟩

private theorem freshSlotCont_sim {Z : List ℕ} {u : Units} {sa sb s1' : St} {rw role : ℕ}
    (hIa : Inv Z sa) (hRa : StRel Z sa sb)
    (huReg : u.region < sa.regions.size) (huSz : u.size = 1) (huPer : u.perRow = 16)
    (huUsed : u.used ≤ u.perRow)
    (huRow : u.used < u.perRow → u.row < sa.rowRegion.size ∧ sa.rowRegion.getD u.row 0 = u.region)
    (huRoles : (sa.regions.getD u.region default).roles = Array.replicate 16 Builder.spare)
    (hc : (freshSlotCont u).run sa = .ok ((rw, role), s1')) :
    (∃ s2', (freshSlotCont u).run sb = .ok ((rw, role), s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') ∧
    (rw < s1'.rowRegion.size ∧ role < 16 ∧ s1'.formulaAtRaw (rw * 16 + role) = Builder.spare) := by
  unfold freshSlotCont at hc ⊢
  rw [bm_run_bind] at hc ⊢
  cases hn : u.next.run sa with
  | error _ => rw [hn] at hc; cases hc
  | ok pn =>
    rcases pn with ⟨⟨u', rw', role'⟩, sm⟩
    rw [hn] at hc; dsimp only at hc
    simp only [bm_run_bind, bm_run_modify, bm_run_ite, bm_run_pure] at hc
    obtain ⟨sbn, hn2, hIn, hRn, _, _, _⟩ := (preserves_unitsNext u).2 hIa hRa huReg hn
    obtain ⟨hregEq, hsz', hper', hused', hrow', hrwLt, hrrEq, hroleLt⟩ :=
      unitsNext_const_spec huSz huPer huUsed huRow hn
    have hregLt_m : u'.region < sm.regions.size ∧ (sm.regions.getD u'.region default).roles = Array.replicate 16 Builder.spare := by
      rw [hregEq]
      unfold Units.next at hn
      cases heq : (u.used == u.perRow)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, rfl⟩; exact ⟨huReg, huRoles⟩
      · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
        cases hr : (Builder.row u.region).run sa with
        | error _ => simp [hr] at hn
        | ok pr =>
          simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
          simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; exact ⟨huReg, huRoles⟩
    have hI_cu : ∀ (ow : ℕ), Inv Z ({ sm with constUnits := some u', constOwnRows := ow } : St) := fun ow =>
      { hIn with constOk := (fun u0 hu0 => by
          simp only [Option.some.injEq] at hu0; subst hu0
          exact ⟨hregLt_m.1, hsz', hper', hused', hrow', hregLt_m.2⟩) }
    have hfm_m : ∀ (ow : ℕ),
        ({ sm with constUnits := some u', constOwnRows := ow } : St).formulaAtRaw (rw' * 16 + role') = Builder.spare := by
      intro ow
      have hwm : 2 ^ sm.logWidth = 16 := by rw [hIn.logW]; decide
      unfold St.formulaAtRaw; dsimp only; rw [hwm]
      have hdiv : (rw' * 16 + role') / 16 = rw' := by omega
      have hmod : (rw' * 16 + role') % 16 = role' := by omega
      rw [hdiv, hmod, hrrEq, ← hregEq, hregLt_m.2]
      simp [Array.getD, hroleLt]
    cases hrz : (role' == 0)
    · simp only [hrz, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨⟨{ sbn with constUnits := some u' }, by rw [hn2]; simp [hrz], hI_cu sm.constOwnRows, ?_⟩, hrwLt, hroleLt, hfm_m sm.constOwnRows⟩
      exact ⟨by have hs := hRn.skel; cases sm; cases sbn; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
        hRn.klen, hRn.kval, hRn.slen, hRn.sval⟩
    · simp only [hrz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨⟨{ sbn with constUnits := some u', constOwnRows := sbn.constOwnRows + 1 }, by rw [hn2]; simp [hrz], hI_cu (sm.constOwnRows + 1), ?_⟩, hrwLt, hroleLt, hfm_m (sm.constOwnRows + 1)⟩
      exact ⟨by have hs := hRn.skel; cases sm; cases sbn; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
        hRn.klen, hRn.kval, hRn.slen, hRn.sval⟩

private theorem freshSlot_spec :
    Preserves freshSlot ∧
    (∀ {s s' : St} {a : ℕ × ℕ}, freshSlot.run s = .ok (a, s') → s'.producer.size = s.producer.size) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {rw role : ℕ},
      Inv Z s1 → StRel Z s1 s2 → freshSlot.run s1 = .ok ((rw, role), s1') → s1'.producer.size < NONE →
      ∃ s2', freshSlot.run s2 = .ok ((rw, role), s2') ∧ Inv Z s1' ∧ StRel Z s1' s2' ∧
        rw < s1'.rowRegion.size ∧ role < 16 ∧ s1'.formulaAtRaw (rw * 16 + role) = Builder.spare) := by
  have hTailMono : ∀ (s : St) {s' : St} {a : ℕ × ℕ}, (freshSlotTail s).run s = .ok (a, s') →
      s.producer.size = s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) := by
    intro s s' a h
    unfold freshSlotTail at h
    cases hbk : s.spare.back? with
    | some slot =>
      rw [hbk] at h; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
    | none =>
      rw [hbk] at h
      cases hcu : s.constUnits with
      | some u =>
        rw [hcu] at h; simp only [bm_run_bind, bm_run_pure] at h
        exact freshSlotCont_mono h
      | none =>
        rw [hcu] at h; simp only [Builder.width, bm_run_bind, bm_run_get, bm_run_pure] at h
        cases hr : (Builder.region "const" (Array.replicate (2 ^ s.logWidth) Builder.spare)).run s with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; dsimp only at h
          have hpr := preserves_region "const" (Array.replicate (2 ^ s.logWidth) Builder.spare)
          have hszr : s.producer.size = pr.2.producer.size := by
            unfold Builder.region Builder.width at hr
            simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_pure] at hr
            cases hsz : ((Array.replicate (2 ^ s.logWidth) Builder.spare).size == 2 ^ s.logWidth)
            · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
            · simp only [hsz, ↓reduceIte] at hr
              cases hlk : s.regionIndex.lookup "const" with
              | some idx =>
                rw [hlk] at hr; dsimp only at hr
                cases hre : ((s.regions.getD idx default).roles == Array.replicate (2 ^ s.logWidth) Builder.spare)
                · rw [hre] at hr; cases hr
                · rw [hre] at hr; rcases hr with ⟨_, rfl⟩; rfl
              | none =>
                rw [hlk] at hr
                rcases hr with ⟨_, rfl⟩; rfl
          have hc := freshSlotCont_mono h
          obtain ⟨a1, b1⟩ := hpr.spongeStable hr; obtain ⟨a2, b2⟩ := hc.2.2.2
          refine ⟨hszr.trans hc.1,
            fun v hv => by rw [hc.2.1 v (hszr ▸ hv), hpr.prodStable hr v hv],
            fun p hp => by have hp1 := hpr.cellStable hr p hp; rw [hc.2.2.1 p (hp1 ▸ hp), hp1],
            Nat.le_trans a1 a2, fun i hi => by rw [b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
  have hTailSim : ∀ {Z : List ℕ} {s1 s2 s1' : St} {rw role : ℕ},
      Inv Z s1 → StRel Z s1 s2 → (freshSlotTail s1).run s1 = .ok ((rw, role), s1') → s1'.producer.size < NONE →
      (∃ s2', (freshSlotTail s1).run s2 = .ok ((rw, role), s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') ∧
      (rw < s1'.rowRegion.size ∧ role < 16 ∧ s1'.formulaAtRaw (rw * 16 + role) = Builder.spare) := by
    intro Z s1 s2 s1' rw role hI hR h hlt
    have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
    unfold freshSlotTail at h ⊢
    cases hbk : s1.spare.back? with
    | some slot =>
      rw [hbk] at h
      simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      have hmem : (rw, role) ∈ s1.spare.toList := by
        rw [Array.back?_eq_getElem?] at hbk
        exact Array.mem_def.mp (Array.mem_of_getElem? hbk)
      obtain ⟨hrw, hro, hfm⟩ := hI.spareOk (rw, role) hmem
      have hI' : Inv Z { s1 with spare := s1.spare.pop } :=
        { hI with spareOk := fun sl hsl => hI.spareOk sl (by
            rw [Array.toList_pop] at hsl
            exact List.mem_of_mem_dropLast hsl) }
      have hR' : StRel Z { s1 with spare := s1.spare.pop } { s2 with spare := s2.spare.pop } :=
        ⟨by have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
         hR.klen, hR.kval, hR.slen, hR.sval⟩
      refine ⟨⟨_, ⟨rfl, rfl⟩, hI', hR'⟩, hrw, hro, ?_⟩
      unfold St.formulaAtRaw; dsimp only; rw [hw1]
      have hdiv : (rw * 16 + role) / 16 = rw := by omega
      have hmod : (rw * 16 + role) % 16 = role := by omega
      rw [hdiv, hmod]; exact hfm
    | none =>
      rw [hbk] at h
      cases hcu : s1.constUnits with
      | some u =>
        rw [hcu] at h; simp only [bm_run_bind, bm_run_pure] at h ⊢
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hI.constOk u hcu
        exact freshSlotCont_sim hI hR a1 a2 a3 a4 a5 a6 h
      | none =>
        rw [hcu] at h
        have hw2 : 2 ^ s2.logWidth = 16 := by rw [← skel_logWidth hR.skel]; exact hw1
        simp only [Builder.width, bm_run_bind, bm_run_get, bm_run_pure, hw1, hw2] at h ⊢
        cases hr : (Builder.region "const" (Array.replicate 16 Builder.spare)).run s1 with
        | error _ => rw [hr] at h; cases h
        | ok pr =>
          rw [hr] at h; dsimp only at h
          have hlt_r : pr.2.producer.size < NONE := by rw [(freshSlotCont_mono h).1]; exact hlt
          obtain ⟨s2r, hr2, hIr, hRr⟩ := (preserves_region "const" (Array.replicate 16 Builder.spare)).sim hI hR hr hlt_r
          obtain ⟨hltReg, _, hroles⟩ := region_lt hr
          rw [hr2]; dsimp only
          exact freshSlotCont_sim hIr hRr hltReg rfl rfl (Nat.le_refl _) (fun hlt' => absurd hlt' (Nat.lt_irrefl _)) hroles h
  refine ⟨?_, ?_, ?_⟩
  · unfold freshSlot
    refine preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
      (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
    refine preserves_get_bind_at freshSlotTail
      (fun s1 s2 h => by unfold freshSlotTail; rw [skel_spare h, skel_constUnits h])
      (fun h => let m := hTailMono _ h; ⟨Nat.le_of_eq m.1, m.2⟩)
      (fun hI hR h hlt => (hTailSim hI hR h hlt).1)
  · intro s s' a h
    unfold freshSlot at h
    simp only [bm_run_bind, bm_run_modify, bm_run_get] at h
    exact (hTailMono _ h).1.symm
  · intro Z s1 s2 s1' rw role hI hR h hlt
    unfold freshSlot at h ⊢
    simp only [bm_run_bind, bm_run_modify, bm_run_get] at h ⊢
    have hI0 : Inv Z { s1 with constMade := s1.constMade + 1 } := { hI with }
    have hR0 : StRel Z { s1 with constMade := s1.constMade + 1 } { s2 with constMade := s2.constMade + 1 } :=
      ⟨by have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
       hR.klen, hR.kval, hR.slen, hR.sval⟩
    have hsk_tail : freshSlotTail { s2 with constMade := s2.constMade + 1 } = freshSlotTail { s1 with constMade := s1.constMade + 1 } := by
      unfold freshSlotTail; rw [skel_spare hR0.skel, skel_constUnits hR0.skel]
    rw [hsk_tail]
    obtain ⟨⟨s2', h2, hI', hR'⟩, hbounds⟩ := hTailSim hI0 hR0 h hlt
    exact ⟨s2', h2, hI', hR', hbounds⟩

theorem fresh_val_spec {k : K} {s s' : St} {v : Val}
    (h : (Builder.fresh k).run s = .ok (v, s')) :
    v = s.producer.size ∧ s'.producer.size = s.producer.size + 1 := by
  rw [fresh_eq, bm_run_bind] at h
  cases hf : freshSlot.run s with
  | error _ => rw [hf] at h; cases h
  | ok pf =>
    rcases pf with ⟨⟨rw, role⟩, sm⟩
    rw [hf] at h; dsimp only at h
    rw [bm_run_bind] at h
    cases hk : (Builder.setKappa rw role k).run sm with
    | error _ => rw [hk] at h; cases h
    | ok pk =>
      rw [hk] at h; dsimp only at h
      have hsm_sz : sm.producer.size = s.producer.size := freshSlot_spec.2.1 hf
      have hpk_sz : pk.2.producer.size = sm.producer.size := by
        unfold Builder.setKappa at hk
        simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_modify, bm_run_pure] at hk
        by_cases h1 : role < 2 ^ sm.logWidth
        · simp only [h1, ↓reduceIte] at hk
          cases h2 : Builder.isExpr ((sm.regions.getD (sm.rowRegion.getD rw 0) default).roles.getD role .forward)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hk; cases hk
          · simp only [h2, ↓reduceIte] at hk
            cases h3 : (k != 0)
            · simp only [h3, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hk; rcases hk with ⟨_, rfl⟩; rfl
            · simp only [h3, ↓reduceIte, Except.ok.injEq] at hk; rcases hk with ⟨_, rfl⟩; rfl
        · simp only [h1, ↓reduceIte] at hk; cases hk
      unfold Builder.produce Builder.newValue at h
      simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
      by_cases h1 : role < 2 ^ pk.2.logWidth
      · simp only [h1, ↓reduceIte] at h
        cases h2 : Builder.isExpr ((pk.2.regions.getD (pk.2.rowRegion.getD rw 0) default).roles.getD role .forward)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h2, ↓reduceIte] at h
          cases h3 : (pk.2.produced.getD (rw * 2 ^ pk.2.logWidth + role) 0 == NONE)
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [hpk_sz, hsm_sz]
      · simp only [h1, ↓reduceIte] at h; cases h

/-- Combined `setKappa` + `produce` on a spare slot with identical `k`: preserves `(Inv Z, StRel Z)`. -/
private theorem sim_setKappa_produce_same {Z : List ℕ} {s1 s2 s1' : St} {rw role v : ℕ} {k : K}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hrw : rw < s1.rowRegion.size) (hrole : role < 16)
    (hfm : s1.formulaAtRaw (rw * 16 + role) = Builder.spare)
    (h : (Builder.setKappa rw role k >>= fun _ => Builder.produce rw role).run s1 = .ok (v, s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (Builder.setKappa rw role k >>= fun _ => Builder.produce rw role).run s2 = .ok (v, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' := by
  have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
  have hw2 : 2 ^ s2.logWidth = 16 := by rw [← skel_logWidth hR.skel]; exact hw1
  have hfm_eq : (s1.regions.getD (s1.rowRegion.getD rw 0) default).roles.getD role .forward = Builder.spare := by
    unfold St.formulaAtRaw at hfm; rw [hw1] at hfm; dsimp only at hfm
    have hdiv : (rw * 16 + role) / 16 = rw := by omega
    have hmod : (rw * 16 + role) % 16 = role := by omega
    rwa [hdiv, hmod] at hfm
  have hisExpr : Builder.isExpr Builder.spare = true := rfl
  unfold Builder.setKappa Builder.produce Builder.newValue at h ⊢
  simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_get, bm_run_modify, bm_run_pure,
    hw1, hw2, hrole, ↓reduceIte, ← skel_regions hR.skel, ← skel_rowRegion hR.skel, hfm_eq, hisExpr] at h ⊢
  cases hk : (k != 0)
  · rw [hk] at h
    simp only [Bool.false_eq_true, ↓reduceIte, hw1, hw2, hrole, ← skel_regions hR.skel, ← skel_rowRegion hR.skel, hfm_eq, hisExpr,
      ← skel_produced hR.skel] at h ⊢
    cases hpr : (s1.produced.getD (rw * 16 + role) 0 == NONE)
    · rw [hpr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [hpr] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      have hpr_eq : s1.produced.getD (rw * 16 + role) 0 = NONE := by simpa [beq_iff_eq] using hpr
      refine ⟨_, ⟨by rw [skel_producer hR.skel], rfl⟩,
        { hI with pSize := by simp [hI.pSize], zProt := ?_, spareKappaZero := ?_ },
        ⟨by have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
         hR.klen, hR.kval, hR.slen, hR.sval⟩⟩
      · intro q hq; obtain ⟨a, b, c⟩ := hI.zProt q hq
        have hne : q ≠ rw * 16 + role := fun heq => b (heq ▸ hpr_eq)
        exact ⟨a, by dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hne]; exact b, c⟩
      · intro q hq hfq; dsimp only at hq
        by_cases heq : q = rw * 16 + role
        · subst heq; exact hI.spareKappaZero _ hpr_eq hfq
        · rw [array_getD_set!_ne _ _ _ _ _ heq] at hq; exact hI.spareKappaZero q hq hfq
  · rw [hk] at h
    simp only [↓reduceIte, hw1, hw2, hrole, hfm_eq, hisExpr, ← skel_produced hR.skel] at h ⊢
    cases hpr : (s1.produced.getD (rw * 16 + role) 0 == NONE)
    · rw [hpr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rw [hpr] at h; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      have hpr_eq : s1.produced.getD (rw * 16 + role) 0 = NONE := by simpa [beq_iff_eq] using hpr
      have hp_lt_p : rw * 16 + role < s1.produced.size := by have := hI.pSize; omega
      have hp_lt_k1 : rw * 16 + role < s1.kappa.size := by have := hI.kSize; omega
      have hp_lt_k2 : rw * 16 + role < s2.kappa.size := hR.klen ▸ hp_lt_k1
      have hnotZ : rw * 16 + role ∉ Z := fun hmem => (hI.zProt _ hmem).2.1 hpr_eq
      have hlt_v : s1.producer.size < NONE := by simp at hlt; omega
      refine ⟨_, ⟨by rw [skel_producer hR.skel], rfl⟩,
        { hI with kSize := by simp [hI.kSize], pSize := by simp [hI.pSize], zProt := ?_, spareKappaZero := ?_ },
        ⟨by have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
         by simp [hR.klen], ?_, hR.slen, hR.sval⟩⟩
      · intro q hq; obtain ⟨a, b, c⟩ := hI.zProt q hq
        have hne : q ≠ rw * 16 + role := fun heq => b (heq ▸ hpr_eq)
        exact ⟨by simp; exact a, by dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hne]; exact b, c⟩
      · intro q hq hfq; dsimp only at hq ⊢
        by_cases heq : q = rw * 16 + role
        · subst heq; rw [array_getD_set!_eq _ _ _ _ hp_lt_p] at hq; omega
        · rw [array_getD_set!_ne _ _ _ _ _ heq] at hq ⊢; exact hI.spareKappaZero q hq hfq
      · intro q; dsimp only
        by_cases heq : q = rw * 16 + role
        · subst heq
          have hnotZ' : Z.contains (rw * 16 + role) = false :=
            Bool.eq_false_iff.mpr fun hc => hnotZ (List.contains_iff_mem.mp hc)
          simp only [hnotZ', Bool.false_eq_true, ↓reduceIte]
          rw [array_getD_set!_eq _ _ _ _ hp_lt_k1, array_getD_set!_eq _ _ _ _ hp_lt_k2]
        · rw [array_getD_set!_ne _ _ _ _ _ heq, array_getD_set!_ne _ _ _ _ _ heq]; exact hR.kval q

theorem preserves_fresh (k : K) : Preserves (Builder.fresh k) := by
  rw [fresh_eq]
  have hfs := freshSlot_spec.1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun {Z s1 s2 s1' a} hI hR h hlt => ?_⟩
  · rw [bm_run_bind] at h; cases h1 : freshSlot.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h2 : (Builder.setKappa p.1.1 p.1.2 k).run p.2 with
      | error _ => rw [h2] at h; cases h
      | ok p2 => rw [h2] at h; dsimp only at h; exact Nat.le_trans (hfs.mono h1) (Nat.le_trans ((preserves_setKappa_not_mem _ _ _).1 h2).1 ((preserves_produce _ _).mono h))
  · rw [bm_run_bind] at h; cases h1 : freshSlot.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h2 : (Builder.setKappa p.1.1 p.1.2 k).run p.2 with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only at h; intro v hv
        have hs2 := (preserves_setKappa_not_mem _ _ _).1 h2
        rw [(preserves_produce _ _).prodStable h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (hfs.mono h1)) hs2.1),
          hs2.2.1 v (Nat.lt_of_lt_of_le hv (hfs.mono h1)), hfs.prodStable h1 v hv]
  · rw [bm_run_bind] at h; cases h1 : freshSlot.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h2 : (Builder.setKappa p.1.1 p.1.2 k).run p.2 with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only at h; intro q hq
        have hs2 := (preserves_setKappa_not_mem _ _ _).1 h2
        have hq1 := hfs.cellStable h1 q hq
        have hq2 := hs2.2.2.1 q (hq1 ▸ hq)
        rw [(preserves_produce _ _).cellStable h q (hq2 ▸ hq1 ▸ hq), hq2, hq1]
  · rw [bm_run_bind] at h; cases h1 : freshSlot.run _ with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h2 : (Builder.setKappa p.1.1 p.1.2 k).run p.2 with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only at h
        obtain ⟨a1, b1⟩ := hfs.spongeStable h1
        obtain ⟨a2, b2⟩ := ((preserves_setKappa_not_mem _ _ _).1 h2).2.2.2
        obtain ⟨a3, b3⟩ := (preserves_produce _ _).spongeStable h
        exact ⟨Nat.le_trans a1 (Nat.le_trans a2 a3), fun i hi => by
          rw [b3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi a1) a2), b2 i (Nat.lt_of_lt_of_le hi a1), b1 i hi]⟩
  · rw [bm_run_bind] at h ⊢; cases h1 : freshSlot.run s1 with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rcases p with ⟨⟨rw, role⟩, sm⟩
      rw [h1] at h; dsimp only at h
      have hlt1 : sm.producer.size < NONE := by
        rw [bm_run_bind] at h; cases h2 : (Builder.setKappa rw role k).run sm with
        | error _ => rw [h2] at h; cases h
        | ok p2 => rw [h2] at h; dsimp only at h; exact Nat.lt_of_le_of_lt (Nat.le_trans ((preserves_setKappa_not_mem _ _ _).1 h2).1 ((preserves_produce _ _).mono h)) hlt
      obtain ⟨s2m, hm2, hIm, hRm, hrw, hrole, hfm⟩ := freshSlot_spec.2.2 hI hR h1 hlt1
      obtain ⟨s2', hp2, hI', hR'⟩ := sim_setKappa_produce_same hIm hRm hrw hrole hfm h hlt
      exact ⟨s2', by rw [hm2]; exact hp2, hI', hR'⟩

/-- `fresh 1` in run 1 vs `fresh 0` in run 2: adds the newly produced raw position `p` to `Z`. -/
theorem sim_fresh_one_zero {Z : List ℕ} {s1 s2 s1' : St} {v : Val}
    (hI : Inv Z s1) (hR : StRel Z s1 s2)
    (h1 : (Builder.fresh 1).run s1 = .ok (v, s1')) (hlt : s1'.producer.size < NONE) :
    ∃ s2' p, (Builder.fresh 0).run s2 = .ok (v, s2') ∧
      v = s1.producer.size ∧ s1'.producer.size = s1.producer.size + 1 ∧
      s1'.producer.getD v NONE = p ∧ p < s1'.kappa.size ∧
      Inv (p :: Z) s1' ∧ StRel (p :: Z) s1' s2' := by
  have hvsz := fresh_val_spec h1
  rw [fresh_eq] at h1 ⊢
  rw [bm_run_bind] at h1 ⊢
  cases hf : freshSlot.run s1 with
  | error _ => rw [hf] at h1; cases h1
  | ok pf =>
    rcases pf with ⟨⟨rw, role⟩, sm⟩
    rw [hf] at h1; dsimp only at h1
    have hltm : sm.producer.size < NONE := by
      rw [bm_run_bind] at h1; cases hk : (Builder.setKappa rw role 1).run sm with
      | error _ => rw [hk] at h1; cases h1
      | ok pk => rw [hk] at h1; dsimp only at h1; exact Nat.lt_of_le_of_lt (Nat.le_trans ((preserves_setKappa_not_mem _ _ _).1 hk).1 ((preserves_produce _ _).mono h1)) hlt
    obtain ⟨s2m, hf2, hIm, hRm, hrw, hrole, hfm⟩ := freshSlot_spec.2.2 hI hR hf hltm
    rw [hf2]; dsimp only
    have hw1 : 2 ^ sm.logWidth = 16 := by rw [hIm.logW]; decide
    have hw2 : 2 ^ s2m.logWidth = 16 := by rw [← skel_logWidth hRm.skel]; exact hw1
    have hfm_eq : (sm.regions.getD (sm.rowRegion.getD rw 0) default).roles.getD role .forward = Builder.spare := by
      unfold St.formulaAtRaw at hfm; rw [hw1] at hfm; dsimp only at hfm
      have hdiv : (rw * 16 + role) / 16 = rw := by omega
      have hmod : (rw * 16 + role) % 16 = role := by omega
      rwa [hdiv, hmod] at hfm
    have hisExpr : Builder.isExpr Builder.spare = true := rfl
    have h0zero : ((0 : K) != 0) = false := by simp
    unfold Builder.setKappa Builder.produce Builder.newValue at h1 ⊢
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_get, bm_run_modify, bm_run_pure,
      hw1, hw2, hrole, ↓reduceIte, ← skel_regions hRm.skel, ← skel_rowRegion hRm.skel, hfm_eq, hisExpr,
      h0zero, Bool.false_eq_true, ← skel_produced hRm.skel] at h1 ⊢
    let p := rw * 16 + role
    have hp_lt_p : p < sm.produced.size := by have := hIm.pSize; omega
    have hp_lt_k1 : p < sm.kappa.size := by have := hIm.kSize; omega
    cases hk1 : ((1 : K) != 0)
    · rw [hk1] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, hw1, hrole, hfm_eq, hisExpr] at h1
      cases hpr : (sm.produced.getD p 0 == NONE)
      · rw [hpr] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases h1
      · rw [hpr] at h1; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩
        have hpr_eq : sm.produced.getD p 0 = NONE := by simpa [beq_iff_eq] using hpr
        have hlt_v : sm.producer.size < NONE := by simp at hlt; omega
        have hsp0 : sm.kappa.getD p 0 = 0 := hIm.spareKappaZero p hpr_eq hfm
        refine ⟨_, p, ⟨by rw [skel_producer hRm.skel], rfl⟩, hvsz.1, hvsz.2,
          by simp [p], hp_lt_k1, ?_, ?_⟩
        · refine { hIm with pSize := by simp [hIm.pSize], zProt := ?_, spareKappaZero := ?_ }
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact ⟨hp_lt_k1, by dsimp only; rw [array_getD_set!_eq _ _ _ _ hp_lt_p]; omega, hfm⟩
            · obtain ⟨a, b, c⟩ := hIm.zProt q hq
              have hne : q ≠ p := fun heq => b (heq ▸ hpr_eq)
              exact ⟨a, by dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hne]; exact b, c⟩
          · intro q hq hfq; dsimp only at hq
            by_cases heq : q = p
            · subst heq; exact hsp0
            · rw [array_getD_set!_ne _ _ _ _ _ heq] at hq; exact hIm.spareKappaZero q hq hfq
        · refine ⟨by have hs := hRm.skel; cases sm; cases s2m; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
            hRm.klen, ?_, hRm.slen, hRm.sval⟩
          intro q; dsimp only
          by_cases heq : q = p
          · subst heq; simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
            have hkv := hRm.kval p
            rw [hkv]; split
            · rfl
            · simpa [Array.getD, hp_lt_k1] using hsp0
          · have hne : (q == p) = false := beq_false_of_ne heq
            simp only [List.contains_cons, hne, Bool.false_or]
            exact hRm.kval q
    · rw [hk1] at h1
      simp only [↓reduceIte, hw1, hrole, hfm_eq, hisExpr] at h1
      cases hpr : (sm.produced.getD p 0 == NONE)
      · rw [hpr] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases h1
      · rw [hpr] at h1; simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩
        have hpr_eq : sm.produced.getD p 0 = NONE := by simpa [beq_iff_eq] using hpr
        have hlt_v : sm.producer.size < NONE := by simp at hlt; omega
        have hsp0 : sm.kappa.getD p 0 = 0 := hIm.spareKappaZero p hpr_eq hfm
        refine ⟨_, p, ⟨by rw [skel_producer hRm.skel], rfl⟩, hvsz.1, hvsz.2,
          by simp [p], by simp [hp_lt_k1], ?_, ?_⟩
        · refine { hIm with kSize := by simp [hIm.kSize], pSize := by simp [hIm.pSize], zProt := ?_, spareKappaZero := ?_ }
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact ⟨by simp [hp_lt_k1], by dsimp only; rw [array_getD_set!_eq _ _ _ _ hp_lt_p]; omega, hfm⟩
            · obtain ⟨a, b, c⟩ := hIm.zProt q hq
              have hne : q ≠ p := fun heq => b (heq ▸ hpr_eq)
              exact ⟨by simp [a], by dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hne]; exact b, c⟩
          · intro q hq hfq; dsimp only at hq ⊢
            by_cases heq : q = p
            · subst heq; rw [array_getD_set!_eq _ _ _ _ hp_lt_p] at hq; omega
            · rw [array_getD_set!_ne _ _ _ _ _ heq] at hq ⊢; exact hIm.spareKappaZero q hq hfq
        · refine ⟨by have hs := hRm.skel; cases sm; cases s2m; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs],
            by simp [hRm.klen], ?_, hRm.slen, hRm.sval⟩
          intro q; dsimp only
          by_cases heq : q = p
          · subst heq; simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
            have hkv := hRm.kval p
            rw [hkv]; split
            · rfl
            · simpa [Array.getD, hp_lt_k1] using hsp0
          · have hne : (q == p) = false := beq_false_of_ne heq
            simp only [List.contains_cons, hne, Bool.false_or]
            rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hRm.kval q

/-! ## Simple unit templates: `xor`, `poolPush`, `poolPop`, `bitAndCopy`, `copy`, `pack`, `arith`, `portOf` -/

theorem preserves_xor (a b : Val) : Preserves (Builder.xor a b) := by
  unfold Builder.xor
  exact preserves_unitsStep St.xorUnits (fun u s => { s with xorUnits := u })
    (fun row base => do Builder.place row base a; Builder.place row (base + 1) b; Builder.produce row base)
    (fun _ _ h => skel_xorUnits h) (fun _ _ hI => hI.xorOk)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ hI hreg => { hI with xorOk := hreg })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun row base => preserves_bind (preserves_place row base a) fun _ =>
      preserves_bind (preserves_place row (base + 1) b) fun _ => preserves_produce row base)

/-- Exact postcondition of `Builder.xor a b`: records `producer[v]` and the adjacent `cell[producer[v] + 1] = b`. -/
theorem xor_spec {a b : Val} {s s' : St} {v : Val}
    (hlog : s.logWidth = 4)
    (h : (Builder.xor a b).run s = .ok (v, s')) :
    v = s.producer.size ∧ s'.producer.size = s.producer.size + 1 ∧
    s'.producer.getD v NONE % 16 + 1 < 16 ∧
    (s'.producer.getD v NONE + 1 < s'.cell.size → s'.cell.getD (s'.producer.getD v NONE + 1) NONE = b) := by
  unfold Builder.xor at h
  simp only [bm_run_bind, bm_run_get] at h
  cases hn : s.xorUnits.next.run s with
  | error _ => rw [hn] at h; cases h
  | ok pn =>
    rcases pn with ⟨⟨u, rw, base⟩, sm⟩
    rw [hn] at h; dsimp only at h
    simp only [bm_run_modify] at h
    have hsm : sm.logWidth = 4 ∧ sm.producer.size = s.producer.size := by
      unfold Units.next at hn
      cases heq : (s.xorUnits.used == s.xorUnits.perRow)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, rfl⟩; exact ⟨hlog, rfl⟩
      · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
        cases hr : (Builder.row s.xorUnits.region).run s with
        | error _ => simp [hr] at hn
        | ok pr =>
          simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
          simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; exact ⟨hlog, rfl⟩
    set sm' : St := { sm with xorUnits := u }
    have hw : 2 ^ sm'.logWidth = 16 := by change 2 ^ sm.logWidth = 16; rw [hsm.1]; decide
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
                    refine ⟨hsm.2, by simp [sm', hsm.2], ?_, ?_⟩
                    · rw [array_getD_push_eq]; omega
                    · intro hltc
                      rw [array_getD_push_eq] at hltc ⊢
                      have hadd : rw * 16 + base + 1 = rw * 16 + (base + 1) := by omega
                      rw [hadd] at hltc ⊢
                      exact array_getD_set!_eq _ _ _ _ (by simpa using hltc)
          · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h; cases h

theorem preserves_poolPush (u : ℕ × ℕ) : Preserves (Builder.poolPush u) :=
  preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ => rfl) (fun _ => rfl)

theorem preserves_poolPop : Preserves Builder.poolPop := by
  unfold Builder.poolPop
  refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_poolHead h, skel_pool h]) fun s => ?_
  by_cases h : s.poolHead < s.pool.size
  · simp only [h, ↓reduceIte]
    refine preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
      (fun _ => rfl) (fun _ => rfl)) fun _ => preserves_pure _
  · simp only [h, ↓reduceIte]; exact preserves_pure none

theorem preserves_bitAndCopy : Preserves Builder.bitAndCopy := by
  unfold Builder.bitAndCopy
  exact preserves_unitsStep St.bitUnits (fun u s => { s with bitUnits := u })
    (fun r role => do let v ← Builder.produce r role; Builder.place r role v; let c ← Builder.produce r (role + 1); pure (v, c))
    (fun _ _ h => skel_bitUnits h) (fun _ _ hI => hI.bitOk)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ hI hreg => { hI with bitOk := hreg })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r role => preserves_bind (preserves_produce r role) fun v =>
      preserves_bind (preserves_place r role v) fun _ =>
        preserves_bind (preserves_produce r (role + 1)) fun c => preserves_pure (v, c))

theorem preserves_copy (v : Val) : Preserves (Builder.copy v) := by
  unfold Builder.copy
  exact preserves_unitsStep St.copyUnits (fun u s => { s with copyUnits := u })
    (fun r base => do Builder.place r (base + 1) v; Builder.produce r base)
    (fun _ _ h => skel_copyUnits h) (fun _ _ hI => hI.copyOk)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ hI hreg => { hI with copyOk := hreg })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r base => preserves_bind (preserves_place r (base + 1) v) fun _ => preserves_produce r base)

private theorem preserves_unitsStep' {α : Type} (proj : St → Units) (upd : Units → St → St)
    (k : ℕ → ℕ → BM α)
    (hproj_sk : ∀ s1 s2, s1.skel = s2.skel → proj s1 = proj s2)
    (hproj_reg : ∀ Z s, Inv Z s → (proj s).region < s.regions.size)
    (hupd_mono : ∀ u s, s.producer.size ≤ (upd u s).producer.size)
    (hupd_prod : ∀ u s v, v < s.producer.size → (upd u s).producer.getD v NONE = s.producer.getD v NONE)
    (hupd_cell : ∀ u s p, s.cell.getD p NONE ≠ NONE → (upd u s).cell.getD p NONE = s.cell.getD p NONE)
    (hupd_inv : ∀ Z u s, Inv Z s → u.region < s.regions.size → Inv Z (upd u s))
    (hupd_sk : ∀ u s1 s2, s1.skel = s2.skel → (upd u s1).skel = (upd u s2).skel)
    (hupd_kap : ∀ u s, (upd u s).kappa = s.kappa)
    (hupd_sp : ∀ u s, (upd u s).sponges = s.sponges)
    (hk : ∀ rw base, Preserves (k rw base)) :
    Preserves (get >>= fun s => (proj s).next >>= fun x => modify (upd x.1) >>= fun _ => k x.2.1 x.2.2) :=
  preserves_unitsStep proj upd k hproj_sk hproj_reg hupd_mono hupd_prod hupd_cell hupd_inv hupd_sk hupd_kap hupd_sp hk

private theorem preserves_packTopStep {α : Type} (k : ℕ → ℕ → BM α)
    (hk : ∀ r base, Preserves (k r base)) :
    Preserves (do let (u, r, base) ← (← get).packTop.next; modify fun s => { s with packTop := u }; k r base) :=
  preserves_unitsStep St.packTop (fun u s => { s with packTop := u }) k
    (fun _ _ h => skel_packTop h) (fun _ _ hI => hI.packTopOk)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ hI hreg => { hI with packTopOk := hreg })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl) hk

private theorem preserves_packNextStep {α : Type} (k : ℕ → ℕ → BM α)
    (hk : ∀ r base, Preserves (k r base)) :
    Preserves (do let (u, r, base) ← (← get).packNext.next; modify fun s => { s with packNext := u }; k r base) :=
  preserves_unitsStep St.packNext (fun u s => { s with packNext := u }) k
    (fun _ _ h => skel_packNext h) (fun _ _ hI => hI.packNextOk)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ hI hreg => { hI with packNextOk := hreg })
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl) hk

private theorem preserves_pack_zero_branch {α : Type} (c : Bool) (jp : Unit → BM α)
    (hjp : ∀ u, Preserves (jp u)) :
    Preserves (if c then (do let z ← Builder.fresh 0; let r ← modify fun s => { s with packZero := some z }; jp r) else jp ()) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hjp ()
  · simp only [↓reduceIte]
    exact preserves_bind (preserves_fresh 0) fun z =>
      preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ => rfl) (fun _ => rfl)) hjp

private theorem preserves_pack_slot_branch {α : Type} (acc : Option Val) (isTop : Bool)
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
      exact preserves_packNextStep
        (fun r base => do let z ← Builder.fresh 0; Builder.place r (base + 15) z; let x ← pure (r, base, base + 15, some z); jp x)
        (fun r base => preserves_bind (preserves_fresh 0) fun z =>
          preserves_bind (preserves_place r (base + 15) z) fun _ =>
            preserves_bind (preserves_pure _) hjp)
    · simp only [↓reduceIte]
      exact preserves_packTopStep
        (fun r base => do let x ← pure (r, base, base + Builder.TOP, none); jp x)
        (fun r base => preserves_bind (preserves_pure _) hjp)
  | some prev =>
    exact preserves_packNextStep
      (fun r base => do Builder.place r (base + 15) prev; let x ← pure (r, base, base + 15, some prev); jp x)
      (fun r base => preserves_bind (preserves_place r (base + 15) prev) fun _ =>
        preserves_bind (preserves_pure _) hjp)

theorem preserves_pack (bits : List (ℕ × Val)) : Preserves (Builder.pack bits) := by
  unfold Builder.pack
  refine preserves_bind (preserves_need _ _) fun _ => ?_
  refine preserves_bind (preserves_forIn_list bits _ _ fun _ _ _ =>
    preserves_bind (preserves_need _ _) fun _ => preserves_pure _) fun at_ => ?_
  refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_packZero h]) fun s => ?_
  refine preserves_pack_zero_branch _ _ fun _ => ?_
  refine preserves_bind (preserves_forIn_range _ _ _ fun t' st => ?_) fun p => ?_
  · refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_packZero h]) fun s => ?_
    refine preserves_bind (preserves_forIn_range _ _ _ fun i cells => ?_) fun cells => ?_
    · cases (at_.getD _ none).orElse (fun _ => s.packZero) with
      | some v => exact preserves_pure _
      | none => exact preserves_throw _
    · refine preserves_pack_slot_branch st.1 _ _ fun ⟨r, base, accRole, accIn⟩ => ?_
      refine preserves_bind (preserves_forIn_range _ _ _ fun i _ =>
        preserves_bind (preserves_place r (base + i) (cells.getD i 0)) fun _ => preserves_pure _) fun _ =>
      preserves_bind (preserves_produce r accRole) fun out => preserves_pure _
  · cases p.1 with
    | none => exact preserves_throw _
    | some out =>
      exact preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
        (fun _ => rfl) (fun _ => rfl)) fun _ => preserves_pure out

theorem preserves_arith (op : Op) (a b : Array Val) (endA : Bool) : Preserves (Builder.arith op a b endA) := by
  unfold Builder.arith
  refine preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
  have hBody : ∀ (k slots : ℕ) (b' : Array Val),
      Preserves (do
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
    preserves_unitsStep
      (fun s => if endA then s.ended.getD k default else s.forwarded.getD k default)
      (fun u s => if endA then { s with ended := s.ended.set! k u } else { s with forwarded := s.forwarded.set! k u })
      (fun r base => do
        for l in [0:3] do
          Builder.place r (base + l) (a.getD l 0)
          Builder.place r (base + 3 + l) (b'.getD l 0)
        let mut out : Array Val := #[]
        for l in [0:3] do out := out.push (← Builder.produce r (base + slots + l))
        pure out)
      (fun _ _ h => by simp only [skel_ended h, skel_forwarded h])
      (fun _ s hI => by
        cases endA
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hk : k < s.forwarded.size
          · exact hI.fwdOk k hk
          · simp only [Array.getD, hk, ↓reduceDIte]; exact hI.zeroReg
        · simp only [↓reduceIte]
          by_cases hk : k < s.ended.size
          · exact hI.endedOk k hk
          · simp only [Array.getD, hk, ↓reduceDIte]; exact hI.zeroReg)
      (fun _ _ => by cases endA <;> exact Nat.le_refl _)
      (fun _ _ _ _ => by cases endA <;> rfl)
      (fun _ _ _ _ => by cases endA <;> rfl)
      (fun _ u s hI hreg => by
        cases endA
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine { hI with fwdOk := fun i hi => ?_ }
          simp only [Array.size_set!] at hi
          by_cases heq : i = k
          · subst heq; rw [array_getD_set!_eq _ _ _ _ hi]; exact hreg
          · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.fwdOk i hi
        · simp only [↓reduceIte]
          refine { hI with endedOk := fun i hi => ?_ }
          simp only [Array.size_set!] at hi
          by_cases heq : i = k
          · subst heq; rw [array_getD_set!_eq _ _ _ _ hi]; exact hreg
          · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.endedOk i hi)
      (fun _ s1 s2 h => by
        cases endA <;> (cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]))
      (fun _ _ => by cases endA <;> rfl)
      (fun _ _ => by cases endA <;> rfl)
      (fun r base =>
        preserves_bind (preserves_forIn_range _ _ _ fun l _ =>
          preserves_bind (preserves_place r (base + l) (a.getD l 0)) fun _ =>
            preserves_bind (preserves_place r (base + 3 + l) (b'.getD l 0)) fun _ => preserves_pure _) fun _ =>
          preserves_bind (preserves_forIn_range _ _ _ fun l out =>
            preserves_bind (preserves_produce r (base + slots + l)) fun v => preserves_pure _) fun out =>
            preserves_pure out)
  cases op <;> cases endA <;> exact hBody _ _ _

theorem preserves_portOf (limbs : Array Val) (source : Source) : Preserves (Builder.portOf limbs source) := by
  unfold Builder.portOf
  refine preserves_bind (preserves_need _ _) fun _ => ?_
  refine preserves_bind preserves_width fun w => ?_
  let k := limbs.size - 3
  exact preserves_unitsStep (fun s => s.portUnits.getD k default)
    (fun u s => { s with portUnits := s.portUnits.set! k u })
    (fun r _ => do
      for l in [0:limbs.size] do Builder.place r l (limbs.getD l 0)
      Builder.port r (w - 1) source)
    (fun _ _ h => by rw [skel_portUnits h])
    (fun _ s hI => by
      by_cases hk : k < s.portUnits.size
      · exact hI.portOk k hk
      · simp only [Array.getD, hk, ↓reduceDIte]; exact hI.zeroReg)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ u s hI hreg => by
      refine { hI with portOk := fun i hi => ?_ }
      simp only [Array.size_set!] at hi
      by_cases heq : i = k
      · subst heq; rw [array_getD_set!_eq _ _ _ _ hi]; exact hreg
      · rw [array_getD_set!_ne _ _ _ _ _ heq]; exact hI.portOk i hi)
    (fun _ s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r _ => preserves_bind (preserves_forIn_range _ _ _ fun l _ =>
      preserves_bind (preserves_place r l (limbs.getD l 0)) fun _ => preserves_pure _) fun _ =>
        preserves_port r (w - 1) source)

end IvSim

end RecCircuit