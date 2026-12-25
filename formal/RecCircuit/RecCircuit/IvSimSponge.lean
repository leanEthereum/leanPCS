-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimKeccak

/-!
# Postcondition for non-seed sponges (`keccak256Lanes_post_spec`)
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

/-- Postcondition for non-seed sponges created after `hi ≤ s.producer.size`: every `.one` constant
absorbed in block 0 or XORed in block `b > 0` has value `≥ hi` (and is stable through the end of the sponge). -/
theorem keccak256Lanes_post_spec {message : Array Bit} {lanes hi : ℕ} {s s' : St} {out : Array Val}
    (hlog : s.logWidth = 4) (hhi : hi ≤ s.producer.size)
    (h : (Builder.keccak256Lanes message lanes).run s = .ok (out, s')) (hlt : s'.producer.size < NONE) :
    s'.sponges.size = s.sponges.size + 1 ∧
    (∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
    (∀ i < s.keccaks.size, s'.keccaks.getD i default = s.keccaks.getD i default) ∧
    let sp := s'.sponges.getD s.sponges.size default
    let blocks := message.size / 1088 + 1
    sp.message = message ∧ sp.perms.size = blocks ∧
    (∀ i < 1600, (if i < 1088 then Ctx.padBitOf message i else .zero) = .one →
      hi ≤ ((s'.keccaks.getD (sp.perms.getD 0 0) default).a.getD 0 #[]).getD i NONE) ∧
    (∀ b, 0 < b → b < blocks → ∀ i < 1088, Ctx.padBitOf message (b * 1088 + i) = .one →
      let x := ((s'.keccaks.getD (sp.perms.getD b 0) default).a.getD 0 #[]).getD i NONE
      x < s'.producer.size ∧ s'.producer.getD x NONE % 16 + 1 < 16 ∧
      s'.producer.getD x NONE + 1 < s'.cell.size ∧
      hi ≤ s'.cell.getD (s'.producer.getD x NONE + 1) NONE) := by
  have hLogXor : ∀ {a b : Val} {sa sb : St} {v : Val}, sa.logWidth = 4 → (Builder.xor a b).run sa = .ok (v, sb) → sb.logWidth = 4 :=
    fun hl h1 => (xor_cell_inBounds hl h1).1
  have hBlockGtLoop : ∀ (b : ℕ) (state : Array Val) (rem k : ℕ) (acc : Array Bit) {sa sb : St} {inp : Array Bit},
      0 < b → k + rem = 1088 → acc.size = 1600 → sa.logWidth = 4 → hi ≤ sa.producer.size → sb.producer.size < NONE →
      (∀ i < k, Ctx.padBitOf message (b * 1088 + i) = .one →
        ∃ x, acc.getD i .zero = .v x ∧ x < sa.producer.size ∧ sa.producer.getD x NONE % 16 + 1 < 16 ∧
          sa.cell.getD (sa.producer.getD x NONE + 1) NONE ≠ NONE ∧
          hi ≤ sa.cell.getD (sa.producer.getD x NONE + 1) NONE) →
      (forIn (m := BM) (List.range' k rem 1) acc fun i input =>
        match (if b * Builder.RATE_BITS + i < message.size then message.getD (b * Builder.RATE_BITS + i) .zero
          else if b * Builder.RATE_BITS + i == message.size ||
              b * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
          else Bit.zero) with
        | .v v => do let x ← Builder.xor (state.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
        | .zero => do let x ← pure (state.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
        | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (state.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))).run sa = .ok (inp, sb) →
      sb.logWidth = 4 ∧ sa.producer.size ≤ sb.producer.size ∧
      (∀ v < sa.producer.size, sb.producer.getD v NONE = sa.producer.getD v NONE) ∧
      (∀ p, sa.cell.getD p NONE ≠ NONE → sb.cell.getD p NONE = sa.cell.getD p NONE) ∧
      sb.sponges = sa.sponges ∧ sb.keccaks = sa.keccaks ∧ inp.size = 1600 ∧
      (∀ i < 1088, Ctx.padBitOf message (b * 1088 + i) = .one →
        ∃ x, inp.getD i .zero = .v x ∧ x < sb.producer.size ∧ sb.producer.getD x NONE % 16 + 1 < 16 ∧
          sb.cell.getD (sb.producer.getD x NONE + 1) NONE ≠ NONE ∧
          hi ≤ sb.cell.getD (sb.producer.getD x NONE + 1) NONE) := by
    intro b state rem; induction rem with
    | zero =>
      intro k acc sa sb inp _ hk hsz hlog' _ _ hprev h1
      have hkeq : k = 1088 := by omega
      subst hkeq
      simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨hlog', Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hsz, hprev⟩
    | succ rem ih =>
      intro k acc sa sb inp hbpos hk hsz hlog' hhi' hlt' hprev h1
      rw [List.range'_succ, List.forIn_cons, bm_run_bind] at h1
      set bit := if b * Builder.RATE_BITS + k < message.size then message.getD (b * Builder.RATE_BITS + k) .zero
        else if b * Builder.RATE_BITS + k == message.size ||
            b * Builder.RATE_BITS + k == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
        else Bit.zero
      have hbitEq : bit = Ctx.padBitOf message (b * 1088 + k) := rfl
      have hStepComb : ∀ {xv : Val} {sm : St},
          (match bit with
            | .v v => Builder.xor (state.getD k 0) v
            | .zero => (pure (state.getD k 0) : BM Val)
            | .one => do let one ← Builder.fresh 1; Builder.xor (state.getD k 0) one).run sa = .ok (xv, sm) →
          (forIn (m := BM) (List.range' (k + 1) rem 1) (acc.set! k (.v xv)) fun i input =>
            match (if b * Builder.RATE_BITS + i < message.size then message.getD (b * Builder.RATE_BITS + i) .zero
              else if b * Builder.RATE_BITS + i == message.size ||
                  b * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
              else Bit.zero) with
            | .v v => do let x ← Builder.xor (state.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
            | .zero => do let x ← pure (state.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
            | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (state.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))).run sm = .ok (inp, sb) →
          sb.logWidth = 4 ∧ sa.producer.size ≤ sb.producer.size ∧
          (∀ v < sa.producer.size, sb.producer.getD v NONE = sa.producer.getD v NONE) ∧
          (∀ p, sa.cell.getD p NONE ≠ NONE → sb.cell.getD p NONE = sa.cell.getD p NONE) ∧
          sb.sponges = sa.sponges ∧ sb.keccaks = sa.keccaks ∧ inp.size = 1600 ∧
          (∀ i < 1088, Ctx.padBitOf message (b * 1088 + i) = .one →
            ∃ x, inp.getD i .zero = .v x ∧ x < sb.producer.size ∧ sb.producer.getD x NONE % 16 + 1 < 16 ∧
              sb.cell.getD (sb.producer.getD x NONE + 1) NONE ≠ NONE ∧
              hi ≤ sb.cell.getD (sb.producer.getD x NONE + 1) NONE) := by
        intro xv sm hx h1'
        have hStep : sm.logWidth = 4 ∧ sa.producer.size ≤ sm.producer.size ∧
            (∀ v < sa.producer.size, sm.producer.getD v NONE = sa.producer.getD v NONE) ∧
            (∀ p, sa.cell.getD p NONE ≠ NONE → sm.cell.getD p NONE = sa.cell.getD p NONE) ∧
            sm.sponges = sa.sponges ∧ sm.keccaks = sa.keccaks ∧
            (bit = .one → xv < sm.producer.size ∧ sm.producer.getD xv NONE % 16 + 1 < 16 ∧
              sm.producer.getD xv NONE + 1 < sm.cell.size ∧
              sm.cell.getD (sm.producer.getD xv NONE + 1) NONE < sm.producer.size ∧
              hi ≤ sm.cell.getD (sm.producer.getD xv NONE + 1) NONE) := by
          have hXorSpKe : ∀ {u v : Val} {sc sd : St} {r : Val}, (Builder.xor u v).run sc = .ok (r, sd) → sd.sponges = sc.sponges ∧ sd.keccaks = sc.keccaks := by
            intro u v sc sd r hx'
            have hrm : RowMono sc sd := by
              unfold Builder.xor at hx'; rw [bm_run_bind, bm_run_get] at hx'; dsimp only at hx'; rw [bm_run_bind] at hx'
              cases hn : sc.xorUnits.next.run sc with | error _ => rw [hn] at hx'; cases hx' | ok pn =>
                rw [hn] at hx'; dsimp only at hx'; rw [bm_run_bind, bm_run_modify] at hx'; dsimp only at hx'; rw [bm_run_bind] at hx'
                cases hp1 : (Builder.place _ _ _).run _ with | error _ => rw [hp1] at hx'; cases hx' | ok pp1 =>
                  rw [hp1] at hx'; dsimp only at hx'; rw [bm_run_bind] at hx'
                  cases hp2 : (Builder.place _ _ _).run _ with | error _ => rw [hp2] at hx'; cases hx' | ok pp2 =>
                    rw [hp2] at hx'; dsimp only at hx'
                    have hm0 : RowMono pn.2 { pn.2 with xorUnits := pn.1.1 } := rowMono_refl _
                    exact rowMono_trans (rowMono_unitsNext hn) (rowMono_trans hm0 (rowMono_trans (rowMono_place hp1) (rowMono_trans (rowMono_place hp2) (rowMono_produce hx'))))
            exact ⟨hrm.2.2.2.2.2.2, hrm.2.2.2.2.1⟩
          cases hbt : bit with
          | v v =>
            rw [hbt] at hx; have hp := preserves_xor (state.getD k 0) v; have hsk := hXorSpKe hx
            exact ⟨hLogXor hlog' hx, hp.mono hx, hp.prodStable hx, hp.cellStable hx, hsk.1, hsk.2, fun h' => by cases h'⟩
          | zero =>
            rw [hbt] at hx; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨_, rfl⟩
            exact ⟨hlog', Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun h' => by cases h'⟩
          | one =>
            rw [hbt] at hx; rw [bm_run_bind] at hx
            cases hf : (Builder.fresh 1).run sa with
            | error _ => rw [hf] at hx; cases hx
            | ok pf =>
              rw [hf] at hx; dsimp only at hx
              have hpf := preserves_fresh 1; have hpx := preserves_xor (state.getD k 0) pf.1
              have hlogf := (rowMono_fresh hf).2.2.2.2.2.1.trans hlog'
              have hlogx := hLogXor hlogf hx
              have hrf := rowMono_fresh hf
              have hskx := hXorSpKe hx
              obtain ⟨hv_f, hsz_f⟩ := fresh_val_spec hf
              obtain ⟨hv_x, hsz_x, hmod_x, hcell_x⟩ := xor_spec hlogf hx
              have hcb_x := (xor_cell_inBounds hlogf hx).2
              refine ⟨hlogx, Nat.le_trans (hpf.mono hf) (hpx.mono hx),
                fun v hv => by rw [hpx.prodStable hx v (Nat.lt_of_lt_of_le hv (hpf.mono hf)), hpf.prodStable hf v hv],
                fun p hp => by have c1 := hpf.cellStable hf p hp; rw [hpx.cellStable hx p (c1 ▸ hp), c1],
                hskx.1.trans hrf.2.2.2.2.2.2, hskx.2.trans hrf.2.2.2.2.1, fun _ => ?_⟩
              refine ⟨by rw [hv_x, hsz_x]; exact Nat.lt_succ_self _, hmod_x, hcb_x,
                by rw [hcell_x hcb_x, hv_f, hsz_x, hsz_f]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _),
                by rw [hcell_x hcb_x, hv_f]; exact hhi'⟩
        obtain ⟨hlog1, hmo1, hpr1, hce1, hsp1, hke1, hone1⟩ := hStep
        have hprev' : ∀ i < k + 1, Ctx.padBitOf message (b * 1088 + i) = .one →
            ∃ x, (acc.set! k (.v xv)).getD i .zero = .v x ∧ x < sm.producer.size ∧
              sm.producer.getD x NONE % 16 + 1 < 16 ∧
              sm.cell.getD (sm.producer.getD x NONE + 1) NONE ≠ NONE ∧
              hi ≤ sm.cell.getD (sm.producer.getD x NONE + 1) NONE := by
          intro i hilt h1bit
          by_cases heq : i = k
          · rcases heq with rfl
            rw [array_getD_set!_eq _ _ _ _ (by omega)]
            obtain ⟨a1, a2, a3, a4, a5⟩ := hone1 (hbitEq.trans h1bit)
            have hmo_rest : sm.producer.size ≤ sb.producer.size := by
              have hp_rest : Preserves (forIn (m := BM) (List.range' (i + 1) rem 1) (acc.set! i (.v xv)) fun j input =>
                match (if b * Builder.RATE_BITS + j < message.size then message.getD (b * Builder.RATE_BITS + j) .zero
                  else if b * Builder.RATE_BITS + j == message.size ||
                      b * Builder.RATE_BITS + j == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
                  else Bit.zero) with
                | .v v => do let x ← Builder.xor (state.getD j 0) v; pure (ForInStep.yield (input.set! j (.v x)))
                | .zero => do let x ← pure (state.getD j 0); pure (ForInStep.yield (input.set! j (.v x)))
                | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (state.getD j 0) v; pure (ForInStep.yield (input.set! j (.v x)))) :=
                preserves_forIn_list _ _ _ fun j _ inp' => by
                  cases (if b * Builder.RATE_BITS + j < message.size then message.getD (b * Builder.RATE_BITS + j) .zero
                    else if b * Builder.RATE_BITS + j == message.size ||
                        b * Builder.RATE_BITS + j == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
                    else Bit.zero) with
                  | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
                  | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
                  | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _
              exact hp_rest.mono h1'
            exact ⟨xv, rfl, a1, a2, by omega, a5⟩
          · rw [array_getD_set!_ne _ _ _ _ _ heq]
            obtain ⟨x, hx1, hx2, hx3, hx4, hx5⟩ := hprev i (by omega) h1bit
            have hpeq := hpr1 x hx2
            have hceq := hce1 _ hx4
            exact ⟨x, hx1, Nat.lt_of_lt_of_le hx2 hmo1, by rwa [hpeq], by rw [hpeq, hceq]; exact hx4, by rw [hpeq, hceq]; exact hx5⟩
        obtain ⟨hlog2, hmo2, hpr2, hce2, hsp2, hke2, hsz2, hfin2⟩ :=
          ih (k + 1) (acc.set! k (.v xv)) hbpos (by omega) (by simp [hsz]) hlog1 (Nat.le_trans hhi' hmo1) hlt' hprev' h1'
        exact ⟨hlog2, Nat.le_trans hmo1 hmo2,
          fun v hv => by rw [hpr2 v (Nat.lt_of_lt_of_le hv hmo1), hpr1 v hv],
          fun p hp => by have c1 := hce1 p hp; rw [hce2 p (c1 ▸ hp), c1],
          hsp2.trans hsp1, hke2.trans hke1, hsz2, hfin2⟩
      cases hbt : bit with
      | v v =>
        rw [hbt] at h1; dsimp only at h1; rw [bm_run_bind] at h1
        cases hx : (Builder.xor (state.getD k 0) v).run sa with
        | error _ => rw [hx] at h1; cases h1
        | ok px => rw [hx] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1; exact hStepComb (by rw [hbt]; exact hx) h1
      | zero =>
        rw [hbt] at h1; dsimp only at h1; rw [bm_run_bind, bm_run_pure] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1
        exact hStepComb (xv := state.getD k 0) (sm := sa) (by rw [hbt]; rfl) h1
      | one =>
        rw [hbt] at h1; dsimp only at h1; rw [bm_run_bind] at h1
        cases hf : (Builder.fresh 1).run sa with
        | error _ => rw [hf] at h1; cases h1
        | ok pf =>
          rw [hf] at h1; dsimp only at h1; rw [bm_run_bind] at h1
          cases hx : (Builder.xor (state.getD k 0) pf.1).run pf.2 with
          | error _ => rw [hx] at h1; cases h1
          | ok px =>
            rw [hx] at h1; dsimp only at h1; rw [bm_run_pure] at h1; dsimp only at h1
            exact hStepComb (by rw [hbt, bm_run_bind, hf]; exact hx) h1
  -- Unfold `keccak256Lanes` and induct over `[0:blocks]` using its exact body!
  unfold Builder.keccak256Lanes at h
  rw [StateT.run_bind, bm_run_need] at h
  cases hln : (decide (4 ≤ lanes) && decide (lanes ≤ 17))
  · simp only [hln, Bool.false_eq_true, ↓reduceIte, except_bind_error] at h; cases h
  · simp only [hln, ↓reduceIte, except_bind_ok] at h; rw [StateT.run_bind, bm_run_need] at h
    cases hmod : (message.size % 8 == 0)
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte, except_bind_error] at h; cases h
    · simp only [hmod, ↓reduceIte, except_bind_ok] at h; rw [StateT.run_bind] at h
      set blocks := message.size / Builder.RATE_BITS + 1
      cases hbl : (forIn (m := BM) [0:blocks] ((#[] : Array Val), (#[] : Array ℕ), (#[] : Array (Array Bit))) _).run s with
      | error _ => rw [hbl, except_bind_error] at h; cases h
      | ok pbl =>
        rcases pbl with ⟨⟨state, perms, inputs⟩, sbl⟩
        rw [hbl, except_bind_ok] at h; dsimp only at h; rw [StateT.run_bind, bm_run_need] at h
        cases hne : (!(state.extract 0 (64 * lanes)).contains NONE)
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, except_bind_error] at h; cases h
        · simp only [hne, ↓reduceIte, except_bind_ok] at h
          simp only [StateT.run_bind, bm_run_modify, except_bind_ok, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          let postBlock : ℕ → Array Val × Array ℕ × Array (Array Bit) → Array Bit → BM (ForInStep (Array Val × Array ℕ × Array (Array Bit))) :=
            fun block st input => do
              let sCur ← get
              let state ← Builder.permute input (if block + 1 == blocks then lanes else 25)
              modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == blocks then lanes else 25) + 4) / 5) }
              pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push input))
          let blockBody : ℕ → Array Val × Array ℕ × Array (Array Bit) → BM (ForInStep (Array Val × Array ℕ × Array (Array Bit))) :=
            fun block st =>
              (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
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
                  | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))) >>=
              fun input =>
                if block > 0 then
                  (forIn (m := BM) [Builder.RATE_BITS:1600] input fun i input =>
                    pure (ForInStep.yield (input.set! i (.v (st.1.getD i 0))))) >>= postBlock block st
                else postBlock block st input
          have hbl_eq : (forIn (m := BM) [0:blocks] ((#[] : Array Val), (#[] : Array ℕ), (#[] : Array (Array Bit))) blockBody).run s =
              .ok ((state, perms, inputs), sbl) := by
            have hfun : blockBody = (fun block (__s : Array Val × Array ℕ × Array (Array Bit)) =>
                (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i __s_1 =>
                  if (block == 0) = true then
                    pure (ForInStep.yield (__s_1.set! i
                      (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
                       else if block * Builder.RATE_BITS + i == message.size ||
                           block * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                       else Bit.zero)))
                  else
                    match (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
                       else if block * Builder.RATE_BITS + i == message.size ||
                           block * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                       else Bit.zero) with
                      | .v v => do let x ← Builder.xor (__s.1.getD i 0) v; pure (ForInStep.yield (__s_1.set! i (.v x)))
                      | .zero => do let x ← pure (__s.1.getD i 0); pure (ForInStep.yield (__s_1.set! i (.v x)))
                      | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (__s.1.getD i 0) v; pure (ForInStep.yield (__s_1.set! i (.v x)))) >>=
                fun __s_1 =>
                  if block > 0 then do
                    let __s_2 ← forIn (m := BM) [Builder.RATE_BITS:1600] __s_1 fun i __s_2 =>
                      pure (ForInStep.yield (__s_2.set! i (.v (__s.1.getD i 0))))
                    let __do_lift ← get
                    let state ← Builder.permute __s_2 (if block + 1 == blocks then lanes else 25)
                    modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == blocks then lanes else 25) + 4) / 5) }
                    pure (ForInStep.yield (state, __s.2.1.push __do_lift.keccaks.size, __s.2.2.push __s_2))
                  else do
                    let __do_lift ← get
                    let state ← Builder.permute __s_1 (if block + 1 == blocks then lanes else 25)
                    modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - ((if block + 1 == blocks then lanes else 25) + 4) / 5) }
                    pure (ForInStep.yield (state, __s.2.1.push __do_lift.keccaks.size, __s.2.2.push __s_1))) := by
              funext block ⟨st1, st21, st22⟩
              dsimp only [blockBody, postBlock]
            rw [hfun]; exact hbl
          have hPostPres : ∀ block st inp', Preserves (postBlock block st inp') := fun block st inp' =>
            preserves_get_bind _ (fun s1 s2 h => by rw [skel_keccaks h]) fun _ =>
              preserves_bind (preserves_permute inp' _) fun _ =>
                preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h])
                  (fun _ => rfl) (fun _ => rfl)) fun _ => preserves_pure _
          have hBodyPres : ∀ block st, Preserves (blockBody block st) := fun block st =>
            preserves_bind (preserves_forIn_range _ _ _ fun i inp => by
              by_cases hb0' : (block == 0) = true
              · simp only [hb0', ↓reduceIte]; exact preserves_pure _
              · simp only [hb0']
                cases (if block * Builder.RATE_BITS + i < message.size then message.getD (block * Builder.RATE_BITS + i) .zero
                  else if block * Builder.RATE_BITS + i == message.size ||
                      block * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                  else Bit.zero) with
                | v v => exact preserves_bind (preserves_xor _ v) fun _ => preserves_pure _
                | zero => exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
                | one => exact preserves_bind (preserves_fresh 1) fun one => preserves_bind (preserves_xor _ one) fun _ => preserves_pure _)
            fun inp => by
              by_cases hgt : block > 0
              · simp only [hgt, ↓reduceIte]
                exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_pure _) (hPostPres block st)
              · simp only [hgt, ↓reduceIte]; exact hPostPres block st inp
          have hBlocks : ∀ (rem k : ℕ) (st0 : Array Val × Array ℕ × Array (Array Bit)) {sa sb : St} {res : Array Val × Array ℕ × Array (Array Bit)},
              k + rem = blocks → st0.2.1.size = k → sa.logWidth = 4 → hi ≤ sa.producer.size → sb.producer.size < NONE →
              (∀ b < k, st0.2.1.getD b 0 < sa.keccaks.size) →
              (0 < k → ∀ i < 1600, (if i < 1088 then Ctx.padBitOf message i else .zero) = .one →
                hi ≤ ((sa.keccaks.getD (st0.2.1.getD 0 0) default).a.getD 0 #[]).getD i NONE) →
              (∀ b, 0 < b → b < k → ∀ i < 1088, Ctx.padBitOf message (b * 1088 + i) = .one →
                let x := ((sa.keccaks.getD (st0.2.1.getD b 0) default).a.getD 0 #[]).getD i NONE
                x < sa.producer.size ∧ sa.producer.getD x NONE % 16 + 1 < 16 ∧
                sa.cell.getD (sa.producer.getD x NONE + 1) NONE ≠ NONE ∧
                hi ≤ sa.cell.getD (sa.producer.getD x NONE + 1) NONE) →
              (forIn (m := BM) (List.range' k rem 1) st0 blockBody).run sa = .ok (res, sb) →
              sb.sponges = sa.sponges ∧ sa.keccaks.size ≤ sb.keccaks.size ∧
              (∀ i < sa.keccaks.size, sb.keccaks.getD i default = sa.keccaks.getD i default) ∧
              res.2.1.size = blocks ∧
              (∀ i < 1600, (if i < 1088 then Ctx.padBitOf message i else .zero) = .one →
                hi ≤ ((sb.keccaks.getD (res.2.1.getD 0 0) default).a.getD 0 #[]).getD i NONE) ∧
              (∀ b, 0 < b → b < blocks → ∀ i < 1088, Ctx.padBitOf message (b * 1088 + i) = .one →
                let x := ((sb.keccaks.getD (res.2.1.getD b 0) default).a.getD 0 #[]).getD i NONE
                x < sb.producer.size ∧ sb.producer.getD x NONE % 16 + 1 < 16 ∧
                sb.cell.getD (sb.producer.getD x NONE + 1) NONE ≠ NONE ∧
                hi ≤ sb.cell.getD (sb.producer.getD x NONE + 1) NONE) := by
            intro rem; induction rem with
            | zero =>
              intro k st0 sa sb res hk hpsz _ _ _ _ hb0 hbg h1
              have hkeq : k = blocks := by omega
              subst hkeq
              simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              have hpos : 0 < blocks := Nat.succ_pos _
              exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, hpsz, hb0 hpos, hbg⟩
            | succ rem ih =>
              intro k st0 sa sb res hk hpsz hlog' hhi' hlt' hplt hb0 hbg h1
              rw [List.range'_succ, List.forIn_cons, StateT.run_bind] at h1
              have hRestMono : ∀ (st_next : Array Val × Array ℕ × Array (Array Bit)) {sc : St},
                  (forIn (m := BM) (List.range' (k + 1) rem 1) st_next blockBody).run sc = .ok (res, sb) → sc.producer.size ≤ sb.producer.size :=
                fun st_next _ hr' => (preserves_forIn_list _ st_next blockBody fun b _ st => hBodyPres b st).mono hr'
              cases k with
              | zero =>
                obtain ⟨inp0, hinp0_run, hinp0_sz, hinp0_get⟩ := block0_loop_pure message sa
                have hinp0_eq : (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) fun i input =>
                    if (0 == 0) = true then
                      pure (ForInStep.yield (input.set! i
                        (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
                         else if 0 * Builder.RATE_BITS + i == message.size ||
                             0 * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                         else Bit.zero)))
                    else
                      match (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
                         else if 0 * Builder.RATE_BITS + i == message.size ||
                             0 * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                         else Bit.zero) with
                      | .v v => do let x ← Builder.xor (st0.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
                      | .zero => do let x ← pure (st0.1.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
                      | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st0.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))).run sa = .ok (inp0, sa) := by
                  have hfun : (fun i (input : Array Bit) =>
                      if (0 == 0) = true then
                        pure (ForInStep.yield (input.set! i
                          (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
                           else if 0 * Builder.RATE_BITS + i == message.size ||
                               0 * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                           else Bit.zero)))
                      else
                        match (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
                           else if 0 * Builder.RATE_BITS + i == message.size ||
                               0 * Builder.RATE_BITS + i == blocks * Builder.RATE_BITS - 1 then Bit.one
                           else Bit.zero) with
                        | .v v => do let x ← Builder.xor (st0.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))
                        | .zero => do let x ← pure (st0.1.getD i 0); pure (ForInStep.yield (input.set! i (.v x)))
                        | .one => do let v ← Builder.fresh 1; let x ← Builder.xor (st0.1.getD i 0) v; pure (ForInStep.yield (input.set! i (.v x)))) =
                      (fun i (input : Array Bit) =>
                        pure (ForInStep.yield (input.set! i
                          (if 0 * Builder.RATE_BITS + i < message.size then message.getD (0 * Builder.RATE_BITS + i) .zero
                           else if 0 * Builder.RATE_BITS + i == message.size ||
                               0 * Builder.RATE_BITS + i == (message.size / Builder.RATE_BITS + 1) * Builder.RATE_BITS - 1 then Bit.one
                           else Bit.zero)))) := by
                    funext i input; rfl
                  rw [hfun]; exact hinp0_run
                dsimp only [blockBody] at h1
                rw [StateT.run_bind, hinp0_eq, except_bind_ok] at h1; dsimp only [postBlock] at h1
                simp only [Nat.not_lt_zero, ↓reduceIte, StateT.run_bind, bm_run_get, except_bind_ok] at h1
                cases hp : (Builder.permute inp0 (if 0 + 1 == blocks then lanes else 25)).run sa with
                | error _ => rw [hp, except_bind_error, except_bind_error] at h1; cases h1
                | ok pp =>
                  rw [hp, except_bind_ok] at h1; simp only [bm_run_modify, except_bind_ok, bm_run_pure] at h1
                  obtain ⟨hksz_p, hkkeep_p, hlog_p, hsp_p, _, ha0_p⟩ := (permute_spec inp0 _).2 hp
                  have hmo_p := (preserves_permute inp0 _).mono hp
                  set sa1 : St := { pp.2 with permutations := pp.2.permutations + 1, planesUnmade := pp.2.planesUnmade + (5 - ((if 0 + 1 == blocks then lanes else 25) + 4) / 5) }
                  obtain ⟨hsp2, hkle2, hkkeep2, hpsz2, hb02, hbg2⟩ :=
                    ih 1 (pp.1, st0.2.1.push sa.keccaks.size, st0.2.2.push inp0) (sa := sa1) (by omega) (by simp [hpsz])
                      (hlog_p.trans hlog') (Nat.le_trans hhi' hmo_p) hlt'
                      (fun b hb => by
                        have hb0' : b = 0 := by omega
                        subst hb0'; rw [← hpsz, array_getD_push_eq]; dsimp only [sa1]; omega)
                      (fun _ i hi1 hone => by
                        have h0 : (st0.2.1.push sa.keccaks.size).getD 0 0 = sa.keccaks.size := by
                          rw [← hpsz]; exact array_getD_push_eq _ _ _
                        rw [h0]; dsimp only [sa1]
                        have hget := ha0_p i (by omega)
                        rw [hinp0_get i hi1, hone] at hget
                        exact Nat.le_trans hhi' hget.1)
                      (fun b hb1 hb2 => by omega) h1
                  refine ⟨hsp2.trans hsp_p, Nat.le_trans (by dsimp only [sa1]; omega) hkle2,
                    fun i hi => by rw [hkkeep2 i (by dsimp only [sa1]; omega)]; exact hkkeep_p i hi,
                    hpsz2, hb02, hbg2⟩
              | succ k' =>
                set b := k' + 1
                have hbpos : 0 < b := Nat.succ_pos k'
                have hbne0 : (b == 0) = false := by simp [b]
                dsimp only [blockBody, postBlock] at h1
                rw [StateT.run_bind] at h1
                cases hrate : (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) _).run sa with
                | error _ => rw [hrate, except_bind_error, except_bind_error] at h1; cases h1
                | ok prate =>
                  rw [hrate, except_bind_ok] at h1
                  have hrange1088 : List.range' ([0:Builder.RATE_BITS] : Std.Legacy.Range).start ([0:Builder.RATE_BITS] : Std.Legacy.Range).size ([0:Builder.RATE_BITS] : Std.Legacy.Range).step = List.range' 0 1088 1 := by
                    apply congrArg (fun n => List.range' 0 n 1); decide
                  obtain ⟨inp_f, hcap_run, hcap_sz, hcap_keep⟩ := cap_loop_pure (fun _ => #[]) (fun _ => #[]) st0.1 prate.1 prate.2 (by
                    have hrate' := hrate
                    simp only [hbne0, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', hrange1088] at hrate'
                    have hcap_pre : ∀ (a : Array Bit) (sc : St),
                        Preserves (forIn (m := BM) [Builder.RATE_BITS:1600] a fun i input => pure (ForInStep.yield (input.set! i (.v (st0.1.getD i 0))))) :=
                      fun a _ => preserves_forIn_range _ _ _ fun _ _ => preserves_pure _
                    have hlt_prate : prate.2.producer.size < NONE := by
                      simp only [hbpos, ↓reduceIte] at h1
                      rw [StateT.run_bind] at h1
                      cases hcp : (forIn (m := BM) [Builder.RATE_BITS:1600] prate.1 _).run prate.2 with
                      | error _ => rw [hcp, except_bind_error, except_bind_error] at h1; cases h1
                      | ok pcp =>
                        rw [hcp, except_bind_ok] at h1
                        rw [StateT.run_bind, bm_run_get, except_bind_ok] at h1; dsimp only at h1; rw [StateT.run_bind] at h1
                        cases hp : (Builder.permute pcp.1 _).run pcp.2 with
                        | error _ => rw [hp, except_bind_error, except_bind_error] at h1; cases h1
                        | ok pp =>
                          rw [hp, except_bind_ok] at h1
                          rw [StateT.run_bind, bm_run_modify, except_bind_ok] at h1; rw [bm_run_pure, except_bind_ok] at h1; dsimp only at h1
                          have hrm := hRestMono (pp.1, st0.2.1.push pcp.2.keccaks.size, st0.2.2.push pcp.1)
                            (sc := { pp.2 with permutations := pp.2.permutations + 1, planesUnmade := pp.2.planesUnmade + (5 - ((if b + 1 == blocks then lanes else 25) + 4) / 5) }) h1
                          exact Nat.lt_of_le_of_lt (Nat.le_trans ((hcap_pre prate.1 prate.2).mono hcp) (Nat.le_trans ((preserves_permute _ _).mono hp) hrm)) hlt'
                    exact (hBlockGtLoop b st0.1 1088 0 (Array.replicate 1600 .zero) hbpos rfl (by simp) hlog' hhi' hlt_prate (fun i hi' => by omega) hrate').2.2.2.2.2.2.1)
                  simp only [hbpos, ↓reduceIte] at h1
                  rw [StateT.run_bind, hcap_run, except_bind_ok] at h1
                  rw [StateT.run_bind, bm_run_get, except_bind_ok] at h1; dsimp only at h1; rw [StateT.run_bind] at h1
                  cases hp : (Builder.permute inp_f (if b + 1 == blocks then lanes else 25)).run prate.2 with
                  | error _ => rw [hp, except_bind_error, except_bind_error] at h1; cases h1
                  | ok pp =>
                    rw [hp, except_bind_ok] at h1
                    rw [StateT.run_bind, bm_run_modify, except_bind_ok] at h1; rw [bm_run_pure, except_bind_ok] at h1; dsimp only at h1
                    set sa1 : St := { pp.2 with permutations := pp.2.permutations + 1, planesUnmade := pp.2.planesUnmade + (5 - ((if b + 1 == blocks then lanes else 25) + 4) / 5) }
                    have hlt_prate : prate.2.producer.size < NONE :=
                      Nat.lt_of_le_of_lt (Nat.le_trans ((preserves_permute _ _).mono hp) (hRestMono _ (sc := sa1) h1)) hlt'
                    have hrate' := hrate
                    simp only [hbne0, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', hrange1088] at hrate'
                    obtain ⟨hlog_r, hmo_r, hpr_r, hce_r, hsp_r, hke_r, _, hone_r⟩ :=
                      hBlockGtLoop b st0.1 1088 0 (Array.replicate 1600 .zero) hbpos rfl (by simp) hlog' hhi' hlt_prate (fun i hi' => by omega) hrate'
                    obtain ⟨hksz_p, hkkeep_p, hlog_p, hsp_p, _, ha0_p⟩ := (permute_spec inp_f _).2 hp
                    have hmo_p := (preserves_permute inp_f _).mono hp
                    have hpr_p := (preserves_permute inp_f _).prodStable hp
                    have hce_p := (preserves_permute inp_f _).cellStable hp
                    have hkesz_r : prate.2.keccaks.size = sa.keccaks.size := congrArg Array.size hke_r
                    obtain ⟨hsp2, hkle2, hkkeep2, hpsz2, hb02, hbg2⟩ :=
                      ih (b + 1) (pp.1, st0.2.1.push prate.2.keccaks.size, st0.2.2.push inp_f) (sa := sa1) (by omega) (by simp [hpsz])
                        (hlog_p.trans hlog_r) (Nat.le_trans hhi' (Nat.le_trans hmo_r hmo_p)) hlt'
                        (fun b' hb' => by
                          by_cases heq : b' = b
                          · subst heq; rw [← hpsz, array_getD_push_eq]; dsimp only [sa1]; omega
                          · rw [array_getD_push_lt _ _ _ _ (by omega)]
                            have hlt0 := hplt b' (by omega); dsimp only [sa1]; omega)
                        (fun _ i hi1 hone => by
                          rw [array_getD_push_lt _ _ _ _ (by omega)]
                          dsimp only [sa1]
                          have hlt0 := hplt 0 hbpos
                          rw [hkkeep_p _ (by omega), hke_r]
                          exact hb0 hbpos i hi1 hone)
                        (fun b' hb1 hb2 i hi1 hone => by
                          by_cases heq : b' = b
                          · subst heq
                            rw [← hpsz, array_getD_push_eq]; dsimp only [sa1]
                            obtain ⟨x, hx_eq, hx_lt, hx_mod, hx_ne, hx_hi⟩ := hone_r i hi1 hone
                            have ha0_eq := ha0_p i (by omega)
                            rw [hcap_keep i hi1, hx_eq] at ha0_eq
                            dsimp only at ha0_eq
                            rw [ha0_eq]
                            have hpeq := hpr_p x hx_lt
                            have hceq := hce_p _ hx_ne
                            exact ⟨Nat.lt_of_lt_of_le hx_lt hmo_p, by rwa [hpeq], by rw [hpeq, hceq]; exact hx_ne, by rw [hpeq, hceq]; exact hx_hi⟩
                          · rw [array_getD_push_lt _ _ _ _ (by omega)]; dsimp only [sa1]
                            have hlt0 := hplt b' (by omega)
                            rw [hkkeep_p _ (by omega), hke_r]
                            obtain ⟨a1, a2, a3, a4⟩ := hbg b' hb1 (by omega) i hi1 hone
                            have hpeq1 := hpr_r _ a1
                            have hceq1 := hce_r _ a3
                            have a1' := Nat.lt_of_lt_of_le a1 hmo_r
                            have hpeq2 := hpr_p _ a1'
                            have hceq2 := hce_p (prate.2.producer.getD (((sa.keccaks.getD (st0.2.1.getD b' 0) default).a.getD 0 #[]).getD i NONE) NONE + 1)
                              (by rw [hpeq1, hceq1]; exact a3)
                            rw [hpeq1] at hceq2
                            exact ⟨Nat.lt_of_lt_of_le a1' hmo_p, by rwa [hpeq2, hpeq1], by rw [hpeq2, hpeq1, hceq2, hceq1]; exact a3, by rw [hpeq2, hpeq1, hceq2, hceq1]; exact a4⟩)
                        h1
                    refine ⟨hsp2.trans (hsp_p.trans hsp_r), Nat.le_trans (by dsimp only [sa1]; rw [hksz_p, hke_r]; omega) hkle2,
                      fun i hi => by rw [hkkeep2 i (by dsimp only [sa1]; rw [hksz_p, hke_r]; omega)]; dsimp only [sa1]; rw [hkkeep_p i (by omega), hke_r],
                      hpsz2, hb02, hbg2⟩
          -- Apply `hBlocks` at `k = 0`!
          have hrangeB : List.range' ([0:blocks] : Std.Legacy.Range).start ([0:blocks] : Std.Legacy.Range).size ([0:blocks] : Std.Legacy.Range).step = List.range' 0 blocks 1 := by
            simp [Std.Legacy.Range.size]
          have hbl' := hbl_eq; rw [Std.Legacy.Range.forIn_eq_forIn_range', hrangeB] at hbl'
          have hrem : 0 + blocks = blocks := Nat.zero_add blocks
          obtain ⟨hsp_bl, hk_le, hk_keep, hpsz, hb0_bl, hbg_bl⟩ :=
            hBlocks blocks 0 (#[], #[], #[]) (sb := sbl) hrem rfl hlog hhi hlt (fun _ h' => by omega) (fun h' => by omega) (fun _ _ h' => by omega) hbl'
          refine ⟨by simp [hsp_bl], fun i hi => by rw [hsp_bl]; exact array_getD_push_lt _ _ _ _ hi, hk_keep, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [hsp_bl, array_getD_push_eq]
          · dsimp only; rw [hsp_bl, array_getD_push_eq]; exact hpsz
          · intro i hi1 hone; dsimp only; rw [hsp_bl, array_getD_push_eq]; exact hb0_bl i hi1 hone
          · intro b hb1 hb2 i hi1 hone
            dsimp only; rw [hsp_bl, array_getD_push_eq]
            obtain ⟨a1, a2, a3, a4⟩ := hbg_bl b hb1 hb2 i hi1 hone
            have hlt_c : sbl.producer.getD (((sbl.keccaks.getD (perms.getD b 0) default).a.getD 0 #[]).getD i NONE) NONE + 1 < sbl.cell.size := by
              by_contra hge
              rw [Array.getD] at a3; simp only [hge, ↓reduceDIte] at a3; exact a3 rfl
            exact ⟨a1, a2, hlt_c, a4⟩

end IvSim

end RecCircuit
