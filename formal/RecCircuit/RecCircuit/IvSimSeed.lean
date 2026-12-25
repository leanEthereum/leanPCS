-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimKeccak

/-!
# Relational IV simulation of the seed sponge (`keccak256` on `NAME ++ iv ++ publicCopy`)
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

private theorem NAME_length_eq : NAME.length = 16 := by decide +kernel

private theorem forIn_range_congr {β : Type} (r : Std.Legacy.Range) (init : β) (f g : ℕ → β → BM (ForInStep β))
    (h : ∀ i b, f i b = g i b) : forIn r init f = forIn r init g := by
  congr 1; funext i b; exact h i b

/-- Abstract one-block 640-bit `keccak256` simulation. -/
private theorem sim_keccak256_oneblock {msg1 msg2 : Array Bit} {iv : List UInt8}
    {s1 s2 s1' : St} {out : Array Val}
    (hsz1 : msg1.size = 640) (hsz2 : msg2.size = 640)
    (hpreM : ∀ i < 128, msg1.getD i .zero = msg2.getD i .zero ∧ ∀ v, msg1.getD i .zero ≠ .v v)
    (hivM : ∀ j < 256, msg1.getD (128 + j) .zero = .one ∧
      msg2.getD (128 + j) .zero = if (iv.getD (j / 8) 0).toNat.testBit (j % 8) then .one else .zero)
    (hsufM : ∀ i, 384 ≤ i → i < 640 → msg1.getD i .zero = msg2.getD i .zero)
    (hI : Inv [] s1) (hR : StRel [] s1 s2) (hsp0 : s1.sponges.size = 0)
    (h1 : (Builder.keccak256 msg1).run s1 = .ok (out, s1'))
    (hlt : s1'.producer.size < NONE) :
    let a0 := (s1'.keccaks.getD s1.keccaks.size default).a.getD 0 #[]
    let lo := s1.producer.size + 128
    let hi := s1.producer.size + 384
    let Z := ((List.range 256).filter fun j => !(iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
      fun j => s1'.producer.getD (a0.getD (128 + j) NONE) NONE
    ∃ s2', (Builder.keccak256 msg2).run s2 = .ok (out, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧
      s1'.sponges.size = 1 ∧
      (s1'.sponges.getD 0 default).message = msg1 ∧
      (s1'.sponges.getD 0 default).perms.getD 0 0 = s1.keccaks.size ∧
      (∀ i < 128, a0.getD i NONE < lo) ∧
      (∀ j < 256, a0.getD (128 + j) NONE = lo + j) ∧
      (∀ i, 640 ≤ i → i < 1600 → hi ≤ a0.getD i NONE) ∧
      hi ≤ s1'.producer.size := by
  unfold Builder.keccak256 Builder.keccak256Lanes at h1
  simp only [hsz1, Builder.RATE_BITS] at h1
  have hneed1 : (decide (4 ≤ 4) && decide (4 ≤ 17)) = true := by decide
  have hneed2 : (640 % 8 == 0) = true := by decide
  rw [bm_run_bind, bm_run_need] at h1
  simp only [hneed1, ↓reduceIte] at h1
  rw [bm_run_bind, bm_run_need] at h1
  simp only [hneed2, ↓reduceIte] at h1
  rw [StateT.run_bind] at h1
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  have hrange1 : List.range' ([0:640 / 1088 + 1] : Std.Legacy.Range).start ([0:640 / 1088 + 1] : Std.Legacy.Range).size ([0:640 / 1088 + 1] : Std.Legacy.Range).step = [0] := by decide
  rw [hrange1] at h1
  simp only [List.forIn_cons, List.forIn_nil] at h1
  rw [StateT.run_bind, StateT.run_bind] at h1
  obtain ⟨inp1, hinp1_run, hinp1_sz, hinp1_get⟩ := block0_loop_pure msg1 s1
  obtain ⟨inp2, hinp2_run, hinp2_sz, hinp2_get⟩ := block0_loop_pure msg2 s2
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  simp only [Builder.RATE_BITS, hsz1] at hinp1_run
  simp only [Builder.RATE_BITS, hsz2] at hinp2_run
  rw [forIn_range_congr [0:1088] (Array.replicate 1600 Bit.zero) _ _ (fun i input => (rfl : _ = pure (ForInStep.yield (input.set! i
    (if 0 * 1088 + i < 640 then msg1.getD (0 * 1088 + i) .zero
     else if 0 * 1088 + i == 640 || 0 * 1088 + i == (640 / 1088 + 1) * 1088 - 1 then Bit.one else Bit.zero)))))] at h1
  rw [hinp1_run, except_bind_ok] at h1
  dsimp only at h1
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
      have hpre : ∀ i < 128, inp1.getD i .zero = inp2.getD i .zero ∧ ∀ v, inp1.getD i .zero ≠ .v v := by
        intro i hi
        rw [hinp1_get i (by omega), hinp2_get i (by omega)]
        simp only [show i < 1088 by omega, ↓reduceIte, Ctx.padBitOf, hsz1, hsz2, show i < 640 by omega]
        exact hpreM i hi
      have hiv : ∀ j < 256, inp1.getD (128 + j) .zero = .one ∧
          inp2.getD (128 + j) .zero = if (iv.getD (j / 8) 0).toNat.testBit (j % 8) then .one else .zero := by
        intro j hj
        rw [hinp1_get (128 + j) (by omega), hinp2_get (128 + j) (by omega)]
        simp only [show 128 + j < 1088 by omega, ↓reduceIte, Ctx.padBitOf, hsz1, hsz2, show 128 + j < 640 by omega]
        exact hivM j hj
      have hsuf : ∀ i, 384 ≤ i → i < 1600 → inp1.getD i .zero = inp2.getD i .zero := by
        intro i hge hlt'
        rw [hinp1_get i hlt', hinp2_get i hlt']
        by_cases h1088 : i < 1088
        · simp only [h1088, ↓reduceIte, Ctx.padBitOf, hsz1, hsz2]
          by_cases h640 : i < 640
          · simp only [h640, ↓reduceIte]; exact hsufM i hge h640
          · simp only [h640, ↓reduceIte]
        · simp only [h1088, ↓reduceIte]
      have hpad : ∀ i, 640 ≤ i → i < 1600 → ∀ v, inp1.getD i .zero ≠ .v v := by
        intro i hge hlt' v
        rw [hinp1_get i hlt']
        by_cases h1088 : i < 1088
        · simp only [h1088, ↓reduceIte, Ctx.padBitOf, hsz1, show ¬ (i < 640) by omega]
          split <;> exact Bit.noConfusion
        · simp only [h1088, ↓reduceIte]; exact Bit.noConfusion
      obtain ⟨s2p, hp2, hIp, hRp, hksz, hlt128, heq256, hge640, hhi_le⟩ :=
        sim_permute_seed hinp1_sz hinp2_sz hpre hiv hsuf hpad hI hR hp hlt
      have hsp_pp : pp2.sponges = s1.sponges := ((permute_spec inp1 4).2 hp).2.2.2.1
      have hsp2_0 : s2p.sponges.size = 0 := by rw [← hRp.slen, hsp_pp]; exact hsp0
      have hpp0 : pp2.sponges.size = 0 := by rw [hRp.slen]; exact hsp2_0
      let sp2 : SpongeT := ⟨msg2, #[].push s2.keccaks.size, #[].push inp2, (pp1.extract 0 (64 * 4)).extract 0 256, 4, pp1.extract 0 (64 * 4)⟩
      let s2' : St := { s2p with permutations := s2p.permutations + 1, planesUnmade := s2p.planesUnmade + (5 - (4 + 4) / 5), sponges := s2p.sponges.push sp2 }
      have hrun2 : (Builder.keccak256 msg2).run s2 = .ok (pp1.extract 0 (64 * 4), s2') := by
        unfold Builder.keccak256 Builder.keccak256Lanes
        simp only [hsz2, Builder.RATE_BITS]
        rw [bm_run_bind, bm_run_need]; simp only [hneed1, ↓reduceIte]
        rw [bm_run_bind, bm_run_need]; simp only [hneed2, ↓reduceIte]
        rw [StateT.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrange1]
        simp only [List.forIn_cons, List.forIn_nil]
        rw [StateT.run_bind, StateT.run_bind]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [forIn_range_congr [0:1088] (Array.replicate 1600 Bit.zero) _ _ (fun i input => (rfl : _ = pure (ForInStep.yield (input.set! i
          (if 0 * 1088 + i < 640 then msg2.getD (0 * 1088 + i) .zero
           else if 0 * 1088 + i == 640 || 0 * 1088 + i == (640 / 1088 + 1) * 1088 - 1 then Bit.one else Bit.zero)))))]
        rw [hinp2_run, except_bind_ok]; dsimp only
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [StateT.run_bind, bm_run_get, except_bind_ok]; dsimp only
        rw [StateT.run_bind, hp2, except_bind_ok]; dsimp only
        rw [StateT.run_bind, bm_run_modify, except_bind_ok]; dsimp only
        rw [bm_run_pure, except_bind_ok]; dsimp only
        rw [bm_run_pure, except_bind_ok]; dsimp only
        rw [StateT.run_bind, bm_run_need]; simp only [hne, ↓reduceIte, except_bind_ok]
        rw [StateT.run_bind, bm_run_modify, except_bind_ok]; dsimp only
        rw [bm_run_pure]
      refine ⟨s2', hrun2, { hIp with }, ⟨?_, hRp.klen, hRp.kval, by simp [s2', hRp.slen], ?_⟩, ?_, ?_, ?_, hlt128, heq256, hge640, hhi_le⟩
      · have hs := hRp.skel; cases pp2; cases s2p; simp only [s2', St.skel, St.mk.injEq] at hs ⊢; simp [hs]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp [hpp0] at hi1; omega
        subst hi0
        left
        refine ⟨rfl, ?_⟩
        simp [s2', sp2, Array.getElem_push, hpp0, hsp2_0, skel_keccaks hR.skel]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp [hpp0]
      · have h0 : (pp2.sponges.push ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pp1.extract 0 (64 * 4)).extract 0 256, 4, pp1.extract 0 (64 * 4)⟩).getD 0 default =
            ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pp1.extract 0 (64 * 4)).extract 0 256, 4, pp1.extract 0 (64 * 4)⟩ := by
          rw [← hpp0]; exact array_getD_push_eq _ _ _
        rw [h0]
      · have h0 : (pp2.sponges.push ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pp1.extract 0 (64 * 4)).extract 0 256, 4, pp1.extract 0 (64 * 4)⟩).getD 0 default =
            ⟨msg1, #[].push s1.keccaks.size, #[].push inp1, (pp1.extract 0 (64 * 4)).extract 0 256, 4, pp1.extract 0 (64 * 4)⟩ := by
          rw [← hpp0]; exact array_getD_push_eq _ _ _
        rw [h0]; rfl

/-- Relational simulation of the seed sponge (`keccak256` on `NAME ++ onesIv ++ publicCopy` vs
`NAME ++ iv ++ publicCopy`, 640 bits < 1088 bits = 1 block). -/
theorem sim_keccak256_seed {publicCopy : Array Val} {iv : List UInt8}
    {s1 s2 s1' : St} {out : Array Val}
    (hpub : publicCopy.size = 256) (hivlen : iv.length = 32)
    (hI : Inv [] s1) (hR : StRel [] s1 s2) (hsp0 : s1.sponges.size = 0)
    (h1 : (Builder.keccak256 (Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v)).run s1 = .ok (out, s1'))
    (hlt : s1'.producer.size < NONE) :
    let msg1 := Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v
    let msg2 := Builder.constantBits NAME ++ Builder.constantBits iv ++ publicCopy.map Bit.v
    let a0 := (s1'.keccaks.getD s1.keccaks.size default).a.getD 0 #[]
    let lo := s1.producer.size + 128
    let hi := s1.producer.size + 384
    let Z := ((List.range 256).filter fun j => !(iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
      fun j => s1'.producer.getD (a0.getD (128 + j) NONE) NONE
    ∃ s2', (Builder.keccak256 msg2).run s2 = .ok (out, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧
      s1'.sponges.size = 1 ∧
      (s1'.sponges.getD 0 default).message = msg1 ∧
      (s1'.sponges.getD 0 default).perms.getD 0 0 = s1.keccaks.size ∧
      (∀ i < 128, a0.getD i NONE < lo) ∧
      (∀ j < 256, a0.getD (128 + j) NONE = lo + j) ∧
      (∀ i, 640 ≤ i → i < 1600 → hi ≤ a0.getD i NONE) ∧
      hi ≤ s1'.producer.size := by
  have hNameLen : NAME.length = 16 := NAME_length_eq
  have hcb_sz : ∀ (bs : List UInt8), (Builder.constantBits bs).size = 8 * bs.length := fun bs => by
    simp [Builder.constantBits]
  have hcb_get : ∀ (bs : List UInt8) (i : ℕ), i < 8 * bs.length →
      (Builder.constantBits bs).getD i .zero =
        if (bs.getD (i / 8) 0).toNat.testBit (i % 8) then Bit.one else Bit.zero := fun bs i hi => by
    simp [Builder.constantBits, Array.getD, hi]
  set msg1 := Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v
  set msg2 := Builder.constantBits NAME ++ Builder.constantBits iv ++ publicCopy.map Bit.v
  have hsz1 : msg1.size = 640 := by simp [msg1, hcb_sz, hNameLen, hpub]
  have hsz2 : msg2.size = 640 := by simp [msg2, hcb_sz, hNameLen, hivlen, hpub]
  refine sim_keccak256_oneblock hsz1 hsz2 ?_ ?_ ?_ hI hR hsp0 h1 hlt
  · intro i hi
    have h1_eq : msg1.getD i .zero = (Builder.constantBits NAME).getD i .zero := by
      dsimp only [msg1]
      rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
          array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
    have h2_eq : msg2.getD i .zero = (Builder.constantBits NAME).getD i .zero := by
      dsimp only [msg2]
      rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen, hivlen]; omega),
          array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
    rw [h1_eq, h2_eq, hcb_get NAME i (by omega)]
    exact ⟨rfl, fun v => by split <;> exact Bit.noConfusion⟩
  · intro j hj
    have h1_eq : msg1.getD (128 + j) .zero = (Builder.constantBits (List.replicate 32 0xff)).getD j .zero := by
      dsimp only [msg1]
      rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
          array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen])]
      simp [hcb_sz, hNameLen]
    have h2_eq : msg2.getD (128 + j) .zero = (Builder.constantBits iv).getD j .zero := by
      dsimp only [msg2]
      rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen, hivlen]; omega),
          array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen])]
      simp [hcb_sz, hNameLen]
    rw [h1_eq, h2_eq, hcb_get (List.replicate 32 0xff) j (by simp; omega), hcb_get iv j (by omega)]
    have hff : ((List.replicate 32 (0xff : UInt8)).getD (j / 8) 0).toNat.testBit (j % 8) = true := by
      have hj8 : j / 8 < 32 := by omega
      have hrep : (List.replicate 32 (0xff : UInt8)).getD (j / 8) 0 = 0xff := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hj8]
      rw [hrep]
      have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
      interval_cases (j % 8) <;> decide
    rw [hff]; simp
  · intro i hge hlt'
    dsimp only [msg1, msg2]
    rw [array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
        array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen, hivlen]; omega)]
    simp [hcb_sz, hNameLen, hivlen]

end IvSim

end RecCircuit
