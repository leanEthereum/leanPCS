-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.D8Check
import RecCircuit.Sponge

/-!
# Keccak-256's sponge over D8t's Keccak-f, on a satisfied circuit

`spongeOk8` is `spongeOk` (`Check.lean`) for D8t's instances (`Keccak8T`, the sponge's `perms` indexing `keccaks8`), and
`sponge_out8`, `sponge_digest8` are `Sponge.lean`'s theorems with `keccak_out8` for `keccak_out`: a checked sponge computes
Keccak-256 of its message bit by bit.
-/

namespace RecCircuit

open Primitives

namespace Ctx

variable {X : Ctx} {w : ℕ → K}

theorem lastPlanes_pos8 {t : Keccak8T} (h : X.keccakOk8 t = true) : 1 ≤ t.lastPlanes := by
  unfold keccakOk8 at h
  simp only [Bool.and_eq_true, Bool.and_assoc] at h
  simpa using h.1


/-- **A checked sponge computes Keccak-256's sponge on its message, bit by bit**: its output's bit `k < 64 · lanes`
is bit `k` of the last block's state (and so its digest's). -/
theorem sponge_out8 (G : X.Good w) {keccaks : Array Keccak8T} (hk : ∀ t ∈ keccaks, X.keccakOk8 t = true)
    {s : SpongeT} (h : X.spongeOk8 keccaks s = true) {mb : ℕ → Bool} (hm : MsgOk X w s.message mb) :
    (∀ k < 256, X.val w (s.digest.getD k NONE) = ofBool (keccak256Bits mb s.message.size k)) ∧
    s.out.size = 64 * s.lanes ∧ s.lanes ≤ 17 ∧
    ∀ k < 64 * s.lanes, X.val w (s.out.getD k NONE) =
      ofBool (spongeState mb s.message.size (s.message.size / 1088) (k / 64) (k % 64)) := by
  simp only [spongeOk8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsize, hperms⟩, h0⟩, hlater⟩, hdsize⟩, hdig⟩, hwhole⟩, ⟨⟨hl4, hl17⟩, hlp⟩⟩, hosize⟩, hout⟩ := h
  simp only [decide_eq_true_eq] at hl4 hl17 hlp
  set n := s.message.size
  let inst := fun (b : ℕ) => keccaks.getD (s.perms.getD b 0) default
  have hinst : ∀ b < n / 1088 + 1, X.keccakOk8 (inst b) = true := by
    intro b hb
    apply hk
    have hb' : b < s.perms.size := hsize ▸ hb
    have hlt := hperms b hb'
    simp only [decide_eq_true_eq] at hlt
    have : s.perms.getD b 0 = s.perms[b] := by simp [Array.getD_eq_getD_getElem?, hb']
    simp only [inst, this]
    exact getD_mem _ hlt
  -- Every block but the last is a whole permutation.
  have hfull : ∀ b, b + 1 < n / 1088 + 1 → (inst b).lastPlanes = 5 := by
    intro b hb
    have := allBelow_spec hwhole b (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with e | e
    · omega
    · exact e
  -- The state after each block, on the lanes made.
  have hstate : ∀ b < n / 1088 + 1, ∀ l < 25, l / 5 < (inst b).lastPlanes → ∀ z < 64,
      Keccak8T.A X w (inst b) 24 l z = ofBool (spongeState mb n b l z) := by
    intro b
    induction b with
    | zero =>
      intro hb l hl hL z hz
      refine keccak_out8 G (hinst 0 hb) _ ?_ l hl hL z hz
      intro l hl z hz
      have hi : 64 * l + z < 1600 := by omega
      have := allBelow_spec h0 _ hi
      rw [Keccak8T.A]
      apply inOk_val G this
      by_cases hr : 64 * l + z < 1088
      · have hl17 : l < 17 := by omega
        simp only [hr, ite_true, hl17]
        exact padBitOf_rel hm _
      · have hl17 : ¬ l < 17 := by omega
        simp only [hr, ite_false, hl17]
        rfl
    | succ b ih =>
      intro hb l' hl' hL' z' hz'
      refine keccak_out8 G (hinst (b + 1) hb) _ ?_ l' hl' hL' z' hz'
      intro l hl z hz
      have hi : 64 * l + z < 1600 := by omega
      have hprev := ih (by omega) l hl (by rw [hfull b hb]; omega) z hz
      have := allBelow_spec (allBelow_spec hlater (b + 1) hb) (64 * l + z) hi
      simp only [Nat.add_one_ne_zero, beq_iff_eq, false_or, Nat.add_sub_cancel] at this
      rw [Keccak8T.A]
      by_cases hr : 1088 ≤ 64 * l + z
      · have hl17 : ¬ l < 17 := by omega
        simp only [hr, ite_true, beq_iff_eq] at this
        simp only [hl17, ite_false]
        rw [this]; exact hprev
      · have hl17 : l < 17 := by omega
        simp only [hr, ite_false] at this
        simp only [hl17, ite_true]
        have hrel := padBitOf_rel hm ((b + 1) * 1088 + (64 * l + z))
        have e : (b + 1) * 1088 + 64 * l + z = (b + 1) * 1088 + (64 * l + z) := by ring
        rw [e]
        unfold BitMeans at hrel
        revert this hrel
        cases padBitOf s.message ((b + 1) * 1088 + (64 * l + z)) with
        | zero =>
          intro this hrel
          simp only [beq_iff_eq] at this
          rw [this, hrel, Bool.xor_false]; exact hprev
        | v u =>
          intro this hrel
          rw [xor_val G this, hrel, ofBool_xor, ← hprev]; rfl
        | one =>
          intro this hrel
          simp only [Bool.and_eq_true] at this
          rw [xor_val G this.1, const_val G this.2, hrel, ofBool_xor, ← hprev]; rfl
  have hpos : 1 ≤ (inst (n / 1088)).lastPlanes := lastPlanes_pos8 (hinst _ (by omega))
  refine ⟨fun k hk => ?_, hosize, hl17, fun k hk => ?_⟩
  · have := allBelow_spec hdig k hk
    simp only [beq_iff_eq] at this
    rw [this]
    have e : k = 64 * (k / 64) + k % 64 := by omega
    have hst := hstate (n / 1088) (by omega) (k / 64) (by omega) (by omega) (k % 64) (Nat.mod_lt _ (by norm_num))
    rw [Keccak8T.A, ← e] at hst
    simp only [Nat.add_sub_cancel]
    exact hst
  · have := allBelow_spec hout k hk
    simp only [beq_iff_eq] at this
    rw [this]
    have e : k = 64 * (k / 64) + k % 64 := by omega
    have hlp' : s.lanes ≤ 5 * (inst (n / 1088)).lastPlanes := by
      simp only [Nat.add_sub_cancel] at hlp; exact hlp
    have hst := hstate (n / 1088) (by omega) (k / 64) (by omega) (by omega) (k % 64) (Nat.mod_lt _ (by norm_num))
    rw [Keccak8T.A, ← e] at hst
    simp only [Nat.add_sub_cancel]
    exact hst

/-- **A checked sponge computes Keccak-256 of its message, bit by bit.** -/
theorem sponge_digest8 (G : X.Good w) {keccaks : Array Keccak8T} (hk : ∀ t ∈ keccaks, X.keccakOk8 t = true)
    {s : SpongeT} (h : X.spongeOk8 keccaks s = true) {mb : ℕ → Bool} (hm : MsgOk X w s.message mb) :
    ∀ k < 256, X.val w (s.digest.getD k NONE) = ofBool (keccak256Bits mb s.message.size k) :=
  (sponge_out8 G hk h hm).1


/-- **A checked sponge, over D16v's or D8t's Keccak-f, computes Keccak-256's sponge bit by bit** (`compile`'s check). -/
theorem sponge_out_any (G : X.Good w) {keccaks : Array KeccakT} {keccaks8 : Array Keccak8T}
    (hk : ∀ t ∈ keccaks, X.keccakOk t = true) (hk8 : ∀ t ∈ keccaks8, X.keccakOk8 t = true)
    {s : SpongeT} (h : X.spongeOk keccaks s = true ∨ X.spongeOk8 keccaks8 s = true) {mb : ℕ → Bool}
    (hm : MsgOk X w s.message mb) :
    (∀ k < 256, X.val w (s.digest.getD k NONE) = ofBool (keccak256Bits mb s.message.size k)) ∧
    s.out.size = 64 * s.lanes ∧ s.lanes ≤ 17 ∧
    ∀ k < 64 * s.lanes, X.val w (s.out.getD k NONE) =
      ofBool (spongeState mb s.message.size (s.message.size / 1088) (k / 64) (k % 64)) := by
  rcases h with h | h
  · exact sponge_out G hk h hm
  · exact sponge_out8 G hk8 h hm

theorem sponge_digest_any (G : X.Good w) {keccaks : Array KeccakT} {keccaks8 : Array Keccak8T}
    (hk : ∀ t ∈ keccaks, X.keccakOk t = true) (hk8 : ∀ t ∈ keccaks8, X.keccakOk8 t = true)
    {s : SpongeT} (h : X.spongeOk keccaks s = true ∨ X.spongeOk8 keccaks8 s = true) {mb : ℕ → Bool}
    (hm : MsgOk X w s.message mb) :
    ∀ k < 256, X.val w (s.digest.getD k NONE) = ofBool (keccak256Bits mb s.message.size k) :=
  (sponge_out_any G hk hk8 h hm).1

/-- **What a run of the D8t sponge builder gives**: if the transcribed builder ran (`keccak256Lanes8`, …) and the checker
accepted every recorded instance and sponge (`compile`'s checks, as `Decode.lean` reads them for D16v), then on a
satisfied witness every sponge computes Keccak-256 of its message, bit by bit. -/
theorem sponges_sound8 (G : X.Good w) {keccaks : Array Keccak8T} {sponges : Array SpongeT}
    (hk : keccaks.all X.keccakOk8 = true) (hs : sponges.all (X.spongeOk8 keccaks) = true)
    {s : SpongeT} (hsp : s ∈ sponges) {mb : ℕ → Bool} (hm : MsgOk X w s.message mb) :
    ∀ k < 256, X.val w (s.digest.getD k NONE) = ofBool (keccak256Bits mb s.message.size k) := by
  simp only [Array.all_eq_true] at hk hs
  refine sponge_digest8 G (keccaks := keccaks) (fun t ht => ?_) ?_ hm
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
    exact hk i hi
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hsp
    exact hs i hi

end Ctx

end RecCircuit

/-- info: 'RecCircuit.Ctx.sponge_digest8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.Ctx.sponge_digest8

/-- info: 'RecCircuit.Ctx.sponge_out8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.Ctx.sponge_out8

/-- info: 'RecCircuit.Ctx.sponges_sound8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.Ctx.sponges_sound8
