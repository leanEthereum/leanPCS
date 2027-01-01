-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Hash.Gadgets

/-!
# SampleInBall's selection on the builder: `Mldsa.Ball`'s `selPhase`

`Gb.selectBytes` reads the bytes `8 … 135` of the stream; `Mldsa.Ball`'s value model of the same rows is
`Mldsa.Ball.selAfter` (the nine-bit register `i`, the one-hot `count`, the `60` selected words after each byte). For a
stream whose wires read the bits `S val` (`StreamBits`), every valuation satisfying the builder's state after byte `p`
reads its registers as `Mldsa.Ball`'s after the bytes `8 … p − 1` (`RegsAt`, `spec_byteStep`: one byte, gadget by
gadget), so after the bytes (`spec_selectBytes`) the selected words read `(selPhase (S val)).selected t` and the
asserted register bit 8 gives `Mldsa.Ball`'s first constraint, `(selPhase (S val)).i 8 = 1`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- **The stream's wires read the bits `S val`**: `1088` wires, wire `n` reading `S val n` under every valuation
satisfying `g`. -/
def StreamBits (g : Gb) (stream : Array Src) (S : (Src → K) → Nat → Bool) : Prop :=
  stream.size = 1088 ∧ ∀ n < 1088, Forced g fun val => val (stream.getD n .zero) = Bits.bitF (S val n)

/-- `StreamBits` survives an extension. -/
theorem StreamBits.of_ext {g g' : Gb} {stream : Array Src} {S : (Src → K) → Nat → Bool} (h : Ext g g')
    (hs : StreamBits g stream S) : StreamBits g' stream S :=
  ⟨hs.1, fun n hn => (hs.2 n hn).of_ext h⟩

/-- Wires spelling `136` bytes read their bits. -/
theorem Spell.streamBits {g : Gb} {stream : Array Src} {M : (Src → K) → Spec.Bytes}
    (hs : Spell g stream M 136) : StreamBits g stream fun val n => Spec.bitOf (M val) n :=
  ⟨hs.size, fun n hn => hs.spell n hn⟩

/-- `Mldsa.Ball`'s registers after byte `p`: the selection after the bytes `8 … p`. -/
theorem selAfter_step (s : Nat → Bool) {p : Nat} (hp : 8 ≤ p) :
    Ball.selAfter s (p + 1 - 8) = Ball.byteStep s p (Ball.selAfter s (p - 8)) := by
  rw [show p + 1 - 8 = (p - 8) + 1 by omega, Ball.selAfter, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show 8 + (p - 8) = p by omega]
  rfl

/-- **The builder's registers read `Mldsa.Ball`'s after the bytes `8 … p − 1`**: the register `i` (nine wires), `count`
(`61`) and `selected` (`60`). -/
def RegsAt (g : Gb) (S : (Src → K) → Nat → Bool) (p : Nat) (iReg count sel : Array Src) : Prop :=
  iReg.size = 9 ∧ count.size = 61 ∧ sel.size = 60 ∧ Forced g fun val =>
    (∀ k < 9, val (iReg.getD k .zero) = (Ball.selAfter (S val) (p - 8)).i k) ∧
    (∀ t ≤ 60, val (count.getD t .zero) = (Ball.selAfter (S val) (p - 8)).count t) ∧
    (∀ t < 60, val (sel.getD t .zero) = (Ball.selAfter (S val) (p - 8)).selected t)

/-- `gt` of byte `p` and the register's low byte is `Mldsa.Ball`'s. -/
theorem gGt_byte {val : Src → K} {stream X : Array Src} {s : Nat → Bool} {R : Nat → K} {p : Nat} (hp : p < 136)
    (hsz : stream.size = 1088) (hX : X.size = 9) (hS : ∀ n < 1088, val (stream.getD n .zero) = Bits.bitF (s n))
    (hR : ∀ k < 9, val (X.getD k .zero) = R k) :
    Ball.gGt (fun k => val ((stream.extract (8 * p) (8 * p + 8)).getD k .zero))
        (fun k => val ((X.extract 0 8).getD k .zero))
        (min (stream.extract (8 * p) (8 * p + 8)).size (X.extract 0 8).size) =
      Ball.gGt (Ball.byteCell s p) R 8 := by
  have h8 : min (stream.extract (8 * p) (8 * p + 8)).size (X.extract 0 8).size = 8 := by
    simp only [Array.size_extract, hsz, hX]
    omega
  rw [h8]
  refine Ball.gGt_congr 8 (fun k hk => ?_) (fun k hk => ?_)
  · rw [getD_extract _ (by omega) (by omega), hS _ (by omega)]
    rfl
  · rw [getD_extract _ (by omega) (by omega), Nat.zero_add, hR k (by omega)]

/-- `pack` of byte `p` is `Mldsa.Ball`'s. -/
theorem gPack_byte {val : Src → K} {stream : Array Src} {s : Nat → Bool} {p : Nat} (hp : p < 136)
    (hsz : stream.size = 1088) (hS : ∀ n < 1088, val (stream.getD n .zero) = Bits.bitF (s n)) :
    Ball.gPackFrom (fun k => val ((stream.extract (8 * p) (8 * p + 8)).getD k .zero)) 0
        (stream.extract (8 * p) (8 * p + 8)).size =
      Ball.gPackFrom (Ball.byteCell s p) 0 8 := by
  have h8 : (stream.extract (8 * p) (8 * p + 8)).size = 8 := by
    simp only [Array.size_extract, hsz]
    omega
  rw [h8]
  refine gPackFrom_congr fun k _ hk => ?_
  rw [getD_extract _ (by omega) (by omega), hS _ (by omega)]
  rfl

/-- The initial register `i = 196`, as constant bits. -/
theorem init_iReg (val : Src → K) (hz : val .zero = 0) (ho : val .one = 1) {k : Nat} (hk : k < 9) :
    val (((Array.range 9).map fun k => if (256 - 60) >>> k % 2 = 1 then Src.one else Src.zero).getD k .zero) =
      Bits.bitF ((196 : Nat).testBit k) := by
  rw [getD_map_range _ hk]
  by_cases h : (196 : Nat).testBit k = true
  · rw [ite_eq_left (by rw [shiftRight_mod_two]; exact h), ho, h]
    rfl
  · rw [ite_eq_right (by rw [shiftRight_mod_two]; exact h), hz, Bool.eq_false_iff.2 h]
    rfl

/-- **The register's increment** (`i += accept`, bit by bit): from wires reading `R val`, the nine wires written read
`i_j ⊕ carry_j`, the carry chain from `accept`, under every valuation satisfying the final state. -/
theorem spec_incReg {g : Gb} (iReg : Array Src) (accept : Src) (hs : iReg.size = 9) (R : (Src → K) → Nat → K)
    (hR : Forced g fun val => ∀ j < 9, val (iReg.getD j .zero) = R val j) :
    GSpecAt (forIn [0:9] (iReg, accept) fun k (c : Array Src × Src) => do
        let s ← Gb.xor (c.1.getD k .zero) c.2
        let x ← Gb.mul (c.1.getD k .zero) c.2
        pure (ForInStep.yield (c.1.set! k s, x))) g
      fun c g' => c.1.size = 9 ∧ Forced g' fun val => ∀ j < 9,
        val (c.1.getD j .zero) = Bits.xorG (R val j) (Ball.carry (R val) (val accept) j) := by
  refine (GSpecAt.forIn_range 0 9 _ _
    (fun k (c : Array Src × Src) g' => c.1.size = 9 ∧ Forced g' fun val =>
      (∀ j < 9, val (c.1.getD j .zero) =
        if j < k then Bits.xorG (R val j) (Ball.carry (R val) (val accept) j) else R val j) ∧
      val c.2 = Ball.carry (R val) (val accept) k) g
    ⟨hs, fun val hv => ⟨fun j hj => by rw [ite_eq_right (by omega)]; exact hR val hv j hj, rfl⟩⟩ ?_).mono
    fun c g' _ _ ⟨hcs, hcF⟩ => ⟨hcs, fun val hv j hj => by rw [(hcF val hv).1 j hj, ite_eq_left (by omega)]⟩
  intro k _ hk c g'' _ ⟨hcs, hcF⟩
  refine (spec_xor _ _ g'').bind fun s1 g6 he6 _ hs1 => (spec_mul _ _ g6).bind
    fun x g7 he7 _ hx => GSpecAt.pure ⟨_, rfl, by simp only [Array.size_set!]; exact hcs,
      fun val hv => ⟨fun j hj => ?_, ?_⟩⟩
  · have hv6 := hv.of_ext he7
    have hcF' := hcF val (hv6.of_ext he6)
    show val ((c.1.set! k s1).getD j .zero) = _
    rw [getD_set_hash _ (by omega)]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, hs1 val hv6.toRSat, hcF'.1 j hj, hcF'.2, ite_eq_right (by omega),
        ite_eq_left (by omega), Bits.xorG_eq]
    · rw [ite_eq_right hjk, hcF'.1 j hj]
      split_ifs <;> first | rfl | omega
  · have hv6 := hv.of_ext he7
    have hcF' := hcF val (hv6.of_ext he6)
    show val x = _
    rw [hx val hv.toRSat, hcF'.1 k hk, hcF'.2, ite_eq_right (by omega), Ball.carry, Bits.andG_eq]

/-- **The selected words' update** (`selected[t] ^= accept · count[t] · packed`, `t < n`): from wires reading
`Sel val` and `Cnt val`, the sixty wires written read the updated words, under every valuation satisfying the final
state. -/
theorem spec_selUpdate {g : Gb} (sel count : Array Src) (accept packed : Src) {n : Nat} (hn : n ≤ 60)
    (hs : sel.size = 60)
    (Sel Cnt : (Src → K) → Nat → K) (hSel : Forced g fun val => ∀ u < 60, val (sel.getD u .zero) = Sel val u)
    (hCnt : Forced g fun val => ∀ u ≤ 60, val (count.getD u .zero) = Cnt val u) :
    GSpecAt (forIn [0:n] sel fun t (sl : Array Src) => do
        let s ← Gb.mul accept (count.getD t .zero)
        let term ← Gb.mul s packed
        let y ← Gb.xor (sl.getD t .zero) term
        pure (ForInStep.yield (sl.set! t y))) g
      fun sl g' => sl.size = 60 ∧ Forced g' fun val => ∀ u < 60, val (sl.getD u .zero) =
        if u < n then Bits.xorG (Sel val u) (Bits.andG (Bits.andG (val accept) (Cnt val u)) (val packed))
        else Sel val u := by
  refine (GSpecAt.forIn_range 0 n sel _
    (fun t (sl : Array Src) g' => sl.size = 60 ∧ Forced g' fun val => ∀ u < 60, val (sl.getD u .zero) =
      if u < t then Bits.xorG (Sel val u) (Bits.andG (Bits.andG (val accept) (Cnt val u)) (val packed))
      else Sel val u) g
    ⟨hs, fun val hv u hu => by rw [ite_eq_right (by omega)]; exact hSel val hv u hu⟩ ?_).mono
    fun sl g' _ _ h => by simpa only [Nat.zero_add, Nat.sub_zero] using h
  intro t _ ht sl g'' he'' ⟨hls, hlF⟩
  refine (spec_mul _ _ g'').bind fun s g8 he8 _ hsel => (spec_mul _ _ g8).bind fun term g9 he9 _ hterm =>
    (spec_xor _ _ g9).bind fun y g10 he10 _ hy => GSpecAt.pure ⟨_, rfl,
      by simp only [Array.size_set!]; exact hls, fun val hv u hu => ?_⟩
  have hv9 := hv.of_ext he10
  have hv8 := hv9.of_ext he9
  have hv'' := hv8.of_ext he8
  have hl := hlF val hv''
  show val ((sl.set! t y).getD u .zero) = _
  rw [getD_set_hash _ (by omega)]
  by_cases hut : u = t
  · subst hut
    rw [ite_eq_left rfl, hy val hv.toRSat, hterm val hv9.toRSat, hsel val hv8.toRSat, hl u hu,
      ite_eq_right (by omega), ite_eq_left (by omega), hCnt val (hv''.of_ext he'') u (by omega), Bits.xorG_eq,
      Bits.andG_eq, Bits.andG_eq]
  · rw [ite_eq_right hut, hl u hu]
    split_ifs <;> first | rfl | omega

/-- **The count's shift** (`count` shifted up by `accept`, from the top): from wires reading `Cnt val`, the `61` wires
written read `mux(accept, count[u], count[u − 1])` (`0` below `count[0]`), under every valuation satisfying the final
state. -/
theorem spec_countShift {g : Gb} (count : Array Src) (accept : Src) (hs : count.size = 61)
    (Cnt : (Src → K) → Nat → K) (hCnt : Forced g fun val => ∀ u ≤ 60, val (count.getD u .zero) = Cnt val u) :
    GSpecAt (forIn [0:60 + 1] count fun t' (cn : Array Src) => do
        let y ← Gb.mux accept (cn.getD (60 - t') .zero)
          (if 60 - t' = 0 then Src.zero else cn.getD (60 - t' - 1) .zero)
        pure (ForInStep.yield (cn.set! (60 - t') y))) g
      fun cn g' => cn.size = 61 ∧ Forced g' fun val => ∀ u ≤ 60, val (cn.getD u .zero) =
        Bits.muxG (val accept) (Cnt val u) (if u = 0 then 0 else Cnt val (u - 1)) := by
  refine (GSpecAt.forIn_range 0 (60 + 1) count _
    (fun t' (cn : Array Src) g' => cn.size = 61 ∧ Forced g' fun val => ∀ u ≤ 60, val (cn.getD u .zero) =
      if 61 ≤ u + t' then Bits.muxG (val accept) (Cnt val u) (if u = 0 then 0 else Cnt val (u - 1))
      else Cnt val u) g
    ⟨hs, fun val hv u hu => by rw [ite_eq_right (by omega)]; exact hCnt val hv u hu⟩ ?_).mono
    fun cn g' _ _ ⟨hns, hnF⟩ => ⟨hns, fun val hv u hu => by rw [hnF val hv u hu, ite_eq_left (by omega)]⟩
  intro t' _ ht' cn g'' _ ⟨hns, hnF⟩
  refine (spec_mux _ _ _ g'').bind fun y g9 he9 _ hy => GSpecAt.pure ⟨_, rfl,
    by simp only [Array.size_set!]; exact hns, fun val hv u hu => ?_⟩
  have hn := hnF val (hv.of_ext he9)
  show val ((cn.set! (60 - t') y).getD u .zero) = _
  rw [getD_set_hash _ (by omega)]
  by_cases hut : u = 60 - t'
  · rw [ite_eq_left hut]
    subst hut
    rw [ite_eq_left (by omega), hy val hv.toRSat, hn (60 - t') (by omega), ite_eq_right (by omega), Bits.muxG_eq]
    by_cases h0 : 60 - t' = 0
    · rw [ite_eq_left h0, ite_eq_left h0, (hv.of_ext he9).zero]
    · rw [ite_eq_right h0, ite_eq_right h0, hn (60 - t' - 1) (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hut, hn u hu]
    split_ifs <;> first | rfl | omega

/-- **The selection** (`selectBytes`): from stream wires reading `S val`, the `60` selected wires read `Mldsa.Ball`'s
`(selPhase (S val)).selected t`, and the asserted register bit is `Mldsa.Ball`'s first constraint,
`(selPhase (S val)).i 8 = 1`, under every valuation satisfying the final state. -/
theorem spec_selectBytes {g : Gb} {stream : Array Src} {S : (Src → K) → Nat → Bool} (hs : StreamBits g stream S) :
    GSpecAt (Gb.selectBytes stream) g fun sel g' => sel.size = 60 ∧ Forced g' fun val =>
      (Ball.selPhase (S val)).i 8 = 1 ∧ ∀ t < 60, val (sel.getD t .zero) = (Ball.selPhase (S val)).selected t := by
  unfold Gb.selectBytes
  simp only [show tau = 60 from rfl, show nCoeffs = 256 from rfl]
  refine (GSpecAt.forIn_range 8 136 _ _
    (fun p (st : Array Src × Array Src × Array Src) g' => RegsAt g' S p st.1 st.2.1 st.2.2) g ?_ ?_).bind
    fun st g1 he1 _ hr => ?_
  · -- before the bytes: `Mldsa.Ball`'s `selInit`
    refine ⟨by simp, by simp, by simp, fun val hv => ⟨fun k hk => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
    · exact init_iReg val hv.zero hv.one hk
    · show _ = if t = 0 then 1 else 0
      rw [getD_map_range _ (by omega)]
      by_cases h : t = 0
      · rw [ite_eq_left h, ite_eq_left h, hv.one]
      · rw [ite_eq_right h, ite_eq_right h, hv.zero]
    · show _ = 0
      rw [getD_replicate, hv.zero]
  · -- one byte
    intro p hp8 hp st g' he hr
    obtain ⟨hsi, hsc, hss, hF⟩ := hr
    have hs' := hs.of_ext he
    refine (spec_gt _ _ g').bind fun gtB g2 he2 _ hgt => ?_
    refine (spec_or _ _ g2).bind fun stop g3 he3 _ hstop => ?_
    refine (spec_not _ g3).bind fun accept g4 he4 _ hacc => ?_
    have e4 : Ext g' g4 := he2.trans (he3.trans he4)
    have hA : Forced g4 fun val => val accept = Ball.acceptCell (S val) p (Ball.selAfter (S val) (p - 8)) := by
      intro val hv
      have hv3 := hv.of_ext he4
      have hv2 := hv3.of_ext he3
      have hv1 := hv2.of_ext he2
      have hF1 := hF val hv1
      show val accept = _
      rw [hacc val hv.toRSat, hstop val hv3.toRSat, hgt val hv2.toRSat,
        gGt_byte hp hs'.1 hsi (fun n hn => hs'.2 n hn val hv1) hF1.1, hF1.1 8 (by omega), Ball.acceptCell,
        Bits.notG_eq, Bits.orG_eq]
    -- `i += accept`, bit by bit
    refine (spec_incReg st.1 accept hsi (fun val j => (Ball.selAfter (S val) (p - 8)).i j)
      (fun val hv => (hF val (hv.of_ext e4)).1)).bind fun c g5 he5 _ hc => ?_
    refine (spec_pack _ g5).bind fun packed g6 he6 _ hpk => ?_
    -- `selected[t] ^= accept · count[t] · packed`
    have hF6 := fun val (hv : GSat val g6) => hF val (hv.of_ext (e4.trans (he5.trans he6)))
    refine (spec_selUpdate st.2.2 st.2.1 accept packed (Nat.min_le_left 60 (p - 7)) hss
      (fun val u => (Ball.selAfter (S val) (p - 8)).selected u) (fun val u => (Ball.selAfter (S val) (p - 8)).count u)
      (fun val hv => (hF6 val hv).2.2) (fun val hv => (hF6 val hv).2.1)).bind fun sl g7 he7 _ hsl => ?_
    -- `count` shifted up by `accept`, from the top
    refine (spec_countShift st.2.1 accept hsc (fun val u => (Ball.selAfter (S val) (p - 8)).count u)
      (fun val hv => (hF6 val (hv.of_ext he7)).2.1)).bind fun cn g8 he8 _ hcn => ?_
    -- the registers after byte `p`: `Mldsa.Ball`'s `byteStep`
    refine GSpecAt.pure ⟨_, rfl, hc.1, hcn.1, hsl.1, fun val hv => ?_⟩
    have hv7 := hv.of_ext he8
    have hv6 := hv7.of_ext he7
    have hv5 := hv6.of_ext he6
    have hv4 := hv5.of_ext he5
    have hAv := hA val hv4
    have hpv : val packed = Ball.gPackFrom (Ball.byteCell (S val) p) 0 8 := by
      rw [hpk val hv6, gPack_byte hp hs'.1 (fun n hn => hs'.2 n hn val (hv4.of_ext e4))]
    show (∀ k < 9, val (c.1.getD k .zero) = _) ∧ (∀ t ≤ 60, val (cn.getD t .zero) = _) ∧
      ∀ t < 60, val (sl.getD t .zero) = _
    rw [selAfter_step _ hp8]
    refine ⟨fun k hk => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hc.2 val hv5 k hk, hAv]
      dsimp only [Ball.byteStep]
      rw [ite_eq_left hk]
    · rw [hcn.2 val hv t ht, hAv]
      dsimp only [Ball.byteStep]
      rw [ite_eq_left ht]
    · rw [hsl.2 val hv7 t ht, hAv, hpv]
      dsimp only [Ball.byteStep]
  · -- after the bytes: the assertion
    refine (spec_assertEq _ _ g1).bind fun _ g2 he2 _ ha => GSpecAt.pure ⟨hr.2.2.1, fun val hv => ⟨?_, ?_⟩⟩
    · have h := (hr.2.2.2 val (hv.of_ext he2)).1 8 (by omega)
      rw [← (show Ball.selAfter (S val) (8 + (136 - 8) - 8) = Ball.selPhase (S val) from rfl), ← h, ha val hv,
        hv.one]
    · intro t ht
      exact (hr.2.2.2 val (hv.of_ext he2)).2.2 t ht

end Mldsa.Run

end
