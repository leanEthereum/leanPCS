-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Hash.Select

/-!
# SampleInBall's steps on the builder: `Mldsa.Ball`'s `ballC`

`Gb.ballSteps` runs the `60` steps of SampleInBall on the selected words: each step's eight free bits `jb` (repacked
equal to the selected word), their one-hot (`Gb.oneHot`, `Mldsa.Ball`'s `decoder`: `spec_oneHot`), `c[i] ← c[j]` and the
muxes on the one-hot. Under every valuation satisfying the final state, the step bits read as booleans (`jbOf`: a bit
cell is `1` or `0`) make `Mldsa.Ball`'s model agree: the `c` wires read `Mldsa.Ball`'s `ballC (S val) jb` and each
step's repacked bits are its selected word (`spec_ballSteps`, by `Mldsa.Ball`'s `stepsAfter`, step by step).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- A wire's value as the entry of the values' list (`0` past the end). -/
theorem val_getD_eq {val : Src → K} (hz : val .zero = 0) (a : Array Src) (k : Nat) :
    val (a.getD k .zero) = (a.toList.map val).getD k 0 := by
  rw [← toList_getD]
  by_cases hk : k < a.toList.length
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp only [List.length_map]; omega), hz]

/-! ## The one-hot decoder -/

/-- **`oneHot`** reads `Mldsa.Ball`'s `decoder` of its bits' values, most significant first. -/
theorem spec_oneHot (jb : Array Src) (g : Gb) :
    GSpecAt (Gb.oneHot jb) g fun oh g' => ForcedR g' fun val =>
      oh.toList.map val = Ball.decoder (fun k => val (jb.getD k .zero)) 0 jb.size := by
  unfold Gb.oneHot
  dsimp only
  refine (GSpecAt.forIn_range 0 jb.size #[Src.one] _
    (fun k (oh : Array Src) g' => ForcedR g' fun val =>
      oh.toList.map val = Ball.decoder (fun k => val (jb.getD k .zero)) (jb.size - k) k) g
    (fun val hv => by simp [hv.one, Ball.decoder]) ?_).bind fun oh g' _ _ h => GSpecAt.pure ?_
  · intro k _ hk oh g' _ hoh
    rw [← Array.forIn_toList]
    refine (GSpecAt.forIn_list oh.toList _ (fun i (nx : Array Src) g'' => ForcedR g'' fun val =>
      nx.toList.map val = ((oh.toList.take i).map val).flatMap fun e =>
        [Bits.andnG (val (jb.getD (jb.size - 1 - k) .zero)) e, Bits.andG e (val (jb.getD (jb.size - 1 - k) .zero))])
      0 #[] g' (fun val _ => by simp) ?_).bind fun nx g'' he'' _ hnx => GSpecAt.pure ⟨nx, rfl, fun val hv => ?_⟩
    · intro i hi nx g1 _ hI
      refine (spec_andn _ _ g1).bind fun a g2 he2 _ ha => (spec_mul _ _ g2).bind fun m g3 he3 _ hm =>
        GSpecAt.pure ⟨_, rfl, fun val hv => ?_⟩
      have hv2 := hv.of_ext he3
      have hI' := hI val (hv2.of_ext he2)
      rw [Nat.zero_add] at hI'
      show ((nx.push a).push m).toList.map val = _
      rw [Nat.zero_add, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
        List.flatMap_append, ← hI', Array.toList_push, Array.toList_push, List.map_append, List.map_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
      have e : ∀ b e : K, (1 + b) * e = e + b * e := fun b e => by ring
      rw [ha val hv2, hm val hv, Bits.andnG_eq, Bits.andG_eq, e]
    · have hn := hnx val hv
      rw [Nat.zero_add, List.take_length] at hn
      beta_reduce
      rw [hn, hoh val (hv.of_ext he''), show jb.size - k = jb.size - (k + 1) + 1 by omega,
        show jb.size - 1 - k = jb.size - (k + 1) by omega]
      rfl
  · simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_self] at h
    exact h

/-! ## The steps -/

/-- `Mldsa.Ball`'s step bits read from the builder's step wires `J t`: whether each reads `1`. -/
def jbOf (val : Src → K) (J : Nat → Array Src) (t k : Nat) : Bool := decide (val ((J t).getD k .zero) = 1)

/-- The step wires after step `t`: `J` with step `t`'s bits `jb`. -/
def extendJ (J : Nat → Array Src) (t : Nat) (jb : Array Src) : Nat → Array Src :=
  fun t' => if t' = t then jb else J t'

/-- `extendJ` at the step it sets. -/
theorem extendJ_self (J : Nat → Array Src) (t : Nat) (jb : Array Src) : extendJ J t jb t = jb := by
  rw [extendJ, ite_eq_left rfl]

/-- `extendJ` at another step. -/
theorem extendJ_of_ne (J : Nat → Array Src) {t t' : Nat} (jb : Array Src) (h : t' ≠ t) :
    extendJ J t jb t' = J t' := by
  rw [extendJ, ite_eq_right h]

/-- A step wire that is a bit reads `Mldsa.Ball`'s step bit (and past the wires, `0`). -/
theorem bitF_jbOf {val : Src → K} {J : Nat → Array Src} {t : Nat} (hz : val .zero = 0)
    (hb : ∀ x ∈ J t, val x * val x = val x) (k : Nat) : Bits.bitF (jbOf val J t k) = val ((J t).getD k .zero) := by
  by_cases hk : k < (J t).size
  · exact bitF_decide (hb _ (getD_mem hk))
  · rw [jbOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none, hz]
    decide

/-- `Mldsa.Ball`'s `c` after `n + 1` steps. -/
theorem stepsAfter_succ (s : Nat → Bool) (jb : Nat → Nat → Bool) (n : Nat) :
    Ball.stepsAfter s jb (n + 1) = Ball.cStep (s n) (jb n) (196 + n) (Ball.stepsAfter s jb n) := by
  rw [Ball.stepsAfter, List.range_succ, List.foldl_append]
  rfl

/-- `Mldsa.Ball`'s `c` after `n` steps reads only the first `n` steps' bits. -/
theorem stepsAfter_congr (s : Nat → Bool) {jb jb' : Nat → Nat → Bool} {n : Nat} (h : ∀ t < n, jb t = jb' t) :
    Ball.stepsAfter s jb n = Ball.stepsAfter s jb' n := by
  induction n with
  | zero => rw [Ball.stepsAfter, Ball.stepsAfter, List.range_zero, List.foldl_nil, List.foldl_nil]
  | succ n ih => rw [stepsAfter_succ, stepsAfter_succ, ih fun t ht => h t (by omega), h n (by omega)]

/-- `Mldsa.Ball`'s step with its one-hot read from any bit values `f` equal to the step bits. -/
theorem cStep_eq_of {sign : Bool} {jb : Nat → Bool} {i : Nat} {c : Nat → K} {f : Nat → K}
    (hf : ∀ k, f k = Bits.bitF (jb k)) (k : Nat) :
    Ball.cStep sign jb i c k =
      if k ≤ i then Bits.muxG ((Ball.decoder f 0 8).getD k 0)
          (if k = i then (List.range i).foldl
            (fun acc k ↦ Bits.xorG acc (Bits.andG ((Ball.decoder f 0 8).getD k 0) (c k))) 0 else c k)
          (Bits.gate (Bits.bitF sign) 1 Spec.Membership.three)
      else if k = i then (List.range i).foldl
        (fun acc k ↦ Bits.xorG acc (Bits.andG ((Ball.decoder f 0 8).getD k 0) (c k))) 0 else c k := by
  obtain rfl : f = fun k => Bits.bitF (jb k) := funext hf
  rfl

/-- **`old = Σ_{k < n} onehot[k] · c[k]`**: from wires reading `O val` and `C val`, the accumulated wire reads the
fold, under every valuation satisfying the final state. -/
theorem spec_oldSum {g : Gb} (oh c : Array Src) (n : Nat) (O C : (Src → K) → Nat → K)
    (hO : Forced g fun val => ∀ k < n, val (oh.getD k .zero) = O val k)
    (hC : Forced g fun val => ∀ k < n, val (c.getD k .zero) = C val k) :
    GSpecAt (forIn [0:n] Src.zero fun k old => do
        let term ← Gb.mul (oh.getD k .zero) (c.getD k .zero)
        let x ← Gb.xor old term
        pure (ForInStep.yield x)) g
      fun old g' => Forced g' fun val =>
        val old = (List.range n).foldl (fun acc k => Bits.xorG acc (Bits.andG (O val k) (C val k))) 0 := by
  refine (GSpecAt.forIn_range 0 n Src.zero _
    (fun k old g' => Forced g' fun val =>
      val old = (List.range k).foldl (fun acc k => Bits.xorG acc (Bits.andG (O val k) (C val k))) 0) g
    (fun val hv => hv.zero) ?_).mono fun old g' _ _ h => by simpa only [Nat.zero_add, Nat.sub_zero] using h
  intro k _ hk old g'' he'' hI
  refine (spec_mul _ _ g'').bind fun term g6 he6 _ hterm => (spec_xor _ _ g6).bind fun x g7 he7 _ hx =>
    GSpecAt.pure ⟨x, rfl, fun val hv => ?_⟩
  have hv6 := hv.of_ext he7
  have hv'' := hv6.of_ext he6
  show val x = _
  rw [hx val hv.toRSat, hterm val hv6.toRSat, hI val hv'', List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Bits.xorG_eq, Bits.andG_eq, hO val (hv''.of_ext he'') k hk, hC val (hv''.of_ext he'') k hk]

/-- **`c[k] ← mux(onehot[k], c[k], s)` for `k < n`**: from wires reading `O val` and `C val`, the `256` wires written
read the muxes, under every valuation satisfying the final state. -/
theorem spec_cUpdate {g : Gb} (oh c : Array Src) (s : Src) {n : Nat} (hn : n ≤ 256) (hs : c.size = 256)
    (O C : (Src → K) → Nat → K) (hO : Forced g fun val => ∀ k < n, val (oh.getD k .zero) = O val k)
    (hC : Forced g fun val => ∀ k < 256, val (c.getD k .zero) = C val k) :
    GSpecAt (forIn [0:n] c fun k (c' : Array Src) => do
        let y ← Gb.mux (oh.getD k .zero) (c'.getD k .zero) s
        pure (ForInStep.yield (c'.set! k y))) g
      fun c' g' => c'.size = 256 ∧ Forced g' fun val => ∀ k < 256,
        val (c'.getD k .zero) = if k < n then Bits.muxG (O val k) (C val k) (val s) else C val k := by
  refine (GSpecAt.forIn_range 0 n c _
    (fun m (c' : Array Src) g' => c'.size = 256 ∧ Forced g' fun val => ∀ k < 256,
      val (c'.getD k .zero) = if k < m then Bits.muxG (O val k) (C val k) (val s) else C val k) g
    ⟨hs, fun val hv k hk => by rw [ite_eq_right (Nat.not_lt_zero k)]; exact hC val hv k hk⟩ ?_).mono
    fun c' g' _ _ h => by simpa only [Nat.zero_add, Nat.sub_zero] using h
  intro m _ hm c' g'' he'' ⟨hcs', hcF'⟩
  refine (spec_mux _ _ _ g'').bind fun y g8 he8 _ hy => GSpecAt.pure ⟨_, rfl,
    by simp only [Array.size_set!]; exact hcs', fun val hv k hk => ?_⟩
  have hv'' := hv.of_ext he8
  have hc := hcF' val hv''
  show val ((c'.set! m y).getD k .zero) = _
  rw [getD_set_hash _ (by omega)]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl, hy val hv.toRSat, hc k hk, ite_eq_right (Nat.lt_irrefl k), ite_eq_left (by omega),
      hO val (hv''.of_ext he'') k (by omega), Bits.muxG_eq]
  · rw [ite_eq_right hkm, hc k hk]
    split_ifs <;> first | rfl | omega

/-- **SampleInBall's steps** (`ballSteps`): from stream wires reading `S val` and `60` selected wires, under every
valuation satisfying the final state, some step bits `jb` (the step wires read as booleans) repack to the selected
words, and the `256` wires of `c` read `Mldsa.Ball`'s `ballC (S val) jb`. -/
theorem spec_ballSteps {g : Gb} {stream sel : Array Src} {S : (Src → K) → Nat → Bool} (hs : StreamBits g stream S)
    (hsel : sel.size = 60) :
    GSpecAt (Gb.ballSteps stream sel) g fun c g' => c.size = 256 ∧ Forced g' fun val => ∃ jb : Nat → Nat → Bool,
      (∀ t < 60, Ball.gPackFrom (fun k => Bits.bitF (jb t k)) 0 8 = val (sel.getD t .zero)) ∧
      ∀ k < 256, val (c.getD k .zero) = Ball.ballC (S val) jb k := by
  unfold Gb.ballSteps
  simp only [show tau = 60 from rfl, show nCoeffs = 256 from rfl, show (256 : Nat) - 60 = 196 from rfl]
  refine (GSpecAt.forIn_range 0 sel.size _ _
    (fun t (c : Array Src) g' => c.size = 256 ∧ ∃ J : Nat → Array Src,
      (∀ t' < t, (J t').size = 8 ∧ AllBits g' (J t')) ∧ Forced g' fun val =>
        (∀ t' < t, Ball.gPackFrom (fun k => val ((J t').getD k .zero)) 0 8 = val (sel.getD t' .zero)) ∧
        ∀ k < 256, val (c.getD k .zero) = Ball.stepsAfter (S val) (jbOf val J) t k) g
    ⟨by simp, fun _ => #[], fun t' ht' => absurd ht' (Nat.not_lt_zero _), fun val hv =>
      ⟨fun t' ht' => absurd ht' (Nat.not_lt_zero _), fun k _ => by rw [getD_replicate, hv.zero]; rfl⟩⟩ ?_).bind
    fun c g1 _ _ ⟨hcs, J, hJ, hF⟩ => GSpecAt.pure ⟨hcs, fun val hv => ⟨jbOf val J, fun t ht => ?_, fun k hk => ?_⟩⟩
  rotate_left
  · have e : (fun k => Bits.bitF (jbOf val J t k)) = fun k => val ((J t).getD k .zero) :=
      funext (bitF_jbOf hv.zero ((hJ t (by omega)).2 val hv.toRSat))
    rw [e]
    exact (hF val hv).1 t (by omega)
  · rw [(hF val hv).2 k hk, Nat.zero_add, Nat.sub_zero, hsel]
    rfl
  -- one step
  intro t _ ht c g' he ⟨hcs, J, hJ, hF⟩
  have hs' := hs.of_ext he
  refine (spec_bits 8 g').bind fun jb g1 he1 _ ⟨hjs, hjb⟩ => ?_
  refine (spec_pack jb g1).bind fun rp g2 he2 _ hrp => ?_
  refine (spec_assertEq _ _ g2).bind fun _ g3 he3 _ hrq => ?_
  refine (spec_oneHot jb g3).bind fun oh g4 he4 _ hoh => ?_
  have e4 : Ext g' g4 := he1.trans (he2.trans (he3.trans he4))
  have hO : Forced g4 fun val => ∀ k < 196 + t + 1,
      val (oh.getD k .zero) = (Ball.decoder (fun k => val (jb.getD k .zero)) 0 8).getD k 0 :=
    fun val hv k _ => by rw [val_getD_eq hv.zero oh k, hoh val hv.toRSat, hjs]
  -- `old = Σ_{k < i} onehot[k] · c[k]`
  refine (spec_oldSum oh c (196 + t) _ (fun val k => Ball.stepsAfter (S val) (jbOf val J) t k)
    (fun val hv k hk => hO val hv k (by omega))
    (fun val hv k hk => (hF val (hv.of_ext e4)).2 k (by omega))).bind fun old g5 he5 _ hold => ?_
  refine (spec_row _ _ _ g5).bind fun sv g6 he6 _ ⟨_, hsv⟩ => ?_
  -- `c[k] ← mux(onehot[k], c[k], s)` for `k ≤ i`
  refine (spec_cUpdate oh (c.set! (196 + t) old) sv (n := 196 + t + 1) (by omega)
    (by simp only [Array.size_set!]; exact hcs) _
    (fun val k => if k = 196 + t then val old else Ball.stepsAfter (S val) (jbOf val J) t k)
    (fun val hv => hO val (hv.of_ext (he5.trans he6))) (fun val hv k hk => ?_)).bind fun c' g7 he7 _ hc' => ?_
  · show val ((c.set! (196 + t) old).getD k .zero) = _
    rw [getD_set_hash _ (by omega)]
    by_cases hki : k = 196 + t
    · rw [ite_eq_left hki, ite_eq_left hki]
    · rw [ite_eq_right hki, ite_eq_right hki, (hF val (hv.of_ext (e4.trans (he5.trans he6)))).2 k hk]
  -- the invariant after step `t`
  have E1 : Ext g1 g7 := he2.trans (he3.trans (he4.trans (he5.trans (he6.trans he7))))
  refine GSpecAt.pure ⟨_, rfl, hc'.1, extendJ J t jb, fun t' ht' => ?_, fun val hv => ⟨fun t' ht' => ?_,
    fun k hk => ?_⟩⟩
  · by_cases h : t' = t
    · rw [h, extendJ_self]
      exact ⟨hjs, hjb.of_ext E1⟩
    · rw [extendJ_of_ne J jb h]
      exact ⟨(hJ t' (by omega)).1, (hJ t' (by omega)).2.of_ext (he1.trans E1)⟩
  · by_cases h : t' = t
    · rw [h, extendJ_self, ← hjs, ← hrp val (hv.of_ext (he3.trans (he4.trans (he5.trans (he6.trans he7))))),
        hrq val (hv.of_ext (he4.trans (he5.trans (he6.trans he7))))]
    · rw [extendJ_of_ne J jb h]
      exact (hF val (hv.of_ext (he1.trans E1))).1 t' (by omega)
  · have hjbt : ∀ k, val (jb.getD k .zero) = Bits.bitF (jbOf val (extendJ J t jb) t k) := fun k => by
      rw [bitF_jbOf hv.zero (by rw [extendJ_self]; exact hjb val (hv.of_ext E1).toRSat), extendJ_self]
    have hcongr : Ball.stepsAfter (S val) (jbOf val (extendJ J t jb)) t = Ball.stepsAfter (S val) (jbOf val J) t :=
      stepsAfter_congr _ fun t' ht' => funext fun k => by
        rw [jbOf, jbOf, extendJ_of_ne J jb (by omega)]
    have hsv' : val sv = Bits.gate (Bits.bitF (S val t)) 1 Spec.Membership.three := by
      have hv6 := hv.of_ext he7
      rw [hsv val hv6.toRSat, hv6.one, hv6.three, hs'.2 t (by omega) val (hv6.of_ext (e4.trans (he5.trans he6))),
        Bits.gate]
    rw [hc'.2 val hv k hk, stepsAfter_succ, cStep_eq_of hjbt k, hcongr, hold val (hv.of_ext (he6.trans he7)), hsv']
    split_ifs <;> first | rfl | omega

end Mldsa.Run

end
