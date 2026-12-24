-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Values
public import Pi1.Flock.Bridge
public import Pi1.Sound.Code.Program
public import Pi1.Flock.Uni.TxBasic

/-!
# Flock's verifier as rounds

`Spec.Pi1.verifyWalked (17 + κ) 3 c'` (`crates/leanvm/statement/src/flock_min.rs`, `verify_walked` at π1-rec4) reads
the skip's eight coset values and draws `z`, runs the zerocheck's `14 + κ` rounds and reads `v_a, v_b`, draws `α`,
runs the lincheck's 11 rounds, reads the 64 slices, and requires the structured terminal plus the lincheck's last
claim zero (**`verifyWalked_eq`**): what it computes is a pure function of those reads (`flockTermE`, `flockOutE`).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Flock

/-- **Flock's zero** from its reads: the skip's coset values and `z`, the zerocheck's rounds, `v_a, v_b`, `α`, the
lincheck's rounds, the slices. -/
def flockTermE (κ : Nat) (c' : E) (coset : List E) (z : E) (zc : List (List E × E)) (vab : List E) (alpha : E)
    (lc : List (List E × E)) (slices : List E) : E :=
  let r := (Spec.Pi1.fixedChallenges ++ squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges)).map some
  let claim := UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset)
  let zr := sumcheckFold r zc claim
  let vA := vab.getD 0 0
  let vB := vab.getD 1 0
  let claim2 := vA + alpha * vB + powE alpha 2 * (zr.2 + vA * vB) + powE alpha 3
  let lr := sumcheckFold (List.replicate lincheckRounds none) lc claim2
  KeccakFlock.Terminal.structuredTerminal (some z) (zr.1.take (packing - skip))
      (((zr.1.drop (packing - skip)).take lincheckRounds)) lr.1.reverse slices alpha + lr.2

/-- **Flock's point** from its reads. -/
def flockOutE (κ : Nat) (c' : E) (coset : List E) (z : E) (zc : List (List E × E)) (vab : List E) (alpha : E)
    (lc : List (List E × E)) : List E :=
  let r := (Spec.Pi1.fixedChallenges ++ squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges)).map some
  let claim := UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset)
  let zr := sumcheckFold r zc claim
  let vA := vab.getD 0 0
  let vB := vab.getD 1 0
  let claim2 := vA + alpha * vB + powE alpha 2 * (zr.2 + vA * vB) + powE alpha 3
  let lr := sumcheckFold (List.replicate lincheckRounds none) lc claim2
  lr.1.reverse ++ (zr.1.drop (packing - skip)).drop lincheckRounds

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- `squaresE first n` has length `n`. -/
theorem length_squaresE (first : E) : ∀ n, (squaresE first n).length = n
  | 0 => rfl
  | n + 1 => by
    unfold squaresE
    have : ∀ (l : List Nat) (acc : Array E × E), (l.foldl (fun (acc : Array E × E) _ ↦ (acc.1.push (acc.2 * acc.2),
        acc.2 * acc.2)) acc).1.size = acc.1.size + l.length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
    rw [Array.length_toList, this]; simp; omega

theorem nextScalars_two : nextScalars (S := E) (M := ChannelM m) 2 = (do
    let a ← Channel.nextScalar (S := E) (M := ChannelM m)
    let b ← Channel.nextScalar (S := E) (M := ChannelM m)
    pure [a, b]) := by
  rw [nextScalars_succ, nextScalars_succ, nextScalars_zero]
  simp

/-- Mapping a constant program over a list is mapping it over the range of its length. -/
theorem mapM_const_range {α β : Type} (l : List α) (p : ChannelM m β) :
    l.mapM (fun _ ↦ p) = (List.range l.length).mapM fun _ ↦ p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih, List.length_cons, List.range_succ_eq_map, List.mapM_cons,
      List.mapM_map]; rfl

/-- **Flock's verifier as its reads**, then pure. -/
theorem verifyWalked_eq (κ : Nat) (c' : E) :
    (verifyWalked (keccakR1csLogSize + κ) skip c' : ChannelM m (List E × List E)) = (do
      let coset ← nextScalars (S := E) (M := ChannelM m) 8
      let z ← Channel.sample (S := E) (M := ChannelM m)
      let zc ← (List.range (14 + κ)).mapM fun _ ↦ sumcheckRound (m := m) 3 false
      let vab ← nextScalars (S := E) (M := ChannelM m) 2
      let alpha ← Channel.sample (S := E) (M := ChannelM m)
      let lc ← (List.range 11).mapM fun _ ↦ sumcheckRound (m := m) 3 false
      let slices ← nextScalars (S := E) (M := ChannelM m) 64
      Channel.requireZero (S := E) (M := ChannelM m) (flockTermE κ c' coset z zc vab alpha lc slices)
      pure (flockOutE κ c' coset z zc vab alpha lc, slices)) := by
  unfold verifyWalked zerocheck lagrangeInterpolate sumcheck
  have hc : List.mapM (Channel.const (S := E) (M := ChannelM m)) Spec.Pi1.fixedChallenges =
      pure Spec.Pi1.fixedChallenges := mapM_congr_pure _ id (fun _ ↦ rfl) _
  have hl : (List.map some (Spec.Pi1.fixedChallenges ++
      squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges))).length = 14 + κ := by
    simp [length_squaresE, Spec.Pi1.fixedChallenges, keccakR1csLogSize, skip, nFixedChallenges]; omega
  simp only [hc, squares_eq, zero_eq, pure_bind, show (skip > 0) = True from by decide, ite_true,
    lagrangeWeights_eq, dot_eq, sumcheckDrawn_eq 3 (by norm_num), pow_eq, structuredTerminal_eq, add_eq, mul_eq,
    show 2 ^ skip = 8 from rfl, show 2 ^ (skip + 1) = 16 from rfl, show kBits = 64 from rfl]
  rw [mapM_const_range (List.map some (Spec.Pi1.fixedChallenges ++
      squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges))) (sumcheckRound 3 false), hl,
    mapM_const_range (List.replicate lincheckRounds (none : Option E)) (sumcheckRound 3 false),
    List.length_replicate, show lincheckRounds = 11 from rfl]
  rw [nextScalars_two]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-! ## Flock's reads as the chain program reads them -/

/-- A round's values and its first challenge. -/
def valsChal (x : UniSound.UMsg × List E) : List E × E := (x.1.2, x.2.headD 0)

theorem polyEval_eq_polyEvalE (l : List E) (x : E) : UniStatement.polyEval l x = polyEvalE l x := by
  simp [polyEvalE, UniStatement.polyEval, List.foldl_reverse]

theorem roundPolyE_eq_decodeMsg (c : E) (e : Option E) (vals : List E) :
    roundPolyE c e vals = FlockSound.Uni.decodeMsg c e vals := by
  cases e <;> rfl

theorem decodeSC_eq_sumcheckFold : ∀ (c : E) (es : List (Option E)) (d : UniSound.Done) (acc : Array E),
    d.length = es.length →
    (es.zip (d.map valsChal)).foldl
        (fun (s : Array E × E) ar ↦ (s.1.push ar.2.2, polyEvalE (roundPolyE s.2 ar.1 ar.2.1) ar.2.2)) (acc, c) =
      (acc ++ (FlockSound.Uni.decodeSC c es d).1.toArray, (FlockSound.Uni.decodeSC c es d).2)
  | c, [], [], acc, _ => by simp [FlockSound.Uni.decodeSC]
  | c, e :: es, r :: d, acc, h => by
    have h' : d.length = es.length := by simpa using h
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, decodeSC_eq_sumcheckFold _ es d _ h']
    simp only [FlockSound.Uni.decodeSC, valsChal, roundPolyE_eq_decodeMsg, ← polyEval_eq_polyEvalE]
    simp
  | _, [], _ :: _, _, h => absurd h (by simp)
  | _, _ :: _, [], _, h => absurd h (by simp)

theorem sumcheckFold_eq_decodeSC (c : E) (es : List (Option E)) (d : UniSound.Done) (h : d.length = es.length) :
    sumcheckFold es (d.map valsChal) c = FlockSound.Uni.decodeSC c es d := by
  unfold sumcheckFold
  rw [decodeSC_eq_sumcheckFold c es d #[] h]
  simp

theorem squaresE_succ (first : E) (n : Nat) : squaresE first (n + 1) = UniStatement.squares first (n + 1) := by
  have key : ∀ (l : List Nat) (acc : Array E) (x : E), ((l.foldl (fun (a : Array E × E) _ ↦
      (a.1.push (a.2 * a.2), a.2 * a.2)) (acc, x)).1) = acc ++ (UniStatement.squares (x * x) l.length).toArray := by
    intro l
    induction l with
    | nil => intro acc x; simp [UniStatement.squares]
    | cons a l ih =>
      intro acc x
      rw [List.foldl_cons, ih]
      simp [UniStatement.squares]
  simp only [squaresE, key, List.length_range]
  simp [UniStatement.squares]

/-- `squaresE` is `UniStatement.squares`. -/
theorem squaresE_eq (first : E) : ∀ n, squaresE first n = UniStatement.squares first n
  | 0 => rfl
  | n + 1 => squaresE_succ first n

theorem fixedChallenges_eq : Spec.Pi1.fixedChallenges = UniStatement.Flock.fixedChallenges := by
  simp only [fixedChallenges, phi_eq, pow_zero, pow_one, Nat.reducePow, UniStatement.Flock.fixedChallenges,
      UniSound.epow_eq_pow, List.cons.injEq, and_true, true_and]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem powE_two (a : E) : powE a 2 = UniStatement.epow a 2 := by
  rw [UniSound.epow_eq_pow]; simp [powE, powLoopE]; ring

theorem powE_three (a : E) : powE a 3 = UniStatement.epow a 3 := by
  rw [UniSound.epow_eq_pow]; simp [powE, powLoopE]; ring

theorem vFront4_eq (κ : Nat) (r0 r1 r4 : UniSound.UMsg × List E) (zc lc rest : UniSound.Done)
    (hzc : zc.length = 14 + κ) (hlc : lc.length = 11) :
    vFront4 κ (r0 :: r1 :: (zc ++ r4 :: (lc ++ rest))) =
      ((none, []), [r0.2.getD 3 0]) :: r1 :: (zc ++ r4 :: lc) := by
  unfold vFront4 roundAt
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, true_and]
  rw [show r1 :: (zc ++ r4 :: (lc ++ rest)) = (r1 :: (zc ++ r4 :: lc)) ++ rest by simp]
  exact List.take_left' (by simp [hzc, hlc]; omega)

theorem flockArgs_eq (κ : Nat) (c' : E) (coset : List E) (z : E) (zc : UniSound.Done) (hzc : zc.length = 14 + κ) :
    sumcheckFold ((Spec.Pi1.fixedChallenges ++ squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges)).map
        some) (zc.map valsChal) (UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset)) =
      FlockSound.Uni.decodeSC (UniStatement.Flock.lagrangeInterpolate 16 (List.replicate 8 0 ++ coset) z)
        ((UniStatement.Flock.fixedChallenges ++ UniStatement.squares c' (7 + κ)).map some) zc := by
  rw [sumcheckFold_eq_decodeSC _ _ _ (by
    simp [length_squaresE, hzc, Spec.Pi1.fixedChallenges, keccakR1csLogSize, skip, nFixedChallenges]; omega),
    fixedChallenges_eq, squaresE_eq,
    show keccakR1csLogSize + κ - skip - nFixedChallenges = 7 + κ by
      simp [keccakR1csLogSize, skip, nFixedChallenges]; omega]
  rfl

/-- **Flock's zero in the chain program is its reads'.** -/
theorem flockZeroE_eq (κ : Nat) (r0 r1 r4 : UniSound.UMsg × List E) (zc lc rest : UniSound.Done)
    (hzc : zc.length = 14 + κ) (hlc : lc.length = 11) (slices : List E) :
    flockZeroE κ (r0 :: r1 :: (zc ++ r4 :: (lc ++ rest))) slices =
      flockTermE κ (r0.2.getD 3 0) r1.1.2 (r1.2.headD 0) (zc.map valsChal) r4.1.2 (r4.2.headD 0) (lc.map valsChal)
        slices := by
  unfold flockZeroE
  rw [vFront4_eq κ r0 r1 r4 zc lc rest hzc hlc, UniKeccakSound.KF.kTerm_shape _ _ _ _ _ _ hzc hlc,
    UniKeccakSound.KF.sampRec3_cons]
  unfold UniKeccakSound.KF.kTermOf flockTermE
  simp only [List.headD_cons]
  rw [flockArgs_eq κ _ r1.1.2 (r1.2.headD 0) zc hzc, sumcheckFold_eq_decodeSC _ _ _ (by rw [List.length_replicate]; exact hlc),
    powE_two, powE_three]
  rfl

/-- **Flock's point in the chain program is its reads'.** -/
theorem flockPointE_eq (κ : Nat) (r0 r1 r4 : UniSound.UMsg × List E) (zc lc rest : UniSound.Done)
    (hzc : zc.length = 14 + κ) (hlc : lc.length = 11) :
    flockPointE κ (r0 :: r1 :: (zc ++ r4 :: (lc ++ rest))) =
      flockOutE κ (r0.2.getD 3 0) r1.1.2 (r1.2.headD 0) (zc.map valsChal) r4.1.2 (r4.2.headD 0) (lc.map valsChal) := by
  unfold flockPointE
  rw [vFront4_eq κ r0 r1 r4 zc lc rest hzc hlc]
  simp only [List.cons_append, List.append_assoc]
  rw [UniKeccakSound.KF.kOutT_shape _ _ _ _ _ _ _ hzc hlc, UniKeccakSound.KF.sampRec3_cons]
  unfold UniKeccakSound.KF.kOutOf flockOutE
  simp only [List.headD_cons]
  rw [flockArgs_eq κ _ r1.1.2 (r1.2.headD 0) zc hzc, sumcheckFold_eq_decodeSC _ _ _ (by rw [List.length_replicate]; exact hlc),
    powE_two, powE_three]
  rfl

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.verifyWalked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.verifyWalked_eq
