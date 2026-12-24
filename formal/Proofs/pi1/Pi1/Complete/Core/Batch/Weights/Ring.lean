-- New here: the prover's ring-switch weight (`Spec.Pi1.Prover.ringCoefficients`, `linearImages`, `applyLinear`) as
-- the map `Φ(x) = Σ_k d_k x^(2^k)` of the map's tower-order coefficients.
module

public import Pi1.Complete.Core.Batch.Cube
public import Pi1.Ids.BWeight

/-!
# The prover's ring-switch map

* **`ringCoefficients_getD`**: `ringCoefficients map` holds the map's tower-order coefficients `d_k`
  (`UniStatement.Flock.towerCoefficients`): its stages, run on the 64 unit vectors, project coordinate by coordinate
  to the verifier's stages (`Pi1.Ids.TowerNet.twStage`) on a unit vector (`stages_loop`);
* **`applyLinear_linearImages`**: the map applied from its 192 basis images is `Φ(x) = Σ_k c_k x^(2^k)`, since `Φ` is
  additive (characteristic two) and `x` is the sum of its set bits' basis words;
* **`ringEntry_eq`**: at an eq product of a cube point, `Φ` is `Σ_k d_k Π_m (bit ? p_m^(2^k) : 1 + p_m^(2^k))`.
-/

@[expose] public section

namespace Pi1.Complete.Weights

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Finset Pi1.Ids.TowerNet

/-! ## The coefficients -/

/-- `ringCoefficients`' stage step, on the coefficients' vectors. -/
def vStep (j : ℕ) (b : E × Array (Array E)) (kk : ℕ) : E × Array (Array E) :=
  let power := if kk * (2 * 2 ^ j) > 0 then Tower.frob b.1 (2 * 2 ^ j) else b.1
  (power, b.2.set! (kk * (2 * 2 ^ j)) (Array.ofFn (n := Tower.kBits) fun i ↦
    (b.2.getD (kk * (2 * 2 ^ j)) #[]).getD i.val 0 + power * (b.2.getD (kk * (2 * 2 ^ j) + 2 ^ j) #[]).getD i.val 0))

/-- `ringCoefficients`' stage `j`. -/
def vStage (map : List E) (g : Array (Array E)) (j : ℕ) : Array (Array E) :=
  ((List.range (Tower.kBits / (2 * 2 ^ j))).foldl (vStep j) (map.getD j 0, g)).2

/-- The unit vectors. -/
def units : Array (Array E) :=
  (Array.range Tower.kBits).map fun k ↦ (Array.replicate Tower.kBits (0 : E)).set! k 1

theorem ringCoefficients_eq (map : List E) :
    Spec.Pi1.Prover.ringCoefficients map = ((List.range Tower.stages).foldl (vStage map) units).getD 0 #[] := by
  unfold Spec.Pi1.Prover.ringCoefficients
  dsimp only
  rw [foldl_congr' _ (vStage map) ?_]
  · rfl
  · intro g j
    unfold vStage
    rfl

/-- Coordinate `i` of each vector. -/
def proj (i : ℕ) (g : Array (Array E)) : Array E := g.map (·.getD i 0)

theorem getD_proj (i : ℕ) (g : Array (Array E)) (k : ℕ) : (proj i g).getD k 0 = (g.getD k #[]).getD i 0 := by
  unfold proj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases g[k]? <;> simp

theorem kBits_eq : Tower.kBits = 64 := rfl

theorem proj_vStep (i : ℕ) (hi : i < 64) (j : ℕ) (b : E × Array (Array E)) (kk : ℕ) :
    ((vStep j b kk).1, proj i (vStep j b kk).2) = tw2 j (b.1, proj i b.2) kk := by
  obtain ⟨p, g⟩ := b
  unfold vStep tw2
  dsimp only
  refine Prod.ext rfl ?_
  dsimp only
  rw [getD_proj, getD_proj]
  unfold proj
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]
  refine congrArg (Array.setIfInBounds (Array.map (fun x ↦ x.getD i 0) g) (kk * (2 * 2 ^ j))) ?_
  rw [FlockSound.Uni.getD_ofFn]
  simp only [show i < Tower.kBits from hi, ↓reduceDIte]

theorem proj_foldl_vStep (i : ℕ) (hi : i < 64) (j : ℕ) :
    ∀ (l : List ℕ) (b : E × Array (Array E)),
      ((l.foldl (vStep j) b).1, proj i (l.foldl (vStep j) b).2) = l.foldl (tw2 j) (b.1, proj i b.2)
  | [], _ => rfl
  | kk :: l, b => by
    rw [List.foldl_cons, List.foldl_cons, proj_foldl_vStep i hi j l, proj_vStep i hi j b kk]

theorem proj_vStage (i : ℕ) (hi : i < 64) (map : List E) (g : Array (Array E)) (j : ℕ) :
    proj i (vStage map g j) = twStage map (proj i g) j := by
  unfold vStage twStage
  rw [kBits_eq]
  exact congrArg Prod.snd (proj_foldl_vStep i hi j (List.range (64 / (2 * 2 ^ j))) (map.getD j 0, g))

theorem proj_stages (i : ℕ) (hi : i < 64) (map : List E) :
    ∀ (l : List ℕ) (g : Array (Array E)), proj i (l.foldl (vStage map) g) = l.foldl (twStage map) (proj i g)
  | [], _ => rfl
  | j :: l, g => by rw [List.foldl_cons, List.foldl_cons, proj_stages i hi map l, proj_vStage i hi]

theorem size_units : units.size = 64 := by
  unfold units
  rw [Array.size_map, Array.size_range, kBits_eq]

theorem getD_units (k : ℕ) (hk : k < 64) : units.getD k #[] = (Array.replicate 64 (0 : E)).set! k 1 := by
  unfold units
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, kBits_eq]
  simp only [hk, ↓reduceIte, Option.map_some, Option.getD_some]

theorem size_proj_units (i : ℕ) : (proj i units).size = 64 := by rw [proj, Array.size_map, size_units]

theorem getD_proj_units (i : ℕ) (hi : i < 64) (k : ℕ) : (proj i units).getD k 0 = if k = i then 1 else 0 := by
  rw [getD_proj]
  by_cases hk : k < 64
  · rw [getD_units k hk, FlockSound.Uni.getD_set!, Array.size_replicate]
    by_cases hki : k = i
    · subst hki; simp [hk]
    · simp only [hki, false_and, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi,
        Option.getD_some]
  · have : units.getD k #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [size_units]; omega)]
      rfl
    rw [this, ite_eq_right (show k ≠ i by omega)]
    rfl

/-- **`ringCoefficients` holds the map's tower-order coefficients.** -/
theorem ringCoefficients_getD (map : List E) (i : ℕ) (hi : i < 64) :
    (Spec.Pi1.Prover.ringCoefficients map).getD i 0 = (UniStatement.Flock.towerCoefficients map).getD i 0 := by
  rw [ringCoefficients_eq, ← getD_proj, proj_stages i hi, show Tower.stages = 6 from rfl]
  obtain ⟨-, h⟩ := stages_loop map (proj i units) (size_proj_units i) 6 le_rfl
  rw [h 0 (by norm_num) (by simp), twSum]
  rw [Finset.sum_eq_single i]
  · rw [getD_proj_units i hi, zero_add]
    simp only [↓reduceIte, mul_one]
    rw [towP_eq_coefD, FlockSound.Uni.towerCoefficients_getD map i hi]
  · intro t _ hti
    rw [getD_proj_units i hi, zero_add]
    simp [hti]
  · intro h; exact absurd (Finset.mem_range.mpr (show i < 2 ^ 6 by norm_num; omega)) h

/-- The coefficients' vectors keep `64` entries of `64` words. -/
def Inv64 (g : Array (Array E)) : Prop := g.size = 64 ∧ ∀ k < 64, (g.getD k #[]).size = 64

theorem inv64_vStep (j : ℕ) (b : E × Array (Array E)) (kk : ℕ) (h : Inv64 b.2) : Inv64 (vStep j b kk).2 := by
  unfold vStep
  dsimp only
  refine ⟨by rw [FlockSound.Uni.size_set!, h.1], fun k hk ↦ ?_⟩
  rw [FlockSound.Uni.getD_set!]
  by_cases hc : kk * (2 * 2 ^ j) = k ∧ kk * (2 * 2 ^ j) < b.2.size
  · rw [ite_eq_left hc]; exact Array.size_ofFn.trans kBits_eq
  · rw [ite_eq_right hc]; exact h.2 k hk

theorem inv64_foldl_vStep (j : ℕ) : ∀ (l : List ℕ) (b : E × Array (Array E)), Inv64 b.2 →
    Inv64 (l.foldl (vStep j) b).2
  | [], _, h => h
  | kk :: l, b, h => by rw [List.foldl_cons]; exact inv64_foldl_vStep j l _ (inv64_vStep j b kk h)

theorem inv64_stages (map : List E) : ∀ (l : List ℕ) (g : Array (Array E)), Inv64 g →
    Inv64 (l.foldl (vStage map) g)
  | [], _, h => h
  | j :: l, g, h => by
    rw [List.foldl_cons]
    exact inv64_stages map l _ (inv64_foldl_vStep j _ (map.getD j 0, g) h)

theorem inv64_units : Inv64 units :=
  ⟨size_units, fun k hk ↦ by rw [getD_units k hk, FlockSound.Uni.size_set!, Array.size_replicate]⟩

theorem size_ringCoefficients (map : List E) : (Spec.Pi1.Prover.ringCoefficients map).size = 64 := by
  rw [ringCoefficients_eq]
  exact (inv64_stages map _ units inv64_units).2 0 (by norm_num)

/-! ## The map from its basis images -/

/-- **`Φ(x) = Σ_k c_k x^(2^k)`** of a coefficients' array. -/
def phi (c : Array E) (x : E) : E := ∑ k ∈ range c.size, c.getD k 0 * x ^ 2 ^ k

theorem phi_add (c : Array E) (x y : E) : phi c (x + y) = phi c x + phi c y := by
  unfold phi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_pow_char_pow (R := E) (p := 2), mul_add]

theorem phi_zero (c : Array E) : phi c 0 = 0 := by
  unfold phi
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [zero_pow (by positivity), mul_zero]

theorem foldl_image (x acc : E) : ∀ (l : List E),
    l.foldl (fun (b : E × E) c ↦ (b.1 * b.1, b.2 + c * b.1)) (x, acc) =
      (x ^ 2 ^ l.length, acc + ∑ k ∈ range l.length, l.getD k 0 * x ^ 2 ^ k)
  | [] => by simp
  | c :: l => by
    rw [List.foldl_cons]
    have := foldl_image (x * x) (acc + c * x) l
    rw [this]
    refine Prod.ext ?_ ?_
    · simp only [List.length_cons, ← sq, ← pow_mul, ← pow_succ']
    · simp only [List.length_cons]
      rw [Finset.sum_range_succ', List.getD_cons_zero, pow_zero, pow_one]
      have h : ∀ k, (x * x) ^ 2 ^ k = x ^ 2 ^ (k + 1) := fun k ↦ by rw [← sq, ← pow_mul, ← pow_succ']
      simp only [h, List.getD_cons_succ]
      ring

/-- **A basis image** is `Φ` of the basis word. -/
theorem getD_linearImages (c : Array E) (b : ℕ) (hb : b < 192) :
    (Spec.Pi1.Prover.linearImages c).getD b 0 = phi c (Spec.Pi1.Prover.bitBasis b) := by
  unfold Spec.Pi1.Prover.linearImages
  rw [FlockSound.Uni.getD_ofFn]
  simp only [hb, ↓reduceDIte]
  rw [← Array.foldl_toList, foldl_image, zero_add, Array.length_toList, phi]
  dsimp only
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-! ### `K` as its bits -/

/-- The word of a lane at limb `l`. -/
def emb (l : ℕ) (a : K) : E := if l = 0 then ⟨a, 0, 0⟩ else if l = 1 then ⟨0, a, 0⟩ else ⟨0, 0, a⟩

theorem emb_add (l : ℕ) (a b : K) : emb l (a + b) = emb l a + emb l b := by
  unfold emb
  split_ifs <;> rw [E.add_def] <;> apply E.ext_c <;> simp

theorem emb_zero (l : ℕ) : emb l 0 = 0 := by
  unfold emb
  split_ifs <;> rw [E.zero_def]

theorem bitBasis_eq (l i : ℕ) (hi : i < 64) :
    Spec.Pi1.Prover.bitBasis (64 * l + i) = emb l (K.ofLane ((1 : UInt64) <<< i.toUInt64)) := by
  unfold Spec.Pi1.Prover.bitBasis emb
  have h1 : (64 * l + i) / 64 = l := by omega
  have h2 : (64 * l + i) % 64 = i := by omega
  rw [h1, h2]

theorem toNat_toUInt64_mod (i : ℕ) (hi : i < 64) : i.toUInt64.toNat % 64 = i := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

theorem toNat_shift (i : ℕ) (hi : i < 64) : ((1 : UInt64) <<< i.toUInt64).toNat = 2 ^ i := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64_mod i hi, UInt64.toNat_one, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)]

theorem ofLane_add (a b : UInt64) : K.ofLane a + K.ofLane b = K.ofLane (a ^^^ b) := rfl

theorem testBit_lane (w : UInt64) (i : ℕ) (hi : i < 64) :
    ((w >>> i.toUInt64) &&& 1 = 1) ↔ w.toNat.testBit i = true := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_toUInt64_mod i hi, UInt64.toNat_one,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]

/-- `applyLinear`'s fold over one lane. -/
def limbF (images : Array E) (base : ℕ) (lane : UInt64) (acc : E) : E :=
  Nat.fold 64 (fun i _ acc ↦ if (lane >>> i.toUInt64) &&& 1 = 1 then acc + images.getD (base + i) 0 else acc) acc

theorem applyLinear_eq (images : Array E) (x : E) :
    Spec.Pi1.Prover.applyLinear images x = limbF images 128 x.c2.lane (limbF images 64 x.c1.lane
      (limbF images 0 x.c0.lane 0)) := rfl

theorem mod_pow_succ_bit (x n : ℕ) : x % 2 ^ (n + 1) = x % 2 ^ n + (if x.testBit n then 2 ^ n else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]

/-- **A lane's fold over its bits**: the images of its set bits summed. -/
theorem limbFold (c : Array E) (l base : ℕ) (hl : l < 3) (hbase : base = 64 * l) (w : UInt64) (acc : E) :
    ∀ n ≤ 64, Nat.fold n (fun i _ acc ↦
      if (w >>> i.toUInt64) &&& 1 = 1 then acc + (Spec.Pi1.Prover.linearImages c).getD (base + i) 0 else acc) acc =
      acc + phi c (emb l (K.ofLane (UInt64.ofNat (w.toNat % 2 ^ n))))
  | 0, _ => by
    rw [Nat.fold_zero, pow_zero, Nat.mod_one, show K.ofLane (UInt64.ofNat 0) = 0 from rfl, emb_zero, phi_zero,
      add_zero]
  | n + 1, hn => by
    rw [Nat.fold_succ, limbFold c l base hl hbase w acc n (by omega), mod_pow_succ_bit]
    by_cases hb : w.toNat.testBit n = true
    · rw [ite_eq_left ((testBit_lane w n (by omega)).mpr hb), getD_linearImages c _ (by omega), hbase,
        bitBasis_eq l n (by omega), add_assoc, ← phi_add, ← emb_add, ofLane_add]
      simp only [hb, ↓reduceIte]
      congr 4
      apply UInt64.toNat_inj.mp
      have hlt : w.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
      have h64 : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [UInt64.toNat_xor, UInt64.toNat_ofNat', toNat_shift n (by omega), UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show w.toNat % 2 ^ n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show w.toNat % 2 ^ n + 2 ^ n < 2 ^ 64 by omega), Nat.xor_comm,
        ← Heap.add_eq_xor_of_dvd (dvd_refl _) hlt, Nat.add_comm]
    · have hb' : w.toNat.testBit n = false := by simpa using hb
      rw [ite_eq_right (fun h ↦ hb ((testBit_lane w n (by omega)).mp h))]
      simp [hb']

theorem lane_eq (w : UInt64) : K.ofLane (UInt64.ofNat (w.toNat % 2 ^ 64)) = K.ofLane w := by
  rw [Nat.mod_eq_of_lt (UInt64.toNat_lt w), UInt64.ofNat_toNat]

theorem limbF_eq (c : Array E) (l base : ℕ) (hl : l < 3) (hbase : base = 64 * l) (w : UInt64) (acc : E) :
    limbF (Spec.Pi1.Prover.linearImages c) base w acc = acc + phi c (emb l (K.ofLane w)) := by
  rw [limbF, limbFold c l base hl hbase w acc 64 le_rfl, lane_eq]

/-- **The map applied from its basis images** is `Φ`. -/
theorem applyLinear_linearImages (c : Array E) (x : E) :
    Spec.Pi1.Prover.applyLinear (Spec.Pi1.Prover.linearImages c) x = phi c x := by
  rw [applyLinear_eq, limbF_eq c 0 0 (by norm_num) rfl, limbF_eq c 1 64 (by norm_num) rfl,
    limbF_eq c 2 128 (by norm_num) rfl, zero_add, ← phi_add, ← phi_add]
  congr 1
  unfold emb
  simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  rw [E.add_def, E.add_def]
  apply E.ext_c <;> simp

/-! ## At an eq product -/

theorem frob_one_add (x : E) (k : ℕ) : (1 + x) ^ 2 ^ k = 1 + x ^ 2 ^ k := by
  rw [add_pow_char_pow (R := E) (p := 2), one_pow]

/-- **`Φ` at an eq product** of a point at the bits of `i`. -/
theorem phi_eqProd (map p : List E) (i : ℕ) :
    phi (Spec.Pi1.Prover.ringCoefficients map) (eqProd p i) =
      ∑ k ∈ range 64, (UniStatement.Flock.towerCoefficients map).getD k 0 *
        ∏ m ∈ range p.length, (if i.testBit m then UniStatement.sqn (p.getD m 0) k
          else 1 + UniStatement.sqn (p.getD m 0) k) := by
  unfold phi
  rw [size_ringCoefficients]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ringCoefficients_getD map k (Finset.mem_range.mp hk), eqProd, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  split_ifs
  · rw [FlockSound.Uni.sqn_eq]
  · rw [frob_one_add, FlockSound.Uni.sqn_eq]

end Pi1.Complete.Weights

end

/-- info: 'Pi1.Complete.Weights.ringCoefficients_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.ringCoefficients_getD

/-- info: 'Pi1.Complete.Weights.applyLinear_linearImages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.applyLinear_linearImages

/-- info: 'Pi1.Complete.Weights.phi_eqProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.phi_eqProd
