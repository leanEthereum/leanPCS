-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Shake.Semantics
import Base.Facts

@[expose] public section

/-!
# The ML-DSA circuit's Keccak-f computes Keccak-f[1600]

A state of sources *computes* a state of bits when its source for lane `i`, bit `z` computes bit `z` of lane `i`
(`StateComputes`). θ (`spec_theta`), ρ and π (`rhoPi_computes`, wiring), χ (`spec_chiStep`) and ι (`spec_iota`) of
`Gb.keccakF` compute their bit specifications in `Base.Keccak.KeccakBits`, loop by loop (`Spec.mapM_range`, one
gadget an index `64 i + z`); so does a round (`spec_round`) and, by induction on the round constants, Keccak-f
(`spec_keccakF`). `spec_keccakF_lanes`: when the input state's sources compute the bits of a state of lanes
`A val`, the output's compute those of `keccakF1600 (A val)` (`Base.Keccak.keccakF_bits`). The proofs follow
membership's (`Membership.F0.ChiCircuit.spec_keccakF`), over a ring of characteristic two and without row counts.
-/

namespace Mldsa.Shake

open Membership.F0.ChiCircuit
open Membership.F0.ChiCircuit.Builder (rhoPi State notG)
open Base.Keccak Spec.Keccak

variable {R : Type} [CommRing R] [CharP R 2]

/-! ## States and loops -/

/-- The state's sources compute the bits `S val`. -/
def StateComputes (b : Builder) (st : State) (S : (Src → R) → Bits) : Prop :=
  ∀ i < 25, ∀ z < 64, Computes b (st.get i z) fun val => S val i z

omit [CharP R 2] in
/-- `StateComputes` of states equal bit by bit. -/
theorem StateComputes.congr {b : Builder} {st : State} {S S' : (Src → R) → Bits} (hs : StateComputes b st S)
    (h : ∀ val, BitsEq (S val) (S' val)) : StateComputes b st S' :=
  fun i hi z hz => (hs i hi z hz).congr fun val _ => h val i hi z hz

/-- Lane `i`, bit `z` of a list's state. -/
theorem get_toArray {l : List Src} {i z : Nat} (h : 64 * i + z < l.length) :
    State.get l.toArray i z = l[64 * i + z] := by
  simp [State.get, Array.getD_eq_getD_getElem?, h]

/-- An in-range entry of a mapped range's array. -/
theorem getD_map_range_toArray {α : Type} (f : Nat → α) (n k : Nat) (d : α) (h : k < n) :
    ((List.range n).map f).toArray.getD k d = f k := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `(64 i + z) / 64 = i`, `z < 64`. -/
theorem div64 {i z : Nat} (hz : z < 64) : (64 * i + z) / 64 = i := by omega
/-- `(64 i + z) % 64 = z`, `z < 64`. -/
theorem mod64 {i z : Nat} (hz : z < 64) : (64 * i + z) % 64 = z := by omega

/-- The results of a loop over `64 n` indices, element `k` satisfying `P (k / 64) (k % 64)`, as a state of lanes:
bit `z` of lane `i` satisfies `P i z`. -/
theorem lanes_of_mapM {l : List Src} {n : Nat} {b : Builder} {P : Nat → Nat → Src → Builder → Prop}
    (hlen : l.length = 64 * n) (h : ∀ k (hk : k < l.length), P (k / 64) (k % 64) l[k] b) :
    ∀ i < n, ∀ z < 64, P i z (State.get l.toArray i z) b := by
  intro i hi z hz
  have hk : 64 * i + z < l.length := by rw [hlen]; omega
  rw [get_toArray hk]
  have := h _ hk
  rwa [div64 hz, mod64 hz] at this

/-! ## θ -/

/-- A chain of XORs (`foldlM` of `Gb.xor`): `init ⊕ f y₁ ⊕ f y₂ ⊕ …`. -/
theorem spec_xorChain (l : List Nat) (f : Nat → Src) (F : Nat → (Src → R) → Bool) :
    ∀ (init : Src) (I : (Src → R) → Bool) (b : Builder), Computes b init I →
      (∀ y ∈ l, Computes b (f y) (F y)) →
      Spec (l.foldlM (fun acc y => Gb.xor acc (f y)) init) b
        (fun o b' => Computes b' o fun val => l.foldl (fun acc y => acc ^^ F y val) (I val)) := by
  induction l with
  | nil => intro init I b hi _; exact Spec.pure hi
  | cons y l ih =>
    intro init I b hi hf
    rw [List.foldlM_cons]
    refine Spec.bind (computes_xor hi (hf y (by simp))) fun a b' he ha => ?_
    exact ih a _ b' ha fun y' hy' => (hf y' (by simp [hy'])).of_rowsExt he

/-- **θ** computes `KeccakBits.theta`. -/
theorem spec_theta {st : State} {S : (Src → R) → Bits} {b : Builder} (hs : StateComputes b st S) :
    Spec (Gb.theta st) b fun st' b' => StateComputes b' st' fun val => KeccakBits.theta (S val) := by
  unfold Gb.theta
  -- the column parities
  have hc := Spec.mapM_range (fun k => [1, 2, 3, 4].foldlM
      (fun acc y => Gb.xor acc (st.get (k / 64 + 5 * y) (k % 64))) (st.get (k / 64) (k % 64))) 320 b
    (fun k a b' => Computes b' a fun val => KeccakBits.thetaC (S val) (k / 64) (k % 64)) (fun _ => computes_mono _)
    (fun k hk b' he => spec_xorChain [1, 2, 3, 4] _ (fun y val => S val (k / 64 + 5 * y) (k % 64)) _ _ b'
      ((hs _ (by omega) _ (by omega)).of_rowsExt he)
      (fun y hy => (hs _ (by simp at hy; omega) _ (by omega)).of_rowsExt he))
  refine Spec.bind hc fun cs b1 he1 ⟨hlen1, hcs⟩ => ?_
  have hcs' := lanes_of_mapM (n := 5) (b := b1)
    (P := fun x z a b' => Computes b' a fun val => KeccakBits.thetaC (S val) x z) (by omega) hcs
  -- the mixes
  have hd := Spec.mapM_range (fun k => Gb.xor (State.get cs.toArray ((k / 64 + 4) % 5) (k % 64))
      (State.get cs.toArray ((k / 64 + 1) % 5) ((k % 64 + 63) % 64))) 320 b1
    (fun k a b' => Computes b' a fun val => KeccakBits.thetaD (S val) (k / 64) (k % 64)) (fun _ => computes_mono _)
    (fun k hk b' he => (computes_xor ((hcs' ((k / 64 + 4) % 5) (by omega) (k % 64) (by omega)).of_rowsExt he)
      ((hcs' ((k / 64 + 1) % 5) (by omega) ((k % 64 + 63) % 64) (by omega)).of_rowsExt he)).mono
      fun _ _ _ h => h)
  refine Spec.bind hd fun ds b2 he2 ⟨hlen2, hds⟩ => ?_
  have hds' := lanes_of_mapM (n := 5) (b := b2)
    (P := fun x z a b' => Computes b' a fun val => KeccakBits.thetaD (S val) x z) (by omega) hds
  -- the lanes
  have ha := Spec.mapM_range (fun k => Gb.xor (st.get (k / 64) (k % 64))
      (State.get ds.toArray (k / 64 % 5) (k % 64))) 1600 b2
    (fun k a b' => Computes b' a fun val => KeccakBits.theta (S val) (k / 64) (k % 64)) (fun _ => computes_mono _)
    (fun k hk b' he => (computes_xor ((hs (k / 64) (by omega) (k % 64) (by omega)).of_rowsExt
      ((he1.trans he2).trans he)) ((hds' (k / 64 % 5) (by omega) (k % 64) (by omega)).of_rowsExt he)).mono
      fun _ _ _ h => h)
  refine Spec.bind ha fun as b3 _ ⟨hlen3, has⟩ => Spec.pure ?_
  exact lanes_of_mapM (n := 25) (b := b3)
    (P := fun x z a b' => Computes b' a fun val => KeccakBits.theta (S val) x z) (by omega) has

/-! ## ρ and π -/

omit [CharP R 2] in
/-- **ρ and π** (wiring only) compute `KeccakBits.rhoPi`. -/
theorem rhoPi_computes {st : State} {S : (Src → R) → Bits} {b : Builder} (hs : StateComputes b st S) :
    StateComputes b (rhoPi st) fun val => KeccakBits.rhoPi (S val) := by
  intro j hj z hz
  have hk : 64 * j + z < 1600 := by omega
  simp only [rhoPi, State.get]
  rw [getD_map_range_toArray _ _ _ _ hk, div64 hz, mod64 hz]
  exact hs _ (piInv_lt j hj) _ (mod64_lt _)

/-! ## χ -/

/-- **χ** computes `KeccakBits.chi`. -/
theorem spec_chiStep {st : State} {S : (Src → R) → Bits} {b : Builder} (hs : StateComputes b st S) :
    Spec (Gb.chiStep st) b fun st' b' => StateComputes b' st' fun val => KeccakBits.chi (S val) := by
  unfold Gb.chiStep
  have ha := Spec.mapM_range (fun k => Gb.chi (st.get (k / 64) (k % 64))
      (st.get ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (k % 64))
      (st.get ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (k % 64))) 1600 b
    (fun k a b' => Computes b' a fun val => KeccakBits.chi (S val) (k / 64) (k % 64)) (fun _ => computes_mono _)
    (fun k hk b' he => (computes_chi ((hs (k / 64) (by omega) (k % 64) (by omega)).of_rowsExt he)
      ((hs ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (by omega) (k % 64) (by omega)).of_rowsExt he)
      ((hs ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (by omega) (k % 64) (by omega)).of_rowsExt he)).mono
      fun _ _ _ h => h)
  refine Spec.bind ha fun as b1 _ ⟨hlen1, has⟩ => Spec.pure ?_
  exact lanes_of_mapM (n := 25) (b := b1)
    (P := fun x z a b' => Computes b' a fun val => KeccakBits.chi (S val) x z) (by omega) has

/-! ## ι -/

/-- **ι** computes `KeccakBits.iota`. -/
theorem spec_iota {st : State} {S : (Src → R) → Bits} {b : Builder} (rc : UInt64) (hs : StateComputes b st S) :
    Spec (Gb.iota st rc) b fun st' b' => StateComputes b' st' fun val => KeccakBits.iota rc (S val) := by
  unfold Gb.iota
  have ha := Spec.mapM_range (fun z => if rc.toNat.testBit z then notG (st.get 0 z) else pure (st.get 0 z))
    64 b (fun z a b' => Computes b' a fun val => KeccakBits.iota rc (S val) 0 z) (fun _ => computes_mono _)
    (fun z hz b' he => by
      have h0 := (hs 0 (by omega) z hz).of_rowsExt he
      by_cases hr : rc.toNat.testBit z
      · simp only [hr, ite_true]
        exact (computes_notG h0).mono fun a b'' _ ha => ha.congr fun val _ => by
          simp [KeccakBits.iota, ← testBit_toNat64, hr]
      · simp only [hr]
        exact Spec.pure (h0.congr fun val _ => by simp [KeccakBits.iota, ← testBit_toNat64, hr]))
  refine Spec.bind ha fun ls b1 he1 ⟨hlen1, hls⟩ => Spec.pure fun i hi z hz => ?_
  have get_eq : State.get ((List.range 1600).map fun k =>
      if k < 64 then ls.toArray.getD k .zero else st.getD k .zero).toArray i z =
      if i = 0 then ls.getD z .zero else st.get i z := by
    simp only [State.get]
    rw [getD_map_range_toArray _ _ _ _ (by omega)]
    by_cases h0 : i = 0
    · subst h0; simp only [Nat.mul_zero, Nat.zero_add, hz, ite_true]; exact Base.toArray_getD _ _ _
    · have : ¬ 64 * i + z < 64 := by omega
      simp only [this, ite_false, h0]
  rw [get_eq]
  by_cases h0 : i = 0
  · subst h0
    simp only [ite_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hls z (by omega)
  · simp only [h0, ite_false]
    exact ((hs i hi z hz).of_rowsExt he1).congr fun val _ => by simp [KeccakBits.iota, h0]

/-! ## A round and the permutation -/

/-- **A round** computes `KeccakBits.round`. -/
theorem spec_round {st : State} {S : (Src → R) → Bits} {b : Builder} (rc : UInt64) (hs : StateComputes b st S) :
    Spec (Gb.round st rc) b fun st' b' => StateComputes b' st' fun val => KeccakBits.round (S val) rc := by
  unfold Gb.round
  refine Spec.bind (spec_theta hs) fun a b1 _ ha => ?_
  refine Spec.bind (spec_chiStep (rhoPi_computes ha)) fun c b2 _ hc => ?_
  exact spec_iota rc hc

/-- **Keccak-f[1600]** (`Gb::keccak_f`) computes `KeccakBits.keccakF`, round by round. -/
theorem spec_keccakF {st : State} {S : (Src → R) → Bits} {b : Builder} (hs : StateComputes b st S) :
    Spec (Gb.keccakF st) b fun st' b' => StateComputes b' st' fun val => KeccakBits.keccakF (S val) := by
  suffices ∀ (rcs : List UInt64) (st : State) (S : (Src → R) → Bits) (b : Builder), StateComputes b st S →
      Spec (rcs.foldlM Gb.round st) b fun st' b' => StateComputes b' st' fun val => rcs.foldl KeccakBits.round (S val)
    from this keccakRC st S b hs
  intro rcs
  induction rcs with
  | nil => intro st S b hs; exact Spec.pure hs
  | cons rc rcs ih =>
    intro st S b hs
    rw [List.foldlM_cons]
    exact Spec.bind (spec_round rc hs) fun a b1 _ ha => ih a _ b1 ha

/-- **Keccak-f[1600] on lanes**: when the input's sources compute the bits of the lanes `A val`, the output's compute
those of `keccakF1600 (A val)`. -/
theorem spec_keccakF_lanes {st : State} {A : (Src → R) → KeccakState} {b : Builder}
    (hs : StateComputes b st fun val => laneBits (A val)) :
    Spec (Gb.keccakF st) b fun st' b' => StateComputes b' st' fun val => laneBits (keccakF1600 (A val)) :=
  (spec_keccakF hs).mono fun _ _ _ h => h.congr fun val i hi z hz => (keccakF_bits (A val) i hi z hz).symm

end Mldsa.Shake

end
