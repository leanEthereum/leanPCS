-- New here: the Keccak-f block's witness holds its ports.
module

public import Pi1.Complete.Core.Trace.Copies.Keccak

/-!
# The block's ports

`Spec.Pi1.FlockBlock.blockWords input` (`build_block_witness`'s `z`, `2^11` words) holds the input lane `l` at its
input port's word `4l + 2` (`blockWords_in`) and Keccak-f[1600] of the input's lane `l` at its output port's word
`4l` (`blockWords_out`): no later write touches the input port, and the last round writes the output port.
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Spec.Pi1.Keccak

/-! ## Writes -/

/-- `set!` at `i` leaves any other word. -/
theorem getD_set!_ne (z : Array UInt64) {i w : ℕ} (x : UInt64) (h : i ≠ w) :
    (z.set! i x)[w]?.getD 0 = z[w]?.getD 0 := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

/-- `set!` in range reads back the value. -/
theorem getD_set!_eq (z : Array UInt64) {w : ℕ} (x : UInt64) (h : w < z.size) :
    (z.set! w x)[w]?.getD 0 = x := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt h]; rfl

/-- One step of a loop of two writes. -/
def write2 (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) (z : Array UInt64) (i : ℕ) :
    Array UInt64 :=
  (z.set! (f1 i) (g1 i)).set! (f2 i) (g2 i)

/-- A loop of two writes keeps the size. -/
theorem size_write2 (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) :
    ∀ (L : List ℕ) (z : Array UInt64), (L.foldl (write2 f1 g1 f2 g2) z).size = z.size
  | [], _ => rfl
  | i :: L, z => by
    rw [List.foldl_cons, size_write2 f1 g1 f2 g2 L]
    simp [write2]

/-- Writes elsewhere leave a word. -/
theorem write2_other (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) (w : ℕ) :
    ∀ (L : List ℕ) (z : Array UInt64), (∀ i ∈ L, f1 i ≠ w ∧ f2 i ≠ w) →
      (L.foldl (write2 f1 g1 f2 g2) z)[w]?.getD 0 = z[w]?.getD 0
  | [], _, _ => rfl
  | i :: L, z, h => by
    rw [List.foldl_cons, write2_other f1 g1 f2 g2 w L _ (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)), write2,
      getD_set!_ne _ _ (h i List.mem_cons_self).2, getD_set!_ne _ _ (h i List.mem_cons_self).1]

/-- The last write to a word is the one read. -/
theorem write2_hit (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) :
    ∀ (L : List ℕ) (z : Array UInt64) (s : ℕ), s ∈ L → L.Nodup → (∀ i ∈ L, f2 i = f2 s → i = s) →
      (∀ i ∈ L, f1 i ≠ f2 s) → f2 s < z.size → (L.foldl (write2 f1 g1 f2 g2) z)[f2 s]?.getD 0 = g2 s
  | [], _, _, h, _, _, _, _ => absurd h List.not_mem_nil
  | i :: L, z, s, hs, hnd, hinj, h1, hlt => by
    rw [List.foldl_cons]
    by_cases hsi : s = i
    · subst hsi
      rw [write2_other f1 g1 f2 g2 (f2 s) L _ (fun k hk ↦ ⟨h1 k (List.mem_cons_of_mem _ hk),
        fun e ↦ (List.nodup_cons.mp hnd).1 (hinj k (List.mem_cons_of_mem _ hk) e ▸ hk)⟩), write2,
        getD_set!_eq _ _ (by simpa using hlt)]
    · have hs' : s ∈ L := (List.mem_cons.mp hs).resolve_left hsi
      exact write2_hit f1 g1 f2 g2 L _ s hs' (List.nodup_cons.mp hnd).2
        (fun k hk e ↦ hinj k (List.mem_cons_of_mem _ hk) e) (fun k hk ↦ h1 k (List.mem_cons_of_mem _ hk))
        (by simpa [write2] using hlt)

/-- One step of a loop of one write. -/
def write1 (f : ℕ → ℕ) (g : ℕ → UInt64) (z : Array UInt64) (i : ℕ) : Array UInt64 := z.set! (f i) (g i)

/-- A loop of writes keeps the size. -/
theorem size_write1 (f : ℕ → ℕ) (g : ℕ → UInt64) :
    ∀ (L : List ℕ) (z : Array UInt64), (L.foldl (write1 f g) z).size = z.size
  | [], _ => rfl
  | i :: L, z => by
    rw [List.foldl_cons, size_write1 f g L]
    simp [write1]

/-- A word no write targets is unchanged. -/
theorem write1_other (f : ℕ → ℕ) (g : ℕ → UInt64) (w : ℕ) :
    ∀ (L : List ℕ) (z : Array UInt64), (∀ i ∈ L, f i ≠ w) →
      (L.foldl (write1 f g) z)[w]?.getD 0 = z[w]?.getD 0
  | [], _, _ => rfl
  | i :: L, z, h => by
    rw [List.foldl_cons, write1_other f g w L _ (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)), write1,
      getD_set!_ne _ _ (h i List.mem_cons_self)]

/-- A word only write `s` targets holds `g s`. -/
theorem write1_hit (f : ℕ → ℕ) (g : ℕ → UInt64) :
    ∀ (L : List ℕ) (z : Array UInt64) (s : ℕ), s ∈ L → L.Nodup → (∀ i ∈ L, f i = f s → i = s) →
      f s < z.size → (L.foldl (write1 f g) z)[f s]?.getD 0 = g s
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | i :: L, z, s, hs, hnd, hinj, hlt => by
    rw [List.foldl_cons]
    by_cases hsi : s = i
    · subst hsi
      rw [write1_other f g (f s) L _ (fun k hk e ↦ (List.nodup_cons.mp hnd).1 (hinj k (List.mem_cons_of_mem _ hk) e ▸ hk)),
        write1, getD_set!_eq _ _ hlt]
    · have hs' : s ∈ L := (List.mem_cons.mp hs).resolve_left hsi
      exact write1_hit f g L _ s hs' (List.nodup_cons.mp hnd).2
        (fun k hk e ↦ hinj k (List.mem_cons_of_mem _ hk) e) (by simpa [write1] using hlt)

/-! ## `blockWords` as loops -/

/-- One round of `build_block_witness`: `t_j` and `A_j` written, the state moved on. -/
def roundStep (zs : Array UInt64 × Array UInt64) (j : ℕ) : Array UInt64 × Array UInt64 :=
  match round zs.2 j with
  | (_, t, out) =>
    ((List.range lanes).foldl (fun z l ↦ (z.set! (tWord j l) t[l]!).set! (stateWord (j : Int) l) out[l]!) zs.1,
      out)

/-- The words before the rounds: the constant rows, the input port. -/
def preWords (input : Array UInt64) : Array UInt64 :=
  let z0 := (List.range quads).foldl (write1 (fun q ↦ portWord q roleY) fun _ ↦ 1) (Array.replicate words 0)
  let z1 := (z0.set! (portWord xQuad roleX) 2).set! (portWord xQuad roleV) 2
  (List.range lanes).foldl (write1 (fun l ↦ portWord l roleC) fun l ↦ input[l]!) z1

/-- `build_block_witness` as loops. -/
def bw (input : Array UInt64) : Array UInt64 :=
  let zs := (List.range rounds).foldl roundStep (preWords input, input)
  (List.range lanes).foldl (write1 (fun l ↦ portWord l roleV) fun l ↦ zs.2[l]!) zs.1

/-- `blockWords` is its loop form `bw`, with `Id.run` left folded (unfolding it by `simp` costs the kernel minutes). -/
theorem blockWords_eq_bw (input : Array UInt64) : blockWords input = bw input := by
  unfold blockWords bw roundStep preWords write1
  simp only [pure_bind, List.forIn_pure_yield_eq_foldl]
  rfl

/-- `roundStep` writes round `j`'s products and output lanes. -/
theorem roundStep_eq (zs : Array UInt64 × Array UInt64) (j : ℕ) :
    roundStep zs j = ((List.range lanes).foldl (write2 (tWord j) (fun l ↦ (round zs.2 j).2.1[l]!)
      (stateWord (j : Int)) (fun l ↦ (round zs.2 j).2.2[l]!)) zs.1, (round zs.2 j).2.2) := by
  unfold roundStep
  rcases h : round zs.2 j with ⟨b, t, out⟩
  rfl

/-- `A_j`'s word for a round `j`. -/
theorem stateWord_nat (j l : ℕ) :
    stateWord (j : Int) l = if j = 23 then 4 * l else 64 * (j + 2) + 32 + l := by
  simp only [stateWord, portWord, roleX, rounds]
  have h0 : ¬ ((j : Int) < 0) := by omega
  simp only [h0, ↓reduceIte, Int.toNat_natCast]
  by_cases hj : j = 23
  · subst hj; rfl
  · have : j ≠ 24 - 1 := by omega
    simp [hj]

/-- The round steps' state is the fold of the rounds' outputs. -/
theorem roundSteps_snd (L : List ℕ) : ∀ zs : Array UInt64 × Array UInt64,
    (L.foldl roundStep zs).2 = L.foldl (fun s j ↦ (round s j).2.2) zs.2 := by
  induction L with
  | nil => intro _; rfl
  | cons j L ih => intro zs; rw [List.foldl_cons, List.foldl_cons, ih]; rfl

/-- The round steps keep the size of the words. -/
theorem roundSteps_size (L : List ℕ) : ∀ zs : Array UInt64 × Array UInt64,
    (L.foldl roundStep zs).1.size = zs.1.size := by
  induction L with
  | nil => intro _; rfl
  | cons j L ih => intro zs; rw [List.foldl_cons, ih, roundStep_eq, size_write2]

/-- Rounds write no input port word. -/
theorem roundSteps_in (L : List ℕ) (hL : ∀ j ∈ L, j < rounds) (l : ℕ) (hl : l < 25) :
    ∀ zs : Array UInt64 × Array UInt64, (L.foldl roundStep zs).1[4 * l + 2]?.getD 0 = zs.1[4 * l + 2]?.getD 0 := by
  induction L with
  | nil => intro _; rfl
  | cons j L ih =>
    intro zs
    rw [List.foldl_cons, ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)), roundStep_eq]
    have hj := hL j List.mem_cons_self
    apply write2_other
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [stateWord_nat]
    simp only [tWord, rounds, lanes] at hj hi' ⊢
    constructor
    · omega
    · split_ifs <;> omega

/-- `preWords input` has size `words`. -/
theorem preWords_size (input : Array UInt64) : (preWords input).size = words := by
  unfold preWords
  rw [size_write1]
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  rw [size_write1, Array.size_replicate]

/-- A block has `2048` words. -/
theorem words_eq : words = 2048 := rfl

/-- The input port before the rounds. -/
theorem preWords_in (input : Array UInt64) (l : ℕ) (hl : l < 25) :
    (preWords input)[4 * l + 2]?.getD 0 = input[l]! := by
  have h := preWords_size input
  unfold preWords at h ⊢
  rw [size_write1] at h
  exact write1_hit (fun l ↦ portWord l roleC) (fun l ↦ input[l]!) (List.range lanes) _ l
    (List.mem_range.mpr hl) List.nodup_range (fun i _ e ↦ by simp only [portWord, roleC] at e; omega)
    (by rw [h, words_eq]; simp only [portWord, roleC]; omega)

theorem bw_size (input : Array UInt64) : (bw input).size = words := by
  unfold bw
  rw [size_write1, roundSteps_size, preWords_size]

/-- **`z` has `2^11` words**. -/
theorem blockWords_size (input : Array UInt64) : (blockWords input).size = 2048 := by
  rw [blockWords_eq_bw, bw_size]; rfl

/-- **The input port**: word `4l + 2` is the input's lane `l`. -/
theorem blockWords_in (input : Array UInt64) (l : ℕ) (hl : l < 25) :
    (blockWords input)[4 * l + 2]?.getD 0 = input[l]! := by
  rw [blockWords_eq_bw]
  unfold bw
  rw [write1_other _ _ _ _ _ (fun i _ ↦ by simp only [portWord, roleV]; omega),
    roundSteps_in _ (fun j hj ↦ List.mem_range.mp hj) l hl, preWords_in input l hl]

/-- **The output port**: word `4l` is Keccak-f[1600] of the input's lane `l`. -/
theorem blockWords_out (v : KeccakState) (l : ℕ) (hl : l < 25) :
    (blockWords v.toArray)[4 * l]?.getD 0 = (keccakF1600 v).toArray[l]! := by
  rw [blockWords_eq_bw, ← flockRounds_eq]
  unfold bw
  rw [write1_other _ _ _ _ _ (fun i _ ↦ by simp only [portWord, roleV]; omega)]
  rw [show rounds = 23 + 1 from rfl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil, roundStep_eq]
  have hw : 4 * l = stateWord ((23 : ℕ) : Int) l := by rw [stateWord_nat]; rfl
  have hsz := roundSteps_size (List.range 23) (preWords v.toArray, v.toArray)
  rw [preWords_size] at hsz
  rw [hw, write2_hit (tWord 23) _ (stateWord ((23 : ℕ) : Int)) _ (List.range lanes) _ l (List.mem_range.mpr hl)
    List.nodup_range (fun i hi e ↦ by
      rw [stateWord_nat, stateWord_nat] at e; simp at e; omega)
    (fun i hi ↦ by rw [stateWord_nat]; simp only [tWord, lanes] at hi ⊢; have := List.mem_range.mp hi; simp; omega)
    (by rw [stateWord_nat, hsz, words_eq]; simp; omega), roundSteps_snd]

end Pi1.Complete.Core.Trace.Copies

end

/-- info: 'Pi1.Complete.Core.Trace.Copies.blockWords_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.blockWords_in

/-- info: 'Pi1.Complete.Core.Trace.Copies.blockWords_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.blockWords_out
