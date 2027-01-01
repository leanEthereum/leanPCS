module

public import VerifierCircuit.Proof.SwitchOneHot
public import VerifierCircuit.Proof.WalkOffsetRounds
public import Spec.VerifierCircuit.Universal.Keccak

/-! # The mask of a height that is data

The one-hot of a height reads as the indicator of the height of the class (`OneHotAt`). Its mask then reads as `1` at
each coordinate below that height and `0` above it (`maskValues`), and the selectors of the rounds of the Keccak
reduction (`activeRounds`) read as that mask past the first `start` coordinates, then ones. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Under `w` the one-hot `o` reads as the indicator of the value `k`. -/
def OneHotAt (w : Word → UInt64) (o : OneHot) (k : Nat) : Prop :=
  o.low ≤ k ∧ k - o.low < o.entries.length ∧ o.entries.map (eval w) = indicator o.entries.length (k - o.low)

/-- `1` at each coordinate below `k` and `0` at each coordinate from `k` up to `high`. -/
def maskValues (high k : Nat) : List E := (List.range high).map fun j => if j < k then 1 else 0

theorem maskValues_split (high k : Nat) (le : k ≤ high) :
    maskValues high k = List.replicate k 1 ++ List.replicate (high - k) 0 := by
  apply List.ext_getElem (by simp [maskValues]; omega)
  intro j hj _
  simp only [maskValues, List.length_map, List.length_range] at hj
  simp only [maskValues, List.getElem_map, List.getElem_range, List.getElem_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> rfl

theorem OneHotAt.high {w : Word → UInt64} {o : OneHot} {k : Nat} (h : OneHotAt w o k) : k ≤ o.high := by
  have := h.2.1; unfold OneHot.high; omega

/-- At the indicator of `k` the mask reads as `maskValues`. -/
theorem OneHotAt.mask {w : Word → UInt64} {o : OneHot} {k : Nat} (h : OneHotAt w o k) :
    List.replicate o.low 1 ++ suffixSums ((o.entries.map (eval w)).drop 1) = maskValues o.high k := by
  obtain ⟨low, below, values⟩ := h
  have top : o.low + (o.entries.length - 1) = o.low + o.entries.length - 1 := by omega
  have value : o.low + (k - o.low) = k := by omega
  rw [values, mask_of_indicator o.low o.entries.length (k - o.low) below, maskValues, OneHot.high, top, value]

private def maskStep (w : Word → UInt64) (p : List E × E) (x : Val) : List E × E :=
  ((p.2 + eval w x) :: p.1, p.2 + eval w x)

private def maskValue (w : Word → UInt64) (p : List Val × Val) : List E × E := (p.1.map (eval w), eval w p.2)

/-- The mask reads as the constant one below `low` and, above it, as the sums of the entries above each place. -/
theorem mask_reads (w : Word → UInt64) (base : BaseWords w) (o : OneHot) :
    Reads w o.mask (fun m => m.map (eval w) = List.replicate o.low 1 ++
      suffixSums ((o.entries.map (eval w)).drop 1)) := by
  unfold OneHot.mask
  refine (Reads.fold w _ (maskValue w) (maskStep w) ?_ _ _).bind
    (fun p => Reads.pure w _ (P := (· = List.replicate o.low (Val.constant 1) ++ p.1)) rfl) ?_
  · rintro ⟨m, a⟩ x
    exact (Emits.reads (add_emits w base.oneExt a x)).bind (Q := fun v y => y = (v :: m, v))
      (fun v => Reads.pure w _ rfl) (fun v y hv hy => by subst hy; simp only [maskValue, maskStep, List.map_cons, hv])
  rintro ⟨above, _⟩ _ hp rfl
  have key : (o.entries.drop 1).reverse.foldl (maskStep w) (maskValue w ([], Val.constant 0)) =
      (suffixSums ((o.entries.map (eval w)).drop 1), ((o.entries.map (eval w)).drop 1).sum) := by
    rw [← foldl_sums, ← List.map_drop, ← List.map_reverse, List.foldl_map]
    simp only [maskValue, List.map_nil, eval_constant]
    rfl
  rw [key] at hp
  simp only [maskValue, Prod.mk.injEq] at hp
  simp [hp.1]

theorem mask_replay {s : Builder} (hs : Allocated s) (o : OneHot) (ho : ∀ x ∈ o.entries, ValBound x s) :
    Replay s o.mask (fun m t => ∀ x ∈ m, ValBound x t) := by
  unfold OneHot.mask
  refine (Replay.listFold _ _ hs (P := fun (p : List Val × Val) t => (∀ x ∈ p.1, ValBound x t) ∧ ValBound p.2 t)
    ⟨by simp, constant_bound 0 s⟩ ?_).bind fun p t ht _ hp => Replay.pure ht ?_
  · rintro x hx b hb sb ⟨m, a⟩ ⟨hm, ha⟩
    have hxb : ValBound x b := valBound_grow (ho x (List.mem_of_mem_drop (List.mem_reverse.mp hx))) sb
    refine (add_replay hb a x ha hxb).bind fun v c hc bc hv => Replay.pure hc ⟨fun y hy => ?_, hv⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact (hm y hy).lift bc
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain rfl := List.eq_of_mem_replicate h
      exact constant_bound 1 t
    · exact hp.1 x h

open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)

/-- The selectors of the rounds read as the mask past `start`, then `tail` ones. -/
theorem activeRounds_reads (w : Word → UInt64) (base : BaseWords w) (o : OneHot) (k start tail : Nat) :
    Reads w (activeRounds o start tail) (fun sels => OneHotAt w o k →
      sels.map (eval w) = (maskValues o.high k).drop start ++ List.replicate tail 1) := by
  unfold activeRounds
  apply (mask_reads w base o).bind (fun m => Reads.pure w _ (P := (· = m.drop start ++ List.replicate tail
      (Val.constant 1))) rfl)
  rintro m _ hm rfl h
  rw [List.map_append, List.map_drop, hm, h.mask, List.map_replicate, eval_constant]

/-- Selectors preserve any invariant kept by the mask. -/
theorem ReplayFor.selectors {I : Builder → Prop} {s : Builder} (o : OneHot) (start tail : Nat)
    (mask : ReplayFor I s o.mask ListBound) : ReplayFor I s (activeRounds o start tail) ListBound := by
  unfold activeRounds
  refine mask.bind fun m t ht _ hm => ReplayFor.pure ht fun x hx => ?_
  rcases List.mem_append.mp hx with h | h
  · exact hm x (List.mem_of_mem_drop h)
  · obtain rfl := List.eq_of_mem_replicate h
    exact constant_bound 1 t

theorem activeRounds_replay {s : Builder} (hs : Allocated s) (o : OneHot) (start tail : Nat)
    (ho : ∀ x ∈ o.entries, ValBound x s) :
    Replay s (activeRounds o start tail) ListBound :=
  ReplayFor.selectors o start tail (mask_replay hs o ho)

private theorem fold_length {f : List Val × Val → Val → Build (List Val × Val)}
    (step : ∀ p x, BuildReturns (f p x) (fun q => q.1.length = p.1.length + 1)) :
    ∀ (xs : List Val) (init : List Val × Val),
      BuildReturns (xs.foldlM f init) (fun q => q.1.length = init.1.length + xs.length)
  | [], _ => BuildReturns.pure (by simp)
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact (step init x).bind fun q hq => (fold_length step xs q).imp fun r hr => by simp only [List.length_cons]; omega

/-- The mask has one entry below the largest value for each value. -/
theorem mask_length (o : OneHot) : BuildReturns o.mask (fun m => m.length = o.low + (o.entries.length - 1)) := by
  unfold OneHot.mask
  refine (fold_length (fun p x => BuildReturns.skip _ fun _ => BuildReturns.pure (by simp)) _ _).bind
    fun q hq => BuildReturns.pure ?_
  simp only [List.length_append, List.length_replicate, hq, List.length_nil, List.length_reverse, List.length_drop]
  omega

theorem activeRounds_length (o : OneHot) (start tail : Nat) (entries : 0 < o.entries.length) :
    BuildReturns (activeRounds o start tail) (fun sels => sels.length = o.high - start + tail) := by
  unfold activeRounds
  refine (mask_length o).bind fun m hm => BuildReturns.pure ?_
  simp only [List.length_append, List.length_drop, List.length_replicate, hm, OneHot.high]
  omega

end VerifierCircuit.Proof
