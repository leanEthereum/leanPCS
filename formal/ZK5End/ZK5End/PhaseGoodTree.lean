-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `PhaseGood5`), after `formal/EndToEnd/ZK/PcsBadQ.lean` and
-- `PcsBadOod.lean` (a tracked query whose input is injective in a fresh value costs at most `δq L`).
import ZK5End.PhaseGoodDefs

/-!
# `PhaseGood5`: the cost of a simulated commitment's tracked queries

A simulated commitment's root is the answer of the tree's top call, tracked (`treeF`). Its cost is that each spine
call's input is new: **it is injective in the previous spine call's answer** (the right child's digest), and
between the two only the level's other parents are computed, **whose inputs were fixed before that answer**. So
the gap adds edges only at inputs fixed in advance (`DomIn`), and the spine call's input lies among the edges'
inputs with probability at most `L · pmax` (`badB_gapQ`); the first spine call's input is injective in the last
leaf's digest, a fresh coin (`badB_gapR`). Then the out-of-domain point's inputs are injective in the root, the
top call's answer (`badB_oodAfter`).

* **`badB_spine`**: the spine from level `k` costs at most `k · δq L`.
* **`prEvent_uDist`**: the last leaf's digest, from the coins, has mass at most `pmax`.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

noncomputable section

variable {A α β γ δ : Type}

/-! ### Computations that add edges only at inputs fixed in advance -/

/-- **`m` adds edges only at inputs in `I`, at most `|I|` of them.** -/
def DomIn (m : StateT (Edges × A) ProbComp γ) (I : List KeccakState) : Prop :=
  ∀ s, ∀ p ∈ support (m.run s), (∀ z, inDom p.2 z → inDom s z ∨ z ∈ I) ∧ p.2.1.length ≤ s.1.length + I.length

theorem domIn_pure (b : γ) : DomIn (A := A) (pure b) [] := fun s p hp ↦ by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨fun z h ↦ Or.inl h, by simp⟩

theorem DomIn.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp δ}
    {I J : List KeccakState} (hm : DomIn m I) (hk : ∀ b, DomIn (k b) J) : DomIn (m >>= k) (I ++ J) :=
  fun s p hp ↦ by
    simp only [StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨h1, l1⟩ := hm s q hq
    obtain ⟨h2, l2⟩ := hk q.1 q.2 p hp
    refine ⟨fun z hz ↦ ?_, by simp only [List.length_append]; omega⟩
    rcases h2 z hz with h | h
    · rcases h1 z h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append_left _ h')
    · exact Or.inr (List.mem_append_right _ h)

theorem DomIn.append_nil {m : StateT (Edges × A) ProbComp γ} {I : List KeccakState} (h : DomIn m (I ++ [])) :
    DomIn m I := by
  rwa [List.append_nil] at h

theorem domIn_edgePerm (x : KeccakState) : DomIn (A := A) (edgePerm x) [x] := fun s p hp ↦ by
  rw [edgePerm_run] at hp
  cases h : forwardLookup s.1 x with
  | some y =>
    simp only [lazy_run_some h, map_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨fun z hz ↦ Or.inl hz, by simp⟩
  | none =>
    simp only [lazy_run_none h, Functor.map_map, support_map, Set.mem_image] at hp
    obtain ⟨y, -, rfl⟩ := hp
    refine ⟨fun z hz ↦ ?_, by simp⟩
    rcases (inDom_cons _ _ _ _ _).1 hz with h' | h'
    · exact Or.inr (by simp [h'])
    · exact Or.inl h'

theorem domIn_keccak_pair (level : Array Digest) (j : ℕ) :
    DomIn (A := A) (keccak256With edgePerm (pairBytes level j)) [pairX level j] := by
  rw [keccak_pair_edge]
  exact ((domIn_edgePerm (A := A) (pairX level j)).bind fun y ↦ domIn_pure (digestOf y)).append_nil

theorem parentsM_zero {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    (level : Array Digest) : parentsM F level 0 = pure #[] := by
  simp [parentsM_eq, Array.mapM_eq_mapM_toList]

/-- **The first `n` parents add edges only at their inputs.** -/
theorem domIn_parentsM (level : Array Digest) : ∀ n : ℕ,
    DomIn (A := A) (parentsM edgePerm level n) ((List.range n).map (pairX level))
  | 0 => by
    rw [parentsM_zero]
    exact domIn_pure _
  | n + 1 => by
    rw [parentsM_succ, List.range_succ, List.map_append, List.map_singleton]
    exact (domIn_parentsM level n).bind fun up ↦
      ((domIn_keccak_pair level n).bind fun d ↦ domIn_pure (up.push d)).append_nil

/-- The first `n` parents are `n` digests. -/
theorem size_parentsM (level : Array Digest) : ∀ (n : ℕ) (s : Edges × A),
    ∀ p ∈ support ((parentsM edgePerm level n).run s), p.1.size = n
  | 0, s, p, hp => by
    rw [parentsM_zero] at hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  | n + 1, s, p, hp => by
    rw [parentsM_succ, keccak_pair_edge] at hp
    simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨q, hq, r, -, t, -, rfl⟩ := hp
    simp [size_parentsM level n s q hq]

/-- **The first `n` parents read nodes `0, …, 2n − 1` only.** -/
theorem parentsM_congr {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    {level level' : Array Digest} : ∀ n : ℕ,
    (∀ i < 2 * n, level.getD i default = level'.getD i default) → parentsM F level n = parentsM F level' n
  | 0, _ => by rw [parentsM_zero, parentsM_zero]
  | n + 1, h => by
    rw [parentsM_succ, parentsM_succ, parentsM_congr F n fun i hi ↦ h i (by omega)]
    have : pairBytes level n = pairBytes level' n := by
      simp only [pairBytes, h (2 * n) (by omega), h (2 * n + 1) (by omega)]
    rw [this]

theorem getD_push_lt {a : Array Digest} {d : Digest} {i : ℕ} (h : i < a.size) :
    (a.push d).getD i default = a.getD i default := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem getD_push_size {a : Array Digest} {d : Digest} : (a.push d).getD a.size default = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]

/-! ### A tracked query after a gap -/

theorem badB_q_le (x : KeccakState) (k : KeccakState → FProg A α) (s : Edges × A) (B : ℝ≥0∞)
    (hk : ∑' y, Pr{let z ← uState}[z = y] * badB (k y) ((x, y) :: s.1, s.2) ≤ B) :
    badB (.q x k) s ≤ (open Classical in if inDom s x then 1 else 0) + s.1.length * nInv + B := by
  classical
  rw [badB_q]
  exact add_le_add (εq_le s x) hk

theorem ind_le_of_imp {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ≥0∞) else 0) ≤ if Q then 1 else 0 := by
  split_ifs with hp hq
  · exact le_rfl
  · exact absurd (h hp) hq
  · exact zero_le
  · exact le_rfl

/-- **A tracked query after a gap, its input injective in the previous tracked answer**: the gap adds edges only
at inputs fixed before that answer. -/
theorem badB_gapQ (L : ℕ) (x : KeccakState) (gap : StateT (Edges × A) ProbComp γ) (I : List KeccakState)
    (hgap : DomIn gap I) (G : KeccakState → KeccakState) (hG : ∀ z, Pr{let y ← uState}[G y = z] ≤ pmax)
    (K : KeccakState → γ → FProg A α) (s : Edges × A) (hs : s.1.length + 1 + I.length ≤ L) (B : ℝ≥0∞)
    (hK : ∀ y, ∀ p ∈ support (gap.run ((x, y) :: s.1, s.2)),
      badB (K y p.1) p.2 ≤ (open Classical in if inDom p.2 (G y) then 1 else 0) + p.2.1.length * nInv + B) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (.step gap (K y)) ((x, y) :: s.1, s.2) ≤ δq L + B := by
  classical
  set Lst : List KeccakState := x :: (s.1.map Prod.fst ++ I) with hLst
  have hpt : ∀ y, badB (.step gap (K y)) ((x, y) :: s.1, s.2) ≤
      (if G y ∈ Lst then 1 else 0) + (L * nInv + B) := by
    intro y
    refine badB_step_le _ _ _ _ fun p hp ↦ (hK y p hp).trans ?_
    obtain ⟨hd, hl⟩ := hgap _ p hp
    have h1 : (if inDom p.2 (G y) then (1 : ℝ≥0∞) else 0) ≤ if G y ∈ Lst then 1 else 0 := by
      refine ind_le_of_imp fun h ↦ ?_
      rcases hd _ h with h2 | h2
      · rcases (inDom_cons _ _ _ _ _).1 h2 with h3 | h3
        · simp [hLst, h3]
        · simp [hLst, mem_of_inDom h3]
      · simp [hLst, h2]
    have h2 : (p.2.1.length : ℝ≥0∞) * nInv ≤ L * nInv := by
      gcongr
      simp only [List.length_cons] at hl
      exact_mod_cast (by omega : p.2.1.length ≤ L)
    calc _ ≤ (if G y ∈ Lst then (1 : ℝ≥0∞) else 0) + L * nInv + B := by gcongr
      _ = _ := by ring
  calc ∑' y, Pr{let z ← uState}[z = y] * badB (.step gap (K y)) ((x, y) :: s.1, s.2)
      ≤ ∑' y, Pr{let z ← uState}[z = y] * ((if G y ∈ Lst then 1 else 0) + (L * nInv + B)) :=
        ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact hpt y
    _ = Pr{let y ← uState}[G y ∈ Lst] + (L * nInv + B) := by rw [tsum_add_const, tsum_ind]
    _ ≤ Lst.length * pmax + (L * nInv + B) := by gcongr; exact prEvent_mem_le _ _ _ hG _
    _ ≤ δq L + B := by
        have hL : (Lst.length : ℝ≥0∞) ≤ L := by
          simp only [hLst, List.length_cons, List.length_append, List.length_map]
          exact_mod_cast (by omega : s.1.length + I.length + 1 ≤ L)
        calc (Lst.length : ℝ≥0∞) * pmax + (L * nInv + B) ≤ L * pmax + (L * nInv + B) := by gcongr
          _ = δq L + B := by rw [δq]; ring

/-- **A tracked query after a gap, its input injective in a value drawn before the gap** (the draw leaves the
state). -/
theorem badB_gapR (L : ℕ) (m : StateT (Edges × A) ProbComp β) (D : ProbComp β) (hm : StateIndep m D)
    (gap : StateT (Edges × A) ProbComp γ) (I : List KeccakState) (hgap : DomIn gap I)
    (F : β → γ → KeccakState) (K : β → γ → FProg A α) (s : Edges × A)
    (hF : ∀ p ∈ support (gap.run s), ∀ z, Pr{let u ← D}[F u p.1 = z] ≤ pmax)
    (hs : s.1.length + I.length ≤ L) (B : ℝ≥0∞)
    (hK : ∀ u, ∀ p ∈ support (gap.run s),
      badB (K u p.1) p.2 ≤ (open Classical in if inDom p.2 (F u p.1) then 1 else 0) + p.2.1.length * nInv + B) :
    badB (.step m fun u ↦ .step gap (K u)) s ≤ δq L + B := by
  classical
  set Lst : List KeccakState := s.1.map Prod.fst ++ I with hLst
  set c : ℝ≥0∞ := L * nInv + B
  rw [badB_step_indep m D hm]
  have hpt : ∀ u, badB (.step gap (K u)) s ≤
      ∑' p, Pr{let y ← gap.run s}[y = p] * ((if F u p.1 ∈ Lst then 1 else 0) + c) := by
    intro u
    rw [badB]
    refine ENNReal.tsum_le_tsum fun p ↦ ?_
    by_cases hp : p ∈ support (gap.run s)
    · gcongr
      refine (hK u p hp).trans ?_
      obtain ⟨hd, hl⟩ := hgap _ p hp
      have h1 : (if inDom p.2 (F u p.1) then (1 : ℝ≥0∞) else 0) ≤ if F u p.1 ∈ Lst then 1 else 0 := by
        refine ind_le_of_imp fun h ↦ ?_
        rcases hd _ h with h2 | h2
        · simp [hLst, mem_of_inDom h2]
        · simp [hLst, h2]
      have h2 : (p.2.1.length : ℝ≥0∞) * nInv ≤ L * nInv := by
        gcongr
        exact_mod_cast (by omega : p.2.1.length ≤ L)
      calc _ ≤ (if F u p.1 ∈ Lst then (1 : ℝ≥0∞) else 0) + L * nInv + B := by gcongr
        _ = _ := by ring
    · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]
  calc ∑' u, Pr{let y ← D}[y = u] * badB (.step gap (K u)) s
      ≤ ∑' u, Pr{let y ← D}[y = u] *
          ∑' p, Pr{let y ← gap.run s}[y = p] * ((if F u p.1 ∈ Lst then 1 else 0) + c) :=
        ENNReal.tsum_le_tsum fun u ↦ by gcongr; exact hpt u
    _ = ∑' p, Pr{let y ← gap.run s}[y = p] *
          ∑' u, Pr{let y ← D}[y = u] * ((if F u p.1 ∈ Lst then 1 else 0) + c) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun p ↦ tsum_congr fun u ↦ ?_
        ring
    _ ≤ Lst.length * pmax + c := by
        refine wavg_le _ _ _ fun p hp ↦ ?_
        rw [tsum_add_const, tsum_ind]
        gcongr
        exact prEvent_mem_le _ _ _ (hF p hp) _
    _ ≤ δq L + B := by
        have hL : (Lst.length : ℝ≥0∞) ≤ L := by
          simp only [hLst, List.length_append, List.length_map]
          exact_mod_cast hs
        calc (Lst.length : ℝ≥0∞) * pmax + c ≤ L * pmax + (L * nInv + B) := by gcongr
          _ = δq L + B := by rw [δq]; ring

/-! ### The out-of-domain point after the root, a tracked answer -/

/-- **An out-of-domain point of a root that is a tracked answer** costs at most `n · δq L`. -/
theorem badB_oodAfter (L n : ℕ) (hn : n ≤ 256) (x : KeccakState) (f : Digest → List E → FProg A α)
    (s : Edges × A) (hs : s.1.length + 1 + n ≤ L) (B : ℝ≥0∞)
    (hk : ∀ r zs (s' : Edges × A), s'.1.length = s.1.length + 1 + n → badB (f r zs) s' ≤ B) :
    ∑' y, Pr{let z ← uState}[z = y] * badB ((oodF n (digestOf y)).bind (f (digestOf y))) ((x, y) :: s.1, s.2) ≤
      n * δq L + B := by
  classical
  set c : ℝ≥0∞ := n * (L * nInv) + B
  have hpt : ∀ y, badB ((oodF n (digestOf y)).bind (f (digestOf y))) ((x, y) :: s.1, s.2) ≤
      ((List.range n).map fun j ↦
        if inDom ((x, y) :: s.1, s.2) (oodX n (digestOf y) j) then (1 : ℝ≥0∞) else 0).sum + c := by
    intro y
    have := badB_listF_ood L n hn (digestOf y) ((x, y) :: s.1, s.2) B (List.range n) ((x, y) :: s.1, s.2)
      (f (digestOf y)) (fun j hj ↦ List.mem_range.1 hj) List.nodup_range (fun z hz ↦ Or.inl hz)
      (by simp only [List.length_cons, List.length_range]; omega)
      (fun cs s' hs' ↦ hk _ cs s' (by simp only [List.length_cons, List.length_range] at hs'; omega))
    simp only [List.length_range] at this
    rw [add_assoc] at this
    exact this
  calc ∑' y, Pr{let z ← uState}[z = y] * badB ((oodF n (digestOf y)).bind (f (digestOf y))) ((x, y) :: s.1, s.2)
      ≤ ∑' y, Pr{let z ← uState}[z = y] * (((List.range n).map fun j ↦
          if inDom ((x, y) :: s.1, s.2) (oodX n (digestOf y) j) then (1 : ℝ≥0∞) else 0).sum + c) :=
        ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact hpt y
    _ = ((List.range n).map fun j ↦
          Pr{let y ← uState}[inDom ((x, y) :: s.1, s.2) (oodX n (digestOf y) j)]).sum + c := by
        rw [tsum_add_const, tsum_list_sum]
        congr 1
        exact congrArg List.sum (List.map_congr_left fun j _ ↦ tsum_ind _ _)
    _ ≤ ((List.range n).map fun _ ↦ ((s.1.length + 1 : ℕ) : ℝ≥0∞) * pmax).sum + c := by
        gcongr
        refine List.sum_le_sum fun j _ ↦ ?_
        have hH : ∀ z, Pr{let y ← uState}[oodX n (digestOf y) j = z] ≤ pmax :=
          fun z ↦ prEvent_uState_digest (fun r ↦ oodX n r j) (oodX_inj_root n j) z
        calc Pr{let y ← uState}[inDom ((x, y) :: s.1, s.2) (oodX n (digestOf y) j)]
            ≤ Pr{let y ← uState}[oodX n (digestOf y) j = x] +
                Pr{let y ← uState}[inDom s (oodX n (digestOf y) j)] :=
              (prEvent_mono _ _ (fun y ↦ oodX n (digestOf y) j = x ∨ inDom s (oodX n (digestOf y) j))
                fun y h ↦ by
                  rcases (inDom_cons _ _ _ _ _).1 h with h | h
                  · exact Or.inl h.symm
                  · exact Or.inr h).trans (prEvent_or_le _ _ _)
          _ ≤ pmax + s.1.length * pmax := add_le_add (hH x) (prEvent_inDom_le _ _ hH s)
          _ = ((s.1.length + 1 : ℕ) : ℝ≥0∞) * pmax := by push_cast; ring
    _ ≤ n * δq L + B := by
        rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
        have hL : ((s.1.length + 1 : ℕ) : ℝ≥0∞) ≤ L := by exact_mod_cast (by omega : s.1.length + 1 ≤ L)
        calc (n : ℝ≥0∞) * (((s.1.length + 1 : ℕ) : ℝ≥0∞) * pmax) + c ≤
              n * (L * pmax) + (n * (L * nInv) + B) := by gcongr
          _ = n * δq L + B := by rw [δq]; ring

/-! ### The tree's spine -/

theorem treeF_succ_bind (k : ℕ) (level : Array Digest) (K : List (Array Digest) → FProg A α) :
    (treeF (k + 1) level).bind K =
      .step (parentsM edgePerm level (2 ^ k - 1)) fun up ↦ .q (pairX level (2 ^ k - 1)) fun y ↦
        (treeF k (up.push (digestOf y))).bind fun rest ↦ K (level :: rest) := by
  simp only [treeF, FProg.bind, FProg.bind_assoc]

theorem two_pow_sub (k : ℕ) : 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 2 := by
  have := Nat.one_le_two_pow (n := k)
  rw [pow_succ]
  omega

/-- The spine call's input at a level whose last node is a tracked answer's digest. -/
def spineX (up : Array Digest) (d : Digest) : KeccakState :=
  blockIn zeroSt (padBlock (digestBytes (up.getD (up.size - 1) default) ++ digestBytes d))

theorem pairX_push (k : ℕ) (up : Array Digest) (d : Digest) (hup : up.size + 1 = 2 ^ (k + 1)) :
    pairX (up.push d) (2 ^ k - 1) = spineX up d := by
  have hk := Nat.one_le_two_pow (n := k)
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hs1 : 2 * (2 ^ k - 1) = up.size - 1 := by omega
  have hs2 : 2 * (2 ^ k - 1) + 1 = up.size := by omega
  simp only [pairX, pairBytes, spineX]
  rw [hs2, hs1, getD_push_size, getD_push_lt (by omega)]

theorem spineX_inj (a : Digest) : Function.Injective fun d : Digest ↦
    blockIn zeroSt (padBlock (digestBytes a ++ digestBytes d)) := fun d d' h ↦ by
  have := blockIn_pad_inj (by simp [digestBytes_len]) (by simp [digestBytes_len]) h
  exact digestBytes_injective (List.append_cancel_left this)

theorem prEvent_spineX (up : Array Digest) (z : KeccakState) :
    Pr{let y ← uState}[spineX up (digestOf y) = z] ≤ pmax :=
  prEvent_uState_digest (fun d ↦ spineX up d) (spineX_inj _) z

/-- **The spine from level `k`**: the previous spine answer `y` is the last node of the level
`up.push (digestOf y)`; the `k` spine calls left cost at most `k · δq L`, then the continuation after the root's
call (`Kfull` of the levels, the root `#[digestOf y']` last, `y'` the top call's answer). -/
theorem badB_spine (L h : ℕ) (Kfull : List (Array Digest) → FProg A α) (B : ℝ≥0∞) :
    ∀ (k : ℕ) (up : Array Digest) (pre : List (Array Digest)) (x : KeccakState) (s : Edges × A),
    up.size + 1 = 2 ^ k → pre.length + k = h → s.1.length + 2 ^ k ≤ L →
    (∀ (pre' : List (Array Digest)) (x' : KeccakState) (s' : Edges × A), pre'.length = h →
      s'.1.length + 1 ≤ s.1.length + 2 ^ k →
      ∑' y, Pr{let z ← uState}[z = y] * badB (Kfull (pre' ++ [#[digestOf y]])) ((x', y) :: s'.1, s'.2) ≤ B) →
    ∑' y, Pr{let z ← uState}[z = y] *
      badB ((treeF k (up.push (digestOf y))).bind fun rest ↦ Kfull (pre ++ rest)) ((x, y) :: s.1, s.2) ≤
      k * δq L + B
  | 0, up, pre, x, s, hup, hpre, _, hK => by
    have h0 : up = #[] := Array.eq_empty_of_size_eq_zero (by simpa using hup)
    subst h0
    have hb : ∀ y : KeccakState, ((treeF 0 ((#[] : Array Digest).push (digestOf y))).bind
        fun rest ↦ Kfull (pre ++ rest)) = Kfull (pre ++ [#[digestOf y]]) := fun y ↦ rfl
    simp only [hb, Nat.cast_zero, zero_mul, zero_add]
    exact hK pre x s (by omega) (by simp)
  | k + 1, up, pre, x, s, hup, hpre, hs, hK => by
    classical
    have hk1 := Nat.one_le_two_pow (n := k)
    have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hshape : ∀ y : KeccakState, ((treeF (k + 1) (up.push (digestOf y))).bind fun rest ↦ Kfull (pre ++ rest)) =
        .step (parentsM edgePerm up (2 ^ k - 1)) fun g ↦ .q (spineX up (digestOf y)) fun y' ↦
          (treeF k (g.push (digestOf y'))).bind fun rest ↦
            Kfull ((pre ++ [up.push (digestOf y)]) ++ rest) := by
      intro y
      rw [treeF_succ_bind, pairX_push k up _ hup,
        parentsM_congr _ _ fun i hi ↦ getD_push_lt (by omega)]
      simp only [List.append_assoc, List.singleton_append]
    simp only [hshape]
    have hI : ((List.range (2 ^ k - 1)).map (pairX up)).length = 2 ^ k - 1 := by simp
    refine (badB_gapQ L x (parentsM edgePerm up (2 ^ k - 1)) _ (domIn_parentsM up _)
      (fun y ↦ spineX up (digestOf y)) (prEvent_spineX up) _ s (by rw [hI]; omega)
      (k * δq L + B) fun y p hp ↦ ?_).trans (le_of_eq (by push_cast; ring))
    obtain ⟨-, hl⟩ := domIn_parentsM (A := A) up (2 ^ k - 1) _ p hp
    rw [hI] at hl
    simp only [List.length_cons] at hl
    refine badB_q_le _ _ _ _ ?_
    exact badB_spine L h Kfull B k p.1 (pre ++ [up.push (digestOf y)]) _ p.2
      (by rw [size_parentsM up _ _ p hp]; omega) (by simp; omega) (by omega)
      fun pre' x' s' hpre' hs' ↦ hK pre' x' s' hpre' (by omega)

/-! ### The last leaf's digest is fresh -/

theorem mapM_range_succ {τ : Type} (n : ℕ) (X : ProbComp τ) :
    (List.range (n + 1)).mapM (fun _ ↦ X) =
      (do let a ← X; let xs ← (List.range n).mapM fun _ ↦ X; pure (a :: xs)) := by
  rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

theorem prEvent_cons_le {τ : Type} (X : ProbComp τ) (Y : ProbComp (List τ)) (a₀ : τ) (P : List τ → Prop)
    (p q : ℝ≥0∞) (hX : Pr{let a ← X}[a = a₀] ≤ p) (hY : Pr{let l ← Y}[P l] ≤ q) :
    Pr{let l ← (do let a ← X; let xs ← Y; pure (a :: xs))}[l.headD a₀ = a₀ ∧ P l.tail] ≤ p * q := by
  classical
  rw [prEvent_bind_eq_tsum]
  have h : ∀ a, Pr{let z ← X}[z = a] * Pr{let l ← (do let xs ← Y; pure (a :: xs))}[l.headD a₀ = a₀ ∧ P l.tail] ≤
      if a = a₀ then Pr{let z ← X}[z = a₀] * q else 0 := by
    intro a
    split_ifs with ha
    · subst ha
      gcongr
      rw [prEvent_bind_eq_tsum]
      calc ∑' xs, Pr{let z ← Y}[z = xs] *
            Pr{let l ← (pure (a :: xs) : ProbComp (List τ))}[l.headD a = a ∧ P l.tail]
          = ∑' xs, Pr{let z ← Y}[z = xs] * (if P xs then 1 else 0) := by
            refine tsum_congr fun xs ↦ ?_
            simp [prEvent_pure]
        _ = Pr{let l ← Y}[P l] := tsum_ind _ _
        _ ≤ q := hY
    · have h0 : Pr{let l ← (do let xs ← Y; pure (a :: xs))}[l.headD a₀ = a₀ ∧ P l.tail] = 0 :=
        (prEvent_eq_zero_iff _ _).2 fun l hl h ↦ by
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hl
          obtain ⟨xs, -, rfl⟩ := hl
          exact ha h.1
      rw [h0, mul_zero]
  calc ∑' a, Pr{let z ← X}[z = a] * Pr{let l ← (do let xs ← Y; pure (a :: xs))}[l.headD a₀ = a₀ ∧ P l.tail]
      ≤ ∑' a, if a = a₀ then Pr{let z ← X}[z = a₀] * q else 0 := ENNReal.tsum_le_tsum h
    _ = Pr{let z ← X}[z = a₀] * q := tsum_ite_eq _ _
    _ ≤ p * q := by gcongr

/-- **The first four of `n + 4` uniform words** have mass at most `c64^4`. -/
theorem prEvent_four_words (n : ℕ) (r : Digest) :
    Pr{let w ← (List.range (n + 4)).mapM fun _ ↦ cwDist}[w.getD 0 0 = r[0] ∧ w.getD 1 0 = r[1] ∧
      w.getD 2 0 = r[2] ∧ w.getD 3 0 = r[3]] ≤ c64 * (c64 * (c64 * (c64 * 1))) := by
  have e : ∀ l : List UInt64, (l.getD 0 0 = r[0] ∧ l.getD 1 0 = r[1] ∧ l.getD 2 0 = r[2] ∧ l.getD 3 0 = r[3]) →
      (l.headD r[0] = r[0] ∧ (l.tail.headD r[1] = r[1] ∧ (l.tail.tail.headD r[2] = r[2] ∧
        (l.tail.tail.tail.headD r[3] = r[3] ∧ True)))) := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp_all
  refine (prEvent_mono _ _ _ fun l h ↦ e l h).trans ?_
  rw [show n + 4 = n + 3 + 1 from rfl, mapM_range_succ]
  refine prEvent_cons_le cwDist _ r[0] (fun t ↦ t.headD r[1] = r[1] ∧ (t.tail.headD r[2] = r[2] ∧
    (t.tail.tail.headD r[3] = r[3] ∧ True))) c64 (c64 * (c64 * (c64 * 1))) (prEvent_cwDist _).le ?_
  rw [show n + 3 = n + 2 + 1 from rfl, mapM_range_succ]
  refine prEvent_cons_le cwDist _ r[1] (fun t ↦ t.headD r[2] = r[2] ∧ (t.tail.headD r[3] = r[3] ∧ True)) c64
    (c64 * (c64 * 1)) (prEvent_cwDist _).le ?_
  rw [show n + 2 = n + 1 + 1 from rfl, mapM_range_succ]
  refine prEvent_cons_le cwDist _ r[2] (fun t ↦ t.headD r[3] = r[3] ∧ True) c64 (c64 * 1)
    (prEvent_cwDist _).le ?_
  rw [mapM_range_succ]
  refine prEvent_cons_le cwDist _ r[3] (fun _ ↦ True) c64 1 (prEvent_cwDist _).le ?_
  exact prEvent_le_one _

/-- A uniform state from the model's coins, xs `ProbComp` runs them. -/
def csDist : ProbComp KeccakState := simulateQ coinsOf coinState

theorem digestOf_ofFn (w : List UInt64) :
    digestOf (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0) =
      #v[w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0] := by
  simp [digestOf, Keccak.lane, Array.getD_eq_getD_getElem?]

/-- **The digest of a state from the model's coins** has mass at most `pmax`. -/
theorem prEvent_digest_csDist (r : Digest) : Pr{let d ← csDist}[digestOf d = r] ≤ pmax := by
  have hc : csDist = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
      ((List.range 25).mapM fun _ ↦ cwDist) := by
    simp only [csDist, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
    rfl
  rw [hc, prEvent_map]
  refine (prEvent_mono _ _ _ fun w h ↦ ?_).trans ((prEvent_four_words 21 r).trans ?_)
  · rw [digestOf_ofFn] at h
    subst h
    simp
  · rw [pmax, mul_one]
    calc c64 * (c64 * (c64 * c64)) ≤ c64 * (c64 * (c64 * 1)) := by gcongr; exact c64_le_one
      _ = c64 * (c64 * c64) := by rw [mul_one]

/-- The last leaf's chain answers, xs `ProbComp` runs the coins. -/
def uDist : ProbComp (List KeccakState) := simulateQ coinsOf leafStates

/-- **A function of the last leaf's digest, injective in it**, has mass at most `pmax`. -/
theorem getD3 (a b c d : KeccakState) : [a, b, c, d].toArray.getD 3 default = d := by
  simp [Array.getD_eq_getD_getElem?]

theorem prEvent_uDist (H : Digest → KeccakState) (hH : Function.Injective H) (z : KeccakState) :
    Pr{let u ← uDist}[H (MerkleHide.KeccakLeaf.keccakChain.out (u.toArray.getD 3 default)) = z] ≤ pmax := by
  classical
  have hu : uDist = (do let a ← csDist; let b ← csDist; let c ← csDist; let d ← csDist; pure [a, b, c, d]) := by
    rw [uDist, leafStates, simulateQ_list_mapM]
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.mapM_cons, List.mapM_nil,
      LawfulMonad.bind_assoc, pure_bind, csDist]
  have hd : Pr{let d ← csDist}[H (digestOf d) = z] ≤ pmax := by
    by_cases hz : ∃ r, H r = z
    · obtain ⟨r, rfl⟩ := hz
      exact (prEvent_mono _ _ _ fun d h ↦ hH h).trans (prEvent_digest_csDist r)
    · push Not at hz
      rw [(prEvent_eq_zero_iff _ _).2 fun d _ h ↦ hz _ h]
      exact zero_le
  have key : ∀ a b c : KeccakState, Pr{let l ← (do let d ← csDist; pure [a, b, c, d])}[
      H (MerkleHide.KeccakLeaf.keccakChain.out (l.toArray.getD 3 default)) = z] ≤ pmax := by
    intro a b c
    rw [prEvent_bind_eq_tsum]
    simp only [prEvent_pure, getD3]
    rw [tsum_ind]
    exact hd
  rw [hu, prEvent_bind_eq_tsum]
  refine wavg_le _ _ _ fun a _ ↦ ?_
  rw [prEvent_bind_eq_tsum]
  refine wavg_le _ _ _ fun b _ ↦ ?_
  rw [prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ fun c _ ↦ key a b c

end

end V5z
