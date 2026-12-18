-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `RestGrind`'s chain): with good new edges and a fresh root, the claim's sponge chain (Keccak-256 of
-- the claim's bytes, the seed) is new and in order, so `λ`'s input is no old input and no input of the chain.
import ZK5End.SimCoinsGood

/-!
# The claim's chain up to `λ`, on good edges

`lamPre` computes, over the edges `E''` (lookups), the claim's Keccak-256 (`absorbWith`: block inputs `B₁, …, Bₘ`,
each next one carrying the previous answer's capacity, `B₁` the claim's first block), the seed (`seedOf` of the last
answer) and `λ`'s input `x_λ = duplexInput ⟨y_s, rootPend root⟩` (carrying the seed answer's capacity).

**`det_lam`**: if every edge of `E''` above `Eg` is good over the older ones (`InvG Eg E''`) and the root is fresh
in `Eg`, then `x_λ` is no input of `Eg`, no input of the chain, not the seed input, and not of zero capacity: each
link of the chain is a new edge, newer than the previous one, with a good answer (`YGood`; a fresh input `XGood` is
impossible: `B₁` and the seed input have zero capacity, `B_{k+1}` carries an older answer's capacity).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open V5zCore.PlainZkTable.CoinsAlt (capZ CapEq)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Traces of `absorbWith` -/

/-- **A trace of `absorbWith`'s calls** from `st`: its `b + 1` inputs and answers. -/
def AbsTr : ℕ → KeccakState → List UInt8 → List (KeccakState × KeccakState) → Prop
  | 0, st, d, tr => ∃ y, tr = [(blockIn st (padBlock d), y)]
  | b + 1, st, d, tr => ∃ y rest, tr = (blockIn st (d.take rate), y) :: rest ∧ AbsTr b y (d.drop rate) rest

theorem lane_ge (s : KeccakState) (j : Fin 25) : Keccak.lane s j.val = s[j] :=
  Zk5FS.OpeningAlt.lane_eq' s j.val j.isLt

theorem capEq_blockIn (st : KeccakState) (blk : List UInt8) : CapEq 17 (blockIn st blk) st := by
  intro j hj
  simp only [blockIn, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [if_neg (by omega)]
  exact Zk5FS.OpeningAlt.lane_eq' _ _ _

theorem capZ_blockIn_zero (blk : List UInt8) : capZ (blockIn zeroSt blk) := by
  intro j hj
  simp only [blockIn, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [if_neg (by omega), Zk5FS.OpeningAlt.lane_eq' _ _ j.isLt]
  simp

theorem capZ_seedOf (y : KeccakState) : capZ (seedOf y) := by
  intro j hj
  simp only [seedOf, seedInput, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem capEq_duplexInput (y : KeccakState) (p : List (E × ℕ)) : CapEq 17 (duplexInput ⟨y, p⟩) y := by
  intro j hj
  simp only [duplexInput, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [if_neg (by omega)]
  exact Zk5FS.OpeningAlt.lane_eq' _ _ _

theorem capZ_of_capEq {a b : KeccakState} (h : CapEq 17 a b) (hb : capZ b) : capZ a :=
  fun j hj ↦ (h j hj).trans (hb j hj)

/-! ### Positions in the edges -/

theorem forwardLookup_idx : ∀ {E : Edges} {x y : KeccakState}, forwardLookup E x = some y →
    ∃ i, ∃ hi : i < E.length, E[i] = (x, y) ∧ ∀ j (hj : j < i), (E[j]'(by omega)).1 ≠ x
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · cases h
      exact ⟨0, by simp, by simp [hax], fun j hj ↦ absurd hj (by omega)⟩
    · obtain ⟨i, hi, he, hm⟩ := forwardLookup_idx h
      refine ⟨i + 1, by simp; omega, by simpa using he, fun j hj ↦ ?_⟩
      rcases j with _ | j
      · simpa using hax
      · simpa using hm j (by omega)

/-- Edges above `Eg`: the edge at position `i < |E''| − |Eg|` is good over the edges after it. -/
theorem invG_at {Eg E'' : Edges} (h : InvG Eg E'') :
    ∀ i (hi : i < E''.length - Eg.length), GoodE (E''[i]'(by omega)) (E''.drop (i + 1)) := by
  obtain ⟨N, rfl, hN⟩ := h
  induction N with
  | nil => intro i hi; simp at hi
  | cons e N ih =>
    intro i hi
    rcases i with _ | i
    · simpa using hN.1
    · have := ih hN.2 i (by simp at hi ⊢; omega)
      simpa using this

theorem mem_drop_idx {E : Edges} {i j : ℕ} (hj : j < E.length) (hij : i < j) : E[j] ∈ E.drop (i + 1) := by
  rw [List.mem_iff_getElem]
  refine ⟨j - (i + 1), by simp; omega, ?_⟩
  simp only [List.getElem_drop]
  congr 1
  omega

theorem mem_Eg_idx {Eg E'' : Edges} (h : InvG Eg E'') {e : KeccakState × KeccakState} (he : e ∈ Eg) :
    ∃ j, ∃ hj : j < E''.length, E''.length - Eg.length ≤ j ∧ E''[j] = e := by
  obtain ⟨N, rfl, -⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  refine ⟨N.length + k, by simp; omega, by simp, ?_⟩
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

/-! ### One link -/

variable {Eg E'' : Edges}

/-- **An older input carrying a good answer's capacity is impossible**: an edge at `j` whose input carries the
capacity of the good answer at `i` is newer (`j < i`). -/
theorem idx_lt_of_capEq (i : ℕ) (hi : i < E''.length) (hY : YGood (E''[i]).1 (E''[i]).2 (E''.drop (i + 1))) (j : ℕ)
    (hj : j < E''.length) (hc : CapEq 17 (E''[i]).2 (E''[j]).1) : j < i := by
  by_contra hji
  rcases Nat.lt_or_eq_of_le (not_lt.1 hji) with h | h
  · exact (hY.2.2.2 _ (mem_drop_idx hj h)).1 hc
  · subst h
    exact hY.2.1 hc

/-- **An older input that is a good answer's seed input is impossible.** -/
theorem idx_lt_of_seed (i : ℕ) (hi : i < E''.length) (hY : YGood (E''[i]).1 (E''[i]).2 (E''.drop (i + 1))) (j : ℕ)
    (hj : j < E''.length) (hs : seedOf (E''[i]).2 = (E''[j]).1) : j < i := by
  by_contra hji
  rcases Nat.lt_or_eq_of_le (not_lt.1 hji) with h | h
  · exact (hY.2.2.2 _ (mem_drop_idx hj h)).2 hs
  · subst h
    exact hY.2.2.1 hs

/-- **A new edge with a zero-capacity input has a good answer.** -/
theorem yGood_of_capZ (h : InvG Eg E'') (j : ℕ) (hj : j < E''.length - Eg.length) (hz : capZ (E''[j]'(by omega)).1) :
    YGood (E''[j]'(by omega)).1 (E''[j]'(by omega)).2 (E''.drop (j + 1)) := by
  rcases (invG_at h j hj).2.2 with hY | hX
  · exact hY
  · exact absurd hz hX.1

/-- **A new edge whose input carries an older answer's capacity has a good answer.** -/
theorem yGood_of_older (h : InvG Eg E'') (j : ℕ) (hj : j < E''.length - Eg.length) (i : ℕ) (hi : i < E''.length)
    (hji : j < i) (hc : CapEq 17 (E''[j]'(by omega)).1 (E''[i]).2) :
    YGood (E''[j]'(by omega)).1 (E''[j]'(by omega)).2 (E''.drop (j + 1)) := by
  rcases (invG_at h j hj).2.2 with hY | hX
  · exact hY
  · exact absurd hc (hX.2 _ (mem_drop_idx hi hji))

/-- An input recorded in the edges, not an input of `Eg`, is at a new position. -/
theorem new_of_not_Eg (h : InvG Eg E'') {x y : KeccakState} (hl : forwardLookup E'' x = some y)
    (hx : ∀ e ∈ Eg, e.1 ≠ x) :
    ∃ i, ∃ hi : i < E''.length - Eg.length, E''[i]'(by omega) = (x, y) ∧
      ∀ j (hj : j < i), (E''[j]'(by omega)).1 ≠ x := by
  obtain ⟨i, hi, he, hm⟩ := forwardLookup_idx hl
  refine ⟨i, ?_, he, hm⟩
  by_contra hc
  obtain ⟨N, rfl, -⟩ := h
  have hmem : (N ++ Eg)[i] ∈ Eg := by
    rw [List.getElem_append_right (by simp at hc ⊢; omega)]
    exact List.getElem_mem _
  exact hx _ hmem (by rw [he])

/-! ### The chain -/

/-- **The first position of a recorded input is new with a good answer**, as a hypothesis on a list's head. -/
def HeadGood (Eg E'' : Edges) (x : KeccakState) : Prop :=
  ∀ i (hi : i < E''.length), (E''[i]).1 = x → (∀ j (hj : j < i), (E''[j]'(by omega)).1 ≠ x) →
    ∃ hN : i < E''.length - Eg.length, YGood (E''[i]'(by omega)).1 (E''[i]'(by omega)).2 (E''.drop (i + 1))

theorem absTr_head : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8) (tr : List (KeccakState × KeccakState)),
    AbsTr b st d tr → ∃ y rest, tr = (blockIn st (if b = 0 then padBlock d else d.take rate), y) :: rest
  | 0, st, d, tr, ⟨y, h⟩ => ⟨y, [], by simpa using h⟩
  | b + 1, st, d, tr, ⟨y, rest, h, _⟩ => ⟨y, rest, by simpa using h⟩

/-- **The trace of `absorbWith` is new and in order**: if its first input's first position is new with a good
answer, so is its last call's edge, at a position `iL`, and every input of the trace is recorded only at `iL` or
after. -/
theorem absChain (h : InvG Eg E'') :
    ∀ (b : ℕ) (st : KeccakState) (d : List UInt8) (tr : List (KeccakState × KeccakState)), AbsTr b st d tr →
      (∀ e ∈ tr, forwardLookup E'' e.1 = some e.2) →
      HeadGood Eg E'' (blockIn st (if b = 0 then padBlock d else d.take rate)) →
        ∃ iL, ∃ hiL : iL < E''.length - Eg.length,
          (E''[iL]'(by omega)).2 = (tr.getLastD (default, default)).2 ∧
          YGood (E''[iL]'(by omega)).1 (E''[iL]'(by omega)).2 (E''.drop (iL + 1)) ∧
          ∀ e ∈ tr, ∀ j (hj : j < E''.length), (E''[j]).1 = e.1 → iL ≤ j := by
  intro b
  induction b with
  | zero =>
    intro st d tr htr hrec hH
    obtain ⟨y, rfl⟩ := htr
    obtain ⟨i, hi, he, hm⟩ := forwardLookup_idx (hrec _ (List.mem_singleton_self _))
    obtain ⟨hN, hY⟩ := hH i hi (by rw [he]; simp) hm
    refine ⟨i, hN, by simp [he], hY, fun e he' j hj hje ↦ ?_⟩
    rw [List.mem_singleton] at he'
    subst he'
    by_contra hc
    exact hm j (by omega) hje
  | succ b ih =>
    intro st d tr htr hrec hH
    obtain ⟨y, rest, rfl, hrest⟩ := htr
    obtain ⟨i, hi, he, hm⟩ := forwardLookup_idx (hrec _ List.mem_cons_self)
    obtain ⟨hN, hY⟩ := hH i hi (by rw [he]; simp) hm
    obtain ⟨y1, rest1, hr1⟩ := absTr_head b y (d.drop rate) rest hrest
    have hrec' : ∀ e ∈ rest, forwardLookup E'' e.1 = some e.2 := fun e he ↦ hrec e (List.mem_cons_of_mem _ he)
    have hH' : HeadGood Eg E'' (blockIn y (if b = 0 then padBlock (d.drop rate) else (d.drop rate).take rate)) := by
      intro j hj hje hmj
      have hc : CapEq 17 (E''[i]).2 (E''[j]).1 := by
        rw [he, hje]
        exact (capEq_blockIn _ _).symm
      have hji := idx_lt_of_capEq i hi hY j hj hc
      exact ⟨by omega, yGood_of_older h j (by omega) i hi hji (by rw [he, hje]; exact capEq_blockIn _ _)⟩
    obtain ⟨iL, hiL, hlast, hYL, hall⟩ := ih y (d.drop rate) rest hrest hrec' hH'
    have hne : rest ≠ [] := by rw [hr1]; simp
    refine ⟨iL, hiL, by rw [hlast, hr1]; simp only [List.getLastD_cons], hYL, fun e he' j hj hje ↦ ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · -- the first input: recorded first at `i`, and `iL` is newer than `rest`'s head, newer than `i`.
      obtain ⟨j1, hj1, he1, -⟩ := forwardLookup_idx (hrec' _ (by rw [hr1]; exact List.mem_cons_self))
      have h1 := hall _ (by rw [hr1]; exact List.mem_cons_self) j1 hj1 (by rw [he1])
      have hc : CapEq 17 (E''[i]).2 (E''[j1]).1 := by
        rw [he, he1]
        simp only
        split_ifs <;> exact (capEq_blockIn _ _).symm
      have h2 := idx_lt_of_capEq i hi hY j1 hj1 hc
      by_contra hc'
      exact hm j (by omega) hje
    · exact hall e he' j hj hje

/-- **`λ`'s input is fresh against the old edges and the chain** (pure): over good edges above `Eg` with a fresh
root, the claim's Keccak-256 trace `tr` (from the zero state) and the seed answer `ys`, all recorded, `λ`'s input
`duplexInput ⟨ys, rootPend root⟩` is no input of `Eg`, of the trace, nor the seed input, and has a non-zero
capacity; every position recording it is newer than the seed's. -/
theorem det_lam (h : InvG Eg E'') (root : Digest) (hR : RootFresh Eg root) (c : Commitment) (claim : Claim)
    (hc : c.root = root) (tr : List (KeccakState × KeccakState))
    (htr : AbsTr ((pcsClaimBytes c claim).length / rate) zeroSt (pcsClaimBytes c claim) tr)
    (hrec : ∀ e ∈ tr, forwardLookup E'' e.1 = some e.2) (ys : KeccakState)
    (hs : forwardLookup E'' (seedOf (tr.getLastD (default, default)).2) = some ys) :
    (∀ e ∈ Eg, e.1 ≠ duplexInput ⟨ys, rootPend root⟩) ∧ (∀ e ∈ tr, e.1 ≠ duplexInput ⟨ys, rootPend root⟩) ∧
      seedOf (tr.getLastD (default, default)).2 ≠ duplexInput ⟨ys, rootPend root⟩ ∧ ¬ capZ (duplexInput ⟨ys, rootPend root⟩) := by
  set d := pcsClaimBytes c claim
  set xl := duplexInput ⟨ys, rootPend root⟩
  -- The first block is fresh in `Eg`, so new, with a good answer.
  have hfirst : blockIn zeroSt (if d.length / rate = 0 then padBlock d else d.take rate) = Zk5FS.firstBlock d := by
    unfold Zk5FS.firstBlock
    split_ifs <;> rfl
  have hH : HeadGood Eg E'' (blockIn zeroSt (if d.length / rate = 0 then padBlock d else d.take rate)) := by
    intro i hi hie hm
    have hroot : RootIn (E''[i]).1 root := ⟨c.ood, claim, by rw [hie, hfirst, ← hc]⟩
    have hN : i < E''.length - Eg.length := by
      by_contra hc'
      obtain ⟨N, hE, -⟩ := h
      have hmem : E''[i] ∈ Eg := by
        have : E''[i] = (N ++ Eg)[i]'(by rw [← hE]; exact hi) := by simp only [hE]
        rw [this, List.getElem_append_right (by rw [hE] at hc'; simp at hc'; omega)]
        exact List.getElem_mem _
      exact hR _ hmem hroot
    refine ⟨hN, yGood_of_capZ h i hN ?_⟩
    rw [hie]
    exact capZ_blockIn_zero _
  obtain ⟨iL, hiL, hlast, hYL, hall⟩ := absChain h _ zeroSt d tr htr hrec hH
  -- The seed: newer than the last block, with a good answer.
  obtain ⟨is, his, hse, hsm⟩ := forwardLookup_idx hs
  have hseed : seedOf (E''[iL]'(by omega)).2 = (E''[is]).1 := by rw [hse, hlast]
  have hsL := idx_lt_of_seed iL (by omega) hYL is his hseed
  have hYs := yGood_of_capZ h is (by omega) (by rw [hse]; exact capZ_seedOf _)
  -- Every position recording `λ`'s input is newer than the seed's.
  have hcap : ∀ j (hj : j < E''.length), (E''[j]).1 = xl → j < is := by
    intro j hj hje
    refine idx_lt_of_capEq is his hYs j hj ?_
    rw [hse, hje]
    exact (capEq_duplexInput _ _).symm
  refine ⟨fun e he hex ↦ ?_, fun e he hex ↦ ?_, fun hex ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨j, hj, hjN, rfl⟩ := mem_Eg_idx h he
    have := hcap j hj hex
    omega
  · obtain ⟨j, hj, he1, -⟩ := forwardLookup_idx (hrec e he)
    have h1 := hall e he j hj (by rw [he1])
    have h2 := hcap j hj (by rw [he1]; exact hex)
    omega
  · have := hcap is his (by rw [hse]; exact hex)
    omega
  · have hys : ¬ capZ ys := by
      have := hYs.1
      rwa [hse] at this
    exact hys (fun j hj ↦ ((capEq_duplexInput ys (rootPend root)) j hj).symm.trans (hz j hj))

end

end V5z.StepWT
