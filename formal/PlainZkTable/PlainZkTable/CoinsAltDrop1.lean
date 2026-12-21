-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: level 1's top call left untracked). The widths
-- follow `E2ECompleteness`'s `wordsLE_levelsA` and leanerVM `mumbai`'s `ladder_folds` (6175f1a0, MIT OR Apache-2.0).
import PlainZkTable.CoinsAltInv
import PlainZkTable.CoinsAltSupp
import PlainZkTable.CoinsAltTopTree

/-!
# Level 1's tree does not reach the sponge's capacity

After the six lane rounds (ideal answers `y₁ … y₆`), level 1's tree (its leaves, lower levels and top call, run for
real) adds no input carrying the last lane answer's capacity (lanes `16 … 24`), but with probability
`(6 + calls) δI N` (**`prEvent_capHit_le`**). So the first sponge call after level 1's commitment (its input carries
`y₆`'s capacity) is fresh, whatever level 1's root is: level 1's top call need not be tracked.

* **Widths** (`wordsLE48_pcsOpeningScript`): every WHIR level after the first folds at most `4` variables
  (`ladder_tail_folds`), so the opening commits rows of at most `48` words: a level-1 leaf is three blocks.
* **Chains** (`ChainD E st k x`): `x` is the `k`-th block input of a Keccak-256 chain from `st`. Level 1's tree adds
  only chains of depth at most `2` from the zero state (`suppC_step1`).
* **Ancestry** (`Anc N k y`): `y` is an answer of `N` whose input carries an answer with ancestry `k - 1`; the lane
  rounds give `Anc 2 y₆` (`LaneL`).
* **`no_chain_hit`**: above the base, a chain of depth `k` never carries the capacity of an answer of ancestry `k`;
  **`no_capHit`**: so no input of the final edges carries `y₆`'s capacity.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open E2ECompleteness.Pcs.Cost (WordsLE OWordsLE oWordsLE_afterSend oWordsLE_afterSample length_wordOf_le
  length_flatMap_kBytes wordsLE_roundA wordsLE_foldRoundsA wordsLE_tailRoundsA wordsLE_sampleQueriesS
  length_levelWordFast)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β γ : Type}

/-! ## Widths -/

/-- **Every WHIR level after the first folds at most `4` variables**; decided over the admissible pairs. -/
theorem ladder_tail_folds (μ logInvRate : ℕ) (levels : List Whir.Level)
    (h : Whir.ladder μ logInvRate = some levels) : ∀ l ∈ levels.tail, l.fold ≤ 4 := by
  by_cases hadm : Whir.Admissible μ logInvRate
  · have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < Whir.maxLogInvRate + 1, Whir.Admissible μ r →
        ∀ levels, Whir.ladder μ r = some levels →
          (levels.tail.all fun l ↦ decide (l.fold ≤ 4)) = true := by
      decide +kernel
    have hk := key μ (Nat.lt_succ_of_le hadm.2.1) logInvRate (Nat.lt_succ_of_le hadm.2.2.2)
      hadm levels h
    simpa using hk
  · simp [Whir.ladder, hadm] at h

/-- **The WHIR levels commit rows of at most `48` words** when every level after the first folds at most `4`. -/
theorem wordsLE48_levelsA (μ : ℕ) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState) (Wt gt : Array E),
      (∀ l ∈ levels.tail, l.fold ≤ 4) → WordsLE 48 (LeanVM.Prover.levelsA μ index levels s Wt gt) := by
  intro levels
  induction levels with
  | nil => intros; trivial
  | cons level rest ih =>
    intro index s Wt gt hf
    cases rest with
    | nil =>
      rw [LeanVM.Prover.levelsA]
      refine WordsLE.bind (wordsLE_foldRoundsA _ _ _ _ _) fun ⟨s', lf, Wt', g'⟩ ↦ ?_
      dsimp only
      refine WordsLE.bind (WordsLE.sendList _) fun _ ↦
        WordsLE.bind (WordsLE.ret' _) fun ⟨rr, pd, tb⟩ ↦ ?_
      dsimp only
      refine WordsLE.bind WordsLE.grindS fun _ ↦ ?_
      refine WordsLE.bind (wordsLE_sampleQueriesS _ _ _) fun _ ↦ ?_
      refine WordsLE.bind WordsLE.sampleE fun _ ↦ ?_
      refine WordsLE.bind WordsLE.queryS fun _ ↦ ?_
      exact WordsLE.bind (wordsLE_roundA _ _ _) fun _ ↦ wordsLE_tailRoundsA _ _ _ _
    | cons next rest =>
      have hn : next.fold ≤ 4 := hf next (by simp)
      rw [LeanVM.Prover.levelsA]
      refine WordsLE.bind (wordsLE_foldRoundsA _ _ _ _ _) fun ⟨s', lf, Wt', g'⟩ ↦ ?_
      dsimp only
      refine WordsLE.bind (WordsLE.commitS fun p ↦ ?_) fun _ ↦ ?_
      · rw [length_levelWordFast]
        have : 2 ^ next.fold ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn
        omega
      refine WordsLE.bind (WordsLE.sampleN _) fun _ ↦ WordsLE.bind (WordsLE.sendE _) fun _ ↦
        WordsLE.bind (wordsLE_roundA _ _ _) fun _ ↦ WordsLE.bind (WordsLE.ret' _)
          fun ⟨rr, pd, tb⟩ ↦ ?_
      dsimp only
      refine WordsLE.bind WordsLE.grindS fun _ ↦ ?_
      refine WordsLE.bind (wordsLE_sampleQueriesS _ _ _) fun _ ↦ ?_
      refine WordsLE.bind WordsLE.sampleE fun _ ↦ ?_
      refine WordsLE.bind WordsLE.queryS fun _ ↦ ?_
      exact WordsLE.bind (wordsLE_roundA _ _ _) fun _ ↦
        ih _ _ _ _ fun l hl ↦ hf l (by simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl)

/-- **The honest PCS opening script commits rows of at most `48` words.** -/
theorem wordsLE48_pcsOpeningScript (n : ℕ) (table : Array K) (z : List E) (c : Commitment) (claim : Claim) :
    WordsLE 48 (pcsOpeningScript n table z c claim) := by
  unfold pcsOpeningScript
  refine WordsLE.bind WordsLE.sampleE fun lam ↦ ?_
  split
  · trivial
  · rename_i config hc
    exact WordsLE.bind (wordsLE_roundA _ _ _) fun _ ↦
      wordsLE48_levelsA _ _ _ _ _ _ (ladder_tail_folds _ _ _ hc)

/-! ## Chains -/

/-- **`x` is the `k`-th block input of a Keccak-256 chain from `st`** in the edges `E`. -/
inductive ChainD (E : Edges) (st : KeccakState) : ℕ → KeccakState → Prop
  | base (b : List UInt8) : ChainD E st 0 (blockIn st b)
  | step {k : ℕ} {z a : KeccakState} (b : List UInt8) (hz : ChainD E st k z) (he : (z, a) ∈ E) :
      ChainD E st (k + 1) (blockIn a b)

theorem ChainD.mono {E E' : Edges} (hE : ∀ e ∈ E, e ∈ E') {st : KeccakState} {k : ℕ} {x : KeccakState}
    (h : ChainD E st k x) : ChainD E' st k x := by
  induction h with
  | base b => exact .base b
  | step b _ he ih => exact .step b ih (hE _ he)

/-- A chain of depth at most `2` from the zero state. -/
def Ch2 (E : Edges) (e : KeccakState × KeccakState) : Prop := ∃ k ≤ 2, ChainD E zeroSt k e.1

theorem Ch2.mono {E E' : Edges} (hE : ∀ e ∈ E, e ∈ E') {e : KeccakState × KeccakState} (h : Ch2 E e) : Ch2 E' e :=
  let ⟨k, hk, h⟩ := h; ⟨k, hk, h.mono hE⟩

/-- **A run whose new edges have `C`** (the old ones kept). -/
def SuppC (C : Edges → KeccakState × KeccakState → Prop) (m : StateT (Edges × A) ProbComp γ) : Prop :=
  ∀ s : Edges × A, ∀ q ∈ support (m.run s), (∀ e ∈ s.1, e ∈ q.2.1) ∧ ∀ e ∈ q.2.1, e ∈ s.1 ∨ C q.2.1 e

section SuppC

variable {C : Edges → KeccakState × KeccakState → Prop}
  (hC : ∀ E E' e, (∀ x ∈ E, x ∈ E') → C E e → C E' e)
include hC

theorem SuppC.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp β}
    (hm : SuppC C m) (hk : ∀ b, SuppC C (k b)) : SuppC C (m >>= k) := by
  intro s q hq
  rw [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  obtain ⟨g1, n1⟩ := hm s q1 hq1
  obtain ⟨g2, n2⟩ := hk q1.1 q1.2 q hq
  refine ⟨fun e he ↦ g2 e (g1 e he), fun e he ↦ ?_⟩
  rcases n2 e he with h | h
  · rcases n1 e h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hC _ _ _ g2 h')
  · exact Or.inr h

omit hC in
theorem suppC_pure (b : γ) : SuppC (A := A) C (pure b) := by
  intro s q hq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  exact ⟨fun e he ↦ he, fun e he ↦ Or.inl he⟩

theorem SuppC.map {m : StateT (Edges × A) ProbComp γ} (hm : SuppC C m) (f : γ → β) : SuppC C (f <$> m) := by
  rw [map_eq_bind_pure_comp]
  exact hm.bind hC fun _ ↦ suppC_pure _

theorem SuppC.listMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (hf : ∀ b, SuppC C (f b)) :
    ∀ l : List ε, SuppC C (l.mapM f)
  | [] => by simpa using suppC_pure (A := A) (C := C) ([] : List γ)
  | b :: l => by
    rw [List.mapM_cons]
    exact (hf b).bind hC fun _ ↦ (SuppC.listMapM f hf l).bind hC fun _ ↦ suppC_pure _

theorem SuppC.arrayMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (hf : ∀ b, SuppC C (f b))
    (l : Array ε) : SuppC C (l.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact (SuppC.listMapM hC f hf l.toList).map hC _

end SuppC

theorem ch2_mono : ∀ (E E' : Edges) (e : KeccakState × KeccakState), (∀ x ∈ E, x ∈ E') → Ch2 E e → Ch2 E' e :=
  fun _ _ _ hE h ↦ h.mono hE

/-- **Absorbing `b + 1` blocks from a chain state**: the new edges are chain inputs of depth at most `d + b`, the
answer's input one of depth `d + b`. -/
theorem supp_absorbD (st0 : KeccakState) : ∀ (b d : ℕ) (st : KeccakState) (dat : List UInt8) (s : Edges × A),
    (∀ bb, ChainD s.1 st0 d (blockIn st bb)) →
    ∀ q ∈ support ((absorbWith edgePerm b st dat).run s),
      (∀ e ∈ s.1, e ∈ q.2.1) ∧ (∃ x, (x, q.1) ∈ q.2.1 ∧ ChainD q.2.1 st0 (d + b) x) ∧
        ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ k ≤ d + b, ChainD q.2.1 st0 k e.1
  | 0, d, st, dat, s, hst, q, hq => by
    obtain ⟨h1, h2, h3⟩ := supp_edgePerm _ s q hq
    refine ⟨h2, ⟨_, h1, (hst _).mono h2⟩, fun e he ↦ ?_⟩
    rcases h3 e he with h | h
    · exact Or.inl h
    · exact Or.inr ⟨d, le_rfl, by rw [h]; exact (hst _).mono h2⟩
  | b + 1, d, st, dat, s, hst, q, hq => by
    simp only [absorbWith, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨q1, hq1, hq⟩ := hq
    obtain ⟨m1, g1, n1⟩ := supp_edgePerm _ s q1 hq1
    have hst' : ∀ bb, ChainD q1.2.1 st0 (d + 1) (blockIn q1.1 bb) := fun bb ↦
      .step bb ((hst _).mono g1) m1
    obtain ⟨g2, ⟨x, hx, hxd⟩, n2⟩ := supp_absorbD st0 b (d + 1) q1.1 (dat.drop rate) q1.2 hst' q hq
    refine ⟨fun e he ↦ g2 e (g1 e he), ⟨x, hx, by rw [show d + (b + 1) = d + 1 + b by omega]; exact hxd⟩,
      fun e he ↦ ?_⟩
    rcases n2 e he with h | ⟨k, hk, h⟩
    · rcases n1 e h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨d, by omega, by rw [h']; exact ((hst _).mono g1).mono g2⟩
    · exact Or.inr ⟨k, by omega, h⟩

/-- **A Keccak-256 of at most two whole blocks**: chains of depth at most `2` from the zero state. -/
theorem suppC_keccak (dat : List UInt8) (hd : dat.length / rate ≤ 2) :
    SuppC (A := A) Ch2 (KeccakHash.keccak256With edgePerm dat) := by
  intro s q hq
  simp only [KeccakHash.keccak256With, StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨g, -, n⟩ := supp_absorbD zeroSt _ 0 _ dat s (fun bb ↦ .base bb) q1 hq1
  exact ⟨g, fun e he ↦ (n e he).imp id fun ⟨k, hk, h⟩ ↦ ⟨k, by omega, h⟩⟩

theorem suppC_edgePerm_top (lv : Array Digest) : SuppC (A := A) Ch2 (edgePerm (topIn lv)) := by
  intro s q hq
  obtain ⟨-, h2, h3⟩ := supp_edgePerm _ s q hq
  exact ⟨h2, fun e he ↦ (h3 e he).imp id fun h ↦ ⟨0, by omega, by rw [h]; exact .base _⟩⟩

theorem suppC_parentsM (lv : Array Digest) (k : ℕ) : SuppC (A := A) Ch2 (parentsM edgePerm lv k) := by
  unfold parentsM
  exact SuppC.arrayMapM ch2_mono _ (fun j ↦ suppC_keccak _ (by simp [digestBytes_len, rate])) _

theorem suppC_lowM : ∀ (j : ℕ) (lv : Array Digest), SuppC (A := A) Ch2 (Coins.lowM edgePerm j lv)
  | 0, lv => suppC_pure _
  | j + 1, lv => by
    unfold Coins.lowM
    exact (suppC_parentsM lv _).bind ch2_mono fun up ↦ (suppC_lowM j up).bind ch2_mono fun _ ↦ suppC_pure _

theorem suppC_leafDigestsM (h : ℕ) (w : Word) (hw : ∀ i, (w i).length ≤ 48) :
    SuppC (A := A) Ch2 (leafDigestsM edgePerm h w) := by
  unfold leafDigestsM
  refine SuppC.arrayMapM ch2_mono _ (fun i ↦ suppC_keccak _ ?_) _
  rw [length_flatMap_kBytes]
  have := hw i
  simp only [rate]
  omega

/-- **Level 1's tree**: its leaves, lower levels and top call. -/
def step1 (n : ℕ) (w : Word) : StateT (Edges × A) ProbComp ((List (Array Digest) × Array Digest) × KeccakState) := do
  let l ← leafDigestsM edgePerm (n - 7 + 1) w
  let r₁ ← Coins.lowM edgePerm (n - 7) l
  let y₁ ← edgePerm (topIn r₁.2)
  return (r₁, y₁)

theorem suppC_step1 (n : ℕ) (w : Word) (hw : ∀ i, (w i).length ≤ 48) : SuppC (A := A) Ch2 (step1 n w) := by
  unfold step1
  exact (suppC_leafDigestsM _ w hw).bind ch2_mono fun l ↦ (suppC_lowM _ l).bind ch2_mono fun r₁ ↦
    (suppC_edgePerm_top _).bind ch2_mono fun _ ↦ suppC_pure _

/-- Level 1's tree's calls. -/
def K1 (n : ℕ) : ℕ := 2 ^ (n - 7 + 1) * 3 + 2 ^ (n - 7 + 1) + 1

theorem nci_step1 {B : Edges} {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (n : ℕ) (w : Word)
    (hw : ∀ i, (w i).length ≤ 48) : NCI (A := A) (InvFrom B) (δI N) N (step1 n w) (K1 n) := by
  unfold step1 K1
  exact ((nci_leafDigestsM hN _ w hw).bind fun l ↦ (nci_lowM hN _ l).bind fun r₁ ↦
    (nci_edgePerm hN _).bind fun _ ↦ nci_pure _).mono (by omega)

/-! ## Ancestry -/

/-- **`y` is an answer of `N` of ancestry `k`**: its input carries the capacity of an answer of ancestry `k - 1`. -/
def Anc (N : Edges) : ℕ → KeccakState → Prop
  | 0, y => ∃ x, (x, y) ∈ N
  | k + 1, y => ∃ x, (x, y) ∈ N ∧ ∃ y', Anc N k y' ∧ CapEq 17 x y'

theorem Anc.mono {N N' : Edges} (hN : ∀ e ∈ N, e ∈ N') : ∀ {k : ℕ} {y : KeccakState}, Anc N k y → Anc N' k y
  | 0, _, ⟨x, hx⟩ => ⟨x, hN _ hx⟩
  | _ + 1, _, ⟨x, hx, y', hy', hc⟩ => ⟨x, hN _ hx, y', Anc.mono hN hy', hc⟩

theorem Anc.pred {N : Edges} : ∀ {k : ℕ} {y : KeccakState}, Anc N (k + 1) y → Anc N k y
  | 0, _, ⟨x, hx, _⟩ => ⟨x, hx⟩
  | _ + 1, _, ⟨x, hx, y', hy', hc⟩ => ⟨x, hx, y', Anc.pred hy', hc⟩

theorem Anc.of_le {N : Edges} : ∀ {k k' : ℕ} {y : KeccakState}, Anc N k' y → k ≤ k' → Anc N k y
  | k, k', y, h, hk => by
    induction k' with
    | zero => rwa [show k = 0 by omega]
    | succ k' ih =>
      rcases Nat.lt_or_ge k (k' + 1) with hk' | hk'
      · exact ih h.pred (by omega)
      · rwa [show k = k' + 1 by omega]

theorem InvN.good_of_mem : ∀ {N B : Edges}, InvN N B → ∀ {e : KeccakState × KeccakState}, e ∈ N → ¬ capZ e.2
  | [], _, _, _, he => absurd he List.not_mem_nil
  | _ :: _, _, h, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1.1
    · exact InvN.good_of_mem h.2 he

theorem capEq17_blockIn (a : KeccakState) (b : List UInt8) : CapEq 17 (blockIn a b) a :=
  fun j hj ↦ blockIn_getElem a b j hj

/-- **A chain of depth `k` never carries the capacity of an answer of ancestry `k`**, above the base. -/
theorem no_chain_hit {N B : Edges} (hinv : InvN N B) :
    ∀ {k : ℕ} {z y : KeccakState}, ChainD (N ++ B) zeroSt k z → Anc N k y → CapEq 17 z y → False := by
  intro k z y hz
  induction hz generalizing y with
  | base b =>
    intro ⟨x, hx⟩ hc
    exact hinv.good_of_mem hx (capZ_of_capEq hc.symm (capZ_blockIn_zero b))
  | step b hz he ih =>
    rename_i k z a
    intro ⟨x, hx, y', hy', hc'⟩ hc
    have hea : CapEq 17 (z, a).2 (x, y).2 := (capEq17_blockIn a b).symm.trans hc
    have := InvN.unique hinv hx he hea
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ih hy' hc'

/-- **No input of the final edges carries the last lane answer's capacity**: the edges are `M ++ (x, y) :: C`
above the base `B` (`C = Cn ++ B`), `y` of ancestry `2`, every edge old (in `(x, y) :: C`) or a chain of depth at
most `2`. -/
theorem no_capHit {M Cn B : Edges} {x y : KeccakState} (hinv : InvN (M ++ (x, y) :: Cn) B)
    (hanc : Anc (M ++ (x, y) :: Cn) 2 y)
    (hcls : ∀ e ∈ M ++ (x, y) :: Cn ++ B, e ∈ (x, y) :: (Cn ++ B) ∨ Ch2 (M ++ (x, y) :: Cn ++ B) e) :
    ¬ ∃ e ∈ M ++ (x, y) :: Cn ++ B, CapEq 16 y e.1 := by
  rintro ⟨e, he, hc⟩
  have hgood := (InvN.append_cons hinv).1
  rcases hcls e he with h | ⟨k, hk, hz⟩
  · rcases List.mem_cons.1 h with rfl | h
    · exact hgood.2.2.1 hc
    · exact hgood.2.2.2 e h hc
  · exact no_chain_hit hinv hz (hanc.of_le hk) (hc.symm.mono (by norm_num))

/-! ## The lane rounds -/

/-- **The lane rounds' edges** (newest first): each input carries the previous answer's capacity, the oldest the
start state's. -/
inductive LaneL : Edges → KeccakState → KeccakState → Prop
  | one {x y st : KeccakState} (h : CapEq 16 x st) : LaneL [(x, y)] st y
  | cons {x y st y' : KeccakState} {L : Edges} (hL : LaneL L st y') (h : CapEq 16 x y') : LaneL ((x, y) :: L) st y

theorem LaneL.snoc {L : Edges} {st' yo : KeccakState} (h : LaneL L st' yo) {x st : KeccakState}
    (hx : CapEq 16 x st) : LaneL (L ++ [(x, st')]) st yo := by
  induction h with
  | one h' => exact .cons (.one hx) h'
  | cons _ h' ih => exact .cons ih h'

theorem LaneL.anc {L : Edges} {st y : KeccakState} (h : LaneL L st y) : ∀ k, k < L.length → Anc L k y := by
  induction h with
  | one _ =>
    intro k hk
    simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    exact ⟨_, List.mem_singleton_self _⟩
  | cons hL h ih =>
    rename_i x y0 st0 y' L0
    intro k hk
    cases k with
    | zero => exact ⟨x, List.mem_cons_self ..⟩
    | succ k =>
      simp only [List.length_cons] at hk
      exact ⟨x, List.mem_cons_self .., y', (ih k (by omega)).mono fun e he ↦ List.mem_cons_of_mem _ he,
        h.mono (by norm_num)⟩

theorem capEq16_duplexInput (y : KeccakState) (pend : List (E × ℕ)) : CapEq 16 (duplexInput ⟨y, pend⟩) y :=
  fun j hj ↦ duplexInput_cap y pend j.val hj j.isLt

theorem interpI_map_ret {δ : Type} (P : CProg A α) (f : α → δ) :
    interpI (P.bind fun r ↦ CProg.ret (f r)).erase = f <$> interpI P.erase := by
  rw [CProg.erase_bind]
  show FProg.interpWith idealPerm _ = _
  rw [FProg.interpWith_bind, map_eq_bind_pure_comp]
  rfl

/-- One lane round run ideally. -/
theorem interpI_laneRoundsC_succ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    interpI (laneRoundsC (A := A) (k + 1) sp S).erase =
      idealPerm (duplexInput sp) >>= fun st ↦
        (fun r ↦ (challengeOf st :: r.1, r.2.1, r.2.2)) <$>
          interpI (laneRoundsC k (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S)).1
            (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S)).2).erase := by
  have h := laneRoundsC_succ_bind (A := A) k sp S CProg.ret
  rw [cbind_ret] at h
  rw [h]
  show (idealPerm _ >>= fun st ↦ interpI _) = _
  congr 1
  funext st
  exact interpI_map_ret _ _

theorem supp_lane_succ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) (s : Edges × A)
    (q : (List E × Sponge × Option (Script Unit)) × (Edges × A))
    (hq : q ∈ support ((interpI (laneRoundsC (A := A) (k + 1) sp S).erase).run s)) :
    ∃ (st : KeccakState) (R : Sponge × Option (Script Unit)) (q2 : (List E × Sponge × Option (Script Unit)) × (Edges × A)),
      R.1.state = st ∧ q2 ∈ support ((interpI (laneRoundsC (A := A) k R.1 R.2).erase).run
        ((duplexInput sp, st) :: s.1, s.2)) ∧ q.2 = q2.2 ∧ q.1.2.1 = q2.1.2.1 := by
  rw [interpI_laneRoundsC_succ, StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  rw [idealPerm_run', support_map] at hq1
  obtain ⟨st, -, rfl⟩ := hq1
  rw [StateT.run_map, support_map] at hq
  obtain ⟨q2, hq2, rfl⟩ := hq
  exact ⟨st, _, q2, readsOut_state 2 _ _, hq2, rfl, rfl⟩

/-- **The lane rounds' edges**, run ideally. -/
theorem supp_laneRounds (k : ℕ) : ∀ (sp : Sponge) (S : Option (Script Unit)) (s : Edges × A),
    ∀ q ∈ support ((interpI (laneRoundsC (A := A) (k + 1) sp S).erase).run s),
      ∃ L, q.2.1 = L ++ s.1 ∧ L.length = k + 1 ∧ LaneL L sp.state q.1.2.1.state := by
  induction k with
  | zero =>
    intro sp S s q hq
    obtain ⟨st, R, q2, hR, hq2, h2, h1⟩ := supp_lane_succ 0 sp S s q hq
    have h0 : laneRoundsC (A := A) 0 R.1 R.2 = CProg.ret ([], R.1, R.2) := rfl
    rw [h0] at hq2
    change q2 ∈ support ((pure ([], R.1, R.2) : StateT (Edges × A) ProbComp _).run _) at hq2
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq2
    subst hq2
    refine ⟨[(duplexInput sp, st)], by rw [h2]; rfl, rfl, ?_⟩
    rw [h1]
    simp only
    rw [hR]
    exact .one (capEq16_duplexInput sp.state sp.pending)
  | succ k ih =>
    intro sp S s q hq
    obtain ⟨st, R, q2, hR, hq2, h2, h1⟩ := supp_lane_succ (k + 1) sp S s q hq
    obtain ⟨L, hL, hlen, hlane⟩ := ih R.1 R.2 _ q2 hq2
    rw [hR] at hlane
    refine ⟨L ++ [(duplexInput sp, st)], by rw [h2, hL]; simp, by simp [hlen], ?_⟩
    rw [h1]
    exact hlane.snoc (capEq16_duplexInput sp.state sp.pending)

/-- The lane rounds, run ideally, keep `InvFrom B`, but with probability `k δI N`. -/
theorem nci_laneRounds {B : Edges} {N : ℕ} : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    NCI (A := A) (InvFrom B) (δI N) N (interpI (laneRoundsC (A := A) k sp S).erase) k
  | 0, sp, S => by
    simp only [laneRoundsC, CProg.erase, FProg.interpWith]
    exact nci_pure _
  | k + 1, sp, S => by
    rw [interpI_laneRoundsC_succ]
    exact ((nci_idealPerm _).bind fun st ↦ (nci_laneRounds k _ _).map _).mono (by omega)

theorem InvN.append : ∀ {M L B : Edges}, InvN M (L ++ B) → InvN L B → InvN (M ++ L) B
  | [], _, _, _, h => h
  | _ :: M, L, B, h, hL => ⟨by simpa using h.1, InvN.append h.2 hL⟩

/-- **The hit is impossible above the lane rounds**: the lane rounds' edges `L` (at least three) and level 1's
tree's `M`, good above the base. -/
theorem no_capHit_lanes {s1 L M : Edges} {st y : KeccakState} (hlane : LaneL L st y) (hlen : 3 ≤ L.length)
    (hLinv : InvN L s1) (hMinv : InvN M (L ++ s1))
    (hcls : ∀ e ∈ M ++ (L ++ s1), e ∈ L ++ s1 ∨ Ch2 (M ++ (L ++ s1)) e) :
    ¬ ∃ e ∈ M ++ (L ++ s1), CapEq 16 y e.1 := by
  have hanc := hlane.anc 2 (by omega)
  cases hlane with
  | one h => simp at hlen
  | cons hL0 h0 =>
    rename_i x y' Lr
    have hall : InvN (M ++ (x, y) :: Lr) s1 := InvN.append hMinv hLinv
    have heq : M ++ ((x, y) :: Lr ++ s1) = M ++ (x, y) :: Lr ++ s1 := by simp
    rw [heq] at hcls ⊢
    exact no_capHit hall (hanc.mono fun e he ↦ by simp [he]) fun e he ↦ by
      rcases hcls e he with h | h
      · left; simpa using h
      · right; exact h

/-! ## The hit's probability -/

/-- **The six lane rounds, then level 1's tree.** -/
def lanesStep1 (n : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    StateT (Edges × A) ProbComp ((List E × Sponge × Option (Script Unit)) ×
      ((List (Array Digest) × Array Digest) × KeccakState)) :=
  interpI (laneRoundsC (A := A) 6 sp S).erase >>= fun r3 ↦ (fun r ↦ (r3, r)) <$> step1 n (Script.wordOf r3.2.2)

open Classical in
/-- **Level 1's tree does not reach the last lane answer's capacity**: after the six lane rounds and level 1's tree,
some input carries the sponge state's capacity (lanes `16 … 24`) with probability at most `(6 + K1 n) δI N`. -/
theorem prEvent_capHit_le (n N : ℕ) (hN : 2 * N ≤ Fintype.card KeccakState) (sp : Sponge)
    (S : Option (Script Unit)) (hS : OWordsLE 48 S) (s : Edges × A) (hs : s.1.length + 6 + K1 n ≤ N) :
    Pr{let q ← (lanesStep1 (A := A) n sp S).run s}[∃ e ∈ q.2.1, CapEq 16 q.1.1.2.1.state e.1] ≤
      ((6 + K1 n : ℕ) : ℝ≥0∞) * δI N := by
  unfold lanesStep1
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  have hlane := nci_laneRounds (A := A) (B := s.1) (N := N) 6 sp S
  calc ∑' q, Pr{let y ← (interpI (laneRoundsC (A := A) 6 sp S).erase).run s}[y = q] *
        Pr{let p ← ((fun r ↦ (q.1, r)) <$> step1 n (Script.wordOf q.1.2.2)).run q.2}[
          ∃ e ∈ p.2.1, CapEq 16 p.1.1.2.1.state e.1]
      ≤ ∑' q, Pr{let y ← (interpI (laneRoundsC (A := A) 6 sp S).erase).run s}[y = q] *
          ((if InvFrom s.1 q.2.1 then 0 else 1) + K1 n * δI N) := by
        refine tsum_le_of_support _ _ _ fun q hq ↦ ?_
        split_ifs with hinv
        · rw [zero_add, StateT.run_map, prEvent_map]
          obtain ⟨L, hL, hlen, hlaneL⟩ := supp_laneRounds 5 sp S s q hq
          have hw : ∀ i, (Script.wordOf q.1.2.2 i).length ≤ 48 := fun i ↦ length_wordOf_le
            ((hI_laneRoundsC (A := A) (OWordsLE 48) (fun _ h ↦ oWordsLE_afterSend h)
              (fun c _ h ↦ oWordsLE_afterSample c h) 5 sp S hS s q hq).2.2) i
          have hlen2 : q.2.1.length ≤ s.1.length + 6 := by rw [hL, List.length_append, hlen]; omega
          refine le_trans (prEvent_mono_of_support _ _ (fun p ↦ ¬ InvFrom q.2.1 p.2.1) fun p hp hhit hinv' ↦ ?_)
            ((nci_step1 (B := q.2.1) hN n _ hw).2 q.2 (invFrom_base _) (by unfold K1 at hs ⊢; omega))
          obtain ⟨M, hM, hMinv⟩ := hinv'
          obtain ⟨L', hL', hL'inv⟩ := hinv
          have hLL : L' = L := by rw [hL] at hL'; exact List.append_cancel_right hL'.symm
          rw [hLL] at hL'inv
          obtain ⟨g, ncls⟩ := suppC_step1 n _ hw q.2 p hp
          have hp1 : p.2.1 = M ++ (L ++ s.1) := by rw [hM, hL]
          rw [hL] at hMinv
          refine no_capHit_lanes hlaneL (by omega) hL'inv hMinv (fun e he ↦ ?_) ?_
          · rw [← hp1] at he ⊢
            rcases ncls e he with h | h
            · left; rw [← hL]; exact h
            · right; exact h
          · obtain ⟨e, he, hc⟩ := hhit
            exact ⟨e, by rw [← hp1]; exact he, hc⟩
        · exact le_add_right prEvent_le_one'
    _ = Pr{let q ← (interpI (laneRoundsC (A := A) 6 sp S).erase).run s}[¬ InvFrom s.1 q.2.1] + K1 n * δI N := by
        rw [tsum_add_const]
        congr 1
        rw [prEvent_eq_tsum_ite]
        exact tsum_congr fun q ↦ by split_ifs <;> simp_all
    _ ≤ 6 * δI N + K1 n * δI N := by
        refine add_le_add ?_ le_rfl
        have := hlane.2 s (invFrom_base _) (by omega)
        simpa using this
    _ = _ := by push_cast; ring

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.prEvent_capHit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.prEvent_capHit_le
