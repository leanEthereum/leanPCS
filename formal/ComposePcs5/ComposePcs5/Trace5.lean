-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/ComposePcs/ComposePcs/Chain2.lean` of this repository (each fresh query's error, the trace,
-- the two-oracle view, the roots answered after the adversary, the adversary's extractor) to v5z's chain and rounds.
import ComposePcs5.Chain5

/-!
# v5z's chain: each fresh query's error, the trace, mumbai's two-oracle model

* **`prob_listBad5P`**: a fresh query is bad, the candidates pinned, with probability at most
  `(7 |H| + 6) / 2^256 + Kc5.roundError P E` (the parse read off the history; the answers at the out-of-domain
  inputs fix the pinned candidate or pair; the answers the round reads are uniform);
* **`trace_core5P`**: a log holding the chain's six inputs, pinned candidates of the two roots satisfying
  `Kc5.Accepts5` at the chain's challenges while the witness fails the relation, has a bad fresh input;
* in the two-oracle model: `kcBad5P`, `rootBad5` (a fresh answer after the adversary's last query is one of its two
  roots), `advBad5P`, **`prob_advBad5P`** (`(7 |H| + 8) / 2^256 + roundError`); the extractor
  `adversaryExtractor5`.
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace ComposePcs5

open Compose ComposePcs QuotientRpm

variable {K E : Type} [Field K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E] [DecidableEq E] [CharP E 2]
  [Fintype E] [SampleableType E]

variable {P : V5zCore.Kc5.Params K} (W : Wire5 P E) {NW NT : Type} (Kp : Pins5 P E NW NT)

attribute [local instance] Classical.propDecidable

/-! ## Each fresh query is bad with probability at most the round error -/

section Probability

variable {S : Finset (List UInt8)} {W} (hR : RoundsSound5 W)
include hR

/-- The third round's fresh part, for one pair, has probability at most the round error. -/
theorem prob_freshThird5_one (hS₀ : ∀ v : Bytes32, v.toList ∈ S) (c : SCache S) (t : ↥S)
    (ht : c t = none) (hlen : t.1.length = 224) (stmt : V5zCore.Kc5.Params.Stmt K) (gm : Kc5.Msg₁ P)
    (R : Kc5.Msg₂ P E) (α s : E) (v : (Fin 4 → E) × E × E) :
    Pr{let g ← $ᵗ (↥S → Bytes32)}[(tableOf c g t.1).toList ∉ histOf c ∧
      (tableOf c g (tableOf c g t.1).toList).toList ∉ histOf c ∧
      (tableOf c g (tableOf c g t.1).toList).toList ≠ (tableOf c g t.1).toList ∧
      ¬ Kc5.State₄ W.Y3 W.I stmt gm α R s ∧
      Kc5.State₆ W.Y3 W.I stmt gm α R s v (W.chal (tableOf c g t.1),
        W.chal (tableOf c g (tableOf c g t.1).toList),
        W.chal (tableOf c g (tableOf c g (tableOf c g t.1).toList).toList))] ≤ Kc5.roundError P E := by
  let f : Bytes32 → ↥S := fun u => ⟨u.toList, hS₀ u⟩
  let Q : Bytes32 → Bytes32 → Bytes32 → Prop := fun a b d =>
    ¬ Kc5.State₄ W.Y3 W.I stmt gm α R s ∧ Kc5.State₆ W.Y3 W.I stmt gm α R s v (W.chal a, W.chal b, W.chal d)
  refine (prEvent_mono _ _ (fun g => f (g t) ≠ t ∧ f (g (f (g t))) ≠ t ∧
    f (g (f (g t))) ≠ f (g t) ∧ Q (g t) (g (f (g t))) (g (f (g (f (g t))))))
    fun g h => ?_).trans ?_
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [tableOf_fresh c ht g] at h1 h2 h3 h5
    rw [tableOf_of_not_mem c (hS₀ _) h1 g] at h2 h3 h5
    rw [tableOf_of_not_mem c (hS₀ _) h2 g] at h5
    refine ⟨fun e => ?_, fun e => ?_, fun e => h3 (congrArg Subtype.val e), h4, h5⟩
    · have := congrArg (fun s : ↥S => s.1.length) e
      simp [f, hlen] at this
    · have := congrArg (fun s : ↥S => s.1.length) e
      simp [f, hlen] at this
  · refine (prEvent_three_cells t f Q).trans ?_
    rw [prEvent_three_draws]
    exact prob_third_chain5 hR stmt gm α R s v

/-- **The rounds' bad events, the candidates pinned, have probability at most the round error**. -/
theorem prob_round5P (hS₀ : ∀ v : Bytes32, v.toList ∈ S) (c : SCache S) (t : ↥S) (ht : c t = none) :
    Pr{let g ← $ᵗ (↥S → Bytes32)}[FirstBad5P W Kp (histOf c) t.1 (tableOf c g) ∨
      SecondBad5P W Kp (histOf c) t.1 (tableOf c g) ∨ ThirdBad5P W Kp (histOf c) t.1 (tableOf c g)] ≤
      Kc5.roundError P E := by
  let g₀ : ↥S → Bytes32 := fun _ => Vector.replicate 32 0
  have hcg : ∀ g, ∀ d ∈ histOf c, tableOf c g d = tableOf c g₀ d := fun g _ hd =>
    tableOf_eq_of_mem c hd g g₀
  have hhA : ∀ g g' : ↥S → Bytes32, ∀ d ∈ histOf c, tableOf c g d = tableOf c g' d := fun g g' _ hd =>
    tableOf_eq_of_mem c hd g g'
  have hzA : ∀ g g' : ↥S → Bytes32, (∀ x : ↥S, Kp.zin x.1 → g x = g' x) →
      ∀ x, Kp.zin x → tableOf c g x = tableOf c g' x := fun g g' h x hx => tableOf_agree c (Z := Kp.zin) h hx
  have hnz : ∀ y : List UInt8, (y.length = 32 ∨ y.length = 128 ∨ y.length = 224) → ¬ Kp.zin y :=
    fun y hy hz => by
      have := Kp.zin_len y hz
      omega
  have h32 : ∀ v : Bytes32, ¬ Kp.zin v.toList := fun v => hnz _ (Or.inl (by simp))
  by_cases h1 : ∃ pre cW, ParseFirst5 W (histOf c) t.1 (tableOf c g₀) pre cW
  · obtain ⟨pre, cW, hp⟩ := h1
    have hlen : t.1.length = 128 := by
      obtain ⟨st₀, -, hx, -⟩ := hp
      rw [hx]
      simp
    refine (prEvent_mono _ _ (fun g => ∃ n, (Kp.pW.Mem (histOf c) (tableOf c g) cW.1 cW.2 n ∧
      Kp.pW.One (histOf c) (tableOf c g) cW.1 cW.2) ∧ (¬ Kc5.State₁ (W.decode pre.2.2) (Kp.rdW n) ∧
      Kc5.State₂ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW n) (W.chal (g t))))
      fun g h => ?_).trans ?_
    · rcases h with ⟨pre', cW', hp', n, hn, f1, f2⟩ | ⟨pre', cW', cT', α', hp', -⟩ |
        ⟨pre', cW', cT', α', s', v', hp', -⟩
      · rw [parseFirst5_congr (hcg g)] at hp'
        obtain ⟨rfl, rfl⟩ := parseFirst5_unique hp' hp
        rw [tableOf_fresh c ht g] at f2
        exact ⟨n, hn, f1, f2⟩
      · rw [parseSecond5_congr (hcg g)] at hp'
        exact (parseFirst5_parseSecond5 hp hp').elim
      · rw [parseThird5_congr (hcg g)] at hp'
        exact (parseFirst5_parseThird5 hp hp').elim
    · refine prEvent_pinned_le Kp.zin _ _ _
        (fun n g g' h hn => ⟨(Kp.pW.mem_congr (hhA g g') (hzA g g' h)).mp hn.1,
          (Kp.pW.one_congr (hhA g g') (hzA g g' h)).mp hn.2⟩)
        (fun n g g' h hb => by rwa [← h t (hnz _ (Or.inr (Or.inl hlen)))])
        (fun n n' g hn hn' => hn.2 n n' hn.1 hn'.1)
        (fun n => (prEvent_cell t (fun s => ¬ Kc5.State₁ (W.decode pre.2.2) (Kp.rdW n) ∧
          Kc5.State₂ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW n) (W.chal s))).trans
          (prob_first_chain5 hR _ _))
  by_cases h2 : ∃ pre cW cT α, ParseSecond5 W (histOf c) t.1 (tableOf c g₀) pre cW cT α
  · obtain ⟨pre, cW, cT, α, hp⟩ := h2
    have hlen : t.1.length = 128 := by
      obtain ⟨_, _, _, _, hx, _⟩ := hp
      rw [hx]
      simp
    refine (prEvent_mono _ _ (fun g => ∃ u, Kp.Tup (histOf c) (tableOf c g) cW cT u ∧
      (¬ Kc5.State₃ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) ∧
        Kc5.State₄ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) (W.chal (g t))))
      fun g h => ?_).trans ?_
    · rcases h with ⟨pre', cW', hp', -⟩ | ⟨pre', cW', cT', α', hp', u, hu, hf⟩ |
        ⟨pre', cW', cT', α', s', v', hp', -⟩
      · rw [parseFirst5_congr (hcg g)] at hp'
        exact (parseFirst5_parseSecond5 hp' hp).elim
      · rw [parseSecond5_congr (hcg g)] at hp'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := parseSecond5_unique hp' hp
        rw [tableOf_fresh c ht g] at hf
        exact ⟨u, hu, hf⟩
      · rw [parseThird5_congr (hcg g)] at hp'
        exact (parseSecond5_parseThird5 hp hp').elim
    · refine prEvent_pinned_le Kp.zin _ _ _
        (fun u g g' h hu => (Kp.tup_congr (hhA g g') (hzA g g' h)).mp hu)
        (fun u g g' h hb => by rwa [← h t (hnz _ (Or.inr (Or.inl hlen)))])
        (fun u u' g hu hu' => Kp.tup_unique hu hu')
        (fun u => (prEvent_cell t (fun s =>
          ¬ Kc5.State₃ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) ∧
          Kc5.State₄ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) (W.chal s))).trans
          (prob_second_chain5 hR _ _ α _))
  by_cases h3 : ∃ pre cW cT α s v, ParseThird5 W (histOf c) t.1 (tableOf c g₀) pre cW cT α s v
  · obtain ⟨pre, cW, cT, α, s, v, hp⟩ := h3
    have hlen : t.1.length = 224 := by
      obtain ⟨_, _, _, _, _, _, hx, _⟩ := hp
      rw [hx]
      simp
    refine (prEvent_mono _ _ (fun g => ∃ u, Kp.Tup (histOf c) (tableOf c g) cW cT u ∧
      ((tableOf c g t.1).toList ∉ histOf c ∧
      (tableOf c g (tableOf c g t.1).toList).toList ∉ histOf c ∧
      (tableOf c g (tableOf c g t.1).toList).toList ≠ (tableOf c g t.1).toList ∧
      ¬ Kc5.State₄ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) s ∧
      Kc5.State₆ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) s v (W.chal (tableOf c g t.1),
        W.chal (tableOf c g (tableOf c g t.1).toList),
        W.chal (tableOf c g (tableOf c g (tableOf c g t.1).toList).toList))))
      fun g h => ?_).trans ?_
    · rcases h with ⟨pre', cW', hp', -⟩ | ⟨pre', cW', cT', α', hp', -⟩ |
        ⟨pre', cW', cT', α', s', v', hp', f1, f2, f3, u, hu, f4, f5⟩
      · rw [parseFirst5_congr (hcg g)] at hp'
        exact (parseFirst5_parseThird5 hp' hp).elim
      · rw [parseSecond5_congr (hcg g)] at hp'
        exact (parseSecond5_parseThird5 hp' hp).elim
      · rw [parseThird5_congr (hcg g)] at hp'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := parseThird5_unique hp' hp
        exact ⟨u, hu, f1, f2, f3, f4, f5⟩
    · refine prEvent_pinned_le Kp.zin _ _ _
        (fun u g g' h hu => (Kp.tup_congr (hhA g g') (hzA g g' h)).mp hu) (fun u g g' h hb => ?_)
        (fun u u' g hu hu' => Kp.tup_unique hu hu')
        (fun u => prob_freshThird5_one hR hS₀ c t ht hlen _ (Kp.rdW u.1) (Kp.rdT u.2) α s v)
      have e1 : tableOf c g t.1 = tableOf c g' t.1 :=
        tableOf_agree c (Z := fun y => ¬ Kp.zin y) h (hnz _ (Or.inr (Or.inr hlen)))
      have e2 : tableOf c g (tableOf c g' t.1).toList = tableOf c g' (tableOf c g' t.1).toList :=
        tableOf_agree c (Z := fun y => ¬ Kp.zin y) h (h32 _)
      have e3 : tableOf c g (tableOf c g' (tableOf c g' t.1).toList).toList =
          tableOf c g' (tableOf c g' (tableOf c g' t.1).toList).toList :=
        tableOf_agree c (Z := fun y => ¬ Kp.zin y) h (h32 _)
      obtain ⟨f1, f2, f3, f4, f5⟩ := hb
      rw [e1] at f1 f2 f3 f5
      rw [e2] at f2 f3 f5
      rw [e3] at f5
      exact ⟨f1, f2, f3, f4, f5⟩
  · rw [prEvent_eq_zero_of_forall_not _ _ fun g h => ?_]
    · simp
    rcases h with ⟨pre, cW, hp, -⟩ | ⟨pre, cW, cT, α, hp, -⟩ | ⟨pre, cW, cT, α, s, v, hp, -⟩
    · exact h1 ⟨pre, cW, (parseFirst5_congr (hcg g) _ _ _).mp hp⟩
    · exact h2 ⟨pre, cW, cT, α, (parseSecond5_congr (hcg g) _ _ _ _ _).mp hp⟩
    · exact h3 ⟨pre, cW, cT, α, s, v, (parseThird5_congr (hcg g) _ _ _ _ _ _ _).mp hp⟩

/-- **A fresh query is bad, the candidates pinned, with probability at most
`(7 |H| + 6) / 2^256 + roundError`.** -/
theorem prob_listBad5P (hS₀ : ∀ v : Bytes32, v.toList ∈ S) (c : SCache S) (t : ↥S) (ht : c t = none) :
    Pr{let g ← $ᵗ (↥S → Bytes32)}[listBad5P W Kp (histOf c) t.1 (tableOf c g)] ≤
      ((7 * (histOf c).card + 6 : ℕ) : ℝ≥0∞) / 2 ^ 256 + Kc5.roundError P E :=
  (prEvent_or_le _ _ _).trans (add_le_add (prob_coll4 c t ht) (prob_round5P Kp hR hS₀ c t ht))

end Probability

/-! ## The trace -/

section Trace

/-- No collision makes the order of the queries the order of what they refer to. -/
theorem refers4_before5P {L : List (List UInt8)} {T : Table} (hnb : ¬ FreshBad (listBad5P W Kp) T ∅ L) :
    ∀ y ∈ L, ∀ z ∈ L, Refers4 z (T y) → y ∈ before L z := by
  have nb : ∀ y ∈ L, ¬ listBad5P W Kp (before L y) y T := fun y hy => by
    simpa using not_bad_before (listBad5P W Kp) T ∅ L hnb y hy (Finset.notMem_empty _)
  intro y hy z hz h
  by_contra hb
  by_cases hyz : y = z
  · subst hyz
    exact nb y hy (Or.inl (Or.inr ⟨y, Finset.mem_insert_self _ _, h⟩))
  · rcases before_trichotomy L y z hy hz hyz with h' | h'
    · exact hb h'
    · exact nb y hy (Or.inl (Or.inr ⟨z, Finset.mem_insert_of_mem h', h⟩))

/-- No collision: the table is injective on the log. -/
theorem injOn_of_not_freshBad5P {L : List (List UInt8)} {T : Table}
    (hnb : ¬ FreshBad (listBad5P W Kp) T ∅ L) : ∀ y ∈ L, ∀ z ∈ L, T y = T z → y = z := by
  have nb : ∀ y ∈ L, ¬ listBad5P W Kp (before L y) y T := fun y hy => by
    simpa using not_bad_before (listBad5P W Kp) T ∅ L hnb y hy (Finset.notMem_empty _)
  intro y hy z hz hyz
  by_contra hne
  rcases before_trichotomy L y z hy hz hne with h | h
  · exact nb z hz (Or.inl (Or.inl ⟨y, h, hyz⟩))
  · exact nb y hy (Or.inl (Or.inl ⟨z, h, hyz.symm⟩))

/-- **The trace, the candidates pinned**: if the log holds the chain's six inputs, and pinned candidates of the two
roots, read off the log, each its root's only one, satisfy `Kc5.Accepts5` at the chain's challenges while the
witness's cells fail the relation, then some fresh input of the log is bad. -/
theorem trace_core5P (L : List (List UInt8)) (T : Table) (π : RootProof5 E) (uW : NW) (uT : NT) :
    let x₀ := labelOf5 W π.pre
    let x₁ := afterC5 W (T x₀) π.comW
    let x₂ := afterC5 W (T x₁) π.comT
    let x₃ := W.afterValues (T x₂) π.v
    let x₄ := (T x₃).toList
    let x₅ := (T x₄).toList
    (∀ y ∈ [x₀, x₁, x₂, x₃, x₄, x₅], y ∈ L) →
      Kp.pW.Mem L.toFinset T π.rW π.oW uW → Kp.pW.One L.toFinset T π.rW π.oW →
      Kp.pT.Mem L.toFinset T π.rT π.oT uT → Kp.pT.One L.toFinset T π.rT π.oT →
      Kc5.Accepts5 W.Y3 W.I (W.decode π.stmt) (Kp.rdW uW).1 (Kp.rdT uT).1 (W.chal (T x₁)) (W.chal (T x₂))
        π.v.1 π.v.2.1 π.v.2.2 (W.chal (T x₃)) (W.chal (T x₄)) (W.chal (T x₅)) →
      ¬ P.Sat (W.decode π.stmt) (Kc5.cells P (Kp.rdW uW).1) → FreshBad (listBad5P W Kp) T ∅ L := by
  intro x₀ x₁ x₂ x₃ x₄ x₅ mem hW hW1 hT hT1 hacc hsat
  by_contra hnb
  have nb : ∀ y ∈ L, ¬ listBad5P W Kp (before L y) y T := fun y hy => by
    simpa using not_bad_before (listBad5P W Kp) T ∅ L hnb y hy (Finset.notMem_empty _)
  have hinj := injOn_of_not_freshBad5P W Kp hnb
  have hord := refers4_before5P W Kp hnb
  have injB : ∀ y, Set.InjOn T ↑(before L y) := fun y a ha b hb hab =>
    hinj a (mem_of_mem_before L a y ha) b (mem_of_mem_before L b y hb) hab
  have m0 := mem x₀ (by simp)
  have m1 := mem x₁ (by simp)
  have m2 := mem x₂ (by simp)
  have m3 := mem x₃ (by simp)
  have m4 := mem x₄ (by simp)
  have m5 := mem x₅ (by simp)
  have take32 : ∀ st : Bytes32, st.toList.take 32 = st.toList := fun st =>
    List.take_of_length_le (by simp)
  -- The chain's inputs come in their order.
  have b01 : x₀ ∈ before L x₁ := hord x₀ m0 x₁ m1 (Or.inl (Or.inl (take_afterC5 W _ _).symm))
  have b12 : x₁ ∈ before L x₂ := hord x₁ m1 x₂ m2 (Or.inl (Or.inl (take_afterC5 W _ _).symm))
  have b23 : x₂ ∈ before L x₃ := hord x₂ m2 x₃ m3 (Or.inl (Or.inl (W.take_afterValues _ _).symm))
  have b34 : x₃ ∈ before L x₄ := hord x₃ m3 x₄ m4 (Or.inl (Or.inl (take32 _).symm))
  have b45 : x₄ ∈ before L x₅ := hord x₄ m4 x₅ m5 (Or.inl (Or.inl (take32 _).symm))
  have s12 := before_subset_of_mem L x₁ x₂ b12
  have s23 := before_subset_of_mem L x₂ x₃ b23
  have s34 := before_subset_of_mem L x₃ x₄ b34
  have s45 := before_subset_of_mem L x₄ x₅ b45
  have c02 : x₀ ∈ before L x₂ := s12 b01
  have c03 : x₀ ∈ before L x₃ := s23 c02
  have c13 : x₁ ∈ before L x₃ := s23 b12
  -- The roots the chain absorbs.
  have hrW : Refers4 x₁ π.rW := Or.inr (Or.inl (rootPart_afterC5 W (T x₀) π.comW).symm)
  have hrT : Refers4 x₂ π.rT := Or.inr (Or.inl (rootPart_afterC5 W (T x₁) π.comT).symm)
  have w1 := pin_stab hord Kp.pW π.rW π.oW uW x₁ x₁ m1 hrW (Or.inl rfl) hW hW1
  have w2 := pin_stab hord Kp.pW π.rW π.oW uW x₁ x₂ m1 hrW (Or.inr b12) hW hW1
  have w3 := pin_stab hord Kp.pW π.rW π.oW uW x₁ x₃ m1 hrW (Or.inr c13) hW hW1
  have T2 : Kp.Tup (before L x₂) T π.comW π.comT (uW, uT) :=
    ⟨w2, pin_stab hord Kp.pT π.rT π.oT uT x₂ x₂ m2 hrT (Or.inl rfl) hT hT1⟩
  have T3 : Kp.Tup (before L x₃) T π.comW π.comT (uW, uT) :=
    ⟨w3, pin_stab hord Kp.pT π.rT π.oT uT x₂ x₃ m2 hrT (Or.inr b23) hT hT1⟩
  -- The round the decision makes bad.
  rcases bad_of_accepts5 (W.decode π.stmt) (Kp.rdW uW) (Kp.rdT uT) (W.chal (T x₁)) (W.chal (T x₂)) π.v
    (W.chal (T x₃), W.chal (T x₄), W.chal (T x₅)) hacc hsat with hb | hb | hb
  · obtain ⟨h1, h2⟩ := hb
    exact nb x₁ m1 (Or.inr (Or.inl ⟨π.pre, π.comW, ⟨T x₀, ⟨b01, rfl⟩, rfl, injB x₁⟩, uW, w1, h1, h2⟩))
  · obtain ⟨h1, h2⟩ := hb
    exact nb x₂ m2 (Or.inr (Or.inr (Or.inl ⟨π.pre, π.comW, π.comT, _, ⟨T x₀, T x₁,
      ⟨c02, rfl⟩, ⟨b12, rfl⟩, rfl, rfl, injB x₂⟩, (uW, uT), T2, h1, h2⟩)))
  · obtain ⟨h1, h2⟩ := hb
    refine nb x₃ m3 (Or.inr (Or.inr (Or.inr ⟨π.pre, π.comW, π.comT, _, _, π.v,
      ⟨T x₀, T x₁, T x₂, ⟨c03, rfl⟩, ⟨c13, rfl⟩, ⟨b23, rfl⟩, rfl, rfl, rfl, injB x₃⟩,
      fun h => not_mem_before_of_mem_before b34 h, fun h => ?_, fun h => ?_, (uW, uT), T3, h1, h2⟩)))
    · exact not_mem_before_of_mem_before (s45 b34) h
    · have e : x₅ = x₄ := h
      rw [e] at b45
      exact not_mem_before_self L x₄ b45

end Trace

/-! ## In mumbai's two-oracle model -/

open LeanVM LeanVM.Protocol LeanVM.Semantics

/-- **A bad query of both oracles, the candidates pinned**: a Keccak-256 query bad for the view; never a Keccak-f
query. -/
def kcBad5P (H : Finset (List UInt8 ⊕ KeccakState)) (d : List UInt8 ⊕ KeccakState) (T : KTable) : Prop :=
  match d with
  | .inl x => listBad5P W Kp (viewH H) x (viewT T)
  | .inr _ => False

/-- A bad fresh Keccak-256 input of the view is a bad fresh query. -/
theorem freshBad_kc5P (T : KTable) : ∀ (H : Finset (List UInt8 ⊕ KeccakState))
    (L : List (List UInt8 ⊕ KeccakState)),
    FreshBad (listBad5P W Kp) (viewT T) (viewH H) (L.filterMap Sum.getLeft?) →
      FreshBad (kcBad5P W Kp) T H L
  | _, [], h => by simp [FreshBad] at h
  | H, .inl x :: L, h => by
    simp only [List.filterMap_cons, Sum.getLeft?_inl, FreshBad] at h ⊢
    rcases h with ⟨hx, hb⟩ | h
    · exact Or.inl ⟨fun hm => hx (mem_viewH.mpr hm), hb⟩
    · refine Or.inr (freshBad_kc5P T _ L ?_)
      rwa [viewH_insert_inl]
  | H, .inr s :: L, h => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr, FreshBad] at h ⊢
    refine Or.inr (freshBad_kc5P T _ L ?_)
    rwa [viewH_insert_inr]

/-- `listBad5P` reads the table on the inputs asked, at the fresh input, at the 32-byte inputs (the states the
third round's lookahead hashes) and at the pins' inputs. -/
theorem listBad5P_congr {H : Hist} {x : List UInt8} {T T' : Table} (hH : ∀ d ∈ H, T d = T' d)
    (hx : T x = T' x) (hs : ∀ v : Bytes32, T v.toList = T' v.toList) (hz : ∀ y, Kp.zin y → T y = T' y) :
    listBad5P W Kp H x T ↔ listBad5P W Kp H x T' := by
  have hcoll : Coll4 H x T ↔ Coll4 H x T' := by
    unfold Coll4
    rw [hx]
    constructor
    · rintro (⟨y, hy, h⟩ | h)
      · exact Or.inl ⟨y, hy, (hH y hy).symm.trans h⟩
      · exact Or.inr h
    · rintro (⟨y, hy, h⟩ | h)
      · exact Or.inl ⟨y, hy, (hH y hy).trans h⟩
      · exact Or.inr h
  have htup : ∀ cW cT u, Kp.Tup H T cW cT u ↔ Kp.Tup H T' cW cT u := fun _ _ _ => Kp.tup_congr hH hz
  have hmW : ∀ r o n, Kp.pW.Mem H T r o n ↔ Kp.pW.Mem H T' r o n := fun _ _ _ => Kp.pW.mem_congr hH hz
  have hoW : ∀ r o, Kp.pW.One H T r o ↔ Kp.pW.One H T' r o := fun _ _ => Kp.pW.one_congr hH hz
  unfold listBad5P FirstBad5P SecondBad5P ThirdBad5P ParseFirst5 FreshThird5P ParseSecond5 ParseThird5
  simp only [hcoll, hx, hs, htup, hmW, hoW, has_congr hH, injOn_congr hH]

/-- **Each fresh query of both oracles is bad, the candidates pinned, with probability at most
`(7 |H| + 6) / 2^256 + roundError`**, the pins' inputs in the table's uniform part. -/
theorem prob_kcBad5P (hR : RoundsSound5 W) (S : Finset (List UInt8 ⊕ KeccakState))
    (hS₀ : ∀ v : Bytes32, (Sum.inl v.toList : List UInt8 ⊕ KeccakState) ∈ S)
    (hSz : ∀ x, Kp.zin x → (Sum.inl x : List UInt8 ⊕ KeccakState) ∈ S)
    (c : (OracleSpec.ofFn fun d : ↥S => KeccakCalls d.1).QueryCache) (t : ↥S) (ht : c t = none) :
    Pr{let g ← $ᵗ ((d : ↥S) → KeccakCalls d.1)}[kcBad5P W Kp
        ((cacheDom c).map (Function.Embedding.subtype (· ∈ S))) t.1
        (extendTable S (completeTable c g))] ≤
      ((7 * (cacheDom c).card + 6 : ℕ) : ℝ≥0∞) / 2 ^ 256 + Kc5.roundError P E := by
  obtain ⟨d, hd⟩ := t
  cases d with
  | inr s =>
    refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)) bot_le
    intro g h
    exact h
  | inl x =>
    have hx : x ∈ viewH S := mem_viewH.mpr hd
    have hS₁ : ∀ v : Bytes32, v.toList ∈ viewH S := fun v => mem_viewH.mpr (hS₀ v)
    have hc₁ : viewC S c ⟨x, hx⟩ = none := by simp [viewC, ht]
    have hH : histOf (viewC S c) ⊆ viewH S := fun y hy => (mem_histOf.mp hy).1
    have hev : ∀ g, kcBad5P W Kp ((cacheDom c).map (Function.Embedding.subtype (· ∈ S))) (.inl x)
        (extendTable S (completeTable c g)) ↔
        listBad5P W Kp (histOf (viewC S c)) x (tableOf (viewC S c) (viewG S g)) := by
      intro g
      show listBad5P W Kp _ x _ ↔ _
      rw [← histOf_viewC]
      exact listBad5P_congr W Kp (fun y hy => viewT_extendTable c g (hH hy))
        (viewT_extendTable c g hx) (fun v => viewT_extendTable c g (hS₁ v))
        (fun y hy => viewT_extendTable c g (mem_viewH.mpr (hSz y hy)))
    refine (prEvent_mono _ _ (fun g => listBad5P W Kp (histOf (viewC S c)) x
      (tableOf (viewC S c) (viewG S g))) fun g h => (hev g).mp h).trans ?_
    rw [prEvent_view S (fun h => listBad5P W Kp (histOf (viewC S c)) x (tableOf (viewC S c) h))]
    refine (prob_listBad5P Kp hR hS₁ (viewC S c) ⟨x, hx⟩ hc₁).trans ?_
    gcongr
    have hcard : (histOf (viewC S c)).card ≤ (cacheDom c).card := by
      rw [histOf_viewC]
      refine (Finset.card_le_card_of_injOn
        (t := (cacheDom c).map (Function.Embedding.subtype (· ∈ S))) Sum.inl (fun y hy => ?_)
        Sum.inl_injective.injOn).trans (Finset.card_map (Function.Embedding.subtype (· ∈ S))).le
      exact mem_viewH.mp hy
    omega

/-! ## The roots answered after the adversary -/

/-- The two roots a proof announces. -/
def RootProof5.roots (π : RootProof5 E) : List Bytes32 := [π.rW, π.rT]

/-- **A fresh Keccak-256 answer after the adversary's last query is one of its two roots.** -/
def rootBad5 {O : Type} (A : OracleComp KeccakCalls (RootProof5 E × O))
    (H : Finset (List UInt8 ⊕ KeccakState)) (d : List UInt8 ⊕ KeccakState) (T : KTable) : Prop :=
  match d with
  | .inl x => (∀ q ∈ (tableQueryLog A T).map Sigma.fst, q ∈ H) ∧
      viewT T x ∈ (evalWithAnswerFn (QueryImpl.ofFn T) A).1.roots
  | .inr _ => False

theorem prob_rootBad5 {O : Type} (A : OracleComp KeccakCalls (RootProof5 E × O))
    (S : Finset (List UInt8 ⊕ KeccakState))
    (c : (OracleSpec.ofFn fun d : ↥S => KeccakCalls d.1).QueryCache) (t : ↥S) (ht : c t = none) :
    Pr{let g ← $ᵗ ((d : ↥S) → KeccakCalls d.1)}[rootBad5 A
        ((cacheDom c).map (Function.Embedding.subtype (· ∈ S))) t.1
        (extendTable S (completeTable c g))] ≤ (2 : ℝ≥0∞) / 2 ^ 256 := by
  classical
  set Hm := (cacheDom c).map (Function.Embedding.subtype (· ∈ S))
  obtain ⟨d, hd⟩ := t
  cases d with
  | inr s =>
    refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)) bot_le
    intro g h
    exact h
  | inl x =>
    have hagree : ∀ g g', ∀ q ∈ Hm, extendTable S (completeTable c g) q =
        extendTable S (completeTable c g') q := by
      intro g g' q hq
      obtain ⟨⟨q', hq'S⟩, hq'c, rfl⟩ := Finset.mem_map.mp hq
      rw [show (Function.Embedding.subtype (· ∈ S)) ⟨q', hq'S⟩ = (⟨q', hq'S⟩ : ↥S).1 from rfl,
        extendTable_subtype, extendTable_subtype]
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (mem_cacheDom.mp hq'c)
      simp [completeTable, hv]
    by_cases hex : ∃ g₀, ∀ q ∈ (tableQueryLog A (extendTable S (completeTable c g₀))).map
        Sigma.fst, q ∈ Hm
    · obtain ⟨g₀, hg₀⟩ := hex
      set π₀ := (evalWithAnswerFn (QueryImpl.ofFn (extendTable S (completeTable c g₀))) A).1
      have hx : x ∈ viewH S := mem_viewH.mpr hd
      refine (prEvent_mono _ _ (fun g => ∃ r ∈ π₀.roots, viewG S g ⟨x, hx⟩ = r) ?_).trans ?_
      · intro g hg
        obtain ⟨hq, hroot⟩ := hg
        have hc := run_congr A (extendTable S (completeTable c g₀))
          (extendTable S (completeTable c g)) fun q hq' => hagree g₀ g q (hg₀ q hq')
        have hfresh : viewT (extendTable S (completeTable c g)) x = viewG S g ⟨x, hx⟩ := by
          show toB (extendTable S (completeTable c g) (⟨.inl x, hd⟩ : ↥S).1) = _
          rw [extendTable_subtype]
          simp [completeTable, ht, viewG]
        rw [hfresh, ← hc.1] at hroot
        exact ⟨_, hroot, rfl⟩
      · rw [prEvent_view S (fun h => ∃ r ∈ π₀.roots, h ⟨x, hx⟩ = r)]
        refine (prEvent_exists_mem_le _ (fun r (h : ↥(viewH S) → Bytes32) => h ⟨x, hx⟩ = r)
          ((1 : ℝ≥0∞) / 2 ^ 256) π₀.roots fun r _ =>
            (prEvent_cell (⟨x, hx⟩ : ↥(viewH S)) (fun u : Bytes32 => u = r)).trans
              (prEvent_bytes32_eq_le r)).trans (le_of_eq ?_)
        simp only [RootProof5.roots, List.length_cons, List.length_nil]
        rw [mul_one_div]
        norm_num
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)) bot_le
      intro g h
      exact hex ⟨g, h.1⟩

/-- A bad query: `kcBad5P`, or a fresh answer that is an announced root. -/
def advBad5P {O : Type} (A : OracleComp KeccakCalls (RootProof5 E × O))
    (H : Finset (List UInt8 ⊕ KeccakState)) (d : List UInt8 ⊕ KeccakState) (T : KTable) : Prop :=
  kcBad5P W Kp H d T ∨ rootBad5 A H d T

/-- **Each fresh query is bad, the candidates pinned, with probability at most
`(7 |H| + 8) / 2^256 + roundError`.** -/
theorem prob_advBad5P (hR : RoundsSound5 W) {O : Type} (A : OracleComp KeccakCalls (RootProof5 E × O))
    (S : Finset (List UInt8 ⊕ KeccakState))
    (hS₀ : ∀ v : Bytes32, (Sum.inl v.toList : List UInt8 ⊕ KeccakState) ∈ S)
    (hSz : ∀ x, Kp.zin x → (Sum.inl x : List UInt8 ⊕ KeccakState) ∈ S)
    (c : (OracleSpec.ofFn fun d : ↥S => KeccakCalls d.1).QueryCache) (t : ↥S) (ht : c t = none) :
    Pr{let g ← $ᵗ ((d : ↥S) → KeccakCalls d.1)}[advBad5P W Kp A
        ((cacheDom c).map (Function.Embedding.subtype (· ∈ S))) t.1
        (extendTable S (completeTable c g))] ≤
      ((7 * (cacheDom c).card + 8 : ℕ) : ℝ≥0∞) / 2 ^ 256 + Kc5.roundError P E := by
  refine (prEvent_or_le _ _ _).trans ((add_le_add (prob_kcBad5P W Kp hR S hS₀ hSz c t ht)
    (prob_rootBad5 A S c t ht)).trans (le_of_eq ?_))
  rw [add_comm (((7 * (cacheDom c).card + 6 : ℕ) : ℝ≥0∞) / 2 ^ 256), add_assoc,
    ENNReal.div_add_div_same, add_comm]
  congr 2
  push_cast
  ring

/-! ## The adversary's extractor -/

/-- **The extractor**: an explicit, computable function of the adversary's Keccak-256 query log (inputs and answers)
and the proof: `W`'s Merkle tree climbed down from the proof's `W` root through the log's answers, then decoded. -/
def adversaryExtractor5 (c₁ : TableCode (Kc5.Msg₁ P)) (log : Transcript) (π : RootProof5 E) :
    List (Kc5.Msg₁ P) :=
  c₁.dec (merkleWord (histOfTr log) (tableOfTr log) c₁.height c₁.leafLen π.rW)

end ComposePcs5
