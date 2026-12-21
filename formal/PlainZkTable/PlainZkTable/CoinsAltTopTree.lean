-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `TopFresh0`). The Merkle tree's computation is
-- leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`'s `parentsM`, `Statement/Keccak.lean`'s
-- `keccak256With`).
import PlainZkTable.CoinsAltTopProb

/-!
# A Merkle tree's top input is fresh when the edges are collision-free

* **Heights** (`Hgt E d h`): a digest is at height `0` if it is the digest of an answer whose input carries the
  capacity of an answer (a chained Keccak-256 block: a leaf's last block), at height `h + 1` if it is the digest of an
  answer whose input is the parent block `parIn a b` of two digests at height `h`. On collision-free edges a digest
  has one height (`hgt_unique`): equal digests are one edge, and a chained input (non-zero capacity) is never a parent
  block (zero capacity).
* **The leaves and the lower levels** (`supp_leafDigs`, `supp_lowM`): run for real, the leaf digests are at height
  `0`, the two-node level's at height `n − 6`, and every edge is a leaf's first block, a chained block, or a parent
  block of digests below the top.
* **`topIn_fresh`**: on collision-free edges (the digests' bytes avoiding the rows' first 32 bytes), the top input
  was not asked.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

variable {A γ δ : Type}

/-! ## Blocks -/

/-- `x` carries the capacity (lanes `17 … 24`) of an answer of `E`. -/
def ChainIn (E : Edges) (x : KeccakState) : Prop := ∃ e ∈ E, ∀ j : Fin 25, 17 ≤ j.val → x[j] = e.2[j]

/-- The parent block of two digests. -/
def parIn (a b : Digest) : KeccakState := blockIn zeroSt (padBlock (digestBytes a ++ digestBytes b))

theorem topIn_eq (lv : Array Digest) : topIn lv = parIn (lv.getD 0 default) (lv.getD 1 default) := rfl

theorem blockIn_getElem (st : KeccakState) (b : List UInt8) (j : Fin 25) (hj : 17 ≤ j.val) :
    (blockIn st b)[j] = st[j] := by
  have h := lane_blockIn st b j.val j.isLt
  rw [ite_eq_right (by omega : ¬ j.val < 17)] at h
  rwa [LeanVM.Rpm.lane_eq_getElem _ _ j.isLt, LeanVM.Rpm.lane_eq_getElem _ _ j.isLt] at h

theorem capZ_blockIn_zero (b : List UInt8) : capZ (blockIn zeroSt b) := fun j hj ↦ by
  rw [blockIn_getElem _ _ j hj]; simp

theorem chainIn_mono {E E' : Edges} (h : ∀ e ∈ E, e ∈ E') {x : KeccakState} (hx : ChainIn E x) : ChainIn E' x := by
  obtain ⟨e, he, hx⟩ := hx; exact ⟨e, h e he, hx⟩

theorem chainIn_blockIn {E : Edges} {x y : KeccakState} (hxy : (x, y) ∈ E) (b : List UInt8) :
    ChainIn E (blockIn y b) := ⟨(x, y), hxy, fun j hj ↦ blockIn_getElem y b j hj⟩

theorem parIn_inj {a b a' b' : Digest} (h : parIn a b = parIn a' b') : a = a' ∧ b = b' := by
  have hl : (digestBytes a ++ digestBytes b).length = 64 := by simp [digestBytes_len]
  have hl' : (digestBytes a' ++ digestBytes b').length = 64 := by simp [digestBytes_len]
  have he := blockIn_pad_inj (by rw [hl, hl']) (by rw [hl]; norm_num) h
  have h1 := congrArg (List.take 32) he
  have h2 := congrArg (List.drop 32) he
  simp only [List.take_append_of_le_length (by simp [digestBytes_len] : 32 ≤ (digestBytes a).length),
    List.take_append_of_le_length (by simp [digestBytes_len] : 32 ≤ (digestBytes a').length)] at h1
  rw [List.take_of_length_le (by simp [digestBytes_len]), List.take_of_length_le (by simp [digestBytes_len])] at h1
  rw [List.drop_append_of_le_length (by simp [digestBytes_len]), List.drop_append_of_le_length
    (by simp [digestBytes_len])] at h2
  rw [List.drop_of_length_le (by simp [digestBytes_len]), List.drop_of_length_le (by simp [digestBytes_len]),
    List.nil_append, List.nil_append] at h2
  exact ⟨digestBytes_injective h1, digestBytes_injective h2⟩

/-! ## Heights -/

/-- **The height of a digest** in the edges `E`. -/
inductive Hgt (E : Edges) : Digest → ℕ → Prop
  | leaf {d : Digest} (e : KeccakState × KeccakState) (he : e ∈ E) (hd : d = PcsQuotient.EndToEnd.digestOf e.2)
      (hc : ChainIn E e.1) : Hgt E d 0
  | node {d a b : Digest} {h : ℕ} (ha : Hgt E a h) (hb : Hgt E b h) (e : KeccakState × KeccakState) (he : e ∈ E)
      (hin : e.1 = parIn a b) (hd : d = PcsQuotient.EndToEnd.digestOf e.2) : Hgt E d (h + 1)

theorem Hgt.mono {E E' : Edges} (hE : ∀ e ∈ E, e ∈ E') {d : Digest} {h : ℕ} (hd : Hgt E d h) : Hgt E' d h := by
  induction hd with
  | leaf e he hd hc => exact .leaf e (hE e he) hd (chainIn_mono hE hc)
  | node _ _ e he hin hd iha ihb => exact .node iha ihb e (hE e he) hin hd

theorem Hgt.output {E : Edges} {d : Digest} {h : ℕ} (hd : Hgt E d h) :
    ∃ e ∈ E, d = PcsQuotient.EndToEnd.digestOf e.2 := by
  cases hd with
  | leaf e he hd _ => exact ⟨e, he, hd⟩
  | node _ _ e he _ hd => exact ⟨e, he, hd⟩

/-- **On collision-free edges a digest has one height.** -/
theorem hgt_unique {R : List (List UInt8)} {E : Edges} (hE : NoColl R E) {d : Digest} {h : ℕ}
    (hd : Hgt E d h) : ∀ {h'}, Hgt E d h' → h = h' := by
  induction hd with
  | leaf e he hd hc =>
    intro h' hd'
    cases hd' with
    | leaf => rfl
    | node _ _ e' he' hin' hd' =>
      exfalso
      have hee := hE.2.1 e he e' he' (hd.symm.trans hd')
      subst hee
      obtain ⟨o, ho, hco⟩ := hc
      apply hE.1 o ho
      intro j hj
      rw [← hco j hj, hin']
      exact capZ_blockIn_zero _ j hj
  | node ha hb e he hin hd iha ihb =>
    intro h' hd'
    cases hd' with
    | leaf e' he' hd' hc' =>
      exfalso
      have hee := hE.2.1 e he e' he' (hd.symm.trans hd')
      subst hee
      obtain ⟨o, ho, hco⟩ := hc'
      apply hE.1 o ho
      intro j hj
      rw [← hco j hj, hin]
      exact capZ_blockIn_zero _ j hj
    | node ha' hb' e' he' hin' hd' =>
      have hee := hE.2.1 e he e' he' (hd.symm.trans hd')
      subst hee
      obtain ⟨rfl, -⟩ := parIn_inj (hin.symm.trans hin')
      rw [iha ha']

/-! ## The runs' edges -/

theorem mem_of_forwardLookup : ∀ {E : Edges} {x y : KeccakState}, forwardLookup E x = some y → (x, y) ∈ E
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · cases h; subst hax; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_forwardLookup h)

/-- Support of a doubly mapped computation, generic in the computation (so that the kernel never sees the game). -/
theorem support_map_map_pair {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m] {α β γ : Type}
    {X : m α} {f : α → β} {g : β → γ} {q : γ}
    (hq : q ∈ support (g <$> (f <$> X))) : ∃ y, g (f y) = q := by
  rw [support_map] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  rw [support_map] at hb
  obtain ⟨y, -, rfl⟩ := hb
  exact ⟨y, rfl⟩

/-- What one call of the permutation does to the edges. -/
theorem supp_edgePerm (x : KeccakState) (s : Edges × A) (q : KeccakState × (Edges × A))
    (hq : q ∈ support ((edgePerm x).run s)) :
    (x, q.1) ∈ q.2.1 ∧ (∀ e ∈ s.1, e ∈ q.2.1) ∧ ∀ e ∈ q.2.1, e ∈ s.1 ∨ e.1 = x := by
  refine ⟨mem_of_forwardLookup (forwardLookup_of_mem_edgePerm hq).1, ?_⟩
  rw [edgePerm_run] at hq
  cases hx : forwardLookup s.1 x with
  | some y =>
    rw [lazy_run_some hx] at hq
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨fun e he ↦ he, fun e he ↦ Or.inl he⟩
  | none =>
    simp only [lazy_run_none hx, Functor.map_map, support_map, Set.mem_image] at hq
    obtain ⟨y, -, rfl⟩ := hq
    refine ⟨fun e he ↦ List.mem_cons_of_mem _ he, fun e he ↦ ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he

/-- **Absorbing `b + 1` blocks**: the answer's input is the last block (chained if `b > 0`); the new edges are the
first block or chained. -/
theorem supp_absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8) (s : Edges × A)
    (q : KeccakState × (Edges × A)), q ∈ support ((absorbWith edgePerm b st d).run s) →
    (∀ e ∈ s.1, e ∈ q.2.1) ∧
    (∃ x, (x, q.1) ∈ q.2.1 ∧ (b = 0 → x = blockIn st (padBlock d)) ∧ (0 < b → ChainIn q.2.1 x)) ∧
    ∀ e ∈ q.2.1, e ∈ s.1 ∨ e.1 = blockIn st (if b = 0 then padBlock d else d.take rate) ∨ ChainIn q.2.1 e.1
  | 0, st, d, s, q, hq => by
    obtain ⟨h1, h2, h3⟩ := supp_edgePerm _ s q hq
    refine ⟨h2, ⟨_, h1, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩, fun e he ↦ ?_⟩
    rcases h3 e he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simp only [↓reduceIte]; exact h))
  | b + 1, st, d, s, q, hq => by
    simp only [absorbWith, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨q1, hq1, hq⟩ := hq
    obtain ⟨m1, g1, n1⟩ := supp_edgePerm _ s q1 hq1
    obtain ⟨g2, ⟨x, hx, hx0, hxb⟩, n2⟩ := supp_absorbWith b q1.1 (d.drop rate) q1.2 q hq
    refine ⟨fun e he ↦ g2 e (g1 e he), ⟨x, hx, fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩, fun e he ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · rw [hx0 hb]; exact chainIn_blockIn (g2 _ m1) _
      · exact hxb hb
    · rcases n2 e he with h | h | h
      · rcases n1 e h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (by simp only [Nat.add_one_ne_zero, ↓reduceIte]; exact h'))
      · exact Or.inr (Or.inr (by rw [h]; exact chainIn_blockIn (g2 _ m1) _))
      · exact Or.inr (Or.inr h)

/-- **A Keccak-256 of at least one whole block**: its digest is a chained answer's; the new edges are its first
block or chained. -/
theorem supp_keccak_long (d : List UInt8) (hd : rate ≤ d.length) (s : Edges × A) (q : Digest × (Edges × A))
    (hq : q ∈ support ((KeccakHash.keccak256With edgePerm d).run s)) :
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ Hgt q.2.1 q.1 0 ∧
    ∀ e ∈ q.2.1, e ∈ s.1 ∨ e.1 = blockIn zeroSt (d.take rate) ∨ ChainIn q.2.1 e.1 := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  have hb : 0 < d.length / rate := Nat.div_pos hd (by simp [rate])
  obtain ⟨g, ⟨x, hx, -, hxc⟩, n⟩ := supp_absorbWith _ _ _ s q1 hq1
  refine ⟨g, .leaf (x, q1.1) hx rfl (hxc hb), fun e he ↦ ?_⟩
  rcases n e he with h | h | h
  · exact Or.inl h
  · rw [ite_eq_right (by omega)] at h
    exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **A Keccak-256 of two digests** (one block): its digest is the parent's answer. -/
theorem supp_keccak_pair (a b : Digest) (s : Edges × A) (q : Digest × (Edges × A))
    (hq : q ∈ support ((KeccakHash.keccak256With edgePerm (digestBytes a ++ digestBytes b)).run s)) :
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ (∃ e ∈ q.2.1, e.1 = parIn a b ∧ q.1 = PcsQuotient.EndToEnd.digestOf e.2) ∧
    ∀ e ∈ q.2.1, e ∈ s.1 ∨ e.1 = parIn a b := by
  rw [Coins.keccak256With_short _ _ (by simp [digestBytes_len]), StateT.run_map, support_map] at hq
  obtain ⟨q1, hq1, rfl⟩ := hq
  obtain ⟨h1, h2, h3⟩ := supp_edgePerm _ s q1 hq1
  exact ⟨h2, ⟨_, h1, rfl, rfl⟩, h3⟩

/-! ## Lists of calls -/

/-- **What a list of runs does to the edges**, from what each does. -/
theorem supp_listMapM {ε β : Type} (f : ε → StateT (Edges × A) ProbComp β) (P : ε → β → Edges → Prop)
    (C : ε → Edges → KeccakState × KeccakState → Prop)
    (hP : ∀ b r E E', (∀ e ∈ E, e ∈ E') → P b r E → P b r E')
    (hC : ∀ b E E' e, (∀ e ∈ E, e ∈ E') → C b E e → C b E' e)
    (hf : ∀ b (s : Edges × A), ∀ q ∈ support ((f b).run s),
      (∀ e ∈ s.1, e ∈ q.2.1) ∧ P b q.1 q.2.1 ∧ ∀ e ∈ q.2.1, e ∈ s.1 ∨ C b q.2.1 e) :
    ∀ (l : List ε) (s : Edges × A), ∀ q ∈ support ((l.mapM f).run s),
      (∀ e ∈ s.1, e ∈ q.2.1) ∧ q.1.length = l.length ∧
      (∀ i (hi : i < l.length) (hi' : i < q.1.length), P l[i] q.1[i] q.2.1) ∧
      ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ b ∈ l, C b q.2.1 e
  | [], s, q, hq => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    simp
  | b :: l, s, q, hq => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hq
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := hq
    obtain ⟨g1, p1, n1⟩ := hf b s q1 hq1
    obtain ⟨g2, len2, p2, n2⟩ := supp_listMapM f P C hP hC hf l q1.2 q2 hq2
    refine ⟨fun e he ↦ g2 e (g1 e he), by simp [len2], fun i hi hi' ↦ ?_, fun e he ↦ ?_⟩
    · cases i with
      | zero => exact hP _ _ _ _ g2 p1
      | succ i => exact p2 i (by simpa using hi) (by simpa using hi')
    · rcases n2 e he with h | ⟨b', hb', h⟩
      · rcases n1 e h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨b, List.mem_cons_self .., hC _ _ _ _ g2 h'⟩
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h⟩

theorem supp_rangeMapM {β : Type} (f : ℕ → StateT (Edges × A) ProbComp β) (P : ℕ → β → Edges → Prop)
    (C : ℕ → Edges → KeccakState × KeccakState → Prop)
    (hP : ∀ b r E E', (∀ e ∈ E, e ∈ E') → P b r E → P b r E')
    (hC : ∀ b E E' e, (∀ e ∈ E, e ∈ E') → C b E e → C b E' e)
    (hf : ∀ b (s : Edges × A), ∀ q ∈ support ((f b).run s),
      (∀ e ∈ s.1, e ∈ q.2.1) ∧ P b q.1 q.2.1 ∧ ∀ e ∈ q.2.1, e ∈ s.1 ∨ C b q.2.1 e)
    (c : ℕ) (s : Edges × A) (q : Array β × (Edges × A)) (hq : q ∈ support (((Array.range c).mapM f).run s)) :
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ q.1.size = c ∧ (∀ i (hi : i < q.1.size), P i q.1[i] q.2.1) ∧
      ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ b < c, C b q.2.1 e := by
  rw [Array.mapM_eq_mapM_toList, StateT.run_map, support_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  rw [Array.toList_range] at hq'
  obtain ⟨g, len, pp, nn⟩ := supp_listMapM f P C hP hC hf _ s q' hq'
  simp only [List.length_range] at len
  refine ⟨g, by simp [len], fun i hi ↦ ?_, fun e he ↦ ?_⟩
  · simp only [List.size_toArray] at hi
    have := pp i (by simp; omega) hi
    simpa using this
  · rcases nn e he with h | ⟨b, hb, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, List.mem_range.1 hb, h⟩

/-- **The leaf digests**: at height `0`; the new edges are leaves' first blocks or chained. -/
theorem supp_leafDigs (n : ℕ) (t : Table n) (s : Edges × A) (q : Array Digest × (Edges × A))
    (hq : q ∈ support ((Coins.leafDigs edgePerm n t).run s)) :
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ q.1.size = 2 ^ (n - 6 + 1) ∧ (∀ i (hi : i < q.1.size), Hgt q.2.1 q.1[i] 0) ∧
      ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ i < 2 ^ (n - 6 + 1),
        e.1 = blockIn zeroSt ((((Coins.rowsOf t i).flatMap kBytes)).take rate) ∨ ChainIn q.2.1 e.1 := by
  unfold Coins.leafDigs at hq
  refine supp_rangeMapM _ (fun _ r E ↦ Hgt E r 0)
    (fun i E e ↦ e.1 = blockIn zeroSt ((((Coins.rowsOf t i).flatMap kBytes)).take rate) ∨ ChainIn E e.1)
    (fun _ _ _ _ hE h ↦ h.mono hE) (fun _ _ _ _ hE h ↦ h.imp id (chainIn_mono hE)) (fun i s q hq ↦ ?_) _ s q hq
  have hlen : rate ≤ ((Coins.rowsOf t i).flatMap kBytes).length := by
    rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]; simp [Coins.rowsOf, rate]
  obtain ⟨g, hg, nn⟩ := supp_keccak_long _ hlen s q hq
  refine ⟨g, hg, fun e he ↦ ?_⟩
  rcases nn e he with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **One level of parents**: each the answer at its parent block; the new edges are those blocks. -/
theorem supp_parentsM (lv : Array Digest) (c : ℕ) (s : Edges × A) (q : Array Digest × (Edges × A))
    (hq : q ∈ support ((parentsM edgePerm lv c).run s)) :
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ q.1.size = c ∧
      (∀ i (hi : i < q.1.size), ∃ e ∈ q.2.1, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) ∧
        q.1[i] = PcsQuotient.EndToEnd.digestOf e.2) ∧
      ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ i < c, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) := by
  unfold parentsM at hq
  exact supp_rangeMapM _ (fun i r E ↦ ∃ e ∈ E, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) ∧
      r = PcsQuotient.EndToEnd.digestOf e.2)
    (fun i _ e ↦ e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default))
    (fun _ _ _ _ hE ⟨e, he, h⟩ ↦ ⟨e, hE e he, h⟩) (fun _ _ _ _ _ h ↦ h)
    (fun i s q hq ↦ supp_keccak_pair _ _ s q hq) _ s q hq

theorem arr_getD_of_lt {α : Type} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-- **The lower levels**: from a level of `2^(j+1)` digests at height `k`, the two-node level is at height `k + j`;
the new edges are parent blocks of digests below it. -/
theorem supp_lowM : ∀ (j : ℕ) (lv : Array Digest) (k : ℕ) (s : Edges × A), lv.size = 2 ^ (j + 1) →
    (∀ i (hi : i < lv.size), Hgt s.1 lv[i] k) → ∀ q : (List (Array Digest) × Array Digest) × (Edges × A),
    q ∈ support ((Coins.lowM edgePerm j lv).run s) →
    (∀ e ∈ s.1, e ∈ q.2.1) ∧ (∀ i < 2, Hgt q.2.1 (q.1.2.getD i default) (k + j)) ∧
      ∀ e ∈ q.2.1, e ∈ s.1 ∨ ∃ a b h, h < k + j ∧ Hgt q.2.1 a h ∧ Hgt q.2.1 b h ∧ e.1 = parIn a b
  | 0, lv, k, s, hsz, hl, q, hq => by
    simp only [Coins.lowM, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨fun e he ↦ he, fun i hi ↦ ?_, fun e he ↦ Or.inl he⟩
    rw [arr_getD_of_lt _ _ _ (by rw [hsz]; simpa using hi)]
    exact hl i _
  | j + 1, lv, k, s, hsz, hl, q, hq => by
    simp only [Coins.lowM, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hq
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := hq
    obtain ⟨g1, sz1, pp1, nn1⟩ := supp_parentsM lv _ s q1 hq1
    have hlv : ∀ i (hi : i < 2 ^ (j + 2)), Hgt q1.2.1 (lv.getD i default) k := fun i hi ↦ by
      rw [arr_getD_of_lt _ _ _ (by rw [hsz]; exact hi)]
      exact (hl i _).mono g1
    have hup : ∀ i (hi : i < q1.1.size), Hgt q1.2.1 q1.1[i] (k + 1) := fun i hi ↦ by
      obtain ⟨e, he, hin, hd⟩ := pp1 i hi
      rw [sz1] at hi
      exact .node (hlv _ (by rw [pow_succ]; omega)) (hlv _ (by rw [pow_succ]; omega)) e he hin hd
    obtain ⟨g2, h2, nn2⟩ := supp_lowM j q1.1 (k + 1) q1.2 sz1 hup q2 hq2
    refine ⟨fun e he ↦ g2 e (g1 e he), fun i hi ↦ ?_, fun e he ↦ ?_⟩
    · have := h2 i hi
      rwa [show k + 1 + j = k + (j + 1) by omega] at this
    · rcases nn2 e he with h | ⟨a, b, h, hh, ha, hb, hin⟩
      · rcases nn1 e h with h' | ⟨i, hi, hin⟩
        · exact Or.inl h'
        · exact Or.inr ⟨_, _, k, by omega, (hlv _ (by rw [pow_succ]; omega)).mono g2,
            (hlv _ (by rw [pow_succ]; omega)).mono g2, hin⟩
      · exact Or.inr ⟨a, b, h, by omega, ha, hb, hin⟩

/-! ## The top input -/

/-- The rows' first 32 bytes. -/
def rowsR (n : ℕ) (t : Table n) : List (List UInt8) :=
  (List.range (2 ^ (n - 6 + 1))).map fun i ↦ (((Coins.rowsOf t i).flatMap kBytes)).take 32

theorem length_rowsR (n : ℕ) (t : Table n) : (rowsR n t).length = 2 ^ (n - 6 + 1) := by simp [rowsR]

/-- **The top input was not asked**: on collision-free edges whose every input is a leaf's first block, a chained
block or a parent block below the top, the parent block of two digests at the top's height. -/
theorem topIn_fresh (n : ℕ) (t : Table n) (E : Edges) (a : A) (lv2 : Array Digest) (j : ℕ)
    (hNC : NoColl (rowsR n t) E) (hh : ∀ i < 2, Hgt E (lv2.getD i default) j)
    (hcls : ∀ e ∈ E, (∃ i < 2 ^ (n - 6 + 1), e.1 = blockIn zeroSt ((((Coins.rowsOf t i).flatMap kBytes)).take rate)) ∨
      ChainIn E e.1 ∨ ∃ a b h, h < j ∧ Hgt E a h ∧ Hgt E b h ∧ e.1 = parIn a b) :
    ¬ inDom (E, a) (topIn lv2) := by
  intro hin
  have hmem := mem_of_inDom hin
  simp only [List.mem_map] at hmem
  obtain ⟨e, he, hex⟩ := hmem
  rw [topIn_eq] at hex
  rcases hcls e he with ⟨i, hi, hb⟩ | hc | ⟨a', b', h, hlt, ha, -, hpar⟩
  · -- a leaf's first block: the top's left digest is a row's first 32 bytes
    obtain ⟨e', he', hd'⟩ := (hh 0 (by norm_num)).output
    apply hNC.2.2 e' he' _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    rw [← hd']
    have hl : ((Coins.rowsOf t i).flatMap kBytes).length = 512 := by
      rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]; simp [Coins.rowsOf]
    refine list_ext_getD (by simp [digestBytes_len, hl]) fun k hk ↦ ?_
    rw [digestBytes_len] at hk
    have := blockIn_zero_bytes (hb.symm.trans hex) k (by omega)
    rw [padBlock_getD _ k (by simp [digestBytes_len]; omega) (by simp [digestBytes_len])] at this
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_append_left (by simp [digestBytes_len]; omega)] at this
    have hkr : k < rate := by simp [rate]; omega
    simp only [List.getElem?_take, hk, hkr, ↓reduceIte] at this ⊢
    exact this.symm
  · -- a chained block: an answer with a zero capacity
    obtain ⟨o, ho, hco⟩ := hc
    apply hNC.1 o ho
    intro j' hj'
    rw [← hco j' hj', hex]
    exact capZ_blockIn_zero _ j' hj'
  · -- a parent block below the top
    obtain ⟨rfl, -⟩ := parIn_inj (hpar.symm.trans hex)
    have := hgt_unique hNC ha (hh 0 (by norm_num))
    omega

end

end V5zCore.PlainZkTable.CoinsAlt
