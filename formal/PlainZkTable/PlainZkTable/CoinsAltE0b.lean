-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`). The Merkle
-- tree's computation is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`).
import PlainZkTable.CoinsAltE0a

/-!
# Level 0's top call is fresh above a start state

Run for real from a start state `B` (any edges), level 0's leaves and lower levels never ask an input of `B`
(when no leaf's first block is one, `hmask`, and the new edges are good above `B`): a chained input carries a new
answer's capacity, a parent block a new answer's digest. So their edges above `B` are those of a run from no edge
(`suppN_*`: the digests' heights and the edges' classification within the new edges `N`), and the top input is
asked neither in `N` (`topIn_fresh`) nor in `B` (its left digest is a new answer's). **`top0Cost_le`**: level 0's top
call's cost from `B` is at most `K0 n · δB + (|B| + K0 n) 2^-1600` when no leaf's first block is an input of `B`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

variable {A γ δ' : Type}

/-! ## Suffixes -/

/-- **`m` only prepends edges.** -/
def SufS (m : StateT (Edges × A) ProbComp γ) : Prop := ∀ s, ∀ q ∈ support (m.run s), ∃ M, q.2.1 = M ++ s.1

theorem sufS_pure (b : γ) : SufS (A := A) (pure b) := by
  intro s q hq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  exact ⟨[], rfl⟩

theorem SufS.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp δ'} (hm : SufS m)
    (hk : ∀ b, SufS (k b)) : SufS (m >>= k) := by
  intro s q hq
  rw [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  obtain ⟨M1, h1⟩ := hm s q1 hq1
  obtain ⟨M2, h2⟩ := hk q1.1 q1.2 q hq
  exact ⟨M2 ++ M1, by rw [h2, h1, List.append_assoc]⟩

theorem SufS.map {m : StateT (Edges × A) ProbComp γ} (hm : SufS m) (f : γ → δ') : SufS (f <$> m) := by
  rw [map_eq_bind_pure_comp]
  exact hm.bind fun _ ↦ sufS_pure _

theorem SufS.listMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (hf : ∀ b, SufS (f b)) :
    ∀ l : List ε, SufS (l.mapM f)
  | [] => by simpa using sufS_pure (A := A) ([] : List γ)
  | b :: l => by
    rw [List.mapM_cons]
    exact (hf b).bind fun _ ↦ (SufS.listMapM f hf l).bind fun _ ↦ sufS_pure _

theorem SufS.arrayMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (hf : ∀ b, SufS (f b)) (l : Array ε) :
    SufS (l.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact (SufS.listMapM f hf l.toList).map _

/-- **One call**: the edges grow by the call's edge or not at all. -/
theorem suf_edgePerm (x : KeccakState) (s : Edges × A) (q : KeccakState × (Edges × A))
    (hq : q ∈ support ((edgePerm x).run s)) :
    ∃ M, q.2.1 = M ++ s.1 ∧ (x, q.1) ∈ q.2.1 ∧ ∀ e ∈ M, e.1 = x := by
  have hmem := mem_of_forwardLookup (forwardLookup_of_mem_edgePerm hq).1
  rw [edgePerm_run] at hq
  cases hx : forwardLookup s.1 x with
  | some y =>
    rw [lazy_run_some hx] at hq
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨[], rfl, hmem, fun e he ↦ absurd he List.not_mem_nil⟩
  | none =>
    simp only [lazy_run_none hx, Functor.map_map, support_map, Set.mem_image] at hq
    obtain ⟨y, -, rfl⟩ := hq
    exact ⟨[(x, y)], rfl, hmem, fun e he ↦ by simp at he; rw [he]⟩

theorem sufS_edgePerm (x : KeccakState) : SufS (A := A) (edgePerm x) := fun s q hq ↦
  let ⟨M, h, _⟩ := suf_edgePerm x s q hq; ⟨M, h⟩

theorem sufS_absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8), SufS (A := A) (absorbWith edgePerm b st d)
  | 0, _, _ => sufS_edgePerm _
  | b + 1, _, _ => (sufS_edgePerm _).bind fun _ ↦ sufS_absorbWith b _ _

theorem sufS_keccak (d : List UInt8) : SufS (A := A) (KeccakHash.keccak256With edgePerm d) :=
  (sufS_absorbWith _ _ _).bind fun _ ↦ sufS_pure _

theorem sufS_parentsM (lv : Array Digest) (k : ℕ) : SufS (A := A) (parentsM edgePerm lv k) := by
  unfold parentsM
  exact SufS.arrayMapM _ (fun _ ↦ sufS_keccak _) _

theorem sufS_lowM : ∀ (j : ℕ) (lv : Array Digest), SufS (A := A) (Coins.lowM edgePerm j lv)
  | 0, _ => sufS_pure _
  | j + 1, lv => by
    unfold Coins.lowM
    exact (sufS_parentsM lv _).bind fun up ↦ (sufS_lowM j up).bind fun _ ↦ sufS_pure _

/-! ## Goodness from the final edges -/

variable {R : List (List UInt8)} {B : Edges}

/-- An edge of the new part of a suffix of good final edges is good over older edges containing `B`. -/
theorem goodOf {Ef N M : Edges} (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ (N ++ B)) {e : KeccakState × KeccakState}
    (he : e ∈ N) : ∃ older, GoodB R e older ∧ ∀ o ∈ B, o ∈ older := by
  obtain ⟨Nf, hNf, hN⟩ := hEf
  have : Nf = M ++ N := by
    rw [hsuf, ← List.append_assoc] at hNf
    exact (List.append_cancel_right hNf).symm
  subst this
  obtain ⟨older, hg, hB, -⟩ := NCN.good hN (List.mem_append_right _ he)
  exact ⟨older, hg, hB⟩

theorem capEq17_blockIn' (a : KeccakState) (b : List UInt8) : CapEq 17 (blockIn a b) a :=
  fun j hj ↦ blockIn_getElem a b j hj

/-- A chained input from a good new answer is not an input of `B`. -/
theorem not_B_chain {Ef N M : Edges} (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ (N ++ B))
    {x y : KeccakState} (he : (x, y) ∈ N) (bb : List UInt8) : ∀ o ∈ B, o.1 ≠ blockIn y bb := by
  obtain ⟨older, hg, hB⟩ := goodOf hEf hsuf he
  intro o ho h
  exact hg.2.2.2.1 o (hB o ho) (by rw [h]; exact (capEq17_blockIn' y bb).symm)

/-- A parent block of a good new answer's digest is not an input of `B`. -/
theorem not_B_parent {Ef N M : Edges} (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ (N ++ B))
    {e : KeccakState × KeccakState} (he : e ∈ N) (b : Digest) :
    ∀ o ∈ B, o.1 ≠ parIn (PcsQuotient.EndToEnd.digestOf e.2) b := by
  obtain ⟨older, hg, hB⟩ := goodOf hEf hsuf he
  intro o ho h
  exact hg.2.2.2.2 o (hB o ho) b h

theorem mem_left_of_not_B {N : Edges} {x y : KeccakState} (h : (x, y) ∈ N ++ B) (hx : ∀ o ∈ B, o.1 ≠ x) :
    (x, y) ∈ N := by
  rcases List.mem_append.1 h with h | h
  · exact h
  · exact absurd rfl (hx _ h)

/-! ## The chains above `B` -/

/-- **Absorbing `b + 1` blocks above `B`**: the edges stay in the new part, the answer's input is the last block
(chained if `b > 0`), the new edges are the first block or chained within the new part. -/
theorem suppN_absorb (b : ℕ) : ∀ (st : KeccakState) (d : List UInt8) (N0 : Edges) (a : A)
    (q : KeccakState × (Edges × A)), q ∈ support ((absorbWith edgePerm b st d).run (N0 ++ B, a)) →
    ∀ (Ef M : Edges), NoCollB R B Ef → Ef = M ++ q.2.1 →
    (∀ o ∈ B, o.1 ≠ blockIn st (if b = 0 then padBlock d else d.take rate)) →
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ (∃ x, (x, q.1) ∈ M' ++ N0 ∧ (b = 0 → x = blockIn st (padBlock d)) ∧
      (0 < b → ChainIn (M' ++ N0) x)) ∧
      ∀ e ∈ M', e.1 = blockIn st (if b = 0 then padBlock d else d.take rate) ∨ ChainIn (M' ++ N0) e.1 := by
  induction b with
  | zero =>
    intro st d N0 a q hq Ef M hEf hsuf hfirst
    obtain ⟨M1, h1, hmem, hnew⟩ := suf_edgePerm _ _ q hq
    simp only [ite_true] at hfirst
    refine ⟨M1, by rw [h1, List.append_assoc], ⟨_, ?_, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩,
      fun e he ↦ Or.inl (by simp only [ite_true]; exact hnew e he)⟩
    rw [h1, ← List.append_assoc] at hmem
    exact mem_left_of_not_B hmem hfirst
  | succ b ih =>
    intro st d N0 a q hq Ef M hEf hsuf hfirst
    simp only [absorbWith, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨q1, hq1, hq⟩ := hq
    obtain ⟨M1, h1, hmem1, hnew1⟩ := suf_edgePerm _ _ q1 hq1
    simp only [Nat.add_one_ne_zero, ite_false] at hfirst
    rw [h1, ← List.append_assoc] at hmem1
    have hx1 := mem_left_of_not_B hmem1 hfirst
    obtain ⟨M2, h2⟩ := sufS_absorbWith (A := A) b q1.1 (d.drop rate) q1.2 q hq
    have hq1' : q1.2 = ((M1 ++ N0) ++ B, q1.2.2) := Prod.ext (by rw [h1, List.append_assoc]) rfl
    have hsuf' : Ef = (M ++ M2) ++ ((M1 ++ N0) ++ B) := by
      rw [hsuf, h2, h1]; simp
    have hfirst' : ∀ o ∈ B, o.1 ≠ blockIn q1.1 (if b = 0 then padBlock (d.drop rate) else (d.drop rate).take rate) :=
      not_B_chain hEf hsuf' hx1 _
    rw [hq1'] at hq
    obtain ⟨M', h', ⟨x, hx, hx0, hxc⟩, hnew⟩ :=
      ih q1.1 (d.drop rate) (M1 ++ N0) q1.2.2 q hq Ef M hEf hsuf hfirst'
    refine ⟨M' ++ M1, by rw [h']; simp, ⟨x, by simpa using hx, fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩,
      fun e he ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · rw [hx0 hb]
        exact chainIn_blockIn (by simpa using List.mem_append_right M' hx1) _
      · simpa using hxc hb
    · rcases List.mem_append.1 he with he | he
      · rcases hnew e he with h | h
        · right
          rw [h]
          exact chainIn_blockIn (by simpa using List.mem_append_right M' hx1) _
        · right; simpa using h
      · left
        simp only [Nat.add_one_ne_zero, ite_false]
        exact hnew1 e he

/-- **A leaf above `B`**: its digest is at height `0` in the new part; the new edges are its first block or chained. -/
theorem suppN_leaf (d : List UInt8) (hd : rate ≤ d.length) (N0 : Edges) (a : A) (q : Digest × (Edges × A))
    (hq : q ∈ support ((KeccakHash.keccak256With edgePerm d).run (N0 ++ B, a))) (Ef M : Edges)
    (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ q.2.1) (hfirst : ∀ o ∈ B, o.1 ≠ blockIn zeroSt (d.take rate)) :
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ Hgt (M' ++ N0) q.1 0 ∧
      ∀ e ∈ M', e.1 = blockIn zeroSt (d.take rate) ∨ ChainIn (M' ++ N0) e.1 := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨q1, hq1, hq⟩ := hq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  have hb : 0 < d.length / rate := Nat.div_pos hd (by simp [rate])
  obtain ⟨M', h', ⟨x, hx, -, hxc⟩, hnew⟩ := suppN_absorb (R := R) (B := B) _ _ d N0 a q1 hq1 Ef M hEf hsuf
    (by rw [ite_eq_right (by omega)]; exact hfirst)
  refine ⟨M', h', .leaf (x, q1.1) hx rfl (hxc hb), fun e he ↦ ?_⟩
  rw [ite_eq_right (by omega)] at hnew
  exact hnew e he

/-- **A parent above `B`**: its digest is the answer at the parent block, in the new part. -/
theorem suppN_pair (u v : Digest) (eu : KeccakState × KeccakState) (hu : u = PcsQuotient.EndToEnd.digestOf eu.2)
    (N0 : Edges) (heu : eu ∈ N0) (a : A) (q : Digest × (Edges × A))
    (hq : q ∈ support ((KeccakHash.keccak256With edgePerm (digestBytes u ++ digestBytes v)).run (N0 ++ B, a)))
    (Ef M : Edges) (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ q.2.1) :
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ (∃ e ∈ M' ++ N0, e.1 = parIn u v ∧ q.1 = PcsQuotient.EndToEnd.digestOf e.2) ∧
      ∀ e ∈ M', e.1 = parIn u v := by
  rw [Coins.keccak256With_short _ _ (by simp [digestBytes_len]), StateT.run_map, support_map] at hq
  obtain ⟨q1, hq1, rfl⟩ := hq
  obtain ⟨M1, h1, hmem, hnew⟩ := suf_edgePerm _ _ q1 hq1
  have hsuf' : Ef = (M ++ M1) ++ (N0 ++ B) := by rw [hsuf]; simp [h1]
  have hnot : ∀ o ∈ B, o.1 ≠ parIn u v := by
    rw [hu]; exact not_B_parent hEf hsuf' heu v
  rw [h1, ← List.append_assoc] at hmem
  refine ⟨M1, by simp [h1], ⟨_, mem_left_of_not_B hmem hnot, rfl, rfl⟩, fun e he ↦ hnew e he⟩

/-! ## Lists of calls above `B` -/

/-- **What a list of runs does above `B`**, from what each does. -/
theorem suppN_listMapM {ε β : Type} (f : ε → StateT (Edges × A) ProbComp β) (hfs : ∀ b, SufS (f b))
    (P : ε → β → Edges → Prop) (C : ε → Edges → KeccakState × KeccakState → Prop)
    (hP : ∀ b r N N', (∀ e ∈ N, e ∈ N') → P b r N → P b r N')
    (hC : ∀ b N N' e, (∀ x ∈ N, x ∈ N') → C b N e → C b N' e) (Nst : Edges) (l : List ε)
    (hf : ∀ b ∈ l, ∀ (N0 : Edges), (∀ x ∈ Nst, x ∈ N0) → ∀ (a : A), ∀ q ∈ support ((f b).run (N0 ++ B, a)),
      ∀ (Ef M : Edges), NoCollB R B Ef → Ef = M ++ q.2.1 → ∃ M', q.2.1 = M' ++ N0 ++ B ∧ P b q.1 (M' ++ N0) ∧
        ∀ e ∈ M', C b (M' ++ N0) e) :
    ∀ (N0 : Edges), (∀ x ∈ Nst, x ∈ N0) → ∀ (a : A), ∀ q ∈ support ((l.mapM f).run (N0 ++ B, a)), ∀ (Ef M : Edges),
      NoCollB R B Ef → Ef = M ++ q.2.1 →
      ∃ M', q.2.1 = M' ++ N0 ++ B ∧ q.1.length = l.length ∧
        (∀ i (hi : i < l.length) (hi' : i < q.1.length), P l[i] q.1[i] (M' ++ N0)) ∧
        ∀ e ∈ M', ∃ b ∈ l, C b (M' ++ N0) e := by
  induction l with
  | nil =>
    intro N0 _ a q hq Ef M _ _
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨[], by simp, by simp, fun i hi ↦ absurd hi (by simp), fun e he ↦ absurd he List.not_mem_nil⟩
  | cons b l ih =>
    intro N0 hN0 a q hq Ef M hEf hsuf
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hq
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := hq
    obtain ⟨M2, h2⟩ := SufS.listMapM f hfs l q1.2 q2 hq2
    obtain ⟨M1, h1, p1, n1⟩ := hf b List.mem_cons_self N0 hN0 a q1 hq1 Ef (M ++ M2) hEf (by rw [hsuf]; simp [h2])
    have hq1' : q1.2 = ((M1 ++ N0) ++ B, q1.2.2) := Prod.ext h1 rfl
    rw [hq1'] at hq2
    obtain ⟨M2', h2', len2, p2, n2⟩ := ih (fun b' hb' ↦ hf b' (List.mem_cons_of_mem _ hb')) (M1 ++ N0)
      (fun x hx ↦ List.mem_append_right _ (hN0 x hx)) q1.2.2 q2 hq2 Ef M hEf hsuf
    have hsub : ∀ x ∈ M1 ++ N0, x ∈ (M2' ++ M1) ++ N0 := fun x hx ↦ by simp at hx ⊢; tauto
    refine ⟨M2' ++ M1, by rw [h2']; simp, by simp [len2], fun i hi hi' ↦ ?_, fun e he ↦ ?_⟩
    · cases i with
      | zero => exact hP _ _ _ _ hsub p1
      | succ i =>
        have := p2 i (by simpa using hi) (by simpa using hi')
        simpa [List.append_assoc] using this
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨b', hb', h⟩ := n2 e he
        exact ⟨b', List.mem_cons_of_mem _ hb', by simpa [List.append_assoc] using h⟩
      · exact ⟨b, List.mem_cons_self, hC _ _ _ _ hsub (n1 e he)⟩

theorem suppN_rangeMapM {β : Type} (f : ℕ → StateT (Edges × A) ProbComp β) (hfs : ∀ b, SufS (f b))
    (P : ℕ → β → Edges → Prop) (C : ℕ → Edges → KeccakState × KeccakState → Prop)
    (hP : ∀ b r N N', (∀ e ∈ N, e ∈ N') → P b r N → P b r N')
    (hC : ∀ b N N' e, (∀ x ∈ N, x ∈ N') → C b N e → C b N' e) (c : ℕ) (Nst : Edges)
    (hf : ∀ b < c, ∀ (N0 : Edges), (∀ x ∈ Nst, x ∈ N0) → ∀ (a : A), ∀ q ∈ support ((f b).run (N0 ++ B, a)),
      ∀ (Ef M : Edges), NoCollB R B Ef → Ef = M ++ q.2.1 → ∃ M', q.2.1 = M' ++ N0 ++ B ∧ P b q.1 (M' ++ N0) ∧
        ∀ e ∈ M', C b (M' ++ N0) e)
    (N0 : Edges) (hN0 : ∀ x ∈ Nst, x ∈ N0) (a : A) (q : Array β × (Edges × A)) (hq : q ∈ support (((Array.range c).mapM f).run (N0 ++ B, a)))
    (Ef M : Edges) (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ q.2.1) :
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ q.1.size = c ∧ (∀ i (hi : i < q.1.size), P i q.1[i] (M' ++ N0)) ∧
      ∀ e ∈ M', ∃ b < c, C b (M' ++ N0) e := by
  rw [Array.mapM_eq_mapM_toList, StateT.run_map, support_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  rw [Array.toList_range] at hq'
  obtain ⟨M', h', len, pp, nn⟩ := suppN_listMapM f hfs P C hP hC Nst (List.range c)
    (fun b hb ↦ hf b (List.mem_range.1 hb)) N0 hN0 a q' hq' Ef M hEf hsuf
  simp only [List.length_range] at len
  refine ⟨M', h', by simp [len], fun i hi ↦ ?_, fun e he ↦ ?_⟩
  · simp only [List.size_toArray] at hi
    have := pp i (by simp; omega) hi
    simpa using this
  · obtain ⟨b, hb, h⟩ := nn e he
    exact ⟨b, List.mem_range.1 hb, h⟩

end

end V5zCore.PlainZkTable.CoinsAlt
