module

public import LeanPcs.Zk.Step.IdealOpening

/-!
# The events of the ideal opening

What the bound of the run against the ideal opening is made of, for the opening that stops at the
first fold challenge of level `0` in `K`. A history that stops has the challenges of the opening up
to that challenge, and no position (`StopView`): the challenges the ideal opening draws, read
through the stop.

* **Fold challenges to complete with.** `exists_alphas_completion`: six fold challenges whose
  first `j` are outside `K` are replaced from the `j`-th on by challenges outside `K` that are in
  no conjugate relation of `Bad`. There are some because `K` and the conjugates are few
  (`exists_notInK_not_conjugate`), and so `exists_good_completion`.
* **The events of the ideal opening.** The conjugate clause of `Bad` (`idealOpening_conjugate_le`),
  which does not read whether a fold challenge is in `K`.
* **The bound.** `idealOpening_not_goodStop_le`: no good challenges complete a view of the
  challenges, with probability at most `goodError`, which has no term for a fold challenge in `K`.
  That a view has a fold challenge in `K` (`idealOpening_view_foldInK_le`) is
  `LeanPcs.Zk.Masked.RefusalRare`'s.
* **The leaves.** `LeafOpen`: the challenges no good ones complete, or too many positions for a leaf
  to join them; the ideal opening meets it with probability at most `goodError`
  (`idealOpening_leafOpen_le`): good challenges stay good with a leaf among their positions
  (`good_queries`), `Bad` reading no position.
-/

@[expose] public section

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The set -/

/-- **The challenges `c` of a history that stops, whose fresh challenges are `coins`**: `coins`
itself if none of its fold challenges is in `K`; otherwise the fold challenges of `coins` up to the
first in `K`, any after it, and no position. -/
def StopView (coins c : Level0Coins) : Prop :=
  match coins.alphas.findIdx? (fun x ↦ inK x) with
  | none => c = coins
  | some j => c.alphas.take (j + 1) = coins.alphas.take (j + 1) ∧ c.queries = []

/-- The positions of `Q` that are leaves of a tree of a height, other than `leaf`. -/
def otherRows (height leaf : Nat) (Q : List Nat) : List Nat :=
  Q.filter fun q ↦ decide (q < 2 ^ height ∧ q ≠ leaf)

/-- **Good challenges stay good at other positions**, if there are at most `2^lowBits - 2`. -/
theorem good_queries {n logInvRate : Nat} {p : Vector E n} {coins : Level0Coins}
    (h : good n logInvRate p coins) (Q : List Nat) (hQ : Q.length + 2 ≤ 2 ^ lowBits) :
    good n logInvRate p { coins with queries := Q } := by
  obtain ⟨hp, hα, hαK, -, hbad⟩ := h
  exact ⟨hp, hα, hαK, hQ, hbad⟩

/-! ## Fold challenges to complete with -/

/-- Two lists with the same first `k` entries have the same `i`-th entry, for `i < k`. -/
theorem getElem?_eq_of_take_eq {α : Type} {l l' : List α} {k i : Nat}
    (h : l.take k = l'.take k) (hi : i < k) : l[i]? = l'[i]? := by
  rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]

open Classical in
/-- **Some element is outside `K` and is no conjugate of a given one**: `K` and the conjugates
are at most `2^64 + 3` of the `2^192` elements. -/
theorem exists_notInK_not_conjugate (y : E) : ∃ x : E, inK x = false ∧ ¬IsConjugate x y := by
  by_contra hcon
  have hsub : (Finset.univ : Finset E) ⊆
      (Finset.univ.filter fun x : E ↦ inK x = true) ∪
        Finset.univ.filter fun x : E ↦ IsConjugate x y := fun x _ ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    simp only [not_or] at h
    exact hcon ⟨x, by simpa using h.1, h.2⟩
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add card_inK_le (card_isConjugate_left_le y)))
  rw [Finset.card_univ, E.card] at hcard
  norm_num at hcard

/-- **Six fold challenges are replaced from the `j`-th on by ones outside `K` in no conjugate
relation**: if the first `j` are outside `K`, some six challenges outside `K` have the same first
`j`, and each of them is the old one, or is no conjugate of `y i`. -/
theorem exists_alphas_completion (αs : List E) (j : Nat) (y : Nat → E) (hα : αs.length = 6)
    (hpre : ∀ x ∈ αs.take j, inK x = false) :
    ∃ βs : List E, βs.length = 6 ∧ (∀ x ∈ βs, inK x = false) ∧ βs.take j = αs.take j ∧
      ∀ i < 6, βs.getD i 0 = αs.getD i 0 ∨ ¬IsConjugate (βs.getD i 0) (y i) := by
  choose g hgK hgl using fun i : Nat ↦ exists_notInK_not_conjugate (y i)
  obtain ⟨f, hf⟩ : ∃ f : Fin 6 → E, ∀ i, f i = if (i : Nat) < j then αs.getD i 0 else g i :=
    ⟨_, fun _ ↦ rfl⟩
  have hget : ∀ i < 6, αs[i]? = some (αs.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨List.ofFn f, List.length_ofFn, fun x hx ↦ ?_, List.ext_getElem? fun i ↦ ?_,
    fun i hi ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    rw [hf]
    split
    · next hij =>
      exact hpre _ (List.mem_iff_getElem?.mpr
        ⟨i, by rw [List.getElem?_take_of_lt hij, hget i i.isLt]⟩)
    · exact hgK i
  · by_cases hij : i < j
    · simp only [List.getElem?_take, hij, ↓reduceIte]
      by_cases hi : i < 6
      · simp only [List.getElem?_ofFn, hi, ↓reduceDIte, hf, hij, ↓reduceIte, hget i hi]
      · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
          List.getElem?_eq_none (by omega)]
    · simp only [List.getElem?_take, hij, ↓reduceIte]
  · rw [getD_ofFn_eq f i hi, hf]
    split
    · exact .inl rfl
    · exact .inr (hgl i)

/-! ## Events of the ideal opening -/

/-- **What the ideal opening draws**: six fold challenges, and positions drawn by `queries`. -/
theorem idealDraws_support {queries : ProbComp (List Nat)} {c : Level0Coins}
    (hc : c ∈ support (idealDraws queries)) :
    c.alphas.length = LeanVM.Parameters.Whir.initialFold ∧ c.queries ∈ support queries := by
  simp only [idealDraws, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc
  obtain ⟨a, -, positions, hpos, rfl⟩ := hc
  exact ⟨List.length_ofFn, hpos⟩

/-- **The fold challenges of the ideal opening are in the conjugate relation of `Bad`** with
probability at most `15 / |E|`: one of the last five a conjugate of the matching coordinate of
the point. -/
theorem idealOpening_conjugate_le {n : Nat} (e : Nat) (p : Vector E n)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun p coins ↦
        ∃ i : Fin 5, IsConjugate (coins.alphas.getD (i + 1) 0) (p.toList.getD (e + i) 0)) p
        queries}[b] ≤ ENNReal.ofReal (15 / 2 ^ 192) := by
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun a ↦ pure
    (∃ i : Fin 5, IsConjugate ((List.ofFn a).getD (i + 1) 0) (p.toList.getD (e + i) 0)))
    fun a ↦ prEvent_bind_le _ _ fun positions _ ↦ le_rfl).trans ?_
  rw [bind_pure_comp]
  exact prEvent_uniform_conjugate_left_le _

/-- **Challenges whose first `j` fold challenges are outside `K` are completed to good ones**, if
they are not `Bad`: at a point that hides the data, for at most `2^lowBits - 2` positions, some
good challenges have the positions and the first `j` fold challenges. -/
theorem exists_good_completion {n logInvRate : Nat} (p : Vector E n) (c : Level0Coins) (j : Nat)
    (hp : Zk.hides p = true) (hα : c.alphas.length = 6)
    (hpre : ∀ x ∈ c.alphas.take j, inK x = false) (hQ : c.queries.length + 2 ≤ 2 ^ lowBits)
    (hbad : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) c.alphas) :
    ∃ coins : Level0Coins, good n logInvRate p coins ∧ coins.queries = c.queries ∧
      coins.alphas.take j = c.alphas.take j := by
  obtain ⟨βs, hlen, hK, htake, hβ⟩ := exists_alphas_completion c.alphas j
    (fun i ↦ p.toList.getD (n - 5 + (i - 1)) 0) hα hpre
  refine ⟨⟨βs, c.queries⟩, ⟨hp, hlen, hK, hQ, fun e he hB ↦ ?_⟩, rfl, htake⟩
  subst he
  simp only [Nat.add_sub_cancel] at hβ
  obtain ⟨b, hb⟩ := hB
  rcases hβ (b + 1) (by omega) with heq | h1
  · exact hbad e rfl ⟨b, by rw [← heq]; exact hb⟩
  · exact h1 hb

/-- **The challenges of the ideal opening that no good challenges complete.** It pays the
conjugate clause of `Bad`, `15 / 2^192`. -/
noncomputable def goodError : ℝ := 15 / 2 ^ 192

/-- **Every view of challenges is completed by good ones**, if the challenges are not `Bad`: at a
point that hides the data, for six fold challenges and at most `2^lowBits - 2` positions. -/
theorem goodStop_of_stopView {n logInvRate : Nat} {p : Vector E n} {coins c : Level0Coins}
    (hv : StopView coins c) (hp : Zk.hides p = true) (hα : coins.alphas.length = 6)
    (hQ : coins.queries.length + 2 ≤ 2 ^ lowBits)
    (hbad : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) coins.alphas) :
    goodStop n logInvRate p c := by
  unfold StopView at hv
  split at hv
  · next hnone =>
    subst hv
    exact good.goodStop ⟨hp, hα, fun x hx ↦ List.findIdx?_eq_none_iff.mp hnone x hx, hQ, hbad⟩
  · next j hsome =>
    obtain ⟨htake, hq⟩ := hv
    obtain ⟨hj, hjK, hjpre⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hpre : ∀ x ∈ coins.alphas.take j, inK x = false := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
      simpa using hjpre i (by omega)
    obtain ⟨coins', hgood, hq', htake'⟩ := exists_good_completion (logInvRate := logInvRate)
      p ⟨coins.alphas, []⟩ j hp hα hpre (by simp [lowBits]) hbad
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq htake (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    refine ⟨coins', ⟨hq'.trans hq.symm, fun i x hi hguard ↦ ?_⟩, hgood⟩
    by_cases hij : i < j
    · rw [getElem?_eq_of_take_eq htake' hij, ← getElem?_eq_of_take_eq htake (by omega : i < j + 1)]
      exact hi
    · exact absurd hjK (Bool.eq_false_iff.mp (hguard j (by omega) _ hcj))

/-- **No good challenges complete a view of the challenges of the ideal opening** with
probability at most `goodError`. -/
theorem idealOpening_not_goodStop_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (p : Vector E n) (hp : Zk.hides p = true) (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ ¬goodStop n logInvRate p c) p queries}[b] ≤
      ENNReal.ofReal goodError := by
  obtain ⟨⟨-, hmax, -, -⟩, hmin⟩ := hvalid
  dsimp only at hmax
  unfold Spec.LeanPcs.maxVariables at hmax
  unfold Zk.minVariables at hmin
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  have hsub : Pr{let c ← idealDraws queries}[∃ c', StopView c c' ∧
        ¬goodStop (e + 5) logInvRate p c'] ≤
      Pr{let c ← idealDraws queries}[
        ∃ i : Fin 5, IsConjugate (c.alphas.getD (i + 1) 0) (p.toList.getD (e + i) 0)] := by
    refine prEvent_mono_of_support _ _ _ fun c hc ⟨c', hv, hng⟩ ↦ ?_
    obtain ⟨hα, hq⟩ := idealDraws_support hc
    by_contra hcon
    have hlen := hqueries _ hq
    exact hng (goodStop_of_stopView hv hp hα (by simp only [lowBits]; omega)
      fun e' h hB ↦ by
        obtain rfl : e = e' := by omega
        exact hcon hB)
  exact hsub.trans (idealOpening_conjugate_le e p queries)

/-- **The challenges of a history that stops, that may leave a leaf not hidden**: those that no
good challenges complete, and positions too many for a leaf to join them. -/
def LeafOpen (n logInvRate : Nat) (p : Vector E n) (c : Level0Coins) : Prop :=
  ¬goodStop n logInvRate p c ∨ ¬(c.queries.length + 3 ≤ 2 ^ lowBits)

/-- **A view of the challenges of the ideal opening leaves a leaf not hidden** with probability
at most the bound of `idealOpening_not_goodStop_le`: good challenges stay good with a leaf among
their positions. -/
theorem idealOpening_leafOpen_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (p : Vector E n) (hp : Zk.hides p = true) (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ LeafOpen n logInvRate p c) p queries}[b] ≤
      ENNReal.ofReal goodError := by
  refine le_trans ?_ (idealOpening_not_goodStop_le hvalid p hp queries hqueries)
  refine prEvent_mono_of_support (idealDraws queries) _ _ fun c hc ⟨c', hv, hl⟩ ↦ ⟨c', hv, ?_⟩
  rcases hl with hl | hl
  · exact hl
  · exfalso
    refine hl ?_
    obtain ⟨-, hq⟩ := idealDraws_support hc
    have hlen := hqueries _ hq
    unfold StopView at hv
    split at hv
    · rw [hv]; simpa [lowBits] using hlen
    · rw [hv.2]; simp [lowBits]

end LeanPcs.Zk

end
