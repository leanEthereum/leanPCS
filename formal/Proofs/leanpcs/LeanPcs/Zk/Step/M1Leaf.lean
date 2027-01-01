module

public import LeanPcs.Zk.Step.M1Defs
public import LeanPcs.Zk.Step.M2Rows
import LeanPcs.Protocol.Compile.Rom.Encoding
import LeanPcs.WhirProver.Ntt

/-!
# Shifts that hide a leaf, and the rows a script sends

What the hiding of a leaf that is not opened (`leaf_reaches_le`, `leaf_follows_le`,
`LeanPcs.Zk.Masked.Step.M1Leaf`) reads of leanPCS's layout and of the script.

* `prEvent_shift_cond_le`: a shifted event is rare, given an event that the shifts keep.
* `rowAt`: the row of level `0` of a table at a position (`rowAt_add_cancel`).
* `free_family`, `card_block`: on an admitted layout, a family of at least `2^1088` masks of no data, no two
  with one row at a given leaf; there are as many blocks of `17` words.
* `SentH`, `SentOr`, `moves_sent`: a script sends the rows of the first committed matrix at the positions it
  is asked.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover
  LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A shifted event is rare, given an event that the shifts keep -/

/-- **A shifted event is rare, given an event that the shifts keep.** If each map of a family
indexed by `T` keeps a law and an event `C`, and at most one of them sends a given value into an
event `bad`, then `bad` has probability at most `1 / |T|` given `C`. -/
theorem prEvent_shift_cond_le {α T : Type} [Fintype T] (law : ProbComp α) (f : T → α → α)
    (hf : ∀ t, f t <$> law =ᵈ law) (C bad : α → Prop) (hC : ∀ t a, C (f t a) ↔ C a)
    (huniq : ∀ a t t', bad (f t a) → bad (f t' a) → t = t') :
    Fintype.card T * Pr{let a ← law}[C a ∧ bad a] ≤ Pr{let a ← law}[C a] := by
  classical
  have hterm : ∀ t, Pr{let a ← law}[C a ∧ bad a] =
      ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 := fun t ↦ by
    rw [← (hf t).prEvent_eq fun a ↦ C a ∧ bad a, prEvent_map, prEvent_eq_tsum_ite]
    exact tsum_congr fun a ↦ by simp only [hC]
  have hsum : ∀ a, (∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0) ≤
      if C a then Pr{let y ← law}[y = a] else 0 := fun a ↦ by
    by_cases hCa : C a
    · simp only [hCa, true_and, ↓reduceIte]
      by_cases h : ∃ t₀, bad (f t₀ a)
      · obtain ⟨t₀, ht₀⟩ := h
        rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by
          have : ¬ bad (f t a) := fun hb ↦ hne (huniq a t t₀ hb ht₀)
          simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [ht₀]
      · rw [Finset.sum_eq_zero fun t _ ↦ by
          have : ¬ bad (f t a) := fun hb ↦ h ⟨t, hb⟩
          simp [this]]
        exact zero_le
    · simp [hCa]
  calc (Fintype.card T : ℝ≥0∞) * Pr{let a ← law}[C a ∧ bad a]
      = ∑ _t : T, Pr{let a ← law}[C a ∧ bad a] := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ t : T, ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑' a, ∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' a, if C a then Pr{let y ← law}[y = a] else 0 := tsum_le_tsum hsum
    _ = Pr{let a ← law}[C a] := (prEvent_eq_tsum_ite law C).symm

/-! ## The rows of a table and the leaves of the masks -/

/-- The row of level `0` of a table of `2^(n + 2)` words at a position. -/
def rowAt (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) : List K :=
  stackWordFast (n + 2) logInvRate 64 t.toArray x

theorem rowAt_length (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) :
    (rowAt n logInvRate t x).length = 64 := by
  simp [rowAt, LeanPcs.WhirProver.Enc.stackWordFast_eq_range]

/-- Rows of two sums with one first table are equal only if the rows of the second tables are. -/
theorem rowAt_add_cancel {n logInvRate : Nat} (a b b' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : rowAt n logInvRate (addWords a b) x = rowAt n logInvRate (addWords a b') x) :
    rowAt n logInvRate b x = rowAt n logInvRate b' x := by
  simp only [rowAt, LeanPcs.WhirProver.Enc.stackWordFast_eq_range] at h ⊢
  refine List.map_congr_left fun u hu ↦ ?_
  have hu' : u < 64 := by simpa using hu
  have h' := List.map_inj_left.1 h u hu
  rw [stackCodes_getD_add _ _ a b hu', stackCodes_getD_add _ _ a b' hu'] at h'
  exact add_left_cancel h'

/-! ## Families of shifts that hide a leaf -/

/-- **Shifts by masks of no data, free.** On an admitted layout, a family of at least `2^1088`
masks no two of which have tables of no data with one row at a given leaf. -/
theorem free_family {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) (x : Nat)
    (hx : x < 2 ^ (n - 4 + logInvRate)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
          rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t' := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
    have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
  have he : e + 7 ≤ 64 := by
    have := hvalid.1.2.1; simp only [maxVariables] at this; omega
  have hx' : x < 2 ^ (e + 1 + logInvRate) := by
    rwa [show e + 5 - 4 + logInvRate = e + 1 + logInvRate by omega] at hx
  refine ⟨(Fin 6 → Bool) → K, inferInstance, M2.bump (fun _ ↦ false), ?_, fun c c' h ↦ ?_⟩
  · have h : Fintype.card ((Fin 6 → Bool) → K) = (2 ^ 64) ^ 2 ^ 6 := by
      rw [Fintype.card_fun, K.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc 2 ^ 1088 ≤ 2 ^ (64 * 2 ^ 6) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 ^ 64) ^ 2 ^ 6 := pow_mul 2 64 (2 ^ 6)
      _ = Fintype.card ((Fin 6 → Bool) → K) := h.symm
  · funext u
    have hl := M2.laneAt_eq_of_bytes_eq he logInvRate _ _ hx' hx' (congrArg rowBytes h) u
    rw [← zero_addWords (M2.bump (fun _ ↦ false) c),
      ← zero_addWords (M2.bump (fun _ ↦ false) c'), M2.laneAt_table_bump,
      M2.laneAt_table_bump, M2.prodW_first, mul_one, mul_one] at hl
    exact add_left_cancel hl

/-- There are at least `2^1088` blocks of `17` words. -/
theorem card_block : 2 ^ 1088 ≤ Fintype.card (Fin 17 → K) := by
  have h : Fintype.card (Fin 17 → K) = (2 ^ 64) ^ 17 := by
    rw [Fintype.card_fun, K.card, Fintype.card_fin]
  calc 2 ^ 1088 ≤ 2 ^ (64 * 17) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (2 ^ 64) ^ 17 := pow_mul 2 64 17
    _ = Fintype.card (Fin 17 → K) := h.symm

/-! ## The rows a script sends -/

theorem SentRow.cons {n : Nat} {τ : GHistory n} {g : Bytes} (y : (q : GMove n) × q.Answer)
    (h : SentRow τ g) : SentRow (y :: τ) g := by
  obtain ⟨before, after, ps, opened, row, rfl, hrow, hg⟩ := h
  exact ⟨y :: before, after, ps, opened, row, rfl, hrow, hg⟩

theorem SentRowAt.cons {n : Nat} {τ : GHistory n} {q : GMove n} {g : Bytes}
    (y : (q : GMove n) × q.Answer) (h : SentRowAt τ q g) : SentRowAt (y :: τ) q g := by
  rcases h with h | ⟨τ₀, ps, opened, row, rfl, hq, hrow, hg⟩
  · exact .inl (h.cons y)
  · exact .inr ⟨y :: τ₀, ps, opened, row, rfl, hq, hrow, hg⟩

/-- **A row that a history of the script's moves sends for the matrix `0`**: a row of a `rows`
move that directly follows a `query` answered by the matrix `0`, among those paired with the
positions of the answer. -/
def SentH (h : History) (row : List K) : Prop :=
  ∃ (h₁ h₂ : History) (ps : List Nat) (opened : List (List K)),
    h = h₁ ++ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ::
      (⟨.rows opened, ()⟩ : (q : Move Word) × q.Answer) :: h₂ ∧
    row ∈ (ps.zip opened).map Prod.snd

theorem SentH.cons {h : History} {row : List K} (y : (q : Move Word) × q.Answer)
    (hs : SentH h row) : SentH (y :: h) row := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨y :: h₁, h₂, ps, opened, rfl, hrow⟩

/-- A row a history of the script's moves sends is sent by the history of the game. -/
theorem SentH.lift {n : Nat} {h : History} {row : List K} (hs : SentH h row) :
    SentRow (liftHistory (n := n) h) (rowBytes row) := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨liftHistory h₁, liftHistory h₂, ps, opened, row, by simp [liftHistory], hrow, rfl⟩

/-- The row of a matrix at a position is among its rows at positions that hold it. -/
theorem mem_zip_rows (W : Word) {ps : List Nat} {x : Nat} (hx : x ∈ ps) :
    W x ∈ ((ps.zip (ps.map W)).map Prod.snd) := by
  rw [List.map_snd_zip (by simp)]
  exact List.mem_map_of_mem hx

/-- **Each position a history opens in the matrix `0` has its row sent**, by the history, or by
the next move if the history ends with the query of that position. -/
def SentOr {α : Type} (W : Word) (c' : Rpm.Free (Move Word) Move.Answer α) (h : History) :
    Prop :=
  ∀ (ps : List Nat) (x : Nat), (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ h → x ∈ ps →
    SentH h (W x) ∨ ∃ (h₀ : History) (k : Unit → Rpm.Free (Move Word) Move.Answer α),
      h = h₀ ++ [(⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer)] ∧
        c' = .query (.rows (ps.map W)) k

theorem sentOr_cons {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {t : History} (y : (q : Move Word) × q.Answer)
    (hy : ∀ ps : List Nat, y ≠ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer))
    (h : SentOr W c' t) : SentOr W c' (y :: t) := fun ps x hmem hx ↦ by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · exact absurd heq.symm (hy ps)
  · rcases h ps x hmem' hx with hs | ⟨h₀, k, rfl, hc⟩
    · exact .inl (hs.cons y)
    · exact .inr ⟨y :: h₀, k, rfl, hc⟩

theorem sentOr_of_query {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {q : Move Word} (hq : q ≠ .query) {k : q.Answer → Rpm.Free (Move Word) Move.Answer α}
    (ih : ∀ r t, (k r).After t c' → SentOr W c' t) :
    ∀ h, (Rpm.Free.query q k).After h c' → SentOr W c' h
  | [], _ => fun ps x hmem ↦ absurd hmem List.not_mem_nil
  | y :: t, hA => by
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hA
    exact sentOr_cons _ (fun ps h ↦ hq (Sigma.mk.inj h).1) (ih r t hr)

/-- **A script sends the rows of the first committed matrix at the positions it is asked**: along
a history that a script on committed matrices follows, each position opened in the matrix `0` has
its row sent. -/
theorem moves_sent (W : Word) {α : Type} (S : Script α) :
    ∀ (rest : List Word) (h : History) (c' : Rpm.Free (Move Word) Move.Answer α),
      (S.moves id (W :: rest)).After h c' → SentOr W c' h := by
  induction S with
  | ret a =>
    intro rest h c' hA ps x hmem
    rw [(Rpm.Free.after_pure_iff.mp hA).1] at hmem
    exact absurd hmem List.not_mem_nil
  | send v k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .send v) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | sample k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .sample) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih r rest t c') h hA
  | grind k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .grind) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | commit word k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .commit word) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih (rest ++ [word]) t c') h hA
  | query k ih =>
    intro rest h c' hA ps x hmem hx
    rcases h with _ | ⟨y, h'⟩
    · exact absurd hmem List.not_mem_nil
    obtain ⟨opening, rfl, hA'⟩ := Rpm.Free.after_query_cons_iff.mp hA
    have hhead : (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) = ⟨.query, opening⟩ →
        opening.2.map ((W :: rest).getD opening.1 fun _ ↦ []) = ps.map W := fun heq ↦ by
      obtain rfl : (0, ps) = opening := eq_of_heq (Sigma.mk.inj heq).2
      rfl
    rcases h' with _ | ⟨y₂, h''⟩
    · rcases List.mem_cons.mp hmem with heq | hmem'
      · have hc := Rpm.Free.after_nil_iff.mp hA'
        rw [hhead heq] at hc
        exact .inr ⟨[], _, by rw [heq]; rfl, hc⟩
      · exact absurd hmem' List.not_mem_nil
    · obtain ⟨r₂, rfl, hA''⟩ := Rpm.Free.after_query_cons_iff.mp hA'
      rcases List.mem_cons.mp hmem with heq | hmem'
      · refine .inl ⟨[], h'', ps, ps.map W, ?_, mem_zip_rows W hx⟩
        rw [← heq, ← hhead heq]
        rfl
      · rcases List.mem_cons.mp hmem' with heq | hmem''
        · exact nomatch (Sigma.mk.inj heq).1
        · rcases ih _ rest h'' c' hA'' ps x hmem'' hx with hs | ⟨h₀, k', rfl, hc⟩
          · exact .inl ((hs.cons _).cons _)
          · exact .inr ⟨_ :: _ :: h₀, k', rfl, hc⟩

end LeanPcs.Zk

end
