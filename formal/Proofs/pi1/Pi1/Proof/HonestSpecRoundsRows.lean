module

public import Pi1.Proof.HonestSpecRoundsMessages

/-!
# The Spec prover's row loop

The Spec prover keeps `C1`'s weights as one array, the combined form's weights with the slot weights added at each
cover (`SlotsAdded`). The verifier's slot weights are zero past the tables' words (`rowState_high`), so the array holds
their sum (`SlotsAdded.isTable`). A row round folds it (`SlotsAdded.fold`), and a cover adds the raw weight and the
cover's weights where the verifier's cover step puts them (`SlotsAdded.cover`, `coverStep_getD`). At a cover the Spec
prover finds the table's joint sum (`find?_zip_map`), whose columns at the full point are the cover's message
(`chi_value`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Polynomial Pi1.Rounds Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## The verifier's slot weights -/

theorem getD_map_range (n j : ℕ) (g : ℕ → E) : ((List.range n).map g).getD j 0 = if j < n then g j else 0 := by
  by_cases h : j < n <;> simp [List.getD_eq_getElem?_getD, h]

section Slots

variable (R : JointSum) (x : List E) (sent : ℕ → List E) (t0 : E)

/-- **The verifier's slot weights are zero past the tables' words**, `2^(d + 3)` words before the rows. -/
theorem rowState_high (hR : R.Fits) : ∀ i ≤ R.packs.rowVars, ∀ j, 2 ^ (R.packs.rowVars + 3 - i) ≤ j →
    (R.rowState x sent t0 i).2.getD j 0 = 0
  | 0, _, j, _ => by simp [JointSum.rowState]
  | i + 1, hi, j, hj => by
    have ih := rowState_high hR i (by omega)
    have hp : 2 ^ (R.packs.rowVars + 3 - i) = 2 * 2 ^ (R.packs.rowVars + 3 - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    set W := (R.rowState x sent t0 i).2
    have hfold : ∀ y, (fold W y).getD j 0 = 0 := fun y ↦ by
      by_cases hj' : j < W.length / 2
      · rw [Pi1.Proof.fold_getD W y hj', foldT, ih _ (by omega), ih _ (by omega)]
        simp
      · simp [List.getD_eq_getElem?_getD, fold_length, hj']
    rw [JointSum.rowState_succ, JointSum.rowStep_eq]
    cases hf : R.packs.tables.find? (·.rowVars == i + 1) with
    | none => exact hfold _
    | some t =>
      have ht := List.mem_of_find?_eq_some hf
      have htr : t.rowVars = i + 1 := by simpa using List.find?_some hf
      obtain ⟨hcut, -, -, ha⟩ := mem_tables hR.packs ht
      rw [htr] at hcut ha
      have hwin : ¬(t.start >>> (i + 1) ≤ j ∧ j < t.start >>> (i + 1) + 5) := by omega
      simp only [JointSum.coverStep, JointSum.roundStep]
      rw [getD_map_range]
      simp only [hwin, ↓reduceIte]
      split_ifs with hjn
      · unfold JointSum.startSlots
        split_ifs with he
        · have hW : W = [] := by
            obtain ⟨h0, h1⟩ := JointSum.rowState_slots R x sent t0 hR i (by omega)
            by_contra hne
            have hl := h1 (by by_contra hc; exact hne (h0 (by omega)))
            have := hR.vars
            rw [List.isEmpty_iff, ← List.length_eq_zero_iff, fold_length, hl,
              show R.vars - i = R.vars - i - 1 + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos] at he
            exact (Nat.two_pow_pos _).ne' he
          have hc : i + 1 = cut R.packs := by
            obtain ⟨h0, h1⟩ := JointSum.rowState_slots R x sent t0 hR i (by omega)
            by_contra hc
            have hl := h1 (by omega)
            rw [show (R.rowState x sent t0 i).2 = [] from hW] at hl
            exact (Nat.two_pow_pos _).ne' hl.symm
          have hb := (bWords_fits hR.packs).2.1
          rw [← hc] at hb
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show R.packs.bWords >>> (i + 1) ≠ j by omega),
            List.getElem?_replicate]
          split_ifs <;> rfl
        · exact hfold _
      · rfl

end Slots

/-! ## `C1`'s weights -/

theorem getD_modify (a : Array E) (p j : ℕ) (g : E → E) :
    (a.modify p g).getD j 0 = if j = p ∧ j < a.size then g (a.getD j 0) else a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : j = p
  · subst h1
    by_cases h2 : j < a.size
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-- Adding `c` on the window `[b, b + n)` adds `c` there to the array's words. -/
theorem window_getD (a : Array E) (b : ℕ) (c : ℕ → E) (F : Array E → ℕ → Array E)
    (hF : ∀ w σ, F w σ = w.modify (b + σ) (· + c σ)) : ∀ n, ((List.range n).foldl F a).size = a.size ∧
      ∀ j, ((List.range n).foldl F a).getD j 0 = a.getD j 0 + if b ≤ j ∧ j < b + n ∧ j < a.size then c (j - b) else 0
  | 0 => ⟨rfl, fun j ↦ by
    simp only [List.range_zero, List.foldl_nil, show ¬(b ≤ j ∧ j < b ∧ j < a.size) by omega,
      ↓reduceIte, add_zero]⟩
  | n + 1 => by
    obtain ⟨hs, hg⟩ := window_getD a b c F hF n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hF]
    refine ⟨by rw [Array.size_modify, hs], fun j ↦ ?_⟩
    rw [getD_modify, hs, hg]
    by_cases h1 : j = b + n ∧ j < a.size
    · obtain ⟨rfl, h2⟩ := h1
      simp [h2]
    · simp only [h1, ↓reduceIte]
      rw [if_congr (show b ≤ j ∧ j < b + n ∧ j < a.size ↔ b ≤ j ∧ j < b + (n + 1) ∧ j < a.size by
        constructor <;> intro h <;> omega) rfl rfl]

/-- **`C1`'s weights of the Spec prover**: `N` words, the form's weights `B` and the slot weights `W` added. -/
def SlotsAdded (N : ℕ) (arr B : Array E) (W : List E) : Prop :=
  arr.size = N ∧ ∀ j < N, arr.getD j 0 = B.getD j 0 + W.getD j 0

namespace SlotsAdded

variable {N : ℕ} {arr B : Array E} {W : List E}

/-- `C1`'s weights hold the form's weights and the slot weights if the slot weights are zero past its words. -/
theorem isTable (h : SlotsAdded N arr B W) {V : ℕ} {f : ℕ → E} (hB : IsTable V B f) (hBs : B.size = N)
    (hN : N ≤ 2 ^ V) (hW : ∀ j, N ≤ j → W.getD j 0 = 0) : IsTable V arr fun j ↦ f j + W.getD j 0 := by
  refine ⟨h.1 ▸ hN, fun j hj ↦ ?_⟩
  show tableOf arr j = f j + W.getD j 0
  rw [← hB.2 j hj, tableOf, tableOf]
  have := h.1
  by_cases hjN : j < N
  · exact h.2 j hjN
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega), hW j (by omega)]
    simp

/-- **A row round** folds `C1`'s weights, the form's weights and the slot weights. -/
theorem bind (h : SlotsAdded (2 * N) arr B W) (hW : W = [] ∨ 2 * N ≤ W.length) (y : E) :
    SlotsAdded N (Prover.fold arr y) (Prover.fold B y) (Pi1.Proof.fold W y) := by
  refine ⟨by simp only [Prover.fold, Array.size_ofFn, h.1]; omega, fun j hj ↦ ?_⟩
  have hWj : (Pi1.Proof.fold W y).getD j 0 = foldT (fun σ ↦ W.getD σ 0) y j := by
    rcases hW with rfl | hW
    · simp [foldT, Pi1.Proof.fold]
    · exact Pi1.Proof.fold_getD W y (by omega)
  rw [fold_getD, fold_getD, hWj]
  simp only [foldT, tableOf]
  rw [h.2 _ (by omega), h.2 _ (by omega)]
  ring

/-- **A cover** adds the raw weight at `p` at the first cover and the cover's weights `c` on the window at `a`. -/
theorem cover (h : SlotsAdded N arr B W) {W' : List E} (first : Prop) [Decidable first] (p : ℕ) (w : E) (a : ℕ)
    (c : ℕ → E) (F : Array E → ℕ → Array E) (hF : ∀ w σ, F w σ = w.modify (a + σ) (· + c σ))
    (hW' : ∀ j < N, W'.getD j 0 =
      W.getD j 0 + (if first ∧ j = p then w else 0) + if a ≤ j ∧ j < a + 5 then c (j - a) else 0) :
    SlotsAdded N ((List.range 5).foldl F (if first then arr.modify p (· + w) else arr)) B W' := by
  have hp : (if first then arr.modify p (· + w) else arr).size = N ∧ ∀ j < N,
      (if first then arr.modify p (· + w) else arr).getD j 0 = arr.getD j 0 + if first ∧ j = p then w else 0 := by
    split_ifs with hf
    · refine ⟨by rw [Array.size_modify, h.1], fun j hj ↦ ?_⟩
      rw [getD_modify, h.1]
      by_cases hjp : j = p
      · subst hjp
        simp [hj, hf, add_comm]
      · simp [hjp]
    · exact ⟨h.1, fun j _ ↦ by simp [hf]⟩
  obtain ⟨hs, hg⟩ := window_getD _ a c F hF 5
  refine ⟨hs.trans hp.1, fun j hj ↦ ?_⟩
  rw [hg, hp.2 j hj, hp.1, hW' j hj, h.2 j hj]
  simp only [hj, and_true]
  ring

end SlotsAdded

/-- **The verifier's cover step** on the slot weights: the raw weight at the first cover and the cover's weights on
the table's window. -/
theorem coverStep_getD (R : JointSum) (t : Table) {m : ℕ} (r even : List E) (ξ : E) {st : E × List E}
    (hW : st.2 = [] ∨ st.2.length = 2 ^ (R.vars - m)) (hb : st.2 = [] → R.packs.bWords >>> m < 2 ^ (R.vars - m))
    {j : ℕ} (hj : j < 2 ^ (R.vars - m)) :
    (R.coverStep t m r even ξ st).2.getD j 0 = st.2.getD j 0 +
      (if st.2 = [] ∧ j = R.packs.bWords >>> m then rawTerminal R.packs R.u R.v R.f r else 0) +
      if t.start >>> m ≤ j ∧ j < t.start >>> m + 5 then
        (cover (terminal t R.u R.v R.f r).linear (terminal t R.u R.v R.f r).product even ξ).1 (j - t.start >>> m)
      else 0 := by
  have hslots : ∀ j, (R.startSlots m r st.2).getD j 0 = st.2.getD j 0 +
      if st.2 = [] ∧ j = R.packs.bWords >>> m then rawTerminal R.packs R.u R.v R.f r else 0 := fun j ↦ by
    unfold JointSum.startSlots
    by_cases he : st.2 = []
    · have := hb he
      by_cases hjp : j = R.packs.bWords >>> m
      · subst hjp
        simp [he, List.getD_eq_getElem?_getD, this]
      · simp [he, hjp, List.getD_eq_getElem?_getD, List.getElem?_replicate, Ne.symm hjp]
        split_ifs <;> rfl
    · simp [he]
  have hlen : (R.startSlots m r st.2).length = 2 ^ (R.vars - m) := by
    unfold JointSum.startSlots
    rcases hW with h | h <;> split_ifs <;> simp_all
  simp only [JointSum.coverStep]
  rw [getD_map_range]
  simp only [hlen ▸ hj, ↓reduceIte]
  by_cases hwin : t.start >>> m ≤ j ∧ j < t.start >>> m + 5
  · simp only [hwin, and_self, ↓reduceIte]
    rw [cover_add (fun σ ↦ (R.startSlots m r st.2).getD (t.start >>> m + σ) 0) (terminal t R.u R.v R.f r).linear,
      hslots, Nat.add_sub_cancel' hwin.1]
  · simp only [hwin, ↓reduceIte]
    rw [hslots, add_zero]

/-! ## The tables' joint sums -/

theorem find?_zip_map (K : Table → Prover.Joint) (k : ℕ) (p : Table × Prover.Joint → Bool)
    (hp : ∀ t J, p (t, J) = (t.rowVars == k)) :
    ∀ l : List Table, (l.zip (l.map K)).find? p = (l.find? (·.rowVars == k)).map fun t ↦ (t, K t)
  | [] => rfl
  | t :: l => by
    rw [List.map_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons, hp, find?_zip_map K k p hp l]
    cases t.rowVars == k <;> rfl

/-- **A table's columns at its full point** are the extensions of its words there, the cover's message. -/
theorem chi_value (R : JointSum) (hR : R.Fits) {t : Table} (ht : t ∈ R.packs.tables) {r : List E}
    (hr : r.length = t.rowVars) {LN COL : ℕ → Array E} (TR : List (Array E × Array E × Array E))
    (hS : ∀ σ < 5, IsTable t.rowVars (COL σ) (slotWord t R.trace σ)) {k : ℕ} (hk : k < 5) :
    (((r.foldl Prover.Joint.bind ⟨(List.range 5).map (fun k ↦ (LN k, COL k)), TR⟩).pairs.getD k default).2).getD 0 0 =
      foldAll R.word r (t.start >>> r.length + k) := by
  have h0 := ((hS k hk).foldl r (V := 0) (by omega)).2 0 (by norm_num)
  rw [foldl_bind]
  simp only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  show tableOf _ 0 = _
  rw [h0, foldAll_zero, foldAll_eq_rowValue]
  have hstart := (mem_tables hR.packs ht).2.2.1
  rw [hr]
  set a := t.start >>> t.rowVars
  refine congrArg (rowValue · r) (funext fun row ↦ ?_)
  rw [slotWord, JointSum.word, hstart]
  ring_nf

/-! ## The loop's state -/

theorem map_zip_map {α β γ : Type} (f : α → β) (g : α × β → γ) :
    ∀ l : List α, (l.zip (l.map f)).map g = l.map fun a ↦ g (a, f a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.map_cons, map_zip_map f g l]

theorem foldAll_add (f g : ℕ → E) : ∀ s : List E, foldAll (fun j ↦ f j + g j) s = fun j ↦ foldAll f s j + foldAll g s j
  | [] => rfl
  | y :: s => by
    have h : foldT (fun j ↦ f j + g j) y = fun j ↦ foldT f y j + foldT g y j := funext fun j ↦ by
      simp only [foldT]
      ring
    show foldAll (foldT (fun j ↦ f j + g j) y) s = fun j ↦ foldAll (foldT f y) s j + foldAll (foldT g y) s j
    rw [h]
    exact foldAll_add _ _ s

theorem foldl_foldT_zero : ∀ s : List E, s.foldl foldT (fun _ ↦ (0 : E)) = fun _ ↦ 0
  | [] => rfl
  | y :: s => by
    rw [List.foldl_cons, show foldT (fun _ ↦ (0 : E)) y = fun _ ↦ 0 from funext fun _ ↦ by simp [foldT]]
    exact foldl_foldT_zero s

theorem mapIdx_range_three (P : ℕ → Array E × Array E) (h : Array E → Array E)
    (G : ℕ → Array E × Array E → Array E × Array E) (hG : ∀ g w W, G g (w, W) = if g = c1 then (h w, W) else (w, W)) :
    ((List.range 3).map P).mapIdx G = (List.range 3).map fun g ↦ if g = c1 then (h (P g).1, (P g).2) else P g := by
  simp [List.range_succ, hG, c1]

/-- **The true round polynomial** is the live tables' polynomials, the slot weights' or the raw lanes', and the other
part's. -/
theorem roundPoly_eq (R : JointSum) {r W : List E} (hW : r.length < cut R.packs → W = []) :
    R.roundPoly r W = (R.packs.tables.map fun t ↦ if r.length < t.rowVars then (R.table t).H r else 0).sum +
      (pairPoly (fun σ ↦ W.getD σ 0) (foldAll R.word r) (2 ^ (R.vars - r.length - 1)) +
        (if r.length < cut R.packs then [R.raw.H r] else []).sum + R.extra.H r) := by
  rw [JointSum.roundPoly]
  split_ifs with h
  · simp [hW h, pairPoly, ProdSum.lin, add_assoc]
  · simp [slots_H, add_assoc]
    rfl

section State

variable (R : JointSum) (FW WD : ℕ → Array E) (chi : Table → Prover.Joint) (raw : Array E × Array E) (n0 : ℕ)

/-- **The Spec prover's state in the rows** after `i` row rounds and their covers, at the challenges `x` and the
messages `sent`: the row point, each table's joint sum folded at its rows, and the stacks' pairs with the verifier's
slot weights added to `C1`'s weights. Before the first cover the raw lanes' pair follows. -/
structure RowsState (x : List E) (sent : ℕ → List E) (t0 : E) (i : ℕ) (J : Prover.Joint) (chis : List Prover.Joint)
    (r : List E) : Prop where
  point : r = rowPoint R.packs x i
  chis : chis = R.packs.tables.map fun t ↦ (r.take t.rowVars).foldl Prover.Joint.bind (chi t)
  pairs : ∃ arr, J = ⟨(List.range 3).map (fun g ↦ (if g = c1 then arr else r.foldl Prover.fold (FW g),
      r.foldl Prover.fold (WD g))) ++
      (if i < cut R.packs then [(r.foldl Prover.fold raw.1, r.foldl Prover.fold raw.2)] else []), []⟩ ∧
    SlotsAdded (2 ^ (n0 - i)) arr (r.foldl Prover.fold (FW c1)) (R.rowState x sent t0 i).2

/-- **The Spec prover's arrays hold the joint sum's tables**: the form's weights and the words of the three stacks,
`C1`'s weights on `2^n0` words in the joint sum's variables, the raw lanes' pair and each table's joint sum. -/
structure Holds : Prop where
  fits : R.Fits
  n : R.extra.n = 3
  coef : ∀ g, R.extra.coef g = 1
  form : ∀ g < 3, IsTable R.vars (FW g) (R.extra.A g)
  words : ∀ g < 3, IsTable R.vars (WD g) (R.extra.B g)
  word : R.extra.B c1 = R.word
  size : (FW c1).size = 2 ^ n0
  low : R.packs.rowVars + 3 ≤ n0
  high : n0 ≤ R.vars
  rawWeight : IsTable (cut R.packs) raw.1 (rawWeight R.packs R.u R.v R.f)
  rawWord : IsTable (cut R.packs) raw.2 (rawWord R.packs R.trace)
  chi : ∀ t ∈ R.packs.tables, ∃ LN PR COL : ℕ → Array E,
    chi t = ⟨(List.range 5).map (fun k ↦ (LN k, COL k)),
      (List.range 5).map fun k ↦ (PR k, COL ((k + 1) % 5), COL ((k + 2) % 5))⟩ ∧
    (∀ k < 5, IsTable t.rowVars (LN k) fun row ↦ R.f.getD 0 0 * linearWeight t R.u R.v k row) ∧
    (∀ k < 5, IsTable t.rowVars (PR k) (productWeight t R.u R.v R.f k)) ∧
    ∀ σ < 5, IsTable t.rowVars (COL σ) (slotWord t R.trace σ)

variable {R FW WD chi raw n0} {x : List E} {sent : ℕ → List E} {t0 : E} {i : ℕ} {J : Prover.Joint}
  {chis : List Prover.Joint} {r : List E}

/-- **A row round of the Spec prover**: the point, the tables' joint sums and the stacks' pairs after `y`, before a
cover. -/
theorem RowsState.bind (h : RowsState R FW WD chi raw n0 x sent t0 i J chis r) (hR : R.Fits)
    (hn0 : R.packs.rowVars < n0) (hn0V : n0 ≤ R.vars) (hi : i < R.packs.rowVars) (hx : x.length = R.packs.rowAt i)
    (y : E) (L : List Table) (hL : L = R.packs.tables) (G : Table × Prover.Joint → Prover.Joint)
    (hG : ∀ t K, G (t, K) = if (r ++ [y]).length ≤ t.rowVars then K.bind y else K) :
    r ++ [y] = rowPoint R.packs (x ++ [y]) (i + 1) ∧
      (L.zip chis).map G =
        R.packs.tables.map (fun t ↦ ((r ++ [y]).take t.rowVars).foldl Prover.Joint.bind (chi t)) ∧
      ∃ arr, J.bind y = ⟨(List.range 3).map (fun g ↦ (if g = c1 then arr else (r ++ [y]).foldl Prover.fold (FW g),
          (r ++ [y]).foldl Prover.fold (WD g))) ++
          (if i < cut R.packs then [((r ++ [y]).foldl Prover.fold raw.1, (r ++ [y]).foldl Prover.fold raw.2)]
          else []), []⟩ ∧
        SlotsAdded (2 ^ (n0 - (i + 1))) arr ((r ++ [y]).foldl Prover.fold (FW c1))
          (Pi1.Proof.fold (R.rowState x sent t0 i).2 y) := by
  subst hL
  have hrl : r.length = i := by rw [h.point, rowPoint_length]
  refine ⟨?_, ?_, ?_⟩
  · rw [rowPoint_succ, rowPoint_append _ hR.packs hx.symm.le, ← hx, getD_append_self, h.point]
  · rw [h.chis, map_zip_map]
    refine List.map_congr_left fun t _ ↦ ?_
    rw [hG]
    split_ifs with hl
    · rw [List.length_append, List.length_singleton] at hl
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega), List.foldl_append]
      rfl
    · rw [List.take_append_of_le_length (by simp at hl; omega)]
  · obtain ⟨arr, hJ, hA⟩ := h.pairs
    have hp : 2 ^ (n0 - i) = 2 * 2 ^ (n0 - (i + 1)) := by rw [← pow_succ']; congr 1; omega
    refine ⟨Prover.fold arr y, ?_, ?_⟩
    · rw [hJ]
      simp only [Prover.Joint.bind, List.map_append, List.map_map, List.map_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      congr 2
      split_ifs <;> rfl
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine (hp ▸ hA).bind ?_ y
      obtain ⟨h0, h1⟩ := JointSum.rowState_slots R x sent t0 hR i hi.le
      by_cases hc : i < cut R.packs
      · exact Or.inl (h0 hc)
      · refine Or.inr ?_
        rw [h1 (by omega), ← hp]
        exact Nat.pow_le_pow_right two_pos (by omega)

theorem foldl_fold_size : ∀ (r : List E) {a : Array E} {n : ℕ}, a.size = 2 ^ n → r.length ≤ n →
    (r.foldl Prover.fold a).size = 2 ^ (n - r.length)
  | [], _, _, h, _ => h
  | y :: r, a, n, h, hr => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hr; omega⟩
    have hs : (Prover.fold a y).size = 2 ^ m := by simp only [Prover.fold, Array.size_ofFn, h, pow_succ]; omega
    rw [List.foldl_cons, foldl_fold_size r hs (by simp at hr; omega), List.length_cons]
    congr 1
    omega

variable (H : Holds R FW WD chi raw n0)
include H

theorem Holds.tableMessage {t : Table} (ht : t ∈ R.packs.tables) {r : List E} (hr : r.length < t.rowVars) :
    (r.foldl Prover.Joint.bind (chi t)).message =
      (((R.table t).H r).coeff 0, ((R.table t).H r).coeff 2, ((R.table t).H r).coeff 3) := by
  obtain ⟨LN, PR, COL, hc, hL, hP, hS⟩ := H.chi t ht
  rw [hc]
  exact Honest.tableMessage R hr hL hP hS

theorem Holds.value {t : Table} (ht : t ∈ R.packs.tables) {r : List E} (hr : r.length = t.rowVars) {k : ℕ}
    (hk : k < 5) : (((r.foldl Prover.Joint.bind (chi t)).pairs.getD k default).2).getD 0 0 =
      foldAll R.word r (t.start >>> r.length + k) := by
  obtain ⟨LN, PR, COL, hc, -, -, hS⟩ := H.chi t ht
  rw [hc]
  exact chi_value R H.fits ht hr _ hS hk

theorem Holds.rawValue {r : List E} (hr : r.length = cut R.packs) :
    (r.foldl Prover.fold raw.1).getD 0 0 = rawTerminal R.packs R.u R.v R.f r := by
  have h0 := (H.rawWeight.foldl r (V := 0) (by omega)).2 0 (by norm_num)
  rw [tableOf] at h0
  rw [h0, foldAll_zero, (terminalEq R.packs R.u R.v R.f r).2 (hr ▸ (bWords_fits H.fits.packs).2.2)]

/-- **The stacks' pairs of the Spec prover** hold the form's weights, with the slot weights on `C1`, and the words. -/
theorem RowsState.isTable (h : RowsState R FW WD chi raw n0 x sent t0 i J chis r) (hi : i ≤ R.packs.rowVars) :
    ∃ arr, J = ⟨(List.range 3).map (fun g ↦ (if g = c1 then arr else r.foldl Prover.fold (FW g),
      r.foldl Prover.fold (WD g))) ++
      (if i < cut R.packs then [(r.foldl Prover.fold raw.1, r.foldl Prover.fold raw.2)] else []), []⟩ ∧
    ∀ g < 3, IsTable (R.vars - r.length) (if g = c1 then arr else r.foldl Prover.fold (FW g))
      fun j ↦ foldAll (R.extra.A g) r j + if g = 0 then (R.rowState x sent t0 i).2.getD j 0 else 0 := by
  have hR := H.fits
  have hrl : r.length = i := by rw [h.point, rowPoint_length]
  obtain ⟨arr, hJ, hA⟩ := h.pairs
  have hV : R.packs.rowVars < R.vars := by have := hR.vars; omega
  have hsz : (r.foldl Prover.fold (FW c1)).size = 2 ^ (n0 - i) :=
    hrl ▸ foldl_fold_size r H.size (by have := H.low; omega)
  have hpow : 2 ^ (n0 - i) ≤ 2 ^ (R.vars - r.length) := Nat.pow_le_pow_right two_pos (by have := H.high; omega)
  refine ⟨arr, hJ, fun g hg ↦ ?_⟩
  by_cases g0 : g = c1
  · subst g0
    simpa [c1] using hA.isTable ((H.form c1 hg).foldl r (V := R.vars - r.length) (by omega)) hsz (hrl ▸ hpow)
      fun j hj ↦ rowState_high R x sent t0 hR i hi j (le_trans (Nat.pow_le_pow_right two_pos (by
        have := H.low; omega)) hj)
  · simpa [g0, show g ≠ 0 from g0] using (H.form g hg).foldl r (V := R.vars - r.length) (by omega)

/-- **The Spec prover's message in a row round** is the true round polynomial's at the verifier's slot weights. -/
theorem RowsState.message (h : RowsState R FW WD chi raw n0 x sent t0 i J chis r) (hi : i < R.packs.rowVars)
    (L : List Table) (hL : L = R.packs.tables) (F : E × E × E → Table × Prover.Joint → E × E × E)
    (hF : ∀ m t J, F m (t, J) = (m.1 + J.message.1, m.2.1 + J.message.2.1, m.2.2 + J.message.2.2))
    (p : Table × Prover.Joint → Bool) (hp : ∀ t J, p (t, J) = decide (r.length < t.rowVars)) :
    let Q := R.roundPoly r (R.rowState x sent t0 i).2
    ((L.zip chis).filter p).foldl F J.message = (Q.coeff 0, Q.coeff 2, Q.coeff 3) := by
  intro Q
  subst hL
  have hR := H.fits
  have hrl : r.length = i := by rw [h.point, rowPoint_length]
  set W := (R.rowState x sent t0 i).2
  obtain ⟨h0, -⟩ := JointSum.rowState_slots R x sent t0 hR i hi.le
  obtain ⟨arr, hJ, hA⟩ := h.isTable H hi.le
  have hJm := stacksMessage H.n H.coef (q := r) (by rw [hR.extra, hrl]; have := hR.vars; omega)
    (a := fun g ↦ if g = c1 then arr else r.foldl Prover.fold (FW g)) (b := fun g ↦ r.foldl Prover.fold (WD g))
    (Wf := fun j ↦ W.getD j 0) (fun g hg ↦ by rw [hR.extra]; exact hA g hg)
    (fun g hg ↦ (H.words g hg).foldl r (by rw [hR.extra, hrl]; have := hR.vars; omega))
    (extra := if i < cut R.packs then [(r.foldl Prover.fold raw.1, r.foldl Prover.fold raw.2)] else [])
    (qe := if i < cut R.packs then [R.raw.H r] else []) ?_
  · rw [h.chis, foldl_live (fun t ↦ (R.table t).H r) _ r.length F hF p hp _ _ fun t ht hlt ↦ by
      rw [List.take_of_length_le hlt.le]; exact H.tableMessage ht hlt, hJ, hJm]
    have hQ : Q = _ := roundPoly_eq R (W := W) (fun hc ↦ h0 (hrl ▸ hc))
    rw [hQ, show R.extra.B 0 = R.word from H.word, hrl, hR.extra]
    simp only [coeff_add, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · split_ifs with hc
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      rw [raw_H]
      exact pairFits r (by omega) H.rawWeight H.rawWord
    · exact List.Forall₂.nil

/-- **A cover of the Spec prover** adds the raw weight at the first cover and the cover's weights to `C1`'s weights,
where the verifier's cover step adds them to its slot weights. -/
theorem cover_slots (hi : i < R.packs.rowVars) (hx : x.length = R.packs.rowAt i) (hr : r = rowPoint R.packs x i)
    {t : Table} (hf : R.packs.tables.find? (·.rowVars == i + 1) = some t) {sent' : ℕ → List E}
    (hsent : ∀ c < R.packs.rowAt i, sent' c = sent c) (y ξ : E) {arr : Array E}
    (hA : SlotsAdded (2 ^ (n0 - (i + 1))) arr ((r ++ [y]).foldl Prover.fold (FW c1))
      (Pi1.Proof.fold (R.rowState x sent t0 i).2 y))
    (first : Prop) [Decidable first] (hfirst : first ↔ i + 1 = cut R.packs) (F : Array E → ℕ → Array E)
    (hF : ∀ w σ, F w σ = w.modify (t.start >>> (i + 1) + σ) (· + (cover (terminal t R.u R.v R.f (r ++ [y])).linear
      (terminal t R.u R.v R.f (r ++ [y])).product (sent' (R.packs.rowAt i + 1)) ξ).1 σ)) :
    SlotsAdded (2 ^ (n0 - (i + 1))) ((List.range 5).foldl F (if first then
        arr.modify (R.packs.bWords >>> (i + 1)) (· + rawTerminal R.packs R.u R.v R.f (r ++ [y])) else arr))
      ((r ++ [y]).foldl Prover.fold (FW c1)) (R.rowState (x ++ [y, ξ]) sent' t0 (i + 1)).2 := by
  have hR := H.fits
  have ht := List.mem_of_find?_eq_some hf
  have htr : t.rowVars = i + 1 := by simpa using List.find?_some hf
  have hcut := (mem_tables hR.packs ht).1
  have hV := hR.vars
  obtain ⟨h0, h1⟩ := JointSum.rowState_slots R x sent t0 hR i hi.le
  have hx' : ∀ c < R.packs.rowAt i, (x ++ [y, ξ]).getD c 0 = x.getD c 0 := fun c hc ↦
    List.getD_append _ _ _ _ (by omega)
  have hpt : rowPoint R.packs (x ++ [y, ξ]) (i + 1) = r ++ [y] := by
    rw [rowPoint_succ, hr]
    congr 1
    · exact List.map_congr_left fun k hk ↦ hx' _ (rowAt_lt hR.packs (by simpa using hk))
    · simp [List.getD_eq_getElem?_getD, hx]
  have hfold : Pi1.Proof.fold (R.rowState x sent t0 i).2 y = [] ↔ i + 1 = cut R.packs := by
    constructor
    · intro he
      by_contra hc
      have hl := h1 (by omega)
      rw [← List.length_eq_zero_iff, fold_length, hl, show R.vars - i = R.vars - i - 1 + 1 by omega, pow_succ,
        Nat.mul_div_cancel _ two_pos] at he
      exact (Nat.two_pow_pos _).ne' he
    · intro hc
      rw [h0 (by omega)]
      rfl
  refine hA.cover first _ _ _ _ F hF fun j hj ↦ ?_
  have hj' : j < 2 ^ (R.vars - (i + 1)) :=
    lt_of_lt_of_le hj (Nat.pow_le_pow_right two_pos (by have := H.high; omega))
  rw [JointSum.rowState_succ, JointSum.rowStep_eq, hf]
  dsimp only
  rw [point_take _ _ (by omega), hpt, R.rowState_congr x sent t0 hR i hi.le hx' hsent,
    show (x ++ [y, ξ]).getD (R.packs.rowAt i) 0 = y by simp [List.getD_eq_getElem?_getD, hx],
    show (x ++ [y, ξ]).getD (R.packs.rowAt i + 1) 0 = ξ by simp [List.getD_eq_getElem?_getD, hx]]
  rw [coverStep_getD R t _ _ ξ ?_ ?_ hj']
  · simp only [JointSum.roundStep, hfold, hfirst]
  · show Pi1.Proof.fold (R.rowState x sent t0 i).2 y = [] ∨
      (Pi1.Proof.fold (R.rowState x sent t0 i).2 y).length = 2 ^ (R.vars - (i + 1))
    by_cases hc : i < cut R.packs
    · exact Or.inl (by rw [h0 hc]; rfl)
    · exact Or.inr (JointSum.fold_length_pow (by rw [h1 (by omega)]; congr 1; omega) _)
  · intro he
    have hc := hfold.mp he
    show R.packs.bWords >>> (i + 1) < 2 ^ (R.vars - (i + 1))
    have hb := (bWords_fits hR.packs).2.1
    rw [← hc] at hb
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right two_pos (by omega))

variable (H : Holds R FW WD chi raw n0)
include H

/-- **A row round after which no table ends** keeps the Spec prover's state. -/
theorem RowsState.next (h : RowsState R FW WD chi raw n0 x sent t0 i J chis r) (hi : i < R.packs.rowVars)
    (hx : x.length = R.packs.rowAt i) (hf : R.packs.tables.find? (·.rowVars == i + 1) = none)
    {sent' : ℕ → List E} (hsent : ∀ c < R.packs.rowAt i, sent' c = sent c) (y : E) :
    RowsState R FW WD chi raw n0 (x ++ [y]) sent' t0 (i + 1) (J.bind y)
      (R.packs.tables.map fun t ↦ ((r ++ [y]).take t.rowVars).foldl Prover.Joint.bind (chi t)) (r ++ [y]) := by
  have hR := H.fits
  obtain ⟨hpt, -, arr, hJ, hA⟩ := h.bind hR (by have := H.low; omega) H.high hi hx y _ rfl
    (fun p ↦ if (r ++ [y]).length ≤ p.1.rowVars then p.2.bind y else p.2) fun _ _ ↦ rfl
  have hcut : cut R.packs ≠ i + 1 := fun hc ↦ by
    obtain ⟨t, ht, htc⟩ := exists_cut hR.packs
    simpa [htc, hc] using List.find?_eq_none.mp hf t ht
  have hW : (R.rowState (x ++ [y]) sent' t0 (i + 1)).2 = Pi1.Proof.fold (R.rowState x sent t0 i).2 y := by
    rw [JointSum.rowState_succ, JointSum.rowStep_eq, hf]
    dsimp only
    rw [R.rowState_congr x sent t0 hR i hi.le (fun c hc ↦ List.getD_append _ _ _ _ (by omega)) hsent,
      show (x ++ [y]).getD (R.packs.rowAt i) 0 = y by simp [List.getD_eq_getElem?_getD, hx]]
    rfl
  refine ⟨hpt, rfl, arr, ?_, hW ▸ hA⟩
  rw [hJ]
  simp only [show i + 1 < cut R.packs ↔ i < cut R.packs by omega]

/-- **A row round and the cover of the table that ends** keep the Spec prover's state. -/
theorem RowsState.coverNext (h : RowsState R FW WD chi raw n0 x sent t0 i J chis r) (hi : i < R.packs.rowVars)
    (hx : x.length = R.packs.rowAt i) {t : Table} (hf : R.packs.tables.find? (·.rowVars == i + 1) = some t)
    {sent' : ℕ → List E} (hsent : ∀ c < R.packs.rowAt i, sent' c = sent c) (y ξ : E)
    (Pr : List (Array E × Array E) × E) (hPr : Pr = if i + 1 = cut R.packs then
      ((J.bind y).pairs.take 3, (((J.bind y).pairs.getD 3 default).1).getD 0 0) else ((J.bind y).pairs, 0))
    (even : List E) (heven : sent' (R.packs.rowAt i + 1) = even) (lams : List E) (hl : R.lams = lams)
    (F : Array E → ℕ → Array E) (hF : ∀ w σ, F w σ = w.modify (t.start >>> (i + 1) + σ) (· + (cover
      (terminal t R.u R.v (factors lams) (r ++ [y])).linear (terminal t R.u R.v (factors lams) (r ++ [y])).product
        even ξ).1 σ))
    (G' : ℕ → Array E × Array E → Array E × Array E)
    (hG' : ∀ g w W, G' g (w, W) = if g = c1 then ((List.range 5).foldl F (if i + 1 = cut R.packs then
      w.modify (R.packs.bWords >>> (i + 1)) (· + Pr.2) else w), W) else (w, W)) :
    RowsState R FW WD chi raw n0 (x ++ [y, ξ]) sent' t0 (i + 1) ⟨Pr.1.mapIdx G', []⟩
      (R.packs.tables.map fun t ↦ ((r ++ [y]).take t.rowVars).foldl Prover.Joint.bind (chi t)) (r ++ [y]) := by
  have hR := H.fits
  have ht := List.mem_of_find?_eq_some hf
  have htr : t.rowVars = i + 1 := by simpa using List.find?_some hf
  have hcut := (mem_tables hR.packs ht).1
  rw [htr] at hcut
  obtain ⟨hpt, -, arr, hJ, hA⟩ := h.bind hR (by have := H.low; omega) H.high hi hx y _ rfl
    (fun p ↦ if (r ++ [y]).length ≤ p.1.rowVars then p.2.bind y else p.2) fun _ _ ↦ rfl
  have hrl : (r ++ [y]).length = i + 1 := by rw [hpt, rowPoint_length]
  have hpt' : rowPoint R.packs (x ++ [y, ξ]) (i + 1) = r ++ [y] := by
    rw [rowPoint_succ, h.point]
    congr 1
    · exact List.map_congr_left fun k hk ↦ List.getD_append _ _ _ _
        (by have := rowAt_lt hR.packs (show k < i by simpa using hk); omega)
    · simp [List.getD_eq_getElem?_getD, hx]
  have hP1 : Pr.1 = (List.range 3).map fun g ↦ (if g = c1 then arr else (r ++ [y]).foldl Prover.fold (FW g),
      (r ++ [y]).foldl Prover.fold (WD g)) := by
    rw [hPr, hJ]
    split_ifs with hc hc' <;> first | exact List.take_left' (by simp) | omega | simp only [List.append_nil]
  have hP2 : i + 1 = cut R.packs → Pr.2 = rawTerminal R.packs R.u R.v R.f (r ++ [y]) := fun hc ↦ by
    rw [hPr, hJ]
    simp only [hc, show i < cut R.packs by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by simp : (List.map _ (List.range 3)).length ≤ 3)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact H.rawValue (by rw [hrl]; exact hc)
  refine ⟨hpt'.symm, rfl, (List.range 5).foldl F (if i + 1 = cut R.packs then
    arr.modify (R.packs.bWords >>> (i + 1)) (· + rawTerminal R.packs R.u R.v R.f (r ++ [y])) else arr), ?_,
    cover_slots H hi hx h.point hf hsent y ξ hA (i + 1 = cut R.packs) Iff.rfl F fun w σ ↦ by rw [hF, heven, ← hl]⟩
  rw [hP1, mapIdx_range_three _ _ G' hG']
  simp only [show ¬i + 1 < cut R.packs by omega, ↓reduceIte, List.append_nil]
  congr 1
  refine List.map_congr_left fun g _ ↦ ?_
  by_cases g0 : g = c1
  · by_cases hc : i + 1 = cut R.packs
    · simp only [g0, hc, hP2 hc, ↓reduceIte]
    · simp only [g0, hc, ↓reduceIte]
  · simp [g0]

end State

end Pi1.Proof.Honest

end
