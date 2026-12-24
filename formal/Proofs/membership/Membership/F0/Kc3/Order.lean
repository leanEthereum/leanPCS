-- Ported from b928045d:formal/legacy/Kc3Circuit/Kc3Circuit/Honest.lean (the order of the rows): leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc3.Sound
public import Membership.F0.Kc3.Folds

@[expose] public section

/-!
# The order of the rows

`closedRow_order`: an input row reads itself; every other row of `membershipT 22` reads rows from `11` on, before it
unless it is an anchor.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc3Closed

open Spec.Membership Kc3Bridge Kc3Wiring Kc3Words LeanVM.Parameters Kc3Fold

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT

/-! ## The order of the rows -/

/-- Row `r` of the deployed circuit reads row `r'`. -/
def Reads (r r' : ℕ) : Prop :=
  ((membershipT 22).rows.getD r idle).x = .row r' ∨ ((membershipT 22).rows.getD r idle).y = .row r' ∨
    ((membershipT 22).rows.getD r idle).c = .row r'

/-- What a row may read for the honest computation's order: a row from `11` on, before it unless it is an
anchor. -/
def OkSrc (r : ℕ) (s : Src) : Prop := ∀ r', s = .row r' → 11 ≤ r' ∧ (r < 11 ∨ r' < r)

theorem okSrc_const {r : ℕ} {s : Src} (h : s = .zero ∨ s = .one ∨ s = .three ∨ s = .free) : OkSrc r s := by
  intro r' hr; rcases h with rfl | rfl | rfl | rfl <;> cases hr

theorem okSrc_cases {r : ℕ} {s : Src} (h : s = .zero ∨ s = .one ∨ ∃ r', s = .row r' ∧ 11 ≤ r' ∧ r' < r) :
    OkSrc r s := by
  rcases h with rfl | rfl | ⟨r', rfl, h1, h2⟩
  · exact okSrc_const (Or.inl rfl)
  · exact okSrc_const (Or.inr (Or.inl rfl))
  · intro r'' e; injection e with e; subst e; exact ⟨h1, Or.inr h2⟩

theorem pw_ok (J j : ℕ) (hJ : J < 8) (hj : j < 64) :
    ∀ r', (pw.getD J []).getD j .zero = .row r' → 11 ≤ r' ∧ r' < qr.2.rows.size := by
  intro r' e
  rw [pw_getD J j hJ hj] at e
  have h := wire_cases _ (wire_index_lt J j hj)
  split at e
  · rcases h _ (List.mem_cons_self ..) with h | h | ⟨r'', h, h1, h2⟩
    · rw [h] at e; cases e
    · rw [h] at e; cases e
    · rw [h] at e; injection e with e; subst e; exact ⟨h1, h2⟩
  · rcases h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h | ⟨r'', h, h1, h2⟩
    · rw [h] at e; cases e
    · rw [h] at e; cases e
    · rw [h] at e; injection e with e; subst e; exact ⟨h1, h2⟩

/-- **The order of the rows**: an input row reads itself; every other row reads rows from `11` on, before it
unless it is an anchor. -/
theorem closedRow_order (r : ℕ) :
    (11 ≤ r ∧ r < qr.2.rows.size ∧ r ∈ qr.2.inputs ∧ closedRow r = ⟨.row r, .row r, .row r⟩) ∨
      (OkSrc r (closedRow r).x ∧ OkSrc r (closedRow r).y ∧ OkSrc r (closedRow r).c) := by
  have h11 := S_ge
  have hsrc : ∀ k, k < 11 → OkSrc k (sources.getD k .zero) := by
    intro k hk r' hr
    refine ⟨?_, Or.inl hk⟩
    unfold sources at hr
    rw [List.getD_eq_getElem?_getD] at hr
    by_cases hk8 : k < 8
    · rw [List.getElem?_append_left (by simpa using hk8)] at hr
      simp only [List.getElem?_map, List.getElem?_range hk8, Option.map_some, Option.getD_some] at hr
      cases hr; omega
    · rw [List.getElem?_append_right (by simpa using hk8)] at hr
      simp only [List.length_map, List.length_range] at hr
      rcases h : k - 8 with _ | _ | _ | m <;> simp [h] at hr
  by_cases h1 : r < 11
  · right
    rw [closedRow_anchor h1]
    unfold anchorRow
    refine ⟨okSrc_const (Or.inl rfl), ?_, hsrc r h1⟩
    split
    · exact hsrc r h1
    · exact okSrc_const (Or.inl rfl)
  by_cases h2 : 2 ^ 22 - 16 ≤ r
  · right
    rw [closedRow_random h1 h2]
    unfold RandomShape.row
    split <;> exact ⟨okSrc_const (by simp), okSrc_const (by simp), okSrc_const (by simp)⟩
  by_cases h3 : r < qr.2.rows.size
  · rw [closedRow_built h1 h2 h3]
    rcases builder_row r (by omega) h3 with ⟨hin, hrow⟩ | ⟨-, hs⟩
    · exact Or.inl ⟨by omega, h3, hin, hrow⟩
    · exact Or.inr ⟨okSrc_cases (hs _ (List.mem_cons_self ..)),
        okSrc_cases (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
        okSrc_cases (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩
  · right
    rw [closedRow_pack h1 h2 h3]
    by_cases hp : r - qr.2.rows.size < 504
    · have hJ : (r - qr.2.rows.size) / 63 < pw.length := by rw [pw_len]; omega
      have he : r - qr.2.rows.size = 63 * ((r - qr.2.rows.size) / 63) + (r - qr.2.rows.size) % 63 := by omega
      rw [he, packAll_getD pw _ _ _ pw_length hJ (Nat.mod_lt _ (by decide))]
      refine ⟨okSrc_const (by simp), ?_, ?_⟩
      · intro r' e
        have := pw_ok _ _ (by rw [← pw_len]; exact hJ) (by omega) r' e
        exact ⟨this.1, Or.inr (by omega)⟩
      · split
        · intro r' e
          have := pw_ok _ _ (by rw [← pw_len]; exact hJ) (by omega) r' e
          exact ⟨this.1, Or.inr (by omega)⟩
        · intro r' e; injection e with e; subst e; exact ⟨by omega, Or.inr (by omega)⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_packAll_pw]; omega)]
      exact ⟨okSrc_const (by simp [idle]), okSrc_const (by simp [idle]), okSrc_const (by simp [idle])⟩

theorem no_reads {a b : ℕ} (ha : a < 2 ^ 22) (hab : (11 ≤ a ∧ a < b) ∨ b < 11) (hne : a ≠ b) : ¬ Reads a b := by
  unfold Reads
  rw [rows_getD a ha]
  rcases closedRow_order a with ⟨-, -, -, hrow⟩ | ⟨hx, hy, hc⟩
  · rw [hrow]
    rintro (e | e | e) <;> (injection e with e; exact hne e)
  · rintro (e | e | e)
    · have := hx b e; omega
    · have := hy b e; omega
    · have := hc b e; omega

theorem reads_self {a : ℕ} (ha : a < 2 ^ 22) (h : Reads a a) :
    11 ≤ a ∧ a < qr.2.rows.size ∧ a ∈ qr.2.inputs ∧ closedRow a = ⟨.row a, .row a, .row a⟩ := by
  unfold Reads at h
  rw [rows_getD a ha] at h
  rcases closedRow_order a with h' | ⟨hx, hy, hc⟩
  · exact h'
  · exfalso
    rcases h with e | e | e
    · have := hx a e; omega
    · have := hy a e; omega
    · have := hc a e; omega

/-- The loops' lists: no row reads one set after it. -/
theorem order_pairwise (lo n : ℕ) (hlo : 11 ≤ lo) (hn : lo + n ≤ 2 ^ 22) :
    (List.range' lo n ++ List.range 11).Pairwise (fun a b => a ≠ b ∧ ¬ Reads a b) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine (List.pairwise_lt_range' (s := lo) (n := n)).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_range'_1] at ha hb
    exact ⟨by omega, no_reads (by omega) (Or.inl ⟨by omega, hab⟩) (by omega)⟩
  · refine (List.pairwise_lt_range (n := 11)).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_range] at ha hb
    exact ⟨by omega, no_reads (by omega) (Or.inr hb) (by omega)⟩
  · intro a ha b hb
    simp only [List.mem_range'_1, List.mem_range] at ha hb
    exact ⟨by omega, no_reads (by omega) (Or.inr hb) (by omega)⟩

theorem inputs_lt (r : ℕ) (h : r ∈ qr.2.inputs) : 11 ≤ r ∧ r < qr.2.rows.size := by
  have := builder_facts.1.input_range r (by rw [bTr_inputs]; exact h)
  rw [bTr_size] at this
  exact this

end Membership.F0.Kc3Closed

end
