module

public import VerifierCircuit.Proof.Builder

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- A copy edge points from a cell to a smaller cell. -/
def Copies (p : Array Word) (w : Word → UInt64) : Prop :=
  ∀ i (hi : i < p.size), p[i] < i → w i = w p[i]

theorem root_le (p : Array Word) (i : Word) : root p i ≤ i := by
  rw [root]
  split
  next h => exact Nat.le_trans (root_le p _) (Nat.le_of_lt h)
  next => exact Nat.le_refl _
termination_by i

theorem root_terminal (p : Array Word) (i : Word) : ¬ p[root p i]! < root p i := by
  generalize hr : root p i = r
  rw [root] at hr
  split at hr
  next h => exact hr ▸ root_terminal p _
  next h => exact hr ▸ h
termination_by i

theorem copies_root {p : Array Word} {w : Word → UInt64} (hp : Copies p w)
    (i : Word) (hi : i < p.size) : w (root p i) = w i := by
  rw [root]
  split
  next h =>
    have he : p[i]! = p[i] := by simp [hi]
    have hi' : p[i] < i := he ▸ h
    rw [he]
    exact (copies_root hp p[i] (Nat.lt_trans hi' hi)).trans (hp i hi hi').symm
  next => rfl
termination_by i

private theorem link_iff (p : Array Word) (w : Word → UInt64) {lo hi : Word}
    (bound : hi < p.size) (le : lo ≤ hi) (stop : ¬ p[hi]! < hi) :
    Copies (p.set! hi lo) w ↔ Copies p w ∧ w hi = w lo := by
  have size : (p.set! hi lo).size = p.size := by simp
  have atHi : (p.set! hi lo)[hi]'(size ▸ bound) = lo := by simp [Array.set!]
  have away (i : Nat) (h : i < p.size) (ne : i ≠ hi) :
      (p.set! hi lo)[i]'(size ▸ h) = p[i] := by
    exact Array.getElem_setIfInBounds_ne h (Ne.symm ne)
  constructor
  · intro hp
    constructor
    · intro i h edge
      by_cases eq : i = hi
      · subst i
        exact False.elim (stop (by simpa [bound] using edge))
      · rw [← away i h eq] at edge ⊢
        exact hp i _ edge
    · rcases Nat.eq_or_lt_of_le le with eq | lt
      · rw [eq]
      · rw [← atHi] at lt ⊢
        exact hp hi _ lt
  · rintro ⟨hp,he⟩ i hm edge
    have h := size ▸ hm
    by_cases eq : i = hi
    · subst i
      rwa [atHi]
    · rw [away i h eq] at edge ⊢
      exact hp i h edge

theorem join_iff {s t : Builder} {x y : Word} (w : Word → UInt64)
    (hx : x < s.parent.size) (hy : y < s.parent.size) (h : (join x y).run s = some ((),t)) :
    Copies t.parent w ↔ Copies s.parent w ∧ w x = w y := by
  change some _ = some _ at h
  cases h
  let a := root s.parent x
  let b := root s.parent y
  change Copies (s.parent.set! (max a b) (min a b)) w ↔ _
  have ha := Nat.lt_of_le_of_lt (root_le s.parent x) hx
  have hb := Nat.lt_of_le_of_lt (root_le s.parent y) hy
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h, link_iff _ _ hb h (root_terminal _ _)]
    exact and_congr_right fun hp => by rw [show w b = w y from copies_root hp _ hy,
      show w a = w x from copies_root hp _ hx, eq_comm]
  · rw [Nat.max_eq_left h, Nat.min_eq_right h, link_iff _ _ ha h (root_terminal _ _)]
    exact and_congr_right fun hp => by rw [show w b = w y from copies_root hp _ hy,
      show w a = w x from copies_root hp _ hx]


/-- A join leaves every pre-existing nontrivial parent edge in place. -/
theorem join_copies_back {s t : Builder} {x y : Word} (w : Word → UInt64)
    (run : (join x y).run s = some ((),t)) : Copies t.parent w → Copies s.parent w := by
  cases run
  let a := root s.parent x
  let b := root s.parent y
  intro after j hj edge
  have na : a ≠ j := fun eq =>
      root_terminal s.parent x (by simpa [← eq] using (show s.parent[j]! < j from by simpa [hj] using edge))
  have nb : b ≠ j := fun eq =>
      root_terminal s.parent y (by simpa [← eq] using (show s.parent[j]! < j from by simpa [hj] using edge))
  have ne : max a b ≠ j := by
    rcases Nat.le_total a b with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  have same : (s.parent.set! (max a b) (min a b))[j]'(by simpa using hj) = s.parent[j] :=
    Array.getElem_setIfInBounds_ne hj ne
  change Copies (s.parent.set! (max a b) (min a b)) w at after
  exact (after j (by simpa using hj) (by simpa only [same] using edge)).trans (by rw [same])

/-- Every parent is an earlier cell or the cell itself. -/
def Downward (p : Array Word) : Prop := ∀ i (h : i < p.size), p[i] ≤ i

theorem join_downward {s t : Builder} {x y : Word} (hs : Downward s.parent)
    (h : (join x y).run s = some ((), t)) : Downward t.parent := by
  change some _ = some _ at h
  cases h
  intro i hi
  let a := root s.parent x
  let b := root s.parent y
  have bound : i < s.parent.size := by simpa using hi
  apply Nat.le_trans (Nat.le_of_eq (Array.getElem_setIfInBounds (i := max a b) (a := min a b) bound))
  split
  next eq => exact eq ▸ Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b)
  next => exact hs i bound

theorem join_size {s t : Builder} {x y : Word} (h : (join x y).run s = some ((), t)) :
    t.parent.size = s.parent.size := by
  change some _ = some _ at h
  cases h
  simp

theorem root_parent {p : Array Word} (hp : Downward p) (i : Word) (hi : i < p.size) :
    (p.map (root p))[i]! = root p i := by
  have he : p[i]! = p[i] := by simp [hi]
  have hm : i < (p.map (root p)).size := by simpa using hi
  simp only [getElem!_pos, hm, Array.getElem_map]
  rcases Nat.eq_or_lt_of_le (hp i hi) with eq | lt
  · rw [eq]
  · conv_rhs => rw [root, he, ite_eq_left lt]

theorem copies_comp_root (p : Array Word) (w : Word → UInt64) : Copies p (w ∘ root p) := by
  intro i hi edge
  simp only [Function.comp_apply]
  have he : p[i]! = p[i] := by simp [hi]
  conv_lhs => rw [root, he, ite_eq_left edge]

theorem copies_push {p : Array Word} (w : Word → UInt64) :
    Copies (p.push p.size) w ↔ Copies p w := by
  constructor
  · intro hp i hi h
    simpa only [Array.getElem_push_lt hi] using hp i (by simp; omega) (by simpa only [Array.getElem_push_lt hi] using h)
  · intro hp i hi h
    by_cases bound : i < p.size
    · simpa only [Array.getElem_push_lt bound] using hp i bound (by simpa only [Array.getElem_push_lt bound] using h)
    · have eq : i = p.size := by simp at hi; omega
      subst i
      simp at h

end VerifierCircuit.Proof
