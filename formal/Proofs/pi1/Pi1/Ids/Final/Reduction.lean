-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Batch.Run
import Pi1.Sound.Code.Link
import Pi1.Ids.Final.Flock
public import Pi1.Ids.Read
import Pi1.Ids.Assemble
import Pi1.Rounds.PiopSound
public import Pi1.Ids.Model

@[expose] public section

/-!
# The verifier's reduction on a completed run, in the identity model's terms

`finalE` (the code link's reduction after its reads) on a completed transcript of π1-rec4's rounds computes the
identity model's relations (`relsAt`) at the transcript read as π1-rec3's (`fdD`), combines them, runs the batch's
sumcheck and its end (`finalE_eq_end`). `C2`'s leaf chunks read the shape only
(`heapRelationsE_snd`), so the stacks' layouts are `layoutsOf`.
-/

namespace Pi1.Ids

open LeanVM.Parameters Pi1.Rounds Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop LeanPcs.Field

/-- A fold's second component, when each step's reads only the accumulator's second. -/
theorem foldl_snd {α β γ δ : Type} (l : List α) (f : β × γ → α → β × γ) (g : δ × γ → α → δ × γ)
    (h : ∀ a b x, a.2 = b.2 → (f a x).2 = (g b x).2) :
    ∀ (a : β × γ) (b : δ × γ), a.2 = b.2 → (l.foldl f a).2 = (l.foldl g b).2 := by
  induction l with
  | nil => intro a b hab; exact hab
  | cons x l ih => intro a b hab; exact ih _ _ (h a b x hab)

/-- **`C2`'s leaf chunks read the shape only.** -/
theorem heapRelationsE_snd (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    (heapRelationsE S active weights beta w m relations).2 = (leafChunksOf S).toArray := by
  unfold leafChunksOf heapRelationsE
  simp only [Array.toArray_toList]
  refine foldl_snd _ _ _ (fun a b x hab ↦ ?_) _ _ rfl
  obtain ⟨⟨lv, r, pos⟩, i⟩ := x
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at hab
  subst hab
  cases lv <;> rfl

/-! ## A completed run, read -/

section Run

variable (D : Dep) (pi : Spec.Bytes) (done : Done)

/-- The statement: the public input and round `0`'s six row counts. -/
def sOf : St4 := (pi, (roundAt done 0).1.2.take 6)

/-- Round `0`'s challenges `c, β, γ`. -/
def chOf : List E := (roundAt done 0).2.take 3

/-- The point `t`. -/
def tOf : E := ((roundAt done (flockEnd D.κ)).2.take 1).headD 0

/-- The values at `t`. -/
def valsOf : List E := (roundAt done (29 + D.κ)).1.2

/-- `ρ`. -/
def rhoOf : E := ((roundAt done (29 + D.κ)).2.take 2).headD 0

/-- `λ`. -/
def lamOf : E := ((roundAt done (29 + D.κ)).2.take 2).getD 1 0

/-- The relations at `t`, combined by commitment. -/
def combinedOf : List (Commitment × Combined E) :=
  commitments.filterMap fun c ↦
    (combineE (relsAt D (sOf pi done) (chOf done) (fdD D.κ done) (tOf D done) (valsOf D done)) c
      (rhoOf D done)).map (c, ·)

/-- The batch's sumcheck: the point, the challenges, the last claim. -/
def batchOf : List E × List E × E :=
  sumcheckPairsE (batchTargetE (combinedOf D pi done) (lamOf D done)) 2 (batchV D.shape)
    ((done.drop (30 + D.κ)).map fun x ↦ (x.1.2, x.2.headD 0))

/-- The batch's end. -/
def endOf (tl : List E) : List (Commitment × List E × E) × E :=
  batchEndE (combinedOf D pi done) (layoutsOf D.shape) (ringMapAt D.κ (fdD D.κ done)) (lamOf D done)
    (batchOf D pi done).1 (batchOf D pi done).2.2 tl

end Run

theorem drop_two_four (l : List E) (h : l.length = 4) : l.drop 2 = [l[2]!, l[3]!] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp_all

theorem flockLast_fdD (κ : ℕ) (done : Done) (h : flockEnd κ ≤ done.length) :
    flockLast κ (fdD κ done) = lastD κ done := by
  unfold flockLast fdD
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_vFrontD κ done h]),
    length_vFrontD κ done h, Nat.sub_self]
  rfl

theorem bang_getD (l : List E) (i n : ℕ) (hi : i < n) (h : i < l.length) : l[i]! = (l.take n).getD i 0 := by
  rw [getElem!_pos l i h]
  simp [List.getD_eq_getElem?_getD, hi, h]

theorem bang_headD (l : List E) (n : ℕ) (hn : 0 < n) (h : 0 < l.length) : l[0]! = (l.take n).headD 0 := by
  rcases l with _ | ⟨a, l⟩
  · simp at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp

/-- **The reduction on a completed run, in the identity model's terms**: its batch's end. -/
theorem finalE_eq_end (D : Dep) (pi : Spec.Bytes) (done : Done) (tl : List E) {nV np : ℕ}
    (hd : DoneFits (rec4Rounds 6 D.κ nV np) done) (h6 : D.shape.heights.length = 6) :
    (finalE D.shape (publicWords pi) done tl).2 = (endOf D pi done tl).2 ∧
      (finalE D.shape (publicWords pi) done tl).1.openings = (endOf D pi done tl).1 := by
  have hc2 : c2Round D.shape = flockEnd D.κ := c2Round_eq _
  have hl := DoneFits.length_eq hd
  rw [length_rec4Rounds] at hl
  obtain ⟨x0, M, y, v, B, hdone, hc⟩ := rec4_cut done hd
  have hM := hc.flock_length
  have l0 : (roundAt done 0).2.length = 4 := by rw [hdone]; exact hc.zero_chals
  have l2 : (roundAt done (flockEnd D.κ)).2.length = 5 := by
    rw [hdone, roundAt_cut_c2 x0 M y v B hM]; exact hc.c2_chals
  have lv : (roundAt done (29 + D.κ)).2.length = 4 := by
    rw [hdone, roundAt_cut_v x0 M y v B hM]; exact hc.values_chals
  have b0 : (roundAt done 0).2[0]! = (chOf done).getD 0 0 := bang_getD _ 0 3 (by omega) (by omega)
  have b1 : (roundAt done 0).2[1]! = (chOf done).getD 1 0 := bang_getD _ 1 3 (by omega) (by omega)
  have b2 : (roundAt done 0).2[2]! = (chOf done).getD 2 0 := bang_getD _ 2 3 (by omega) (by omega)
  have bt : (roundAt done (flockEnd D.κ)).2[0]! = tOf D done := bang_headD _ 1 (by omega) (by omega)
  have bρ : (roundAt done (29 + D.κ)).2[0]! = rhoOf D done := bang_headD _ 2 (by omega) (by omega)
  have bl : (roundAt done (29 + D.κ)).2[1]! = lamOf D done := bang_getD _ 1 2 (by omega) (by omega)
  have brm : List.drop 1 (roundAt done (flockEnd D.κ)).2 ++ [(roundAt done (29 + D.κ)).2[2]!,
      (roundAt done (29 + D.κ)).2[3]!] = ringMapAt D.κ (fdD D.κ done) := by
    rw [ringMapAt, flockLast_fdD D.κ done (by omega), lastD, drop_two_four _ lv]
  have bsl : List.take kBits (roundAt done (flockEnd D.κ)).1.2 = (flockLast D.κ (fdD D.κ done)).1.2 := by
    rw [flockLast_fdD D.κ done (by omega)]
    rfl
  have bfp : flockPointE (kappa D.shape) done = flockPointAt D.κ (fdD D.κ done) := by
    have hv := length_vFrontD D.κ done (by omega)
    rw [vFrontD_eq done hd] at hv
    unfold flockPointE flockPointAt fdD
    rw [vFrontD_eq done hd]
    exact kOutT_fst_append D.κ _ hv _ _
  have bv : (roundAt done (29 + D.κ)).1.2 = valsOf D done := rfl
  have bi : List.take D.shape.heights.length (roundAt done 0).1.2 = (sOf pi done).2 := by rw [h6]; rfl
  unfold finalE endOf batchOf combinedOf relsAt
  simp only [hc2, show flockEnd D.κ + 1 = 29 + D.κ by omega, show flockEnd D.κ + 2 = 30 + D.κ by omega, b0, b1, b2,
    bt, bρ, bl, brm, bsl, bfp, bv, bi, heapRelationsE_snd]
  exact ⟨rfl, rfl⟩

end Pi1.Ids

end
