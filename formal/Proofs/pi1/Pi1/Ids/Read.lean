-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Errors

@[expose] public section

/-!
# A run's opened transcript, read as π1-rec3's

The chain opens a run's transcript `done` (`Pi1.Sound.Code.prog`'s, on `Code.rounds`) with the candidate words of
its commitments (`openedOf ws done`: `C1`'s words at round `0`, `C2`'s at `C2`'s round, `wsOf`). The PIOP's last
state reads it as π1-rec3's (`opT`): this file computes what that reading sees, in terms of `done`
(`rd_opT_open_*`, `fdOf_opT_open`: Flock's transcript `fdD κ done`, `brOf_opT_open`: the batch's records).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

/-- **The opened transcript of a run**: each round's message with its root replaced by the candidate `ws`
names. -/
def openedOf (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done) : Op Pi1.Sound.Chain.Words :=
  done.zipIdx.map fun ((m, c), k) ↦ ((ws.getD k none, m.2), c)

/-- **π1-rec4's candidates**: `C1`'s words at round `0`, `C2`'s at round `28 + κ`. -/
def wsOf (κ : ℕ) (w1 w2 : Pi1.Sound.Chain.Words) : List (Option Pi1.Sound.Chain.Words) :=
  (List.range (29 + κ)).map fun k ↦ if k = 0 then some w1 else if k = 28 + κ then some w2 else none

/-- A round's values and challenges. -/
def proj {X : Type} (q : List ((X × List E) × List E)) : List (List E × List E) := q.map fun x ↦ (x.1.2, x.2)

theorem map_zipIdx_fst {α β : Type} (h : α → β) : ∀ (l : List α) (k : ℕ),
    (l.zipIdx k).map (fun p ↦ h p.1) = l.map h
  | [], _ => rfl
  | x :: l, k => by simp [List.zipIdx_cons, map_zipIdx_fst h l (k + 1)]

theorem proj_open (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done) :
    proj (mapOp (openedOf ws done)) = proj done := by
  simp only [proj, mapOp, openedOf, mapMsg, List.map_map, Function.comp_def]
  exact map_zipIdx_fst (fun x : UMsg × List E ↦ (x.1.2, x.2)) done 0

theorem length_open (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done) :
    (mapOp (openedOf ws done)).length = done.length := by
  simp [mapOp, openedOf]

theorem rd_open (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done) (j : ℕ) (hj : j < done.length) :
    rd (mapOp (openedOf ws done)) j =
      (((ws.getD j none).map stk, (roundAt done j).1.2), (roundAt done j).2) := by
  simp [rd, roundAt, mapOp, openedOf, mapMsg, List.getD_eq_getElem?_getD, hj]

theorem wsOf_zero (κ : ℕ) (w1 w2 : Pi1.Sound.Chain.Words) : (wsOf κ w1 w2).getD 0 none = some w1 := by
  simp [wsOf, List.getD_eq_getElem?_getD]

theorem wsOf_c2 (κ : ℕ) (w1 w2 : Pi1.Sound.Chain.Words) : (wsOf κ w1 w2).getD (28 + κ) none = some w2 := by
  simp [wsOf, List.getD_eq_getElem?_getD]

/-! ## Flock's transcript and the batch's records -/

/-- **Flock's front in a run's transcript**: its first round `c'` (round `0`'s fourth challenge), then the rounds
`1 … 27 + κ`, their roots dropped. -/
def vFrontD (κ : ℕ) (done : Done) : Done :=
  ((none, []), [(roundAt done 0).2.getD 3 0]) :: ((done.drop 1).take (27 + κ)).map fun x ↦ ((none, x.1.2), x.2)

/-- **Flock's last round in a run's transcript**: the slices (`C2`'s round's first 64 values), the ring map
`f_0 … f_3` (`C2`'s draw but `t`) and `f_4, f_5` (the values' draw but `ρ, λ`). -/
def lastD (κ : ℕ) (done : Done) : UMsg × List E :=
  ((none, (roundAt done (28 + κ)).1.2.take 64), (roundAt done (28 + κ)).2.drop 1 ++ (roundAt done (29 + κ)).2.drop 2)

/-- **Flock's transcript in a run's**, π1-rec3's Flock rounds. -/
def fdD (κ : ℕ) (done : Done) : Done := vFrontD κ done ++ [lastD κ done]

theorem take_map_proj {X : Type} (q : List ((X × List E) × List E)) (a b : ℕ) :
    ((q.drop a).take b).map (fun x ↦ (((none : Option (E × E)), x.1.2), x.2)) =
      (((proj q).drop a).take b).map fun y ↦ ((none, y.1), y.2) := by
  simp only [proj, ← List.map_take, ← List.map_drop, List.map_map]
  rfl

theorem fdOf_opT_open (κ : ℕ) (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done)
    (hl : 30 + κ ≤ done.length) :
    fdOf (29 + κ) (opT κ (mapOp (openedOf ws done))) = fdD κ done := by
  rw [fdOf_opT_ge _ (by rw [length_open]; exact hl)]
  unfold vFrontO lastOp fdD vFrontD lastD
  rw [rd_open ws done 0 (by omega), rd_open ws done (28 + κ) (by omega), rd_open ws done (29 + κ) (by omega)]
  have e : (((mapOp (openedOf ws done)).drop 1).take (27 + κ)).map (fun x ↦ (((none : Option (E × E)), x.1.2), x.2)) =
      ((done.drop 1).take (27 + κ)).map fun x ↦ ((none, x.1.2), x.2) := by
    rw [take_map_proj, take_map_proj, proj_open]
  simp only [e]

theorem brOf_opT_open (κ : ℕ) (ws : List (Option Pi1.Sound.Chain.Words)) (done : Done)
    (hl : 30 + κ ≤ done.length) :
    brOf (29 + κ) (opT κ (mapOp (openedOf ws done))) = (done.drop (30 + κ)).map fun x ↦ (x.1.2, x.2) := by
  rw [brOf_opT _ (by rw [length_open]; exact hl)]
  unfold brOf
  rw [show 27 + κ + 3 = 30 + κ by omega]
  have := congrArg (List.drop (30 + κ)) (proj_open ws done)
  simpa [proj, List.map_drop] using this

end Pi1.Ids

end
