module

public import LeanPcs.Zk.Masked.Step.Strategy
public import LeanPcs.Zk.Masked.Coupling
import Mathlib.Algebra.CharP.Two
public import LeanPcs.Zk.Step.FixedAnswer

/-!
# The strategies of the two tables, cut at the first bad history, are fixed-answer equivalent

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.FixedAnswer`'s, which this module imports.

The Merkle-lazy game's strategies on the honest table and on the simulator's
(`gameStrategy (realPick n data)`, `gameStrategy (fakePick n)`), each cut at the first bad history
(`GBad`), follow every transcript to every result with the same probability, the masks drawn by
`masksLaw` (`gameStrategy_fixedAnswerEquiv`, the hypothesis of
`Common.Interactive.adaptive_equiv_untilBad`).

* **The bad histories** (`GBad`). A history is bad if an answer to `announce` claims a value that
  is not the data's at the point, or is such that no good challenges (`good`) complete the script's
  moves of the history, up to its first fold challenge in `K` (`Within`). The first cannot happen
  in the environment; the second is a condition on the challenges.
* **The correspondence of the secrets** (`gameStrategy_same`). Along a history that is not bad the
  honest strategy on the masks `m` and the simulator's on `g m` are followed alike, `g` a bijection
  of the masks: `shiftMasks`, with the masks that complete the difference of the data into an
  invisible table at a good completion of the history. The commitment shows nothing of the masks,
  so the shift is chosen once the environment's point is known.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Computations followed alike -/

section Same

variable {Q : Type} {A : Q → Type} {α : Type}

end Same

/-! ## The bad histories -/

variable (L) in
/-- **A bad history of the game**: an answer to `announce` that claims a value that is not the
data's, or whose opening no good challenges complete (`good`), the script's moves of the history
read up to the first fold challenge of level `0` in `K` (`Within`). -/
def GBad {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (history : GHistory n) :
    Prop :=
  ∃ (p : Vector E n) (v : E),
    (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ L.value data p ∨ ¬∃ coins, L.good n logInvRate p coins ∧ Within coins (iopPart history))

/-! ## The correspondence of the secrets -/

/-- **The commitment's moves, followed alike on the two tables.** Along a history whose answer to
`announce`, if any, claims the data's value and has good challenges completing the script's moves,
a bijection of the masks carries the honest prover's moves to the simulator's. -/
theorem attemptMoves_same [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (σ : GHistory n)
    (hσ : ∀ (p : Vector E n) (v : E),
      (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = L.value data p ∧ ∃ coins, L.good n logInvRate p coins ∧ Within coins (iopPart σ)) :
    ∃ g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2)), Function.Bijective g ∧
      ∀ masks, Same (attemptMoves L (realPick L n data) logInvRate masks)
        (attemptMoves L (fakePick L n) logInvRate (g masks)) σ := by
  rcases σ with _ | ⟨⟨q, r⟩, σ'⟩
  · exact ⟨id, Function.bijective_id, fun masks ↦ same_query_nil⟩
  · cases q with
    | plant =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | iop m =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | announce =>
      rcases r with _ | ⟨p, v⟩
      · exact ⟨id, Function.bijective_id, fun masks ↦
          same_query_cons_self (same_refl (.pure ()) _)⟩
      · obtain ⟨rfl, coins, hgood, hwithin⟩ := hσ p v List.mem_cons_self
        have hp : L.hides p = true := ZkLayoutFacts.hides_of_good hgood
        obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid.zk
        have hl : zkLevels n logInvRate = first :: rest := by
          simp only [zkLevels, hladder, Option.getD_some]
        have hzero : L.value (addWords data (fakeData L p (L.value data p))) p = 0 := by
          rw [value_add hvalid, evalWords_fakeData hvalid p hp, CharTwo.add_self_eq_zero]
        obtain ⟨ρ, hinv⟩ := ZkLayoutFacts.cancel hvalid p coins hgood _ hzero
        refine ⟨shiftMasks ρ, (shiftMasks_involutive ρ).bijective, fun masks ↦ ?_⟩
        unfold attemptMoves
        refine same_query_cons_self ?_
        show Same
          (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
            ((realPick L n data).opened masks p (L.value data p))))
          (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
            ((fakePick L n).opened (shiftMasks ρ masks) p (L.value data p)))) σ'
        rw [fake_opened_eq data p _ ρ masks, hl]
        refine same_iopMoves fun history hh ↦ ?_
        have hw : Within coins history := by
          rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
          exact hwithin
        exact tableMoves_add_invisible first rest hfold _ coins _ _ hinv history hw

/-- **The strategies of the two tables are followed alike** along a history that is not bad, the
masks of the simulator's being the image of the honest prover's under a bijection. -/
theorem gameStrategy_same [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) :
    ∀ τ : GHistory n, ¬GBad L logInvRate data τ →
      ∃ g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2)), Function.Bijective g ∧
        ∀ masks, Same (gameStrategy L (realPick L n data) logInvRate masks)
          (gameStrategy L (fakePick L n) logInvRate (g masks)) τ
  | [], _ => ⟨id, Function.bijective_id, fun masks ↦ same_query_nil⟩
  | ⟨q, r⟩ :: τ, hbad => by
    cases q with
    | announce =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | iop move =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | plant =>
      obtain ⟨g, hg, hsame⟩ := attemptMoves_same hvalid data τ fun p v hmem ↦ by
        refine ⟨?_, ?_⟩
        · by_contra hv
          exact hbad ⟨p, v, List.mem_cons_of_mem _ hmem, .inl hv⟩
        · by_contra hc
          exact hbad ⟨p, v, List.mem_cons_of_mem _ hmem, .inr (by rwa [iopPart_cons_plant])⟩
      exact ⟨g, hg, fun masks ↦ same_query_cons_self (hsame masks)⟩

/-! ## Fixed-answer equivalence -/

/-- **Lemma E, for any bad histories that hold those of `GBad`.** On an admitted layout, the
strategies of the honest table and of the simulator's, each cut at the first bad history, follow
every transcript to every result with the same probability, the masks drawn by `masksLaw`. -/
theorem gameStrategy_fixedAnswerEquiv_of_bad [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (bad : GHistory n → Prop)
    (hbad : ∀ τ, GBad L logInvRate data τ → bad τ) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy L (realPick L n data) logInvRate masks).trim bad)
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy L (fakePick L n) logInvRate masks).trim bad) := by
  refine Common.Interactive.fixedAnswerEquiv_trim bad (fun τ a hτ ↦ ?_) (fun τ q hτ ↦ ?_)
  · obtain ⟨g, hg, hsame⟩ := gameStrategy_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).1 a).trans
      ((prEvent_map (masksLaw (n + 2)) g
        (fun masks ↦ (gameStrategy L (fakePick L n) logInvRate masks).Follows τ a)).symm.trans
        ((masksLaw_map_evalDistEq hg).prEvent_eq _))
  · obtain ⟨g, hg, hsame⟩ := gameStrategy_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).2 q).trans
      ((prEvent_map (masksLaw (n + 2)) g
        (fun masks ↦ (gameStrategy L (fakePick L n) logInvRate masks).Reaches τ q)).symm.trans
        ((masksLaw_map_evalDistEq hg).prEvent_eq _))

/-- **Lemma E.** On an admitted layout, the strategies of the honest table and of the
simulator's, each cut at the first bad history (`GBad`), are fixed-answer equivalent, the masks
drawn by `masksLaw`. -/
theorem gameStrategy_fixedAnswerEquiv [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy L (realPick L n data) logInvRate masks).trim (GBad L logInvRate data))
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy L (fakePick L n) logInvRate masks).trim (GBad L logInvRate data)) :=
  gameStrategy_fixedAnswerEquiv_of_bad hvalid data _ fun _ h ↦ h

end LeanPcs.Zk.Masked

end
