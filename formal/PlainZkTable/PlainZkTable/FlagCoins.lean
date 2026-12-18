-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I/WP-O: the coins are a function of the run's calls and answers).
import PlainZkTable.FlagFacts
import PlainZkTable.CoinsAltRunIdent

/-!
# The coins are a function of the run's calls and answers (`CoinsHeads`)

If `F` answers the calls of the run of `t` along `ys` and the run ends there with an output, the feed of `F`'s
answers is `ys` up to the output (`Wf_take`); so the coins over `F` are those of the run on the feed `ys` (`coins_W`), which do
not depend on the table (`postA_shape`) nor on `F`: **`coinsHeads`**, `Coins.CoinsHeads L nq` at every layout and
query count, and at the deployed ones (`coinsHeads_W`, `coinsHeads_T`). Deterministic statements about the honest
prover alone: no start state of the permutation enters.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open WhirView

noncomputable section

variable (L : Layout)

/-- The calls of a run answered by `F` along `ys` and ending there with an output: `F`'s answers to them begin
`ys`. -/
theorem calls_out (F : KeccakState → KeccakState) {α : Type} (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ ys : List KeccakState,
      (∀ j (hj : j < ys.length) x, head (advance c (ys.take j)) = .inl x → F x = ys[j]) →
      (∃ o, head (advance c ys) = .inr o) →
      (callsF F c).length ≤ ys.length ∧ (callsF F c).map F = ys.take (callsF F c).length := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro ys _ _
    have : callsF F (pure a : OracleComp (KeccakState →ₒ KeccakState) α) = [] := rfl
    rw [this]
    simp
  | query_bind x κ ih =>
    intro ys h ho
    rcases ys with _ | ⟨y, ys⟩
    · obtain ⟨o, ho⟩ := ho
      cases ho
    · have hF : F x = y := h 0 (by simp) x rfl
      subst hF
      have h' : ∀ j (hj : j < ys.length) u, head (advance (κ (F x)) (ys.take j)) = .inl u → F u = ys[j] := by
        intro j hj u hu
        have := h (j + 1) (by simp; omega) u (by rw [List.take_succ_cons, advance_cons, feed_query_bind]; exact hu)
        simpa using this
      obtain ⟨h1, h2⟩ := ih (F x) ys h' (by obtain ⟨o, ho⟩ := ho; exact ⟨o, ho⟩)
      rw [callsF_query]
      refine ⟨by simp; omega, ?_⟩
      simp only [List.map_cons, List.length_cons, List.take_succ_cons]
      rw [h2]

/-- **A run ending after the answers `ys`, answered by `F` along it**: the feed of `F`'s answers is the run's
answers up to its output, and the heads are calls before it and the output there. -/
theorem Wf_take (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) (o : OpenOut) (hC : Consistent L p F t dg ys) (ho : hd L p t dg ys = .inr o) :
    (Wf L p F t dg).length ≤ ys.length ∧ Wf L p F t dg = ys.take (Wf L p F t dg).length ∧
      (∀ j < (Wf L p F t dg).length, ∃ x, hd L p t dg (ys.take j) = .inl x) ∧
      ∃ o', hd L p t dg (ys.take (Wf L p F t dg).length) = .inr o' := by
  have h := calls_out F (post L p t dg) ys hC ⟨o, ho⟩
  rw [post_eq_map, callsF_map] at h
  have hWdef : Wf L p F t dg = (callsF F (postA' L p t dg)).map F := rfl
  have hlen : (Wf L p F t dg).length = (callsF F (postA' L p t dg)).length := by rw [hWdef, List.length_map]
  have hW : Wf L p F t dg = ys.take (Wf L p F t dg).length := by rw [hlen, hWdef]; exact h.2
  have hhd : ∀ j ≤ (callsF F (postA' L p t dg)).length,
      (j < (callsF F (postA' L p t dg)).length → ∃ x, hd L p t dg (ys.take j) = .inl x) ∧
      (j = (callsF F (postA' L p t dg)).length → ∃ o', hd L p t dg (ys.take j) = .inr o') := by
    intro j hj
    have hlog : (runA L p t dg (Wf L p F t dg)).2.2.length = (callsF F (postA' L p t dg)).length := by
      rw [run_W]
    have e' : (Wf L p F t dg).take j = ys.take j := by
      rw [hW, List.take_take, min_eq_left (by rw [hlen]; exact hj)]
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
    · rw [← e']
      exact ⟨_, hd_run_lt L p t dg _ j (by rw [hlen]; exact hj) (by rw [hlog]; exact hlt)⟩
    · rw [← e']
      exact ⟨_, hd_run_ge L p t dg _ j (by rw [hlen]; exact hj) (by rw [hlog]; omega)⟩
  refine ⟨by rw [hlen]; exact h.1, hW, fun j hj ↦ ?_, ?_⟩
  · rw [hlen] at hj
    exact (hhd j hj.le).1 hj
  · rw [hlen]
    exact (hhd _ le_rfl).2 rfl

/-- **The coins are a function of the run's calls and answers.** -/
theorem coinsHeads (nq : ℕ) : Coins.CoinsHeads L nq := by
  intro p F F' t t' dg ys o hC hC' ho hl
  have hh : ∀ j ≤ ys.length, hd L p t' dg (ys.take j) = hd L p t dg (ys.take j) := by
    intro j hj
    have := congrArg (fun l ↦ l[j]?) hl
    rw [List.getElem?_eq_getElem (by rw [length_hdList]; omega),
      List.getElem?_eq_getElem (by rw [length_hdList]; omega), getElem_hdList, getElem_hdList] at this
    exact Option.some.inj this
  have hC'' : Consistent L p F' t' dg ys := fun j hj x hx ↦ hC' j hj x (by rw [← hh j hj.le]; exact hx)
  have ho' : hd L p t' dg ys = .inr o := by
    have := hh ys.length le_rfl
    rw [List.take_length] at this
    rw [this, ho]
  obtain ⟨hm, hW, hin, ⟨o₁, hout⟩⟩ := Wf_take L p F t dg ys o hC ho
  obtain ⟨hm', hW', hin', ⟨o₂, hout'⟩⟩ := Wf_take L p F' t' dg ys o hC'' ho'
  have hmm : (Wf L p F' t' dg).length = (Wf L p F t dg).length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, hx⟩ := hin _ h
      rw [← hh _ (by omega), hout'] at hx
      cases hx
    · obtain ⟨x, hx⟩ := hin' _ h
      rw [hh _ hm, hout] at hx
      cases hx
  have hWW : Wf L p F' t' dg = Wf L p F t dg := by rw [hW', hmm, ← hW]
  rw [coins_W, coins_W, hWW]
  obtain ⟨⟨-, h1, -, h3⟩, -⟩ := postA_shape L p t' t (Array.ofFn dg) (Wf L p F t dg, [])
    (Wf L p F t dg, []) rfl
  unfold runA
  rw [h1, h3]

/-- `CoinsHeads` at `W`'s layout (`q0 26 = 224` query positions). -/
theorem coinsHeads_W : Coins.CoinsHeads wLayout (WhirView.q0 26) := coinsHeads wLayout _

/-- `CoinsHeads` at `T`'s layout (`q0 28 = 225` query positions). -/
theorem coinsHeads_T : Coins.CoinsHeads tLayout (WhirView.q0 28) := coinsHeads tLayout _

end

/-- info: 'V5zCore.PlainZkTable.coinsHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coinsHeads

end V5zCore.PlainZkTable
