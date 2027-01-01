module

public import VerifierCircuit.Proof.MerkleGadgets
public import Spec.VerifierCircuit.Serialize
public import Mathlib.Data.List.Chain
public import VerifierCircuit.Proof.MerklePruned

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (parentsOf leafRows distinctPositions distinctPositions_pairwise
  mem_distinctPositions)
open LeanVM.Prover (sibling)

private theorem xor_one (i : ℕ) : i ^^^ 1 = sibling i := by
  have h1 : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (i ^^^ 1) % 2 = 1 ↔ ¬ i % 2 = 1 := by simp
  unfold sibling
  by_cases h : i % 2 = 1
  · rw [ite_eq_right (by omega)]
    omega
  · rw [ite_eq_left (by omega)]
    omega

private theorem forIn_append {α β : Type} (f : α → List β → Option (ForInStep (List β)))
    (g : α → List β) : ∀ (l : List α) (init : List β),
    (∀ a ∈ l, ∀ r, f a r = some (.yield (r ++ g a))) → forIn l init f = some (init ++ l.flatMap g)
  | [], init, _ => by simp
  | a :: l, init, h => by
    rw [List.forIn_cons, h a List.mem_cons_self]
    show forIn l (init ++ g a) f = _
    rw [forIn_append f g l _ fun b hb => h b (List.mem_cons_of_mem a hb)]
    simp

/-- A loop over `[0, m)` that keeps `P` ends in a state of `P m`. -/
private theorem forIn_range' {σ β : Type} (f : ℕ → σ → Option (ForInStep σ)) (P : ℕ → σ → Prop)
    (m : ℕ) (out : σ → β) (b : β)
    (step : ∀ j < m, ∀ s, P j s → ∃ s', f j s = some (.yield s') ∧ P (j + 1) s')
    (hout : ∀ s, P m s → out s = b) (s : σ) (hs : P 0 s) :
    (forIn (List.range' 0 m) s f >>= fun s => pure (out s)) = some b := by
  suffices h : ∀ n j s, j + n = m → P j s → ∃ s', forIn (List.range' j n) s f = some s' ∧ P m s' by
    obtain ⟨s', h1, h2⟩ := h m 0 s (Nat.zero_add m) hs
    rw [h1, Option.bind_eq_bind, Option.bind_some, hout s' h2]
    rfl
  intro n
  induction n with
  | zero => exact fun j s h hs => ⟨s, rfl, by simpa [← h] using hs⟩
  | succ n ih =>
    intro j s h hs
    obtain ⟨s', hf, hs'⟩ := step j (by omega) s hs
    obtain ⟨s'', hl, h''⟩ := ih (j + 1) s' (by omega) hs'
    exact ⟨s'', by simp [List.range'_succ, List.forIn_cons, hf, hl], h''⟩

private theorem eraseDupsBy_index : ∀ (n : ℕ) (l : List Path), l.length ≤ n →
    (l.eraseDupsBy fun a b => a.index == b.index).map (·.index) = (l.map (·.index)).eraseDups ∧
      ∀ a ∈ l.eraseDupsBy (fun a b => a.index == b.index), a ∈ l
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    have ih := eraseDupsBy_index n (l.filter fun b => (b.index == a.index) = false)
      ((List.length_filter_le _ _).trans (by simpa using h))
    rw [List.eraseDupsBy_cons, List.map_cons, List.map_cons, List.eraseDups_cons, ih.1,
      List.filter_map]
    refine ⟨?_, fun x hx => ?_⟩
    · congr 3
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_filter (ih.2 x hx))

private theorem flatMap_filter {α β : Type} (f : α → ℕ) (c : ℕ → Prop) [DecidablePred c]
    (h : ℕ → β) (l : List α) :
    (l.flatMap fun a => if c (f a) then [h (f a)] else []) =
      ((l.map f).filter fun i => decide (c i)).map h := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases hc : c (f a) <;> simp [hc, ih]

/-- The tokens of paths that carry the siblings of a labelled tree are the pruned tokens of the
tree at the distinct indices. -/
theorem openingTokens_pruned (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (height : ℕ)
    (ps : List Path) (xs : List ℕ) (hne : ps ≠ [])
    (hsib : ∀ p ∈ ps, p.siblings = pathAt node height p.index)
    (hrow : ∀ p ∈ ps, p.row = (leafAt p.index).flatMap K.toBytes)
    (hD : (ps.map (·.index)).eraseDups = distinctPositions xs) :
    openingTokens ps = some ((prunedTokens node leafAt height xs).map (Token.mk .back)) := by
  obtain ⟨hidx0, hmem0⟩ := eraseDupsBy_index _ ps le_rfl
  have hD0 := hidx0.trans hD
  have hheight : (ps.head?.map (·.siblings.length)).getD 0 = height := by
    obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [hsib p List.mem_cons_self, pathAt]
  unfold openingTokens
  dsimp only
  rw [hheight, Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine forIn_range' _ (fun j s => (∀ n ∈ s.1, ∃ p ∈ ps, n.index = p.index / 2 ^ j ∧
      n.siblings = p.siblings) ∧
    s.2 ++ (prunedSiblings node j (height - j) (s.1.map (·.index))).map (Token.mk .back) =
      (prunedTokens node leafAt height xs).map (Token.mk .back)) height _ _ ?_ ?_ _ ?_
  · rintro j hj ⟨nodes, tokens⟩ ⟨hnodes, htoks⟩
    dsimp only at hnodes htoks ⊢
    rw [forIn_append _ (fun n => if sibling n.index ∉ nodes.map (·.index) then
      [⟨.back, digestBytes (node j (sibling n.index))⟩] else []) nodes tokens ?_]
    · refine ⟨_, rfl, fun n hn => ?_, ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((eraseDupsBy_index _ _ le_rfl).2 n hn)
        obtain ⟨p, hp, hi, hs⟩ := hnodes m hm
        exact ⟨p, hp, by simp [hi, Nat.pow_succ, Nat.div_div_eq_div_mul], hs⟩
      · dsimp only
        rw [(eraseDupsBy_index _ _ le_rfl).1, List.map_map, ← htoks,
          show height - j = height - (j + 1) + 1 by omega, prunedSiblings,
          flatMap_filter (fun n : Path => n.index) (fun i => sibling i ∉ nodes.map (·.index))
            (fun i => (⟨.back, digestBytes (node j (sibling i))⟩ : Token))]
        simp [levelSiblings, parentsOf, Function.comp_def, digestBytes_eq_merkle]
    · intro n hn r
      obtain ⟨p, hp, hi, hs⟩ := hnodes n hn
      have h : n.siblings[j]? = some (node j (sibling n.index)) := by
        simp [hs, hsib p hp, pathAt, hj, hi]
      by_cases hc : sibling n.index ∈ nodes.map (·.index) <;> simp [xor_one, h, hc]
  · rintro ⟨nodes, tokens⟩ ⟨-, h⟩
    simpa [prunedSiblings] using h
  · refine ⟨fun n hn => ⟨n, hmem0 n hn, by simp, rfl⟩, ?_⟩
    dsimp only
    rw [Nat.sub_zero, hD0]
    simp only [prunedTokens, List.map_append]
    congr 1
    rw [leafRows, ← hD0, List.map_map, List.map_map]
    exact List.map_congr_left fun n hn => by simp [hrow n (hmem0 n hn)]

end VerifierCircuit.Proof
