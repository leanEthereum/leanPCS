module

public import LeanPcs.Zk.Masked.Step.M1Defs
import LeanPcs.Protocol.Compile.Rom.Encoding
public import LeanPcs.Zk.Step.M1Leaf

/-!
# A leaf that is not opened is hidden

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.M1Leaf`'s, which this module imports.

Given that the honest table's strategy reaches a move after a history that is not bad
(`LeafBad`), or follows it to its end, bytes that the history does not send for the tree of
level `0` are those of a leaf of the masks' table with probability at most `leafProb`
(`leaf_reaches_le`, `leaf_follows_le`): the words `ZkLayout.rowBlock` of each such
leaf are uniform. The strategy reads the masks only in the opening, after an answer to
`announce` with a point: before it every shift keeps the strategy, after it a leaf the opening
does not open is hidden by shifts invisible to good challenges with that leaf.
-/

open LeanPCS

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Verifier
open LeanPCS.Spec.Prover (Script stackWordFast stackCodes)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The rows of a table and the leaves of the masks -/

variable (L) in
/-- The leaf of the table of the data and masks at a position: the bytes of its row. -/
def leafOf (n logInvRate : Nat) (data : Vector K (L.dataLen n)) (m : Vector K (2 ^ (n + 2)))
    (x : Nat) : Bytes :=
  rowBytes (rowAt n logInvRate (L.table data m) x)

/-- The table of the data and a sum of masks is the table of the data and the first masks plus
the table of no data and the second. -/
theorem table_add_masks {n : Nat} (data : Vector K (L.dataLen n)) (m κ : Vector K (2 ^ (n + 2))) :
    L.table data (addWords m κ) =
      addWords (L.table data m) (L.table (Vector.replicate _ 0) κ) := by
  rw [← table_add, addWords_zero]

/-- **Two shifts of the masks that give one leaf** have tables of no data with one row there. -/
theorem rowAt_eq_of_leafOf_eq {n logInvRate : Nat} (data : Vector K (L.dataLen n))
    (m κ κ' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : leafOf L n logInvRate data (addWords m κ) x = leafOf L n logInvRate data (addWords m κ') x) :
    rowAt n logInvRate (L.table (Vector.replicate _ 0) κ) x =
      rowAt n logInvRate (L.table (Vector.replicate _ 0) κ') x := by
  have h' := Rom.flatMap_kBytes_inj (by rw [rowAt_length, rowAt_length]) h
  rw [table_add_masks, table_add_masks] at h'
  exact rowAt_add_cancel _ _ _ x h'

/-- A leaf of the masks is the leaf at a position. -/
theorem exists_of_mem_allLeaves {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {m : Vector K (2 ^ (n + 2))} {g : Bytes} (h : g ∈ allLeaves L n logInvRate data m) :
    ∃ x < 2 ^ (n - 4 + logInvRate), leafOf L n logInvRate data m x = g := by
  simp only [allLeaves, plantedLeaves, leafContents, List.mem_map, List.mem_range] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

/-! ## Families of shifts that hide a leaf -/

variable (L) in
/-- **A family of shifts of the masks that hides the leaf `x` along a history**: at least
`2^1088` shifts, each of which keeps how the honest table's strategy is followed along the
history, and no two of which have tables of no data with one row at `x`. -/
def LeafFamily {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (τ : GHistory n)
    (x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t m, Same (gameStrategy L (realPick L n data) logInvRate m)
        (gameStrategy L (realPick L n data) logInvRate (addWords m (κ t))) τ) ∧
      ∀ t t', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t')) x → t = t'

variable (L) in
/-- **The leaf `x` is sent along a history**: where the honest table's strategy reaches a move
after the history, the history and the move send that leaf for the tree of level `0`, and where
it follows the history to its end, the history sends it. -/
def LeafSent {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (τ : GHistory n)
    (x : Nat) : Prop :=
  ∀ m, (∀ q, (gameStrategy L (realPick L n data) logInvRate m).Reaches τ q →
      SentRowAt τ q (leafOf L n logInvRate data m x)) ∧
    ∀ a, (gameStrategy L (realPick L n data) logInvRate m).Follows τ a →
      SentRow τ (leafOf L n logInvRate data m x)

/-- **Shifts by masks of no data, free.** On an admitted layout, a family of at least `2^1088`
masks no two of which have tables of no data with one row at a given leaf
(`ZkLayoutFacts.freeRows`). -/
theorem free_family [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate) (x : Nat)
    (hx : x < 2 ^ (n - 4 + logInvRate)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t)) x =
          rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t')) x → t = t' :=
  ZkLayoutFacts.freeRows hvalid x hx

/-- **Shifts by masks of no data, invisible.** For challenges that are good with a leaf added to
their opened positions, a family of `2^1088` masks whose tables of no data are invisible, no two
with one row at that leaf. -/
theorem block_family [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (p : Vector E n) (coins : Level0Coins) (x : Nat)
    (hgood : L.good n logInvRate p { coins with queries := x :: coins.queries })
    (hx : x < 2 ^ (n - 4 + logInvRate))
    (hq : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    ∃ κ : (Fin 17 → K) → Vector K (2 ^ (n + 2)),
      (∀ b, Invisible (n + 2) logInvRate (L.point p).toList coins
        (L.table (Vector.replicate _ 0) (κ b))) ∧
      ∀ b b', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ b)) x =
        rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ b')) x → b = b' := by
  choose κ hinv hblock using fun b : Fin 17 → K ↦
    ZkLayoutFacts.moveBlock hvalid p coins x hgood hx hq (List.ofFn b) (by simp)
  refine ⟨κ, hinv, fun b b' h ↦ List.ofFn_injective ?_⟩
  rw [← hblock b, ← hblock b']
  exact congrArg L.rowBlock h

/-! ## The bound from the families -/

/-- **A leaf hidden by a family of shifts is hit rarely**, given an event that the shifts keep. -/
theorem leafFamily_le {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {τ : GHistory n}
    {x : Nat} (hfam : LeafFamily L logInvRate data τ x) (C : Vector K (2 ^ (n + 2)) → Prop)
    (hC : ∀ m m', Same (gameStrategy L (realPick L n data) logInvRate m)
      (gameStrategy L (realPick L n data) logInvRate m') τ → (C m ↔ C m')) (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ leafOf L n logInvRate data ρ x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  obtain ⟨T, _, κ, hcard, hsame, hinj⟩ := hfam
  have h := prEvent_shift_cond_le (masksLaw (n + 2)) (fun (t : T) m ↦ addWords m (κ t))
    (fun t ↦ masksLaw_map_evalDistEq
      (Function.Involutive.bijective fun m ↦ addWords_cancel_right m (κ t)))
    C (fun m ↦ leafOf L n logInvRate data m x = g) (fun t m ↦ (hC _ _ (hsame t m)).symm)
    (fun m t t' ht ht' ↦ hinj t t' (rowAt_eq_of_leafOf_eq data m _ _ x (ht.trans ht'.symm)))
  rw [← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
  refine le_trans (mul_le_mul' ?_ le_rfl) h
  exact_mod_cast hcard

/-- **Bytes are a leaf of the masks rarely, given an event that the shifts keep**, if each leaf
is hidden by a family of shifts or is never those bytes under the event. -/
theorem leaf_cond_le {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (C : Vector K (2 ^ (n + 2)) → Prop)
    (hC : ∀ m m', Same (gameStrategy L (realPick L n data) logInvRate m)
      (gameStrategy L (realPick L n data) logInvRate m') τ → (C m ↔ C m')) (g : Bytes)
    (hcases : ∀ x, x < 2 ^ (n - 4 + logInvRate) → LeafFamily L logInvRate data τ x ∨
      ∀ m, C m → leafOf L n logInvRate data m x ≠ g) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  set xs := List.range (2 ^ (n - 4 + logInvRate)) with hxs
  have hx : ∀ x ∈ xs, Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ leafOf L n logInvRate data ρ x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := fun x hx ↦ by
    rcases hcases x (List.mem_range.mp hx) with hfam | hne
    · exact leafFamily_le hfam C hC g
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ ⟨hCρ, hg⟩ ↦
        hne ρ hCρ hg)) zero_le
  refine (prEvent_mono_of_support _ _ (fun ρ ↦ ∃ x ∈ xs, C ρ ∧
    leafOf L n logInvRate data ρ x = g) fun ρ _ ⟨hCρ, hg⟩ ↦ ?_).trans
      ((Common.Interactive.prEvent_exists_mem_list_le _ xs _ hx).trans ?_)
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hh : n - 4 + logInvRate ≤ 30 := by
      have h1 := hvalid.zk.1.2.1
      have h2 := hvalid.zk.1.2.2.2
      simp only [maxVariables] at h1
      dsimp only at h2
      omega
    have hlen : xs.length ≤ 2 ^ 31 := by
      rw [hxs, List.length_range]
      calc 2 ^ (n - 4 + logInvRate) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hh
        _ ≤ 2 ^ 31 := by norm_num
    rw [leafProb, ENNReal.div_eq_inv_mul, mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hlen)
  · obtain ⟨x, hx, hgx⟩ := exists_of_mem_allLeaves hg
    exact ⟨x, List.mem_range.mpr hx, hCρ, hgx⟩

/-! ## Each leaf is hidden or sent -/

/-- **A history that every shift keeps hides each leaf**, by the free family of the layout. -/
theorem leafFamily_of_same [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) {τ : GHistory n} {x : Nat} (hx : x < 2 ^ (n - 4 + logInvRate))
    (h : ∀ m m', Same (gameStrategy L (realPick L n data) logInvRate m)
      (gameStrategy L (realPick L n data) logInvRate m') τ) :
    LeafFamily L logInvRate data τ x := by
  obtain ⟨T, inst, κ, hcard, hinj⟩ := free_family hvalid x hx
  exact ⟨T, inst, κ, hcard, fun t m ↦ h _ _, hinj⟩

/-- Shifts that keep the attempt along a history keep the strategy along the history after
`plant`. -/
theorem same_gameStrategy_plant {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {m m' : _}
    {τ : GHistory n} (h : Same (attemptMoves L (realPick L n data) logInvRate m)
      (attemptMoves L (realPick L n data) logInvRate m') τ) :
    Same (gameStrategy L (realPick L n data) logInvRate m)
      (gameStrategy L (realPick L n data) logInvRate m') (⟨.plant, ()⟩ :: τ) :=
  same_query_cons_self h

/-- **A leaf the opening opens is sent**: along an answer to `announce` with a point and a rest
that opens the leaf `x`, the strategy sends it. -/
theorem leafSent_of_opened {n logInvRate : Nat} (data : Vector K (L.dataLen n)) (p : Vector E n)
    (v : E) (σ' : GHistory n) (x : Nat) (hop : OpenedAt (iopPart σ') x) :
    LeafSent L logInvRate data (⟨.plant, ()⟩ :: ⟨.announce, some (p, v)⟩ :: σ') x := by
  refine fun m ↦ ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
  · rw [gameStrategy, Rpm.Free.reaches_query_cons_self_iff, attemptMoves,
      Rpm.Free.reaches_query_cons_self_iff] at hreach
    obtain ⟨h, mv, rfl, rfl, k, hA⟩ := (reaches_iopMoves_iff _ _ _).mp hreach
    rw [iopPart_liftHistory] at hop
    obtain ⟨ps, hmem, hxps⟩ := hop
    rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
    · exact .inl ((hs.lift.cons _).cons _)
    · obtain ⟨rfl, -⟩ := Rpm.Free.query.inj hc
      exact .inr ⟨⟨.plant, ()⟩ :: ⟨.announce, some (p, v)⟩ :: liftHistory h₀, ps, _, _,
        by rw [liftHistory, List.map_append]; rfl, rfl, mem_zip_rows _ hxps, rfl⟩
  · rw [gameStrategy, Rpm.Free.follows_query_cons_self_iff, attemptMoves,
      Rpm.Free.follows_query_cons_self_iff] at hfol
    obtain ⟨h, rfl, hA⟩ := (follows_iopMoves_iff _ _ _).mp hfol
    rw [iopPart_liftHistory] at hop
    obtain ⟨ps, hmem, hxps⟩ := hop
    rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
    · exact (hs.lift.cons _).cons _
    · exact nomatch hc

/-- **A leaf the opening does not open is hidden**: with good challenges for the leaf that the
rest's moves stay within, shifts of the masks invisible to those challenges (`block_family`) keep
the opening (`tableMoves_add_invisible`). -/
theorem leafFamily_of_not_opened [ZkLayoutFacts L] {n logInvRate : Nat}
    (hvalid : L.Valid n logInvRate) (data : Vector K (L.dataLen n)) (p : Vector E n) (v : E)
    (σ' : GHistory n) (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) (coins : Level0Coins)
    (hgood : L.good n logInvRate p { coins with queries := x :: coins.queries })
    (hwithin : Within coins (iopPart σ'))
    (hrange : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    LeafFamily L logInvRate data (⟨.plant, ()⟩ :: ⟨.announce, some (p, v)⟩ :: σ') x := by
  obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid.zk
  have hl : zkLevels n logInvRate = first :: rest := by
    simp only [zkLevels, hladder, Option.getD_some]
  obtain ⟨κ, hinv, hinj⟩ := block_family hvalid p coins x hgood hx hrange
  refine ⟨Fin 17 → K, inferInstance, κ, card_block, fun b m ↦ ?_, hinj⟩
  refine same_gameStrategy_plant (same_query_cons_self ?_)
  show Same
    (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
      (L.table data m)))
    (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
      (L.table data (addWords m (κ b))))) σ'
  rw [table_add_masks, hl]
  refine same_iopMoves fun history hh ↦ ?_
  have hw : Within coins history := by
    rw [hh, iopPart_liftHistory] at hwithin
    exact hwithin
  exact tableMoves_add_invisible first rest hfold _ coins _ _ (hinv b) history hw

/-- **Each leaf is hidden by a family of shifts or sent**, along a history that is not bad. The
strategy reads the masks only after an answer to `announce` with a point: before it every shift
keeps the strategy (`leafFamily_of_same`); after it the leaf is opened (`leafSent_of_opened`) or
has good challenges that the rest stays within (`leafFamily_of_not_opened`). -/
theorem leaf_cases [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (hbad : ¬LeafBad L logInvRate data τ)
    (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) :
    LeafFamily L logInvRate data τ x ∨ LeafSent L logInvRate data τ x := by
  have hfam := leafFamily_of_same hvalid data (τ := τ) hx
  match τ, hbad, hfam with
  | [], _, hfam => exact .inl (hfam fun _ _ ↦ same_query_nil)
  | ⟨.announce, _⟩ :: _, _, hfam =>
    exact .inl (hfam fun _ _ ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | ⟨.iop _, _⟩ :: _, _, hfam =>
    exact .inl (hfam fun _ _ ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | [⟨.plant, ()⟩], _, hfam => exact .inl (hfam fun _ _ ↦ same_query_cons_self same_query_nil)
  | ⟨.plant, ()⟩ :: ⟨.plant, _⟩ :: _, _, hfam =>
    exact .inl (hfam fun _ _ ↦ same_query_cons_self
      (same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)))
  | ⟨.plant, ()⟩ :: ⟨.iop _, _⟩ :: _, _, hfam =>
    exact .inl (hfam fun _ _ ↦ same_query_cons_self
      (same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)))
  | ⟨.plant, ()⟩ :: ⟨.announce, none⟩ :: _, _, hfam =>
    exact .inl (hfam fun _ _ ↦ same_query_cons_self (same_query_cons_self (same_refl _ _)))
  | ⟨.plant, ()⟩ :: ⟨.announce, some (p, v)⟩ :: σ', hbad, _ =>
    by_cases hop : OpenedAt (iopPart σ') x
    · exact .inr (leafSent_of_opened data p v σ' x hop)
    · by_cases hc : ∃ coins : Level0Coins,
          L.good n logInvRate p { coins with queries := x :: coins.queries } ∧
            Within coins (iopPart σ') ∧
              ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x
      · obtain ⟨coins, hgood, hwithin, hrange⟩ := hc
        exact .inl (leafFamily_of_not_opened hvalid data p v σ' x hx coins hgood hwithin hrange)
      · refine absurd (.inr ⟨p, v, List.mem_cons_of_mem _ List.mem_cons_self, x, hx, ?_, ?_⟩) hbad
        · rwa [iopPart_cons_plant, iopPart_cons_announce]
        · rwa [iopPart_cons_plant, iopPart_cons_announce]

/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of the masks with probability at most `leafProb`, given that the strategy reaches
the move. -/
theorem leaf_reaches_le [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad L logInvRate data τ)
    (q : GMove n) (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy L (realPick L n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate ρ).Reaches τ q] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.2 q) g fun x hx ↦
    (leaf_cases hvalid data τ hτ x hx).imp id fun hsent m hC hgx ↦
      hg (hgx ▸ (hsent m).1 q hC)

/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of the masks with probability at most `leafProb`, given that the strategy follows the
history to its end. -/
theorem leaf_follows_le [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad L logInvRate data τ)
    (a : Unit) (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy L (realPick L n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate ρ).Follows τ a] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.1 a) g fun x hx ↦
    (leaf_cases hvalid data τ hτ x hx).imp id fun hsent m hC hgx ↦
      hg (hgx ▸ (hsent m).2 a hC)

end LeanPcs.Zk.Masked

end
