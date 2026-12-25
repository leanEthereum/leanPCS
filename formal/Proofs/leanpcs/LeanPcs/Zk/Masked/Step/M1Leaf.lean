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
level `0` are those of a leaf of one of the masks with probability at most `leafProb`
(`leaf_reaches_le`, `leaf_follows_le`): the words `ZkLayout.rowBlock` of each such
leaf are uniform.
-/

@[expose] public section

open Security

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Verifier
open Spec.Prover (Script stackWordFast stackCodes)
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
theorem rowAt_eq_of_leafOf_eq [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (data : Vector K (L.dataLen n))
    (m κ κ' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : leafOf L n logInvRate data (addWords m κ) x = leafOf L n logInvRate data (addWords m κ') x) :
    rowAt n logInvRate (L.table (Vector.replicate _ 0) κ) x =
      rowAt n logInvRate (L.table (Vector.replicate _ 0) κ') x := by
  have h' := Rom.flatMap_kBytes_inj (by rw [rowAt_length, rowAt_length]) h
  rw [table_add_masks, table_add_masks] at h'
  exact rowAt_add_cancel _ _ _ x h'

/-- A leaf of all the masks is the leaf of one of them at a position. -/
theorem exists_of_mem_allLeaves {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {ρ : List (Vector K (2 ^ (n + 2)))} {g : Bytes} (h : g ∈ allLeaves L n logInvRate data ρ) :
    ∃ i < ρ.length, ∃ x < 2 ^ (n - 4 + logInvRate), ∃ m, ρ[i]? = some m ∧
      leafOf L n logInvRate data m x = g := by
  obtain ⟨m, hm, hg⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  simp only [plantedLeaves, leafContents, List.mem_map, List.mem_range] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨i, hi, x, hx, ρ[i], List.getElem?_eq_getElem hi, rfl⟩

/-! ## Families of shifts that hide a leaf -/

variable (L) in
/-- **A family of shifts of the masks `i` that hides the leaf `x` along a history**: at least
`2^1088` shifts, each of which keeps how the honest table's strategy is followed along the
history, and no two of which have tables of no data with one row at `x`. -/
def LeafFamily {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t l, Same (gameStrategy L (realPick L n data) logInvRate l)
        (gameStrategy L (realPick L n data) logInvRate (l.modify i fun m ↦ addWords m (κ t))) τ) ∧
      ∀ t t', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t')) x → t = t'

variable (L) in
/-- **The leaf `x` of the masks `i` is sent along a history**: where the honest table's strategy
reaches a move after the history, the history and the move send that leaf for the tree of level
`0`, and where it follows the history to its end, the history sends it. -/
def LeafSent {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∀ l m, l[i]? = some m →
    (∀ q, (gameStrategy L (realPick L n data) logInvRate l).Reaches τ q →
      SentRowAt τ q (leafOf L n logInvRate data m x)) ∧
    ∀ a, (gameStrategy L (realPick L n data) logInvRate l).Follows τ a →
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
theorem block_family [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate) (p : Vector E n)
    (z : List E) (coins : Level0Coins) (x : Nat)
    (hgood : L.good n logInvRate p z { coins with queries := x :: coins.queries })
    (hx : x < 2 ^ (n - 4 + logInvRate))
    (hq : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    ∃ κ : (Fin 17 → K) → Vector K (2 ^ (n + 2)),
      (∀ b, Invisible (n + 2) logInvRate (L.point p).toList z coins
        (L.table (Vector.replicate _ 0) (κ b))) ∧
      ∀ b b', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ b)) x =
        rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ b')) x → b = b' := by
  choose κ hinv hblock using fun b : Fin 17 → K ↦
    ZkLayoutFacts.moveBlock hvalid p z coins x hgood hx hq (List.ofFn b) (by simp)
  refine ⟨κ, hinv, fun b b' h ↦ List.ofFn_injective ?_⟩
  rw [← hblock b, ← hblock b']
  exact congrArg L.rowBlock h

/-! ## The bound from the families -/

/-- **A leaf hidden by a family of shifts is hit rarely**, given an event that the shifts keep. -/
theorem leafFamily_le [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {τ : GHistory n}
    {i x : Nat} (hfam : LeafFamily L logInvRate data τ i x)
    (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy L (realPick L n data) logInvRate l)
      (gameStrategy L (realPick L n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[i]? = some m ∧
        leafOf L n logInvRate data m x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  obtain ⟨T, _, κ, hcard, hsame, hinj⟩ := hfam
  have h := prEvent_shift_cond_le (masksLaw (n + 2))
    (fun (t : T) ρ ↦ ρ.modify i fun m ↦ addWords m (κ t))
    (fun t ↦ masksLaw_modify_evalDistEq i
      (Function.Involutive.bijective fun m ↦ addWords_cancel_right m (κ t)))
    C (fun ρ ↦ ∃ m, ρ[i]? = some m ∧ leafOf L n logInvRate data m x = g)
    (fun t ρ ↦ (hC _ _ (hsame t ρ)).symm) (fun ρ t t' ht ht' ↦ ?_)
  · rw [← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
    refine le_trans (mul_le_mul' ?_ le_rfl) h
    exact_mod_cast hcard
  · obtain ⟨m, hm, hg⟩ := ht
    obtain ⟨m', hm', hg'⟩ := ht'
    rw [List.getElem?_modify] at hm hm'
    cases hρ : ρ[i]? with
    | none => rw [hρ] at hm; exact absurd hm (by simp)
    | some m₀ =>
      rw [hρ] at hm hm'
      simp only [↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hm hm'
      subst hm
      subst hm'
      exact hinj t t' (rowAt_eq_of_leafOf_eq data m₀ _ _ x (hg.trans hg'.symm))

/-- **Bytes are a leaf of one of the masks rarely, given an event that the shifts keep**, if each
leaf of each masks is hidden by a family of shifts or is never those bytes under the event. -/
theorem leaf_cond_le [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy L (realPick L n data) logInvRate l)
      (gameStrategy L (realPick L n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes)
    (hcases : ∀ i x, x < 2 ^ (n - 4 + logInvRate) → LeafFamily L logInvRate data τ i x ∨
      ∀ l m, l[i]? = some m → C l → leafOf L n logInvRate data m x ≠ g) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  set pairs := List.range zkAttempts ×ˢ List.range (2 ^ (n - 4 + logInvRate))
    with hpairs
  have hpair : ∀ ix ∈ pairs, Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
      leafOf L n logInvRate data m ix.2 = g] ≤
        (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := fun ix hix ↦ by
    have hx : ix.2 < 2 ^ (n - 4 + logInvRate) := by
      simpa using (List.mem_product.mp hix).2
    rcases hcases ix.1 ix.2 hx with hfam | hne
    · exact leafFamily_le hfam C hC g
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ ⟨hCρ, m, hm, hg⟩ ↦
        hne ρ m hm hCρ hg)) zero_le
  refine (prEvent_mono_of_support _ _ (fun ρ ↦ ∃ ix ∈ pairs, C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
    leafOf L n logInvRate data m ix.2 = g) fun ρ hρ ⟨hCρ, hg⟩ ↦ ?_).trans
      ((Common.Interactive.prEvent_exists_mem_list_le _ pairs _ hpair).trans ?_)
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hh : n - 4 + logInvRate ≤ 30 := by
      have h1 := hvalid.zk.1.2.1
      have h2 := hvalid.zk.1.2.2.2
      simp only [maxVariables] at h1
      dsimp only at h2
      omega
    have hlen : pairs.length ≤ 2 ^ 31 := by
      rw [hpairs, List.length_product, List.length_range, List.length_range, zkAttempts]
      calc 2 * 2 ^ (n - 4 + logInvRate) ≤ 2 * 2 ^ 30 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hh)
        _ = 2 ^ 31 := by norm_num
    rw [leafProb, ENNReal.div_eq_inv_mul, mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hlen)
  · obtain ⟨i, hi, x, hx, m, hm, hgx⟩ := exists_of_mem_allLeaves hg
    rw [length_of_mem_support_masksLaw hρ] at hi
    exact ⟨(i, x), List.mem_product.mpr ⟨List.mem_range.mpr hi, List.mem_range.mpr hx⟩, hCρ, m,
      hm, hgx⟩

/-! ## Each leaf is hidden or sent -/

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem leafBad_cons_plant {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {τ : GHistory n}
    (z : List E × List E) (h : LeafBad L logInvRate data τ) :
    LeafBad L logInvRate data (⟨.plant, z⟩ :: τ) := by
  rcases h with h | ⟨z₀, hz₀, hacc, hrest⟩ | ⟨o, p, v, z', hmem, hrest⟩
  · exact .inl (gBad_cons_plant z h)
  · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hrest⟩)
  · exact .inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, hrest⟩)

/-- The strategies on masks and on the masks with one table replaced are followed alike along the
empty history. -/
theorem same_strategy_nil {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) :
    ∀ l, Same (gameStrategy L pick logInvRate l) (gameStrategy L pick logInvRate (l.modify i g)) []
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategy]
      exact same_query_nil
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategy]
      exact same_query_nil

/-- The strategies on masks and on the masks with one table replaced are followed alike along a
history that does not start with `plant`: neither follows it. -/
theorem same_strategy_of_ne {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) {q : GMove n}
    (hq : q ≠ .plant) (r : q.Answer) (t : GHistory n) :
    ∀ l, Same (gameStrategy L pick logInvRate l) (gameStrategy L pick logInvRate (l.modify i g))
      (⟨q, r⟩ :: t)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategy]
      exact same_query_cons_of_ne hq hq
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategy]
      exact same_query_cons_of_ne hq hq

/-- A leaf is hidden by a family of shifts along a history that every replacement of the masks
`i` keeps. -/
theorem leafFamily_of_same [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) {τ : GHistory n} {i x : Nat} (hx : x < 2 ^ (n - 4 + logInvRate))
    (h : ∀ (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) l,
      Same (gameStrategy L (realPick L n data) logInvRate l)
        (gameStrategy L (realPick L n data) logInvRate (l.modify i g)) τ) :
    LeafFamily L logInvRate data τ i x := by
  obtain ⟨T, inst, κ, hcard, hinj⟩ := free_family hvalid x hx
  exact ⟨T, inst, κ, hcard, fun t l ↦ h _ l, hinj⟩

variable (L) in
/-- **The leaf `x` is hidden in an attempt at `z` along `σ`**: a family of at least `2^1088`
shifts of the masks that the attempt follows alike along `σ`, no two with tables of no data with
one row at `x`. -/
def AttemptHidden {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (z : List E)
    (σ : GHistory n) (x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t m, Same (attemptMoves L (realPick L n data) logInvRate m z)
        (attemptMoves L (realPick L n data) logInvRate (addWords m (κ t)) z) σ) ∧
      ∀ t t', rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (L.table (Vector.replicate _ 0) (κ t')) x → t = t'

variable (L) in
/-- **The leaf `x` is sent in an attempt at `z` along `σ`**: for every masks, where the attempt
reaches a move after `σ`, `σ` and the move send the leaf, and where it follows `σ`, `σ` sends it. -/
def AttemptSent {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n)) (z : List E)
    (σ : GHistory n) (x : Nat) : Prop :=
  ∀ m, (∀ q, (attemptMoves L (realPick L n data) logInvRate m z).Reaches σ q →
      SentRowAt σ q (leafOf L n logInvRate data m x)) ∧
    ∀ a, (attemptMoves L (realPick L n data) logInvRate m z).Follows σ a →
      SentRow σ (leafOf L n logInvRate data m x)

/-- Shifting the masks by masks whose table of no data vanishes at `z` keeps the committed
table's value at `z`. -/
theorem evalWords_committed_addWords [ZkLayoutFacts L] [ZkLayoutM2 L] {n : Nat} (data : Vector K (L.dataLen n)) (z : List E)
    (κ m : Vector K (2 ^ (n + 2)))
    (h : evalWords (L.table (Vector.replicate _ 0) κ) z = 0) :
    evalWords ((realPick L n data).committed (addWords m κ)) z =
      evalWords ((realPick L n data).committed m) z := by
  show evalWords (L.table data (addWords m κ)) z = evalWords (L.table data m) z
  rw [table_add_masks, evalWords_add, h, add_zero]

/-- **A leaf the opening opens is sent**: along an answer to `announce` and a rest that opens the
leaf `x`, the attempt sends it. -/
theorem attemptSent_of_opened {n logInvRate : Nat} (data : Vector K (L.dataLen n)) (o : E)
    (p : Vector E n) (v : E) (z' : List E) (σ' : GHistory n) (x : Nat)
    (hop : OpenedAt (iopPart σ') x) :
    AttemptSent L logInvRate data z' (⟨.announce o, some (p, v, z')⟩ :: σ') x := by
  refine fun m ↦ ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
  · unfold attemptMoves at hreach
    by_cases ho : o = evalWords ((realPick L n data).committed m) z'
    · subst ho
      rw [Rpm.Free.reaches_query_cons_self_iff] at hreach
      obtain ⟨h, mv, rfl, rfl, k, hA⟩ := (reaches_iopMoves_iff _ _ _).mp hreach
      rw [iopPart_liftHistory] at hop
      obtain ⟨ps, hmem, hxps⟩ := hop
      rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
      · exact .inl (hs.lift.cons _)
      · obtain ⟨rfl, -⟩ := Rpm.Free.query.inj hc
        exact .inr ⟨(⟨.announce _, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ::
          liftHistory h₀, ps, _, _, by rw [liftHistory, List.map_append]; rfl, rfl,
          mem_zip_rows _ hxps, rfl⟩
    · exact absurd hreach (Rpm.Free.not_reaches_query_cons_of_ne
        fun h ↦ ho (GMove.announce.inj h))
  · unfold attemptMoves at hfol
    by_cases ho : o = evalWords ((realPick L n data).committed m) z'
    · subst ho
      rw [Rpm.Free.follows_query_cons_self_iff] at hfol
      obtain ⟨h, rfl, hA⟩ := (follows_iopMoves_iff _ _ _).mp hfol
      rw [iopPart_liftHistory] at hop
      obtain ⟨ps, hmem, hxps⟩ := hop
      rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
      · exact hs.lift.cons _
      · exact nomatch hc
    · exact absurd hfol (Rpm.Free.not_follows_query_cons_of_ne
        fun h ↦ ho (GMove.announce.inj h))

/-- **A leaf the opening does not open is hidden**: with good challenges for the leaf that the
rest's moves stay within, shifts of the masks invisible to those challenges (`block_family`) keep
the opening (`tableMoves_add_invisible`). -/
theorem attemptHidden_of_not_opened [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (o : E) (p : Vector E n) (v : E) (z' : List E)
    (σ' : GHistory n) (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) (coins : Level0Coins)
    (hgood : L.good n logInvRate p z' { coins with queries := x :: coins.queries })
    (hwithin : Within coins (iopPart (⟨.announce o, some (p, v, z')⟩ :: σ')))
    (hrange : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    AttemptHidden L logInvRate data z' (⟨.announce o, some (p, v, z')⟩ :: σ') x := by
  obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid.zk
  have hl : zkLevels n logInvRate = first :: rest := by
    simp only [zkLevels, hladder, Option.getD_some]
  obtain ⟨κ₂, hinv₂, hinj₂⟩ := block_family hvalid p z' coins x hgood hx hrange
  refine ⟨Fin 17 → K, inferInstance, κ₂, card_block, fun b m ↦ ?_, hinj₂⟩
  unfold attemptMoves
  rw [evalWords_committed_addWords data z' _ m (hinv₂ b).ood]
  by_cases ho : o = evalWords ((realPick L n data).committed m) z'
  · subst ho
    refine same_query_cons_self ?_
    show Same
      (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList z'
        (L.table data m)))
      (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList z'
        (L.table data (addWords m (κ₂ b))))) σ'
    rw [table_add_masks, hl]
    refine same_iopMoves fun history hh ↦ ?_
    have hw : Within coins history := by
      rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
      exact hwithin
    exact tableMoves_add_invisible first rest hfold _ z' coins _ _ (hinv₂ b) history hw
  · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
      (fun h ↦ ho (GMove.announce.inj h))

/-- **One attempt: the leaf is hidden by a family of shifts or sent.** After an accepted answer
to `plant` whose out-of-domain point `z` has `n + 2` coordinates, none in `K`, and good challenges
for each leaf alone, along a rest of the history whose answer to `announce`, if any, claims the
data's value, gives the point `z` again and has, for each leaf it does not open, good challenges
with that leaf that complete the script's moves. Before an answer to `announce` with a point,
shifts invisible to the leaf's challenges alone keep the attempt; after it, the leaf is opened
(`attemptSent_of_opened`) or not (`attemptHidden_of_not_opened`). -/
theorem attempt_cases [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (z : List E)
    (hz : ∀ leaf < 2 ^ (n - 4 + logInvRate), ∃ (p : Vector E n) (coins : Level0Coins),
      L.good n logInvRate p z coins ∧ coins.queries = [leaf])
    (σ : GHistory n)
    (hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = L.value data p ∧ z' = z ∧
          ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart σ) leaf →
            ∃ coins : Level0Coins,
              L.good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                Within coins (iopPart σ) ∧
                  ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)
    (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) :
    AttemptHidden L logInvRate data z σ x ∨ AttemptSent L logInvRate data z σ x := by
  obtain ⟨p₀, coins₀, hgood₀, hq₀⟩ := hz x hx
  obtain ⟨ε₀, αs₀, qs₀⟩ := coins₀
  obtain rfl : qs₀ = [x] := hq₀
  obtain ⟨κ₁, hinv₁, hinj₁⟩ := block_family hvalid p₀ z ⟨ε₀, αs₀, []⟩ x hgood₀ hx (by simp)
  have hfam₁ : (∀ (b : Fin 17 → K) m, Same (attemptMoves L (realPick L n data) logInvRate m z)
      (attemptMoves L (realPick L n data) logInvRate (addWords m (κ₁ b)) z) σ) →
      AttemptHidden L logInvRate data z σ x :=
    fun hsame ↦ ⟨Fin 17 → K, inferInstance, κ₁, card_block, hsame, hinj₁⟩
  rcases σ with _ | ⟨⟨q, r⟩, σ'⟩
  · refine .inl (hfam₁ fun b m ↦ ?_)
    unfold attemptMoves
    rw [evalWords_committed_addWords data z _ m (hinv₁ b).ood]
    exact same_query_nil
  cases q with
  | plant =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | iop mv =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | announce o =>
    rcases r with _ | ⟨p, v, z'⟩
    · refine .inl (hfam₁ fun b m ↦ ?_)
      unfold attemptMoves
      rw [evalWords_committed_addWords data z _ m (hinv₁ b).ood]
      by_cases ho : o = evalWords ((realPick L n data).committed m) z
      · subst ho
        exact same_query_cons_self (same_refl (.pure ()) _)
      · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
          (fun h ↦ ho (GMove.announce.inj h))
    · obtain ⟨-, rfl, hcoins⟩ := hσ o p v z' List.mem_cons_self
      by_cases hop : OpenedAt (iopPart σ') x
      · exact .inr (attemptSent_of_opened data o p v z' σ' x hop)
      · obtain ⟨coins, hgood, hwithin, hrange⟩ := hcoins x hx hop
        exact .inl (attemptHidden_of_not_opened hvalid data o p v z' σ' x hx coins hgood
          hwithin hrange)

/-- After an accepted answer to `plant`, the strategies on masks and on the masks with a later
table replaced are followed alike: both attempt the first masks. -/
theorem same_strategy_accepted_succ {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (j : Nat) {r : List E × List E}
    (hacc : (r.2.all fun y ↦ !inK y) = true) (τ : GHistory n) :
    ∀ l, Same (gameStrategy L pick logInvRate l) (gameStrategy L pick logInvRate (l.modify (j + 1) g))
      (⟨.plant, r⟩ :: τ)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    simp only [List.modify_succ_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc, ↓reduceIte]
    exact same_refl _ _

/-- After a refused answer to `plant`, the strategies on masks and on the masks with the first
table replaced are followed alike: both go on with the rest. -/
theorem same_strategy_refused_zero {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) {r : List E × List E}
    (hacc : ¬(r.2.all fun y ↦ !inK y) = true) (τ : GHistory n) :
    ∀ l, Same (gameStrategy L pick logInvRate l) (gameStrategy L pick logInvRate (l.modify 0 g))
      (⟨.plant, r⟩ :: τ)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    simp only [List.modify_zero_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc]
    exact same_refl _ _

/-- After an accepted answer to `plant`, a leaf of the first masks hidden in the attempt is
hidden. -/
theorem leafFamily_accepted_zero {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {x : Nat}
    (h : AttemptHidden L logInvRate data r.1 τ x) :
    LeafFamily L logInvRate data (⟨.plant, r⟩ :: τ) 0 x := by
  obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := h
  refine ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
  cases l with
  | nil =>
    simp only [List.modify_nil]
    exact same_refl _ _
  | cons m rest =>
    simp only [List.modify_zero_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc, ↓reduceIte]
    exact hsame t m

/-- After an accepted answer to `plant`, a leaf of the first masks sent in the attempt is sent. -/
theorem leafSent_accepted_zero {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {x : Nat}
    (h : AttemptSent L logInvRate data r.1 τ x) :
    LeafSent L logInvRate data (⟨.plant, r⟩ :: τ) 0 x := by
  refine fun l m hm ↦ ?_
  cases l with
  | nil => exact absurd hm (by simp)
  | cons m₀ rest =>
    obtain rfl : m₀ = m := by simpa using hm
    refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
    · rw [gameStrategy, Rpm.Free.reaches_query_cons_self_iff] at hreach
      simp only [hacc, ↓reduceIte] at hreach
      exact ((h m₀).1 q hreach).cons _
    · rw [gameStrategy, Rpm.Free.follows_query_cons_self_iff] at hfol
      simp only [hacc, ↓reduceIte] at hfol
      exact ((h m₀).2 a hfol).cons _

/-- After a refused answer to `plant`, a leaf of the masks `j` of the rest hidden along the rest of
the history is a leaf of the masks `j + 1` hidden. -/
theorem leafFamily_refused_succ {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {r : List E × List E} (hacc : ¬(r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {j x : Nat}
    (h : LeafFamily L logInvRate data τ j x) :
    LeafFamily L logInvRate data (⟨.plant, r⟩ :: τ) (j + 1) x := by
  obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := h
  refine ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
  cases l with
  | nil =>
    simp only [List.modify_nil]
    exact same_refl _ _
  | cons m rest =>
    simp only [List.modify_succ_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc]
    exact hsame t rest

/-- After a refused answer to `plant`, a leaf of the masks `j` of the rest sent along the rest of
the history is a leaf of the masks `j + 1` sent. -/
theorem leafSent_refused_succ {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {r : List E × List E} (hacc : ¬(r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {j x : Nat}
    (h : LeafSent L logInvRate data τ j x) :
    LeafSent L logInvRate data (⟨.plant, r⟩ :: τ) (j + 1) x := by
  refine fun l m hm ↦ ?_
  cases l with
  | nil => exact absurd hm (by simp)
  | cons m₀ rest =>
    have hm' : rest[j]? = some m := by simpa using hm
    refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
    · rw [gameStrategy, Rpm.Free.reaches_query_cons_self_iff] at hreach
      simp only [hacc] at hreach
      exact ((h rest m hm').1 q hreach).cons _
    · rw [gameStrategy, Rpm.Free.follows_query_cons_self_iff] at hfol
      simp only [hacc] at hfol
      exact ((h rest m hm').2 a hfol).cons _

/-- **An attempt's hypotheses on a history that is not bad**: after an accepted answer `r` to
`plant`, the leaves have good challenges alone at `r.1`, and every later answer to `announce`
claims the data's value, at `r.1`, with good challenges for each leaf the opening does not open. -/
theorem attempt_hyps_of_not_leafBad {n logInvRate : Nat} {data : Vector K (L.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n}
    (hbad : ¬LeafBad L logInvRate data (⟨.plant, r⟩ :: τ)) :
    (∀ leaf < 2 ^ (n - 4 + logInvRate), ∃ (p : Vector E n) (coins : Level0Coins),
      L.good n logInvRate p r.1 coins ∧ coins.queries = [leaf]) ∧
    ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ →
        v = L.value data p ∧ z' = r.1 ∧
          ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf →
            ∃ coins : Level0Coins,
              L.good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                Within coins (iopPart τ) ∧
                  ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf := by
  refine ⟨fun leaf hleaf ↦ ?_, fun o p v z' hmem ↦ ⟨?_, ?_, ?_⟩⟩
  · by_contra hc
    exact hbad (.inr (.inl ⟨r, List.mem_cons_self, hacc, leaf, hleaf, hc⟩))
  · by_contra hv
    exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl hv⟩))
  · by_contra hz'
    exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
      .inr (.inl ⟨r, List.mem_cons_self, hacc, fun h ↦ hz' h.symm⟩)⟩))
  · intro leaf hleaf hop
    by_contra hc
    exact hbad (.inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, leaf, hleaf, hop, hc⟩))

/-- **Each leaf of each masks is hidden by a family of shifts or sent**, along a history that is
not bad. By induction on the history: before an answer to `plant`, every strategy is followed
alike; after an accepted one, the first masks are attempted (`attempt_cases`) and the others kept;
after a refused one, the first masks are kept and the others are the rest's. -/
theorem leaf_cases [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) :
    ∀ τ : GHistory n, ¬LeafBad L logInvRate data τ → ∀ i x : Nat, x < 2 ^ (n - 4 + logInvRate) →
      LeafFamily L logInvRate data τ i x ∨ LeafSent L logInvRate data τ i x
  | [], _, i, x, hx =>
    .inl (leafFamily_of_same hvalid data hx fun g l ↦ same_strategy_nil _ _ g i l)
  | ⟨q, r⟩ :: τ, hbad, i, x, hx => by
    cases q with
    | announce o =>
      exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
        same_strategy_of_ne _ _ g i (q := .announce o) (fun h ↦ nomatch h) r τ l)
    | iop mv =>
      exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
        same_strategy_of_ne _ _ g i (q := .iop mv) (fun h ↦ nomatch h) r τ l)
    | plant =>
      by_cases hacc : (r.2.all fun y ↦ !inK y) = true
      · cases i with
        | succ j =>
          exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
            same_strategy_accepted_succ _ _ g j hacc τ l)
        | zero =>
          obtain ⟨hclause, hσ⟩ := attempt_hyps_of_not_leafBad hacc hbad
          exact (attempt_cases hvalid data r.1 hclause τ hσ x hx).imp
            (leafFamily_accepted_zero hacc) (leafSent_accepted_zero hacc)
      · cases i with
        | zero =>
          exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
            same_strategy_refused_zero _ _ g hacc τ l)
        | succ j =>
          exact (leaf_cases hvalid data τ (fun h ↦ hbad (leafBad_cons_plant r h)) j x hx).imp
            (leafFamily_refused_succ hacc) (leafSent_refused_succ hacc)

/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of one of the masks with probability at most `leafProb`, given that the strategy
reaches the move. -/
theorem leaf_reaches_le [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad L logInvRate data τ) (q : GMove n)
    (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy L (realPick L n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate ρ).Reaches τ q] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.2 q) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).1 q hC)

/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of one of the masks with probability at most `leafProb`, given that the strategy follows
the history to its end. -/
theorem leaf_follows_le [ZkLayoutFacts L] [ZkLayoutM2 L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad L logInvRate data τ) (a : Unit)
    (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy L (realPick L n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves L n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy L (realPick L n data) logInvRate ρ).Follows τ a] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.1 a) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).2 a hC)

end LeanPcs.Zk.Masked

end
