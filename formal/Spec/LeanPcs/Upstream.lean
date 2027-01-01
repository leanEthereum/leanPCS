module

public import Spec.LeanPcs.Verifier

/-!
# The leanPCS verifier against upstream's

At the rate `1/2` the verifier is upstream's (`verifyWith_logInvRate`), and so is the verifier on
bytes (`verifyBytesWith_logInvRate`). The two programs of the levels differ only in their results
and in the rows of level `0`: upstream appends zero lanes to a row short of `2^(ℓ_0)` words. The
run opens level `0` with rows of `lanes = 2^(ℓ_0)` words (`openWith_bind`), so that these zero lanes
are empty (`lanesOf_of_length`).
-/

@[expose] public section

namespace Spec.LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile

/-- At the rate `1/2` the claim that `bytes` encode is upstream's (`Claim.decode`). -/
theorem decodeClaim_logInvRate (bytes : Bytes) :
    (decodeClaim _root_.LeanPcs.logInvRate bytes).map
        (fun decoded ↦ (⟨decoded.2.1, decoded.2.2.point.toList, decoded.2.2.value⟩ :
          _root_.LeanPcs.Claim)) =
      _root_.LeanPcs.Claim.decode bytes := by
  have hValid (n : Nat) : Shape.Valid ⟨n, _root_.LeanPcs.logInvRate⟩ ↔ _root_.LeanPcs.ValidSize n := by
    simp [Shape.Valid, _root_.LeanPcs.ValidSize, _root_.LeanPcs.logInvRate]
  have hPoint (n : Nat) (data : Bytes) :
      (Vector.ofFn fun j : Fin n ↦ elementOfBytes ((data.drop (24 * j)).take 24)).toList =
        (List.range n).map fun k ↦ elementOfBytes ((data.drop (24 * k)).take 24) := by
    apply List.ext_getElem <;> simp
  unfold decodeClaim _root_.LeanPcs.Claim.decode
  rcases bytes with _ | ⟨b0, _ | ⟨n, rest⟩⟩
  · rfl
  · rfl
  · dsimp only
    cases takeBytes 40 rest with
    | none => rfl
    | some taken =>
      simp only [Option.bind_eq_bind, Option.bind_some, claimBytes_eq_encode, hValid, hPoint]
      by_cases hCheck : _root_.LeanPcs.ValidSize n.toNat ∧
          (⟨⟨digestOfBytes taken.1⟩, (List.range n.toNat).map
            (fun k ↦ elementOfBytes ((taken.2.drop (24 * k)).take 24)),
            elementOfBytes ((taken.2.drop (24 * n.toNat)).take 24)⟩ : _root_.LeanPcs.Claim).encode =
            b0 :: n :: rest
      · simp [guard, hCheck]
        exact hPoint _ _
      · simp [guard, hCheck]
        rfl

/-! ## The simulation -/

/-- Two programs with the same reads, samples, grinds, commitments and queries. Their results may
differ, and after an opening of commitment `0` they need to agree only on rows of `width` words. -/
private inductive Sim {A B : Type} (width : Nat) : VerifierProgram A → VerifierProgram B → Prop
  | ret (a : A) (b : B) : Sim width (.ret a) (.ret b)
  | fail : Sim width .fail .fail
  | read {k : E → VerifierProgram A} {k' : E → VerifierProgram B} :
      (∀ x, Sim width (k x) (k' x)) → Sim width (.read k) (.read k')
  | sample {k : E → VerifierProgram A} {k' : E → VerifierProgram B} :
      (∀ x, Sim width (k x) (k' x)) → Sim width (.sample k) (.sample k')
  | grind (bits : Nat) {k : VerifierProgram A} {k' : VerifierProgram B} :
      Sim width k k' → Sim width (.grind bits k) (.grind bits k')
  | commit (height columns : Nat) {k : VerifierProgram A} {k' : VerifierProgram B} :
      Sim width k k' → Sim width (.commit height columns k) (.commit height columns k')
  | query (i : Nat) (positions : List Nat) {k : List (List K) → VerifierProgram A}
      {k' : List (List K) → VerifierProgram B} :
      (∀ rows, (i = 0 → ∀ row ∈ rows, row.length = width) → Sim width (k rows) (k' rows)) →
      Sim width (.query i positions k) (.query i positions k')

private theorem sim_bind {width : Nat} {A B C : Type} (p : VerifierProgram C)
    {f : C → VerifierProgram A} {g : C → VerifierProgram B} (h : ∀ c, Sim width (f c) (g c)) :
    Sim width (p >>= f) (p >>= g) := by
  induction p with
  | ret c => exact h c
  | fail => exact .fail
  | read k ih => exact .read ih
  | sample k ih => exact .sample ih
  | grind bits k ih => exact .grind bits ih
  | commit height columns k ih => exact .commit height columns ih
  | query i positions k ih => exact .query i positions fun rows _ ↦ ih rows

private theorem sim_queryOpenings {width : Nat} {A B : Type} (i : Nat) (positions : List Nat)
    {f : List (List K) → VerifierProgram A} {g : List (List K) → VerifierProgram B}
    (h : ∀ rows, (i = 0 → ∀ row ∈ rows, row.length = width) → Sim width (f rows) (g rows)) :
    Sim width (VerifierProgram.queryOpenings i positions >>= f)
      (VerifierProgram.queryOpenings i positions >>= g) :=
  .query i positions h

private theorem sim_require {width : Nat} {A B : Type} {c c' : Bool} (hc : c = c')
    {f : Unit → VerifierProgram A} {g : Unit → VerifierProgram B} (h : ∀ u, Sim width (f u) (g u)) :
    Sim width (VerifierProgram.require (c = true) >>= f) (VerifierProgram.require (c' = true) >>= g) := by
  subst hc
  exact sim_bind _ h

private theorem sim_require_pure {width : Nat} {A : Type} (c : Prop) [Decidable c] (a : A) :
    Sim width (do VerifierProgram.require c; pure a) (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact .ret a ()
  · simp only [hc, ↓reduceIte]
    exact .fail

private theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x (by simp), ih fun y hy ↦ h y (by simp [hy])]

private theorem zipWith_congr_mem {α β γ : Type} {l : List α} {l' : List β} {f g : α → β → γ}
    (h : ∀ x ∈ l, ∀ y, f x y = g x y) : List.zipWith f l l' = List.zipWith g l l' := by
  induction l generalizing l' with
  | nil => rfl
  | cons x l ih =>
    cases l' with
    | nil => rfl
    | cons y l' =>
      simp only [List.zipWith_cons_cons, h x (by simp) y, ih fun x hx ↦ h x (by simp [hx])]

/-! ## The levels -/

/-- A row of `2^fold` words needs none of the zero lanes that upstream's `lanesOf` appends at level
`0`. -/
theorem lanesOf_of_length {index fold : Nat} {row : List K} (h : index = 0 → row.length = 2 ^ fold) :
    (if index = 0 then row.map ofK else extRow row) = lanesOf index fold row := by
  unfold lanesOf
  split
  · next h0 => simp [h h0]
  · rfl

/-- The local levels simulate upstream's, if level `0` folds `2^fold = width` words. -/
private theorem whirLevels_sim (logN laneFolds : Nat) (evaluateBasis : List E → E) (width : Nat)
    (levels : List Level) : ∀ (index : Nat) (s : WhirState),
      (index = 0 → ∀ level ∈ levels.head?, 2 ^ level.whir.fold = width) →
      Sim width (Spec.LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s)
        (_root_.LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s) := by
  induction levels with
  | nil =>
    intro index s _
    rw [Spec.LeanPcs.whirLevels, _root_.LeanPcs.whirLevels]
    exact .fail
  | cons head rest ih =>
    intro index s hWidth
    obtain ⟨level, foldGrindingBits⟩ := head
    have hFold : index = 0 → 2 ^ level.fold = width := fun h0 ↦ hWidth h0 _ rfl
    rw [Spec.LeanPcs.whirLevels, _root_.LeanPcs.whirLevels]
    refine sim_bind _ fun pair ↦ ?_
    obtain ⟨alphas, claim⟩ := pair
    dsimp only
    rcases rest with _ | ⟨⟨next, nextBits⟩, rest⟩
    · dsimp only
      refine sim_bind _ fun folded ↦ sim_bind _ fun _ ↦ sim_bind _ fun queries ↦ ?_
      refine sim_queryOpenings _ _ fun words hWords ↦ ?_
      have hLanes : ∀ row ∈ words,
          (if index = 0 then row.map ofK else extRow row) = lanesOf index level.fold row :=
        fun row hRow ↦ lanesOf_of_length fun h0 ↦ (hWords h0 row hRow).trans (hFold h0).symm
      refine sim_require ?_ fun _ ↦ sim_bind _ fun pair ↦ ?_
      · refine all_congr_mem ?_
        rintro ⟨query, row⟩ hx
        dsimp only
        simp only [hLanes row (List.of_mem_zip hx).2]
      · obtain ⟨tail, claim⟩ := pair
        exact sim_require_pure _ _
    · dsimp only
      refine sim_bind _ fun _ ↦ sim_bind _ fun oodPoint ↦ sim_bind _ fun oodValue ↦
        sim_bind _ fun _ ↦ sim_bind _ fun queries ↦ sim_bind _ fun lam ↦ ?_
      refine sim_queryOpenings _ _ fun words hWords ↦ ?_
      have hLanes : ∀ row ∈ words,
          (if index = 0 then row.map ofK else extRow row) = lanesOf index level.fold row :=
        fun row hRow ↦ lanesOf_of_length fun h0 ↦ (hWords h0 row hRow).trans (hFold h0).symm
      have hBatched := zipWith_congr_mem (l := words) (l' := powers lam queries.length)
        (f := fun row queryWeight ↦ queryWeight *
          foldRow (if index = 0 then row.map ofK else extRow row) alphas)
        (g := fun row queryWeight ↦ queryWeight * foldRow (lanesOf index level.fold row) alphas)
        fun row hRow _ ↦ by simp only [hLanes row hRow]
      rw [hBatched]
      exact ih (index + 1) _ fun h ↦ absurd h (Nat.succ_ne_zero index)

/-! ## The openings -/

private theorem takeWords_length (n : Nat) (bytes : Bytes) {words : List K} {rest : Bytes}
    (h : takeWords n bytes = some (words, rest)) : words.length = n := by
  induction n generalizing bytes words rest with
  | zero =>
    simp only [takeWords, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | succ n ih =>
    simp only [takeWords, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨word, bytes'⟩, -, ⟨⟨words', rest'⟩, hWords, hEq⟩⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hEq
    rw [← hEq.1, List.length_cons, ih _ hWords]

private theorem takeRowBack_length {n : Nat} {bytes : Bytes} {words : List K} {rest : Bytes}
    (h : takeRowBack n bytes = some (words, rest)) : words.length = n := by
  simp only [takeRowBack, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨row, rest'⟩, -, ⟨⟨words', rest''⟩, hWords, hEq⟩⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hEq
  rw [← hEq.1]
  exact takeWords_length _ _ hWords

/-- The leaves that `openWith` reads: one of `columns` words at each position. -/
private theorem leaves_of_foldlM (columns : Nat) (distinct : List Nat) :
    ∀ (acc : List (Nat × List K)) (bytes : Bytes) {leaves : List (Nat × List K)} {rest : Bytes},
      distinct.foldlM (m := Option) (init := (acc, bytes)) (fun (acc, bytes) q ↦
          (takeRowBack columns bytes).map fun (words, bytes) ↦ (acc ++ [(q, words)], bytes)) =
        some (leaves, rest) →
      (∀ e ∈ acc, e.2.length = columns) →
      (∀ e ∈ acc, e ∈ leaves) ∧ (∀ q ∈ distinct, ∃ e ∈ leaves, e.1 = q) ∧
        ∀ e ∈ leaves, e.2.length = columns := by
  induction distinct with
  | nil =>
    intro acc bytes leaves rest h hAcc
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun e he ↦ he, by simp, hAcc⟩
  | cons q distinct ih =>
    intro acc bytes leaves rest h hAcc
    simp only [List.foldlM_cons] at h
    rcases hRow : takeRowBack columns bytes with _ | ⟨words, bytes'⟩
    · simp [hRow] at h
    · simp only [hRow, Option.map_some] at h
      have hWords := takeRowBack_length hRow
      obtain ⟨hKeep, hAll, hLength⟩ := ih (acc ++ [(q, words)]) bytes' h (by
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact hAcc e he
        · simp only [List.mem_singleton] at he
          subst he
          exact hWords)
      refine ⟨fun e he ↦ hKeep e (List.mem_append_left _ he), ?_, hLength⟩
      intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact ⟨(q', words), hKeep _ (by simp), rfl⟩
      · exact hAll q' hq'

section Run

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- A continuation of `openWith` sees only leaves of `columns` words. -/
private theorem openWith_bind {C : Type} (root : Digest320) (height columns : Nat)
    (positions : List Nat) (bytes : Bytes) {F G : Option (List _root_.LeanPcs.Opening × Bytes) → M C}
    (hNone : F none = G none)
    (hSome : ∀ openings rest, (∀ opening ∈ openings, opening.leaf.length = columns) →
      F (some (openings, rest)) = G (some (openings, rest))) :
    (_root_.LeanPcs.openWith π root height columns positions bytes >>= F) =
      (_root_.LeanPcs.openWith π root height columns positions bytes >>= G) := by
  unfold _root_.LeanPcs.openWith
  dsimp only
  split
  · simp only [pure_bind]
    exact hNone
  · next leaves bytes' hLeaves =>
    obtain ⟨-, hAll, hLength⟩ := leaves_of_foldlM columns _ [] bytes hLeaves (by simp)
    simp only [bind_assoc]
    congr 1
    funext nodes
    congr 1
    funext climbed
    rcases climbed with _ | ⟨levels, top, bytes''⟩
    · simp only [pure_bind]
      exact hNone
    · dsimp only
      split
      · simp only [pure_bind]
        refine hSome _ _ ?_
        simp only [List.mem_map]
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨e, he, hq'⟩ := hAll q (List.mem_mergeSort.2 (List.mem_eraseDups.2 hq))
        rcases hFind : leaves.find? (fun leaf ↦ decide (leaf.1 = q)) with _ | found
        · simp only [List.find?_eq_none] at hFind
          exact absurd hq' (by simpa using hFind e he)
        · simp only [hFind, Option.map_some, Option.getD_some]
          exact hLength _ (List.mem_of_find?_eq_some hFind)
      · simp only [pure_bind]
        exact hNone

/-- Simulating programs run alike up to their results, if commitment `0` has leaves of `width`
words. -/
private theorem run_sim {width : Nat} {A B C : Type} {p : VerifierProgram A}
    {q : VerifierProgram B} (hpq : Sim width p q) (K1 : Option (A × LeanPcsState) → M C)
    (K2 : Option (B × LeanPcsState) → M C) (hNone : K1 none = K2 none)
    (hSome : ∀ a b s, K1 (some (a, s)) = K2 (some (b, s))) :
    ∀ s : LeanPcsState, s.roots.head?.map (·.2.2) = some width →
      (_root_.LeanPcs.run π p s >>= K1) = (_root_.LeanPcs.run π q s >>= K2) := by
  induction hpq with
  | ret a b =>
    intro s _
    simp only [_root_.LeanPcs.run, pure_bind]
    exact hSome a b s
  | fail =>
    intro s _
    simp only [_root_.LeanPcs.run, pure_bind]
    exact hNone
  | @read k k' _ ih =>
    intro s hs
    simp only [_root_.LeanPcs.run]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | _ <;>
      simp only [pure_bind, bind_assoc, hNone]
    congr 1
    funext sponge
    exact ih x _ hs
  | @sample k k' _ ih =>
    intro s hs
    simp only [_root_.LeanPcs.run, bind_assoc]
    congr 1
    funext pair
    obtain ⟨c, sponge⟩ := pair
    exact ih c _ hs
  | @grind bits k k' _ ih =>
    intro s hs
    simp only [_root_.LeanPcs.run]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | _ <;>
      simp only [pure_bind, bind_assoc, hNone]
    congr 1
    funext pair
    obtain ⟨pow, sponge⟩ := pair
    dsimp only
    split
    · exact ih _ hs
    · simp only [pure_bind, hNone]
  | @commit height columns k k' _ ih =>
    intro s hs
    simp only [_root_.LeanPcs.run]
    rcases takeRoot s.proof with _ | ⟨root, low, high, rest⟩ <;>
      rcases s.sponge.ground with _ | _ <;> simp only [pure_bind, bind_assoc, hNone]
    congr 1
    funext sponge
    congr 1
    funext sponge'
    refine ih _ ?_
    rcases hHead : s.roots.head? with _ | head
    · simp [hHead] at hs
    · simpa [List.head?_append, hHead] using hs
  | @query i positions k k' _ ih =>
    intro s hs
    simp only [_root_.LeanPcs.run]
    rcases hRoot : s.roots[i]? with _ | ⟨root, height, columns⟩
    · simp only [pure_bind, hNone]
    · simp only [bind_assoc]
      refine openWith_bind π root height columns positions s.proof
        (by simp only [pure_bind, hNone]) fun openings rest hOpenings ↦ ?_
      refine ih _ ?_ _ hs
      intro h0 row hRow
      subst h0
      rw [List.head?_eq_getElem?, hRoot] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      simp only [List.mem_map] at hRow
      obtain ⟨opening, hOpening, rfl⟩ := hRow
      rw [hOpenings opening hOpening, hs]

end Run

/-! ## The verifier -/

/-- The first level of upstream's ladder folds `Whir.initialFold` variables. -/
private theorem ladder_head_fold {n : Nat} {first : Level} {rest : List Level}
    (h : _root_.LeanPcs.ladder n = some (first :: rest)) :
    first.whir.fold = LeanVM.Parameters.Whir.initialFold := by
  unfold _root_.LeanPcs.ladder _root_.LeanPcs.ladderShape at h
  split at h
  · dsimp only at h
    split at h
    · revert h
      generalize _root_.LeanPcs.queryTable.getD (n - _root_.LeanPcs.minVariables) [] = queries
      generalize _root_.LeanPcs.foldGrindingTable.getD (n - _root_.LeanPcs.minVariables) [] = bits
      intro h
      rcases queries with _ | ⟨queries, _⟩ <;> rcases bits with _ | ⟨bits, _⟩
      · simp at h
      · simp at h
      · simp at h
      · simp only [List.zip_cons_cons, List.zipWith_cons_cons, Option.some.injEq,
          List.cons.injEq] at h
        rw [← h.1]
    · simp at h
  · simp at h

/-- The claim that `decodeClaim` reads has the rate exponent that it is given. -/
private theorem decodeClaim_logInvRate_eq {logInvRate : Nat} {bytes : Bytes}
    {decoded : (shape : Shape) × Commitment × PcsClaim shape.n}
    (h : decodeClaim logInvRate bytes = some decoded) : decoded.1.logInvRate = logInvRate := by
  unfold decodeClaim at h
  rcases bytes with _ | ⟨b0, _ | ⟨n, rest⟩⟩
  · cases h
  · cases h
  · dsimp only at h
    cases hTake : takeBytes 40 rest with
    | none => simp [hTake] at h
    | some taken =>
      simp only [hTake, guard, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at h
        rw [← h]
      · cases h

section Verify

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- **At the rate `1/2` the verifier is upstream's**: it accepts an opening of a claim if and only
if upstream's verifier (`verifyReadWith`) accepts it. -/
theorem verifyWith_logInvRate (n : Nat) (commitment : Commitment) (claim : PcsClaim n)
    (proof : Proof) :
    verifyWith π ⟨n, _root_.LeanPcs.logInvRate⟩ commitment claim proof =
      (do pure (← _root_.LeanPcs.verifyReadWith π
        ⟨commitment, claim.point.toList, claim.value⟩ proof).isSome) := by
  have hLength : claim.point.toList.length = n := by simp
  unfold verifyWith verifyFoldsWith _root_.LeanPcs.verifyReadWith
  simp only [ladder_logInvRate, hLength]
  rcases hLadder : _root_.LeanPcs.ladder n with _ | ⟨_ | ⟨first, rest⟩⟩
  · simp only [pure_bind, Option.isSome_none]
  · simp only [pure_bind, Option.isSome_none]
  · have hFirst := ladder_head_fold hLadder
    simp only [bind_assoc, claimSeedWith_eq]
    congr 1
    funext seed
    refine run_sim π (whirLevels_sim _ _ _ _root_.LeanPcs.lanes (first :: rest) 0 _ ?_) _ _
      (by simp only [pure_bind, Option.isSome_none]) ?_ _ rfl
    · intro _ level hLevel
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hLevel
      rw [← hLevel, hFirst]
      rfl
    · intro folds read s
      simp only [pure_bind]
      cases s.proof.isEmpty <;> rfl

/-- **At the rate `1/2` the verifier on bytes is upstream's** (`verifyBytesWith`). -/
theorem verifyBytesWith_logInvRate (bytes proof : Bytes) :
    verifyBytesWith π _root_.LeanPcs.logInvRate bytes proof =
      _root_.LeanPcs.verifyBytesWith π bytes proof := by
  have hDecode := decodeClaim_logInvRate bytes
  unfold verifyBytesWith _root_.LeanPcs.verifyBytesWith
  rcases hd : decodeClaim _root_.LeanPcs.logInvRate bytes with _ | ⟨⟨n, logInvRate⟩, commitment, claim⟩
  · rw [hd, Option.map_none] at hDecode
    rw [← hDecode]
  · have hRate : logInvRate = _root_.LeanPcs.logInvRate := decodeClaim_logInvRate_eq hd
    rw [hd, Option.map_some] at hDecode
    rw [← hDecode]
    subst hRate
    exact verifyWith_logInvRate π n commitment claim proof

end Verify

end Spec.LeanPcs

end
