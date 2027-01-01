module

public import VerifierCircuit.Proof.WhirLevelUForwardOpen
public import VerifierCircuit.Proof.WhirLevelUKeptOpen
public import VerifierCircuit.Proof.WhirLevelUQueries
public import VerifierCircuit.Proof.BusGkrUStock

/-! # A level before the last level of a class from an accepting stock step

The head of the level (`levelHead_step`) replays the stock step up to its query openings, and the opening and the end
of the level (`levelTail_forward`) replay the openings (`levelStep_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A stock run keeps its roots as a prefix. -/
theorem stockRun_roots {α : Type} (p : VerifierProgram α) {y : α} {q' : VerifierProgramState} :
    ∀ q, stockRun p q = some (y, q') → q.roots <+: q'.roots := by
  induction p with
  | ret => intro q h; cases h; exact List.prefix_refl _
  | fail => intro q h; cases h
  | read k ih =>
    intro q h
    simp only [stockRun, LeanVM.Protocol.Compile.run] at h
    split at h
    · rename_i x rest _ _
      generalize absorb (m := Id) keccakF1600 q.sponge x dsObserve = sp at h
      exact (ih x _ h :)
    · cases h
  | sample k ih =>
    intro q h
    simp only [stockRun, LeanVM.Protocol.Compile.run] at h
    generalize squeeze (m := Id) keccakF1600 q.sponge = sp at h
    obtain ⟨c, sp⟩ := sp
    exact (ih c _ h :)
  | grind n k ih =>
    intro q h
    simp only [stockRun, LeanVM.Protocol.Compile.run] at h
    split at h
    · rename_i x rest _ _
      generalize absorbNonce (m := Id) keccakF1600 q.sponge x = r at h
      obtain ⟨pow, sp⟩ := r
      dsimp only [bind, Id.run] at h
      split at h
      · exact (ih _ h :)
      · cases h
    · cases h
  | commit h' w k ih =>
    intro q h
    simp only [stockRun, LeanVM.Protocol.Compile.run] at h
    split at h
    · rename_i d rest _ _
      generalize absorb (m := Id) keccakF1600 q.sponge (digestHalves d).1 dsObserve = sp at h
      generalize absorb (m := Id) keccakF1600 sp (digestHalves d).2 dsObserve = sp' at h
      exact (List.prefix_append _ _).trans (ih _ h)
    · cases h
  | query i ps k ih =>
    intro q h
    simp only [stockRun, LeanVM.Protocol.Compile.run] at h
    split at h
    · rename_i root height width row _
      generalize openWith (m := Id) keccakF1600 root height width ps q.proof = o at h
      dsimp only [bind, Id.run] at h
      split at h
      · exact (ih _ _ h :)
      · cases h
    · cases h

/-- A stock run of `sampleQueriesFrom` returns `count` positions. -/
theorem sampleQueriesFrom_length {height count : Nat} (deep : 0 < height ∧ height ≤ 64) {first : E}
    {xs : List Nat} {q q' : VerifierProgramState}
    (run : stockRun (sampleQueriesFrom height count first) q = some (xs, q')) : xs.length = count := by
  rw [sampleQueriesFrom_eq (Nat.div_pos (by omega) deep.1), sampleQueriesAfter] at run
  obtain ⟨rest, q₁, -, run⟩ := stockRun_bind_some run
  cases run
  simp [stockIndices]

/-- The one-hot of a single constant one reads as its value. -/
theorem single_reads (w : Word → UInt64) (n : Nat) :
    OneHotReads w ⟨n, n, [.constant 1]⟩ n := by
  simp [OneHotReads, indicator, eval_constant]

/-- Where the next branch of level `k` is not the constant zero, the folds up to the level and its OOD samples cover
the variables of the top config. -/
theorem oodLength {ladder : Ladder} {top : Config} (htop : ladder.top = some top) (shape : LadderShape ladder)
    {k : Nat} {slot : Level} (hslot : ladder.levels[k]? = some slot) (hk : k < top.folds.length)
    (next : slot.next ≠ .constant 0) : (top.folds.take k).sum + top.folds[k] + slot.ood.length = top.logN := by
  obtain ⟨top', htop', -, -, -, hood⟩ := shape.top
  obtain rfl : top = top' := Option.some.inj (htop.symm.trans htop')
  have htopMem : top ∈ ladder.configs.flatten := by
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? hc⟩
  have hsum := config_sum_le shape htopMem
  have take := List.sum_take_add_sum_drop top.folds (k + 1)
  rw [hood k slot hslot next, classMu, ← List.sum_take_succ _ _ hk]
  omega

/-- The numbers of level `k` of the class `c` that the ladder has: the fold count of the top config, the folds before
the level, the variables and the height of its tree, its query count, which is positive. -/
theorem levelNumbers {ladder : Ladder} {top : Config} (htop : ladder.top = some top) (shape : LadderShape ladder)
    {k : Nat} {slot : Level} (hslot : ladder.levels[k]? = some slot) {c : Config} (hc : c ∈ ladder.configs.flatten)
    (hkc : k < c.folds.length) {l : LeanVM.Parameters.Whir.Level} (hl : c.levels[k]? = some l) :
    top.folds[k]? = some l.fold ∧ c.folds[k]! = l.fold ∧ (top.folds.take k).sum = (c.folds.take k).sum ∧
      classMu c k = c.logN - ((c.folds.take k).sum + l.fold) ∧ classHeight c k = classMu c k + l.logInvRate ∧
      c.queries[k]! = l.queries ∧ 0 < l.queries ∧ 2 ≤ classMu c k ∧ 0 < classHeight c k ∧
      classHeight c k ≤ 64 := by
  obtain ⟨top', htop', -, -, hcfg, -⟩ := shape.top
  obtain rfl : top = top' := Option.some.inj (htop.symm.trans htop')
  obtain ⟨rest, hrest⟩ := (hcfg c hc).1
  have hfold : c.folds[k]? = some l.fold := by simp [Config.folds, hl]
  have foldEq : c.folds[k] = l.fold := (List.getElem?_eq_some_iff.mp hfold).2
  have muEq : classMu c k = c.logN - ((c.folds.take k).sum + l.fold) := by
    rw [classMu, List.sum_take_succ _ _ hkc, foldEq]
  obtain ⟨rate, -, hladder⟩ := shape.stock c hc
  obtain ⟨-, -, -, below, -⟩ := shape.levels k slot hslot c hc hkc
  have := shape.heights slot (List.mem_of_getElem? hslot)
  have := config_sum_le shape hc
  have := List.sum_take_add_sum_drop c.folds (k + 1)
  have mu2 : 2 ≤ classMu c k := by unfold classMu; omega
  have rateEq : c.logInvRates[k]! = l.logInvRate := by simp [Config.logInvRates, hl]
  refine ⟨by rw [← hrest, List.getElem?_append_left hkc, hfold], by simp [Config.folds, hl],
    by rw [← hrest, List.take_append_of_le_length hkc.le], muEq, by rw [classHeight, rateEq],
    by simp [Config.queries, hl], (ladder_levels hladder).2 l (List.mem_of_getElem? hl), mu2, ?_, ?_⟩
  · unfold classHeight
    omega
  · unfold classHeight at below ⊢
    omega

/-- An active level of the class `c` after its head `h`: the opening of its tree from the stock opening of commitment
`k` at the queries `xs`, and the end of the level. The recording reads the stock bytes of the tree from the back of
the proof and ends synchronized with the stock. Where the last bit of the level reads one, the slots past the queries
read as slot 0. -/
theorem levelOpen_forward (merkle : OpenForward) {s : Builder} {t : Transcript} {q q₁ q' : VerifierProgramState}
    (clear : Clear t.sponge) (reads : t.reads = true) (zero : s.constants[(0 : UInt64)]? = some 0) {ladder : Ladder}
    {top : Config} (htop : ladder.top = some top) (shape : LadderShape ladder) (cells : LadderCells ladder s)
    {k : Nat} {slot : Level} (hslot : ladder.levels[k]? = some slot) {c : Config} {lanes : Nat}
    (hL : ∀ w, Agrees w s → LadderReads w ladder c) (hlanes : ∀ w, Agrees w s → OneHotReads w ladder.lanes lanes)
    (lanesValue : ladder.lanes.value = lanes)
    (lanesHigh : 0 < ladder.lanes.high ∧ ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (heightValue : slot.height.value = classHeight c k)
    (inK : LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : slot.active ≠ .constant 0) {state : FoldState}
    (hb : FoldShapeBound top.logN ladder.rounds.length (ladderSlots ladder) state s)
    (hfolds : state.folds.length = (top.folds.take k).sum) (pool : Universal.Merkle.Pool) {ss : WhirState}
    (hm : ∀ w, Agrees w s → LevelMatchU w c lanes k state ss q.roots) (hkc : k < c.folds.length) {count : Nat}
    (hcount : top.folds[k]? = some count) (countEq : c.folds[k]! = count) {h : LevelHead} {u₁ : Transcript}
    {b₁ : Builder} (run₁ : ((levelHead state slot count).run t).run s = some ((h, u₁), b₁))
    (pre₁ : ForwardPrefixU s t b₁ u₁) (sync₁ : Synchronized b₁ u₁ q₁)
    (head₁ : HeadBound slot state.folds.length count h b₁) (roots : q.roots <+: q₁.roots) {xs : List Nat}
    (names₁ : ∀ w, Agrees w b₁ → h.positions.map (eval w) =
      (xs ++ List.replicate (slot.queries.length - xs.length) (xs.headD 0)).map eOfNat ∧
      ∀ x ∈ xs, x < 2 ^ classHeight c k)
    (nonempty : xs ≠ []) {words : List (List K)}
    (stock : stockRun (VerifierProgram.queryOpenings k xs) q₁ = some (words, q')) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder) (node : Nat → Nat → Digest256)
      (leafAt : Nat → List K), ((state.level Universal.Merkle.openings pool ladder k).run t).run s =
        some ((r, u), b) ∧ Synchronized b u q' ∧ Clear u.sponge ∧ u.reads = true ∧
      PrefixU s t b u (prunedBytes node leafAt (classHeight c k) xs) ∧
      (∀ x ∈ xs, x < 2 ^ classHeight c k) ∧
      (∃ rowWords positions, rowWords.value = classRow c lanes k ∧ positions.length = slot.queries.length ∧
        LevelOpened pool r.2 ⟨k, state.root, slot.height, slot.active⟩ rowWords positions (classLeaf c k)
          ⟨k, state.root.map (hints s), classHeight c k, xs, leafAt⟩ node b) ∧
      ∀ w, Agrees w b → eval w slot.last = 1 → SlotCopies w r.1 xs.length := by
  have hslotMem := List.mem_of_getElem? hslot
  have cellsSlot : SlotBound slot s := cells.2.2.2.1 slot hslotMem
  rw [level_eq htop hslot hcount, levelWalk_head]
  have agrees₁ : Agrees (hints b₁) s := pre₁.agrees _ fun _ _ => rfl
  have reads₁ := (hL (hints b₁) agrees₁).levels k slot hslot
  have s₁ := pre₁.size
  have leafEq : classLeaf c k = if k = 0 then 2 ^ count else 3 * 2 ^ count := by
    rw [classLeaf, countEq]
    by_cases k0 : k = 0 <;> simp [k0]
  have rowEq : classRow c lanes k = (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)).value := by
    by_cases k0 : k = 0
    · simp [classRow, k0, lanesValue]
    · simp only [classRow, k0, ↓reduceIte, leafEq]
  have hroot : q₁.roots[k]? = some (state.root.map (hints b₁), slot.height.value,
      if k = 0 then 2 ^ count else 3 * 2 ^ count, (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)).value) := by
    have e := (hm (hints b₁) agrees₁).root
    obtain ⟨tail, htail⟩ := roots
    rw [← htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1, e, heightValue, leafEq, rowEq]
  have hrw : OneHotBound (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)) b₁ := by
    split
    · exact cells.2.2.1.grow s₁
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound _ _
  have rows : 0 < (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)).high ∧ (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)).high ≤ if k = 0 then 2 ^ count else 3 * 2 ^ count := by
    split
    · rename_i k0
      subst k0
      have e : top.folds[0]! = count := by simp [hcount]
      simpa [e] using lanesHigh
    · simp [OneHot.high]
  have row : OneHotReads (hints b₁) (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)) (if k = 0 then ladder.lanes else
      (⟨if k = 0 then 2 ^ count else 3 * 2 ^ count, if k = 0 then 2 ^ count else 3 * 2 ^ count,
        [.constant 1]⟩ : OneHot)).value := by
    split
    · rw [lanesValue]
      exact hlanes _ agrees₁
    · exact single_reads _ _
  obtain ⟨r, u, b, node, leafAt, run₂, sync₂, clear₂, reads₂, pre₂, opened, copies⟩ := levelTail_forward merkle
    sync₁ ((levelHead_clear state slot count).run run₁ clear) (pre₁.reads.trans reads)
    (KeepsPorts.eq (inv := zeroCached) (levelHead_zero state slot count t) run₁ zero) state pool slot k count
    top.logN _ _ h stock hroot rfl head₁ (hb.grow s₁) (shape.slots slot hslotMem).2
    (fun hlam => by
      rw [head₁.folds.2, head₁.ood.2, hfolds, ← (List.getElem?_eq_some_iff.mp hcount).2]
      exact oodLength htop shape hslot (List.getElem?_eq_some_iff.mp hcount).1 fun h0 => hlam (head₁.lambda.2 h0))
    (cellsSlot.grow s₁) inK.1 inK.2 (shape.heights slot hslotMem) hrw rows
    ((List.getElem?_eq_some_iff.mp hslot).1.trans_le shape.numbers) hnot
    (by rw [reads₁.active, ite_eq_left hkc]) (heightValue ▸ reads₁.height hkc) row nonempty
    (heightValue ▸ (names₁ (hints b₁) fun _ _ => rfl).2)
    (by rw [head₁.positions.2]; exact (names₁ (hints b₁) fun _ _ => rfl).1)
  have prefix₂ := pre₁.toPrefixU.trans pre₂
  rw [List.append_nil, ← rowEq, heightValue] at prefix₂
  have sameRoot : state.root.map (hints b₁) = state.root.map (hints s) := by
    have e := (hm (hints b₁) agrees₁).root.symm.trans (hm (hints s) fun _ _ => rfl).root
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact e.1
  refine ⟨r, u, b, node, leafAt, (walk_bind_run run₁).trans run₂, sync₂, clear₂,
    reads₂.trans (pre₁.reads.trans reads), prefix₂, (names₁ (hints b₁) fun _ _ => rfl).2,
    ⟨_, h.positions, rowEq.symm, head₁.positions.2, ?_⟩, fun w hw one => ?_⟩
  · rw [leafEq, ← heightValue, ← sameRoot]
    exact opened
  · have ws : Agrees w s := pre₁.agrees w (pre₂.agrees w hw)
    exact copies w hw one (hm w ws).values (hm w ws).normalized

/-- A level before the last level of the class `c`, from an accepting stock step. The recording reads the stock bytes
of the tree of the level from the back of the proof and ends synchronized with the stock. -/
theorem levelStep_forward (queries : QueriesForward) (merkle : OpenForward) {s : Builder} {t : Transcript}
    {q q' : VerifierProgramState} (sync : Synchronized s t q) (clear : Clear t.sponge) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) {ladder : Ladder} {top : Config} (htop : ladder.top = some top)
    (shape : LadderShape ladder) (cells : LadderCells ladder s) {k : Nat} {slot : Level}
    (hslot : ladder.levels[k]? = some slot) {c : Config} (hc : c ∈ ladder.configs.flatten) {lanes : Nat}
    (hL : ∀ w, Agrees w s → LadderReads w ladder c) (hlanes : ∀ w, Agrees w s → OneHotReads w ladder.lanes lanes)
    (lanesValue : ladder.lanes.value = lanes)
    (lanesHigh : 0 < ladder.lanes.high ∧ ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (heightValue : slot.height.value = classHeight c k)
    (inK : LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : slot.active ≠ .constant 0) {state : FoldState}
    (hb : FoldShapeBound top.logN ladder.rounds.length (ladderSlots ladder) state s)
    (hfolds : state.folds.length = (top.folds.take k).sum) (pool : Universal.Merkle.Pool) {ss ss' : WhirState}
    (hm : ∀ w, Agrees w s → LevelMatchU w c lanes k state ss q.roots) (hk : k + 1 < c.folds.length)
    {l next : LeanVM.Parameters.Whir.Level} (hl : c.levels[k]? = some l)
    (stock : stockRun (stockStep c.logN k l next ss) q = some (ss', q')) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder) (node : Nat → Nat → Digest256)
      (leafAt : Nat → List K) (xs : List Nat), ((state.level Universal.Merkle.openings pool ladder k).run t).run s =
        some ((r, u), b) ∧ Synchronized b u q' ∧ Clear u.sponge ∧ u.reads = true ∧
      PrefixU s t b u (prunedBytes node leafAt (classHeight c k) xs) ∧
      xs.length = c.queries[k]! ∧ (∀ x ∈ xs, x < 2 ^ classHeight c k) ∧
      ∃ rowWords positions, rowWords.value = classRow c lanes k ∧ positions.length = slot.queries.length ∧
        LevelOpened pool r.2 ⟨k, state.root, slot.height, slot.active⟩ rowWords positions (classLeaf c k)
          ⟨k, state.root.map (hints s), classHeight c k, xs, leafAt⟩ node b := by
  have hkc : k < c.folds.length := by omega
  obtain ⟨hcount, countEq, takeFolds, muEq, depthEq, queriesEq, positive, -, deep⟩ :=
    levelNumbers htop shape hslot hc hkc hl
  have at_s := hm (hints s) fun _ _ => rfl
  have hslotMem := List.mem_of_getElem? hslot
  obtain ⟨room₁, room₂, -, -, room₃, room₄, -⟩ := shape.levels k slot hslot c hc hkc
  unfold stockStep at stock
  obtain ⟨⟨alphas, claim⟩, q₀, h₀, h₁⟩ := stockRun_bind_some stock
  have alphasLength : alphas.length = l.fold := by simpa using stockSumcheck_length _ _ _ h₀
  have mu : c.logN - (ss.alphas ++ alphas).length = classMu c k := by
    rw [List.length_append, at_s.alphas, List.length_map, hfolds, alphasLength, takeFolds, muEq]
  dsimp only at h₁
  rw [mu, ← depthEq, ← queriesEq, sampleQueries_first _ (queriesEq ▸ positive)] at h₁
  obtain ⟨_, q₁, hc₁, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨ood, q₂, hc₂, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨value, q₃, hc₃, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨_, q₄, hc₄, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨xs, q₅, hc₅, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨first, q₄', hf, hxs⟩ := stockRun_bind_some hc₅
  obtain ⟨lam, q₆, hc₆, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨words, q₇, hc₇, h₁⟩ := stockRun_bind_some h₁
  obtain rfl : q₇ = q' := (Prod.mk.inj (Option.some.inj h₁)).2
  have headRun : stockRun (do
      let r ← LeanVM.Protocol.Verifier.sumcheck ss.claim 3 (List.replicate l.fold none)
      let n ← stockNext (levelHeight (classMu c k) next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold) (classMu c k)
      let xs ← sampleQueriesFrom (classHeight c k) c.queries[k]! n.2.2
      let lam ← VerifierProgram.sampleChallenge
      Pure.pure (r, n, xs, lam)) q = some (((alphas, claim), (ood, value, first), xs, lam), q₆) := by
    have pureRun {α : Type} (x : α) (σ : VerifierProgramState) : stockRun (Pure.pure x) σ = some (x, σ) := rfl
    simp only [stockNext, stockRun_bind, h₀, hc₁, hc₂, hc₃, hc₄, hf, hxs, hc₆, pureRun, Option.bind_some]
  obtain ⟨h, u₁, b₁, run₁, pre₁, sync₁, head₁, names₁⟩ := (levelHead_step queries clear hb.claim
    (fun w hw => (hm w hw).claim.symm) hb.folds hb.root (cells.2.2.2.1 slot hslotMem)
    (fun w hw => (hL w hw).levels k slot hslot) hk (shape.heads slot hslotMem) (shape.counts slot hslotMem).symm
    ⟨room₁, room₂, room₃, room₄ hk⟩ (queriesEq ▸ positive) deep
    (levelHeight (classMu c k) next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)).replay sync headRun
  have xsLength := sampleQueriesFrom_length deep hxs
  obtain ⟨r, u, b, node, leafAt, run, sync', clear', reads', prefix', below, opened, -⟩ :=
    levelOpen_forward merkle clear reads zero htop shape cells hslot hL hlanes lanesValue lanesHigh heightValue inK hnot
    hb hfolds pool hm hkc hcount countEq run₁ pre₁ sync₁ head₁ (stockRun_roots _ q headRun) (xs := xs) names₁
    (fun h0 => by rw [h0, List.length_nil, queriesEq] at xsLength; omega) hc₇
  exact ⟨r, u, b, node, leafAt, xs, run, sync', clear', reads', prefix', xsLength, below, opened⟩

end VerifierCircuit.Proof
