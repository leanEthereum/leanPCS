module

public import VerifierCircuit.Proof.WhirLevelUForwardLoop
public import VerifierCircuit.Proof.WhirLevelUForwardEnd
import VerifierCircuit.Proof.WhirLevelULadderLevel
public import VerifierCircuit.Proof.WhirOpeningUKept
public import VerifierCircuit.Proof.WhirLevelUFacts

/-! # The levels and the last part of the opening from an accepting stock run

An induction over the levels from `k` on (`levels_forwardU`) joins the runs of `level_forwardU`. The part after the
levels (`last_forwardU`) closes the stock run (`levelsAndLast_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- Two lists with pointwise permuted images have permuted flat images. -/
private theorem perm_flatMap {α β γ : Type} {f : α → List γ} {g : β → List γ} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → (f x).Perm (g y)) → (xs.flatMap f).Perm (ys.flatMap g)
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, hl, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h 0 x y rfl rfl).append (perm_flatMap (by simpa using hl) fun i x y hx hy => h (i + 1) x y hx hy)

/-- The levels from `k` on, from an accepting stock run of the class `c`. -/
private theorem levels_forwardU (queries : QueriesForward) (merkle : OpenForward) (kept : OpenKept)
    (opening : Universal.Opening) {top : Config} (htop : opening.ladder.top = some top)
    (shape : LadderShape opening.ladder) {c : Config} {lanes : Nat} {G : List E → E}
    (hc : c ∈ opening.ladder.configs.flatten) (lanesValue : opening.ladder.lanes.value = lanes)
    (lanesHigh : 0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (lanesTop : opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) (hle : lanes ≤ 2 ^ c.folds[0]!)
    (heights : ∀ i slot, opening.ladder.levels[i]? = some slot → i < c.folds.length →
      slot.height.value = classHeight c i)
    (deepAll : ∀ slot ∈ opening.ladder.levels, slot.height.value ≤ 64)
    (inK : ∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0) {q' : VerifierProgramState} :
    ∀ (n k : Nat) (st : FoldState) (pool : Universal.Merkle.Pool) {s : Builder} {t : Transcript}
      {q : VerifierProgramState}, k + n = opening.ladder.levels.length → Synchronized s t q → Clear t.sponge →
      t.reads = true → s.constants[(0 : UInt64)]? = some 0 → LadderCells opening.ladder s →
      (∀ w, Agrees w s → LadderReads w opening.ladder c ∧ OneHotReads w opening.ladder.lanes lanes) →
      FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s →
      st.folds.length = (top.folds.take k).sum → PoolBoundU pool s → pool.openings.size = k →
      StockAt c lanes G k st s q q' →
      ∃ r u b back, (((List.range' k n).foldlM (m := Walk)
          (fun ((state, pool) : FoldState × Universal.Merkle.Pool) level =>
            FoldState.level state Universal.Merkle.openings pool opening.ladder level) (st, pool)).run t).run s =
          some ((r, u), b) ∧
        Clear u.sponge ∧ PrefixU s t b u back ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) r.1 b ∧
        PoolBoundU r.2 b ∧ pool.openings.toList <+: r.2.openings.toList ∧
        r.2.openings.size = pool.openings.size + n ∧ r.2.takes.size = pool.takes.size + n ∧
        r.2.gives.size = pool.gives.size + ((opening.ladder.levels.drop k).map (·.queries.length)).sum ∧
        (∃ q₁, Synchronized b u q₁ ∧ StockAt c lanes G (k + n) r.1 b q₁ q') ∧
        ∃ (nodess : List (List Universal.Merkle.Node)) (node : Nat → Nat → Nat → Digest256) (backs : List Bytes),
          nodess.length = n ∧ backs.length = n ∧ back = backs.reverse.flatten ∧
          r.2.nodes = pool.nodes ++ nodess.flatten.toArray ∧
          ∀ w, Agrees w b → ∃ parts : List (HashPool.Pool K K), parts.length = n ∧ AddsAll w pool r.2 parts ∧
            ∀ i part, parts[i]? = some part →
              (∃ o, r.2.openings[pool.openings.size + i]? = some o ∧ LevelOpening w c lanes (k + i) o part) ∧
              PartFacts w c lanes (k + i) (nodess.getD i []) (node (k + i)) (backs.getD i []) part := by
  intro n
  induction n with
  | zero =>
    intro k st pool s t q hk sync clear reads zero _ _ hb _ hpool _ stock
    have drop : opening.ladder.levels.drop k = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨(st, pool), t, s, [], rfl, clear, ⟨le_rfl, fun _ h => h, rfl, [], [], by simp, by simp, by simp,
      fun w _ => by simp [frontBytes, activeWords]⟩, zero, hb, hpool, List.prefix_refl _, by simp, by simp,
      by simp [drop], ⟨q, sync, stock⟩, [], fun _ _ _ => default, [], rfl, rfl, rfl, by simp,
      fun w _ => ⟨[], rfl, ⟨by simp, by simp, by simp⟩, fun i part h => by simp at h⟩⟩
  | succ n ih =>
    intro k st pool s t q hk sync clear reads zero cells hL hb hfolds hpool size stock
    rw [List.range'_succ, List.foldlM_cons]
    obtain ⟨r₀, u₀, b₀, back₀, run₀, done₀, q₁, sync₁, stock₁⟩ := level_forwardU queries merkle kept sync clear reads
      zero opening htop shape cells hc hL lanesValue lanesHigh lanesTop hle heights deepAll inK hnot (by omega) st pool
      hb hfolds hpool size stock
    have s₀ := done₀.bytes.size
    obtain ⟨o₀, ho₀⟩ := done₀.openings
    obtain ⟨slot, hslot, hgives₀⟩ := done₀.gives
    obtain ⟨nodes₀, node₀, hnodes₀, parts₀⟩ := done₀.parts
    obtain ⟨r, u, b, back', run', clear', pre', zero', fsb', pbu', pfx', osize', tsize', gsize', ⟨q₂, sync₂, stock₂⟩,
      nodess', node', backs', hnl, hbl, hback, hnodes', parts'⟩ := ih (k + 1) r₀.1 r₀.2 (by omega) sync₁ done₀.clear
        done₀.reads done₀.zero (cells.grow s₀) (fun w hw => hL w (done₀.bytes.agrees w hw)) done₀.bound done₀.folds
        done₀.records (by rw [ho₀, Array.size_push, size]) stock₁
    have pfx₀ : pool.openings.toList <+: r₀.2.openings.toList := by
      rw [ho₀, Array.toList_push]
      exact List.prefix_append _ _
    have drop : opening.ladder.levels.drop k = slot :: opening.ladder.levels.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.mp hslot).2]
    refine ⟨r, u, b, back' ++ back₀, (walk_bind_run run₀).trans run', clear', done₀.bytes.trans pre', zero', fsb',
      pbu', pfx₀.trans pfx', by rw [osize', ho₀, Array.size_push]; omega,
      by rw [tsize', done₀.takes]; omega, by rw [gsize', hgives₀, drop]; simp; omega,
      ⟨q₂, sync₂, by rw [show k + (n + 1) = k + 1 + n by omega]; exact stock₂⟩, nodes₀ :: nodess',
      fun i => if i = k then node₀ else node' i, back₀ :: backs', by simp [hnl], by simp [hbl], by simp [hback],
      by simp [hnodes', hnodes₀], fun w hw => ?_⟩
    obtain ⟨part₀, lp₀⟩ := parts₀ w (pre'.agrees w hw)
    obtain ⟨parts, hlen, hadds, hparts⟩ := parts' w hw
    refine ⟨part₀ :: parts, by simp [hlen], lp₀.adds.all.append hadds, fun i part hp => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hp
      obtain ⟨o, ho, lev⟩ := lp₀.opening
      refine ⟨⟨o, ?_, by simpa using lev⟩, by simpa using lp₀.facts⟩
      rw [Nat.add_zero, openings_prefix pfx' (by rw [ho₀, Array.size_push]; omega), ho]
    | succ i =>
      obtain ⟨⟨o, ho, lev⟩, facts⟩ := hparts i part (by simpa using hp)
      refine ⟨⟨o, by rw [ho₀, Array.size_push] at ho; rw [← ho]; congr 1; omega,
        by rw [show k + (i + 1) = k + 1 + i by omega]; exact lev⟩, ?_⟩
      rw [show k + (i + 1) = k + 1 + i by omega]
      simpa [show k + 1 + i ≠ k by omega] using facts

/-- The replay direction of the levels and the last part. -/
theorem levelsAndLast_forward (queries : QueriesForward) (merkle : OpenForward) (kept : OpenKept) :
    LevelsAndLastForward := by
  intro s t q q' opening c lanes G sync pending reads zero htarget hroot cells shape hnot inK deepAll hlanes lanesPos
    hbasis hreads lanesValue heights hle run
  obtain ⟨top, htop, -⟩ := shape.top
  obtain ⟨hL, hone, -, -⟩ := hreads (hints s) fun _ _ => rfl
  obtain ⟨cpos, clen⟩ := LadderReads.folds_length shape hL
  obtain ⟨_, _, hc⟩ := hL.rate
  have hstart :
      FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) (FoldState.new opening) s :=
    { claim := htarget
      root := hroot
      folds := by simp [FoldState.new, ListBound]
      glued := by simp [FoldState.new]
      residual := ⟨fun x hx => by
        obtain rfl := List.eq_of_mem_replicate hx
        exact constant_bound _ _, by simp [FoldState.new]⟩
      values := ⟨fun x hx => by
        obtain rfl := List.eq_of_mem_replicate hx
        exact constant_bound _ _, by simp [FoldState.new, ladderSlots]⟩
      normalized := ⟨fun cs hcs => by
        obtain rfl := List.eq_of_mem_replicate hcs
        exact ⟨fun x hx => by
          obtain rfl := List.eq_of_mem_replicate hx
          exact constant_bound _ _, by simp⟩, by simp [FoldState.new, ladderSlots]⟩ }
  have empty : Universal.Merkle.openings.default = ({} : Universal.Merkle.Pool) := rfl
  have stock : StockAt c lanes G 0 (FoldState.new opening) s q q' := by
    refine ⟨fun _ => ⟨⟨eval (hints s) opening.target, [], []⟩, fun w hw => ?_, by simpa using run⟩,
      fun h => absurd h (by omega)⟩
    rw [(hreads w hw).2.2.2]
    exact { claim := (eval_agrees htarget hw).symm
            alphas := rfl
            glued := fun _ _ _ _ => Reads.pure w _ (by simp [eval_constant])
            count := rfl
            root := by simp [FoldState.new, classRow]
            residual := fun x hx => by
              obtain rfl := List.eq_of_mem_replicate hx
              exact eval_constant w 0
            values := fun x hx => by
              obtain rfl := List.eq_of_mem_replicate hx
              exact eval_constant w 0
            normalized := fun cs hcs x hx => by
              obtain rfl := List.eq_of_mem_replicate hcs
              obtain rfl := List.eq_of_mem_replicate hx
              exact eval_constant w 0 }
  obtain ⟨⟨st, pool⟩, u, b, back, run₁, clear₁, pre₁, zero₁, hb₁, hpool₁, -, osize, tsize, gsize,
    ⟨q₁, sync₁, stock₁⟩, nodess, node, backs, hnl, hbl, hback, hnodes, parts₁⟩ :=
    levels_forwardU queries merkle kept opening htop shape (configAt_mem hc) lanesValue
      ⟨lanesPos, hlanes top htop⟩ (lanesValue ▸ hone.high.trans (hlanes top htop)) hle heights deepAll inK hnot
      opening.ladder.levels.length 0 (FoldState.new opening) Universal.Merkle.openings.default (by simp) sync
      ⟨pending, sync.ready.2⟩ reads zero cells (fun w hw => ⟨(hreads w hw).1, (hreads w hw).2.1⟩) hstart
      (by simp [FoldState.new]) ⟨by simp [empty], by simp [empty], rfl⟩ (by simp [empty]) stock
  obtain ⟨last, positive, hlast, srun⟩ := stock₁.2 (by omega)
  obtain ⟨a, u', b', run₂, fpre, sync₂, zero₂, -⟩ := (last_forwardU clear₁ zero₁ opening htop shape
    (cells.grow pre₁.size) st hb₁ (fun q pt hq sq hp => hbasis q pt hq (pre₁.size.trans sq) hp) positive
    fun w hw => ⟨(hreads w (pre₁.agrees w hw)).1, (hreads w (pre₁.agrees w hw)).2.2.1, (hlast w hw).1,
      (hlast w hw).2⟩).replay sync₁ srun
  have hpool₂ := hpool₁.grow fpre.size
  refine ⟨(st, pool), u', b', back, ?_, sync₂, by simpa using pre₁.trans fpre.toPrefixU, zero₂, ⟨hpool₂.1, hpool₂.2.1⟩,
    hpool₂.2.2, by simpa [empty] using osize, by simpa [empty] using tsize, by simpa [empty] using gsize,
    fun w hw => ?_⟩
  · unfold levelsAndLast
    rw [List.range_eq_range']
    exact (walk_bind_run run₁).trans ((walk_bind_run run₂).trans rfl)
  obtain ⟨parts, hlen, hadds, hparts⟩ := parts₁ w (fpre.agrees w hw)
  have level : ∀ i part, parts[i]? = some part →
      ∃ o, pool.openings[i]? = some o ∧ LevelOpening w c lanes i o part := fun i part hp => by
    simpa [empty] using (hparts i part hp).1
  have facts : ∀ i part, parts[i]? = some part →
      PartFacts w c lanes i (nodess.getD i []) (node i) (backs.getD i []) part :=
    fun i part hp => by simpa using (hparts i part hp).2
  have past : ∀ i, c.folds.length ≤ i → backs.getD i [] = [] := fun i hi => by
    by_cases hi' : i < parts.length
    · obtain ⟨o, -, lev⟩ := level i parts[i] (List.getElem?_eq_getElem hi')
      exact (facts i parts[i] (List.getElem?_eq_getElem hi')).empty (lev.inactive hi).2
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show backs.length ≤ i by omega)]
  have back_eq : back = (backs.take c.folds.length).reverse.flatten := by
    have drop : ∀ x ∈ backs.drop c.folds.length, x = [] := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hj' : c.folds.length + j < backs.length := by simp at hj; omega
      have := past (c.folds.length + j) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
      simpa [List.getElem_drop] using this
    rw [hback, ← List.take_append_drop c.folds.length backs, List.reverse_append, List.flatten_append,
      List.flatten_eq_nil_iff.mpr (by simpa using drop), List.nil_append, List.take_append_drop]
  refine ⟨parts, by rw [hlen, osize]; simp [empty], by simpa [empty] using hadds,
    fun i o part ho hp => ?_, fun part hp x hx => ?_, node, backs.take c.folds.length,
    by simp; omega, back_eq, fun i part tree hp htr => ?_, ?_⟩
  · obtain ⟨o', ho', lev⟩ := level i part hp
    obtain rfl := Option.some.inj (ho.symm.trans ho')
    exact lev
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    exact (facts i part hi).dead x hx
  · obtain ⟨number, labelled, positions, below, xs, hbytes⟩ := (facts i part hp).trees tree htr
    have active : i < c.folds.length := by
      by_contra hi
      obtain ⟨o, -, lev⟩ := level i part hp
      simp [(lev.inactive (by omega)).2] at htr
    refine ⟨labelled, positions, below, xs, ?_⟩
    rw [← hbytes]
    simp [List.getD_eq_getElem?_getD, active]
  · have lhs : ((Universal.Merkle.openings.default.nodes ++ nodess.flatten.toArray).toList.map HashPool.nodeModel) =
        nodess.flatMap (·.map HashPool.nodeModel) := by
      simp [empty, List.flatMap_def, List.map_flatten]
    rw [hnodes, lhs, List.flatMap_assoc]
    refine perm_flatMap (by omega) fun i nodes part hn hp => ?_
    have f := facts i part hp
    rw [List.getD_eq_getElem?_getD, hn, Option.getD_some] at f
    rcases f.single with none | ⟨tree, one⟩
    · simpa [none] using f.units
    · obtain ⟨number, -⟩ := f.trees tree one
      have u := f.units
      rw [one] at u ⊢
      simpa [number] using u

end VerifierCircuit.Proof
