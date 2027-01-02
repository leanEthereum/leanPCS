module

public import VerifierCircuit.Proof.WhirLevelUKeptLevel
public import VerifierCircuit.Proof.WhirLevelUKeptLast
import VerifierCircuit.Proof.WhirLevelUFacts

/-! # The levels and the last part of the opening against the stock opening of a class

An induction over the levels from `k` on (`levels_keptU`) joins the runs of `level_keptU`. These are the step to the
next level before the last level of the class, the last level up to its openings, and no read after it. The part after
the levels (`last_keptU`) closes the stock run.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

theorem AddsAll.append {w : Word → UInt64} {p q r : Universal.Merkle.Pool} {xs ys : List (HashPool.Pool K K)}
    (h₁ : AddsAll w p q xs) (h₂ : AddsAll w q r ys) : AddsAll w p r (xs ++ ys) where
  nodes part hp := (List.mem_append.mp hp).elim (h₁.nodes part) (h₂.nodes part)
  gives := h₂.gives.trans (by simpa using h₁.gives.append_right _)
  takes := h₂.takes.trans (by simpa using h₁.takes.append_right _)

/-- The bytes of the levels from `k` on are those from `k + 1` on, then those of level `k`. -/
private theorem drop_flatten (backs : List Bytes) (k : Nat) :
    (backs.drop k).reverse.flatten = (backs.drop (k + 1)).reverse.flatten ++ backs.getD k [] := by
  by_cases h : k < backs.length
  · rw [List.drop_eq_getElem_cons h, List.reverse_cons, List.flatten_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
    simp
  · simp [List.drop_eq_nil_of_le (by omega : backs.length ≤ k),
      List.drop_eq_nil_of_le (by omega : backs.length ≤ k + 1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : backs.length ≤ k)]

/-- An opening of a prefix is an opening of the whole. -/
theorem openings_prefix {p q : Universal.Merkle.Pool} (h : p.openings.toList <+: q.openings.toList) {i : Nat}
    (hi : i < p.openings.size) : q.openings[i]? = p.openings[i]? := by
  obtain ⟨rest, hrest⟩ := h
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← hrest, List.getElem?_append_left (by simpa using hi)]

/-- The class `c` that the ladder reads has its levels among the levels of the ladder, and at least one. -/
theorem LadderReads.folds_length {w : Word → UInt64} {ladder : Ladder} {c : Config} (shape : LadderShape ladder)
    (h : LadderReads w ladder c) : 0 < c.folds.length ∧ c.folds.length ≤ ladder.levels.length := by
  obtain ⟨r, -, hc⟩ := h.rate
  have member := configAt_mem hc
  obtain ⟨top, -, hlen, -, hsub, -⟩ := shape.top
  refine ⟨?_, hlen ▸ (hsub c member).1.length_le⟩
  obtain ⟨_, -, hl⟩ := shape.stock c member
  simpa [Config.folds, List.length_pos_iff] using (ladder_levels hl).1

/-- The levels from `k` on. Each satisfying assignment that reads the ladder as a class `c` gives the parts that their
openings add to the pool and, where back bytes open the tree of each part, the stock run of the levels of `c` from `k`
on, up to a run `tail` of the part after the levels. -/
private theorem levels_keptU (merkle : OpenKept) (opening : Universal.Opening)
    {top : Config} (htop : opening.ladder.top = some top) (shape : LadderShape opening.ladder) :
    ∀ (n k : Nat) (st : FoldState) (pool : Universal.Merkle.Pool) {s : Builder} {t : Transcript}, Allocated s →
      Ready t s → LadderCells opening.ladder s → k + n = opening.ladder.levels.length →
      FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s →
      st.folds.length = (top.folds.take k).sum → PoolBoundU pool s →
      Checked s (((List.range' k n).foldlM (m := Walk) (fun ((state, pool) : FoldState × Universal.Merkle.Pool) level =>
          state.level Universal.Merkle.openings pool opening.ladder level) (st, pool)).run t)
        (fun r b => Ready r.2 b ∧
          FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots
            opening.ladder) r.1.1 b ∧ PoolBoundU r.1.2 b)
        (fun w r => pool.openings.toList <+: r.1.2.openings.toList ∧ ∀ c lanes, LadderReads w opening.ladder c →
          OneHotReads w opening.ladder.lanes lanes → lanes ≤ 2 ^ c.folds[0]! →
          (k < c.folds.length → pool.openings.size = k) → (c.folds.length ≤ k → c.folds.length ≤ pool.openings.size) →
          ∃ parts, parts.length = r.1.2.openings.size - pool.openings.size ∧ AddsAll w pool r.1.2 parts ∧
            (∀ i o part, r.1.2.openings[pool.openings.size + i]? = some o → parts[i]? = some part →
              LevelOpening w c lanes (pool.openings.size + i) o part) ∧
            ∀ backs : List Bytes, backs.length ≤ c.folds.length → (∀ i part tree, parts[i]? = some part →
                part.trees = [tree] → OpensAt tree (classRow c lanes (pool.openings.size + i))
                  (backs.getD (pool.openings.size + i) []) ∧
                FreeOff part tree) →
              ∀ G v, (∀ last, LastMatchU w c r.1.1 last → ∀ roots,
                  BackRunU w r.2 v roots [] []
                    (stockLastTail c.logN c.folds[0]! (c.folds.length - 1) c.folds[c.folds.length - 1]! G last) ()) →
                (k < c.folds.length → ∀ ss roots, LevelMatchU w c lanes k st ss roots → ∃ added,
                  BackRunU w t v roots added ((backs.drop k).reverse.flatten)
                    (whirLevels c.logN c.folds[0]! G k (c.levels.drop k) ss) ()) ∧
                (c.folds.length ≤ k → ∀ last, LastMatchU w c st last → ∀ roots,
                  BackRunU w t v roots [] []
                    (stockLastTail c.logN c.folds[0]! (c.folds.length - 1) c.folds[c.folds.length - 1]! G last)
                    ())) := by
  intro n
  induction n with
  | zero =>
    intro k st pool s t hs ht _ hk hb _ hpool
    refine Checked.pure hs ⟨ht, hb, hpool⟩ fun w _ => ⟨List.prefix_refl _, fun c lanes hL _ _ _ _ => ?_⟩
    refine ⟨[], by simp, ⟨by simp, by simp, by simp⟩, by simp, fun backs _ _ G v tail => ⟨fun hlt => ?_, fun _ => tail⟩⟩
    have := (LadderReads.folds_length shape hL).2
    omega
  | succ n ih =>
    intro k st pool s t hs ht cells hk hb hfolds hpool
    rw [List.range'_succ, List.foldlM_cons]
    change Walked s t _ _ _
    refine Walked.seq
      (level_keptU merkle hs ht opening htop shape cells k (by omega) st pool hb hfolds hpool)
      fun ⟨st₀, pool₀⟩ u₀ b₀ hb₀ sb₀ ⟨hr₀, hfb₀, hfl₀, hpb₀, hpre₀, hsz₀⟩ => ?_
    refine (ih (k + 1) st₀ pool₀ hb₀ hr₀ (cells.grow sb₀) (by omega) hfb₀ hfl₀ hpb₀).imp (fun _ _ _ _ h => h)
      fun w r _ ⟨hpre, hlater⟩ hfirst => ⟨hpre₀.trans hpre, fun c lanes hL hl hle hk hLk => ?_⟩
    dsimp only at hpre₀ hsz₀ hfirst
    have size₀ := hpre₀.length_le
    have size := hpre.length_le
    simp only [Array.length_toList] at size₀ size
    obtain ⟨hone, parts₀, hlen₀, hadds₀, hopen₀, hruns₀⟩ := hfirst c lanes hL hl hk hLk
    obtain ⟨parts, hlen, hadds, hopen, hruns⟩ := hlater c lanes hL hl hle
      (fun h => by rw [hone (by omega), hk (by omega)])
      (fun h => by
        by_cases h' : c.folds.length ≤ k
        · exact (hLk h').trans size₀
        · rw [hone (by omega), hk (by omega)]
          omega)
    have hone₀ : parts₀.length ≤ 1 := by omega
    have hpart : ∀ part, parts₀[0]? = some part → ∃ o, pool₀.openings[pool.openings.size]? = some o ∧
        LevelOpening w c lanes pool.openings.size o part := by
      intro part hp
      have hlt : pool.openings.size < pool₀.openings.size := by
        have := (List.getElem?_eq_some_iff.mp hp).1
        omega
      obtain ⟨o, ho⟩ : ∃ o, pool₀.openings[pool.openings.size]? = some o := ⟨_, Array.getElem?_eq_getElem hlt⟩
      exact ⟨o, ho, hopen₀ o part ho hp⟩
    refine ⟨parts₀ ++ parts, by simp only [List.length_append]; omega, hadds₀.append hadds, fun i o part ho hp => ?_,
      fun backs hbl hbacks G v tail => ?_⟩
    · by_cases hi : i < parts₀.length
      · obtain rfl : i = 0 := by omega
        rw [List.getElem?_append_left hi] at hp
        obtain ⟨o', ho', hlev⟩ := hpart part hp
        rw [Nat.add_zero, openings_prefix hpre (by have := (List.getElem?_eq_some_iff.mp hp).1; omega), ho'] at ho
        cases ho
        simpa using hlev
      · rw [List.getElem?_append_right (by omega)] at hp
        have hidx : pool.openings.size + i = pool₀.openings.size + (i - parts₀.length) := by omega
        rw [hidx] at ho ⊢
        exact hopen (i - parts₀.length) o part ho hp
    have hfirstBacks : ∀ part tree, parts₀[0]? = some part → part.trees = [tree] →
        OpensAt tree (classRow c lanes k) (backs.getD k []) ∧ FreeOff part tree := by
      intro part tree hp htr
      obtain ⟨o, -, hlev⟩ := hpart part hp
      by_cases hkL : k < c.folds.length
      · have h := hbacks 0 part tree (by
          rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hp).1; omega)]
          exact hp) htr
        rwa [Nat.add_zero, hk hkL] at h
      · rw [(hlev.inactive (hLk (by omega))).2] at htr
        cases htr
    have hlaterBacks : ∀ i part tree, parts[i]? = some part → part.trees = [tree] →
        OpensAt tree (classRow c lanes (pool₀.openings.size + i))
          (backs.getD (pool₀.openings.size + i) []) ∧ FreeOff part tree := by
      intro i part tree hp htr
      have h := hbacks (parts₀.length + i) part tree (by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hp) htr
      rwa [show pool.openings.size + (parts₀.length + i) = pool₀.openings.size + i by omega] at h
    have runs := hruns₀ (backs.getD k []) hfirstBacks
    obtain ⟨later, after⟩ := hruns backs hbl hlaterBacks G v tail
    have hlevels : c.levels.length = c.folds.length := by simp [Config.folds]
    refine ⟨fun hkL ss roots hm => ?_, fun hLk' last hlm roots => ?_⟩
    · rw [drop_flatten, List.drop_eq_getElem_cons (i := k) (l := c.levels) (by omega)]
      by_cases hnext : k + 1 < c.folds.length
      · obtain ⟨ss', added, hrun, hm'⟩ := runs.step hnext _ _ ss roots
          (List.getElem?_eq_getElem (i := k) (l := c.levels) (by omega))
          (List.getElem?_eq_getElem (i := k + 1) (l := c.levels) (by omega)) hm
        obtain ⟨added', hrun'⟩ := later hnext ss' (roots ++ added) hm'
        rw [List.drop_eq_getElem_cons (i := k + 1) (l := c.levels) (by omega)] at hrun'
        rw [List.drop_eq_getElem_cons (i := k + 1) (l := c.levels) (by omega), whirLevels_step]
        exact ⟨added ++ added', hrun.bind hrun'⟩
      · obtain ⟨last, hrun, hlm⟩ := runs.last (by omega) _ ss roots
          (List.getElem?_eq_getElem (i := k) (l := c.levels) (by omega)) hm
        have hrun' := after (by omega) last hlm (roots ++ [])
        rw [show c.folds.length - 1 = k by omega] at hrun'
        have hk : k < c.levels.length := by omega
        rw [show c.folds[k]! = c.levels[k].fold by simp [Config.folds, hk]] at hrun'
        rw [List.drop_eq_nil_of_le (by omega : c.levels.length ≤ k + 1), List.drop_eq_nil_of_le (by omega),
          whirLevels_last]
        refine ⟨[], ?_⟩
        simpa using hrun.bind hrun'
    · obtain ⟨hpure, hlm'⟩ := runs.after hLk' last hlm
      exact (hpure roots).then (k := fun _ => _) (after (by omega) last hlm' roots)

/-- The extract direction of the levels and the last part. -/
theorem levelsAndLast_kept (merkle : OpenKept) : LevelsAndLastKept := by
  intro s t hs ht opening htarget hroot cells shape _hlanes hbasis
  obtain ⟨top, htop, -⟩ := shape.top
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
  unfold levelsAndLast
  change Walked s t _ _ _
  rw [List.range_eq_range']
  refine Walked.seq (levels_keptU merkle opening htop shape opening.ladder.levels.length 0
    (FoldState.new opening) Universal.Merkle.openings.default hs ht cells (by simp) hstart (by simp [FoldState.new])
    ⟨by simp [empty], by simp [empty], rfl⟩) ?_
  rintro ⟨st, pool⟩ u b hb sb ⟨hr, hfb, hpb⟩
  refine Walked.seq (last_keptU hb hr opening htop shape (cells.grow sb) st hfb
    fun q pt hq sq hp => hbasis q pt hq (by omega) hp) fun _ u' b' hb' sb' hr' => ?_
  refine Walked.pure hb' _ ⟨hr', (hpb.grow sb').1, (hpb.grow sb').2.1, hpb.2.2⟩
    fun w _ hlast hlevels c lanes hL hl hle => ?_
  obtain ⟨parts, hlen, hadds, hopen, hrun⟩ := hlevels.2 c lanes hL hl hle (fun _ => rfl) (fun h => h)
  refine ⟨parts, by simpa [empty] using hlen, hadds,
    fun i o part ho hp => by simpa [empty] using hopen i o part (by simpa [empty] using ho) hp,
    fun backs hbl hbacks G hG => ?_⟩
  have hmatch : LevelMatchU w c lanes 0 (FoldState.new opening) ⟨eval w opening.target, [], []⟩
      [(opening.root.map w, classHeight c 0, lanes)] :=
    { claim := rfl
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
  obtain ⟨run, -⟩ := hrun backs hbl (fun i part tree hp htr => by simpa [empty] using hbacks i part tree hp htr) G u'
    fun last hm roots => hlast c last hL hm G hG roots
  simpa using run (LadderReads.folds_length shape hL).1 _ _ hmatch

end VerifierCircuit.Proof
