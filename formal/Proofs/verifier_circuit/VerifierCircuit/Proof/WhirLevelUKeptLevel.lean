module

public import VerifierCircuit.Proof.WhirLevelUKeptTail
public import VerifierCircuit.Proof.WhirLevelUKeptOpen
public import VerifierCircuit.Proof.WhirLevelUKeptStep
public import VerifierCircuit.Proof.WhirLevelUKeptHead
import VerifierCircuit.Proof.WhirLevelULadderLevel
import VerifierCircuit.Proof.WhirLevelUQueries

/-! # One level of the loop against the stock opening of a class -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

private theorem Checked.walk_eq {α : Type} {s : Builder} {t : Transcript} {f g : Walk α}
    {B : α × Transcript → Builder → Prop} {P : (Word → UInt64) → α × Transcript → Prop} (e : f = g)
    (h : Checked s (g.run t) B P) : Checked s (f.run t) B P := e ▸ h

private theorem liftSome {α β : Type} (x : α) (f : α → Walk β) : ((liftM (some x) : Walk α) >>= f) = f x := rfl

private theorem BackRunU.pure_eq {β : Type} {w : Word → UInt64} {t u : Transcript} {roots : Roots} {a b : β}
    (h : BackRunU w t u roots [] [] (Pure.pure a) b) : a = b ∧ BackRunU w t u roots [] [] (Pure.pure ()) () := by
  obtain ⟨cells, units, hf, hu, hr, run⟩ := h
  refine ⟨?_, cells, units, hf, hu, hr, fun rest log => ?_⟩
  · obtain ⟨_, e⟩ := run [] {}
    change some (a, _) = some (b, _) at e
    exact (Prod.mk.inj (Option.some.inj e)).1
  · obtain ⟨log', e⟩ := run rest log
    change some (a, _) = some (b, _) at e
    refine ⟨log', ?_⟩
    change some ((), _) = some ((), _)
    rw [(Prod.mk.inj (Option.some.inj e)).2]

/-- Adding a list that reads zero keeps a list. -/
private theorem zipWith_add_zeros (l m : List E) (zero : ∀ x ∈ m, x = 0) :
    List.zipWith (· + ·) l m ++ l.drop m.length = l := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      simp only [List.zipWith_cons_cons, List.length_cons, List.drop_succ_cons, List.cons_append,
        zero b List.mem_cons_self, add_zero, ih m fun x hx => zero x (List.mem_cons_of_mem _ hx)]

/-- Adding zero times each entry of a list keeps a list. -/
theorem zipWith_zero_mul {α β : Type} (l : List α) (f : α → E) (m : List β) (g : β → E) :
    List.zipWith (fun a b => a + 0 * b) (l.map f) (m.map g) ++ (l.drop m.length).map f = l.map f := by
  have e : (fun (a b : E) => a + 0 * b) = fun a _ => a := by funext a b; rw [zero_mul, add_zero]
  rw [e]
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.length_cons, List.drop_succ_cons, List.cons_append, ih]

/-- Where the last bit reads zero, the values and the coordinates of the slots read as before. -/
theorem sums_keep {w : Word → UInt64} {st st' : FoldState} {values : List Val}
    {normalized : List (List Val)} {last : Val} (zero : eval w last = 0) (hv : values ≠ [])
    (hn : normalized.length = values.length) (hvl : st'.values.length = st.values.length)
    (hnl : st'.normalized.length = st.normalized.length) (hsn : st.normalized.length = st.values.length)
    (sums : ∀ j v₀ cs₀, st.values[j]? = some v₀ → st.normalized[j]? = some cs₀ →
      ∀ y ys, values[if j < values.length then j else 0]? = some y →
        normalized[if j < values.length then j else 0]? = some ys →
      ∃ v cs, st'.values[j]? = some v ∧ st'.normalized[j]? = some cs ∧
        eval w v = eval w v₀ + eval w last * eval w y ∧
        cs.map (eval w) = List.zipWith (fun a b => a + eval w last * b) (cs₀.map (eval w))
          (ys.map (eval w)) ++ (cs₀.drop ys.length).map (eval w)) :
    st'.values.map (eval w) = st.values.map (eval w) ∧
      st'.normalized.map (List.map (eval w)) = st.normalized.map (List.map (eval w)) := by
  have at_j : ∀ j (hj : j < st.values.length), ∃ v cs, st'.values[j]? = some v ∧ st'.normalized[j]? = some cs ∧
      eval w v = eval w st.values[j] ∧ cs.map (eval w) = st.normalized[j].map (eval w) := by
    intro j hj
    have hi : (if j < values.length then j else 0) < values.length := by
      split
      · assumption
      · exact List.length_pos_iff.mpr hv
    obtain ⟨v, cs, hv', hcs, ev, ecs⟩ := sums j _ _ (List.getElem?_eq_getElem hj)
      (List.getElem?_eq_getElem (hsn ▸ hj)) _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hn ▸ hi))
    refine ⟨v, cs, hv', hcs, by rw [ev, zero, zero_mul, add_zero], ?_⟩
    rw [ecs, zero, zipWith_zero_mul]
  refine ⟨List.ext_getElem? fun j => ?_, List.ext_getElem? fun j => ?_⟩
  · rw [List.getElem?_map, List.getElem?_map]
    by_cases hj : j < st.values.length
    · obtain ⟨v, cs, hv', -, ev, -⟩ := at_j j hj
      rw [hv', List.getElem?_eq_getElem hj, Option.map_some, Option.map_some, ev]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_map, List.getElem?_map]
    by_cases hj : j < st.values.length
    · obtain ⟨v, cs, -, hcs, -, ecs⟩ := at_j j hj
      rw [hcs, List.getElem?_eq_getElem (hsn ▸ hj), Option.map_some, Option.map_some, ecs]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The fold of a leaf of `2 ^ |alphas|` lanes by the equality table is the stock fold of the row. -/
private theorem foldRow_rowLanes (k : Nat) (alphas : List E) (leaf : List K) {H n : Nat}
    (len : leaf.length = H) (fits : n ≤ H)
    (first : k = 0 → H ≤ 2 ^ alphas.length) (later : k ≠ 0 → H = n ∧ n = 3 * 2 ^ alphas.length) :
    LeanVM.Protocol.Verifier.dot (coeffs k H n (LeanVM.Protocol.Verifier.eqKernel alphas)) (rowLanes k (leaf.map K.lane)) =
      foldRow (lanesOf k alphas.length (leaf.take n)) alphas := by
  rw [rowLanes_lanes, foldRow]
  by_cases h : k = 0
  · have width : (LeanVM.Protocol.Verifier.eqKernel alphas).length = 2 ^ alphas.length := by
      suffices h : ∀ a : List E, (LeanVM.Protocol.Verifier.eqKernel a).length = 2 ^ a.length from h alphas
      intro a
      induction a using List.reverseRecOn with
      | nil => rfl
      | append_singleton a x ih =>
        unfold LeanVM.Protocol.Verifier.eqKernel at *
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_map,
          List.length_singleton, ih, pow_succ, Nat.mul_two]
    simp only [h, ↓reduceIte, lanesOf, List.length_take, len, Nat.min_eq_left fits]
    have selected : ((leaf.take n).map ofK).length ≤ 2 ^ alphas.length := by
      rw [List.length_map, List.length_take, len, Nat.min_eq_left fits]
      exact fits.trans (first h)
    rw [List.take_of_length_le selected]
    rw [folded (LeanVM.Protocol.Verifier.eqKernel alphas) _ (n := n) (by simp [coeffs, len]) (by simpa [len] using fits)
      (by rw [List.length_map, len, width]; exact first h), width, List.map_take]
    apply dot_eqKernel
    simp only [List.length_append, List.length_map, List.length_take, len, Nat.min_eq_left fits,
      List.length_replicate, Nat.add_sub_of_le (fits.trans (first h))]
  · obtain ⟨e, depth⟩ := later h
    simp only [h, ↓reduceIte, lanesOf, coeffs, List.take_of_length_le (show leaf.length ≤ n by omega)]
    apply dot_eqKernel
    rw [length_extRow, len, e, depth, Nat.mul_div_cancel_left _ (by decide)]

/-- Level `k` of the ladder. Each run keeps the bounds and adds at most one opening to the pool. Each satisfying
assignment that reads the ladder as a class `c` gives the part of the value model that the level adds to the pool,
and, where back bytes open its tree and no free claim sits at an opened leaf, the stock run of level `k` of `c`. -/
theorem level_keptU (merkle : OpenKept) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (opening : Universal.Opening) {top : Config} (htop : opening.ladder.top = some top)
    (shape : LadderShape opening.ladder) (cells : LadderCells opening.ladder s) (k : Nat)
    (hk : k < opening.ladder.levels.length) (st : FoldState) (pool : Universal.Merkle.Pool)
    (hb : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s)
    (hfolds : st.folds.length = (top.folds.take k).sum) (hpool : PoolBoundU pool s) :
    Checked s ((FoldState.level st Universal.Merkle.openings pool opening.ladder k).run t)
      (fun r b => Ready r.2 b ∧ FoldShapeBound top.logN opening.ladder.rounds.length
        (ladderSlots opening.ladder) r.1.1 b ∧
        r.1.1.folds.length = (top.folds.take (k + 1)).sum ∧ PoolBoundU r.1.2 b ∧
        pool.openings.toList <+: r.1.2.openings.toList ∧ r.1.2.openings.size ≤ pool.openings.size + 1)
      (fun w r => ∀ c lanes, LadderReads w opening.ladder c → OneHotReads w opening.ladder.lanes lanes →
        (k < c.folds.length → pool.openings.size = k) →
        (c.folds.length ≤ k → c.folds.length ≤ pool.openings.size) →
        (k < c.folds.length → r.1.2.openings.size = pool.openings.size + 1) ∧
        ∃ parts, parts.length = r.1.2.openings.size - pool.openings.size ∧ AddsAll w pool r.1.2 parts ∧
          (∀ o part, r.1.2.openings[pool.openings.size]? = some o → parts[0]? = some part →
            LevelOpening w c lanes pool.openings.size o part) ∧
          ∀ back, (∀ part tree, parts[0]? = some part → part.trees = [tree] →
              OpensAt tree (classRow c lanes k) back ∧ FreeOff part tree) →
            LevelRuns w c lanes k st r.1.1 t r.2 back) := by
  obtain ⟨top', htop', hlen, -, hcfg, hood⟩ := shape.top
  have e : top' = top := Option.some.inj (htop'.symm.trans htop)
  subst top'
  have hkt : k < top.folds.length := hlen ▸ hk
  obtain ⟨slot, hslot⟩ : ∃ slot, opening.ladder.levels[k]? = some slot := ⟨_, List.getElem?_eq_getElem hk⟩
  have hcount : top.folds[k]? = some top.folds[k] := List.getElem?_eq_getElem hkt
  have hslotb : SlotBound slot s := cells.2.2.2.1 slot (List.mem_of_getElem? hslot)
  obtain ⟨hact, hlast, hnext, -, -, -, hoods, hblocks⟩ := id hslotb
  unfold FoldState.level
  simp only [htop, hslot, liftSome]
  simp only [hcount, liftSome]
  rw [foldRounds_eq, StateT.run_bind]
  refine Checked.seq (foldRounds_kept hs ht slot.active st.claim st.folds _ hact hb.claim)
    fun ⟨⟨claim₁, folds₁⟩, u₁⟩ b₁ hb₁ sb₁ ⟨hu₁, hc₁, pt, hpt, hptb, hptl⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (switched_back (MuxChecked.prod (MuxChecked.list MuxChecked.val (4 * slot.blocks.length))
      MuxChecked.val) (ι := Nat) (value := fun m rd => (rd.1.take (4 * m), rd.2))
      (pre := fun w m => m ≤ slot.blocks.length ∧ slot.blocks.map (eval w) = ones slot.blocks.length m)
      (post := fun _ m rd => rd.1.drop (4 * m) = List.replicate (4 * (slot.blocks.length - m)) 0)
      (p := fun _ m => stockResidual m) (added := fun _ _ _ => []) hb₁ hu₁ (valBound_grow hlast sb₁)
      ⟨⟨by simp, fun x hx => by obtain rfl := List.eq_of_mem_replicate hx; exact constant_bound _ _⟩,
        constant_bound _ _⟩ (Appends.residualStep _ _)
      (residualStep_kept hb₁ hu₁ (valBound_grow hlast sb₁) (listBound_grow hblocks sb₁))
      (residualStep_kept (t := { u₁ with cursor := { proof := [] }, reads := false }) hb₁ hu₁
        (valBound_grow hlast sb₁) (listBound_grow hblocks sb₁)))
    fun ⟨⟨res, first₁⟩, u₂⟩ b₂ hb₂ sb₂ ⟨⟨⟨hresl, hresb⟩, hf₁⟩, hu₂⟩ => ?_
  have s₂ : s.values.size ≤ b₂.values.size := sb₁.trans sb₂
  rw [StateT.run_bind]
  refine Checked.seq (switched_back (MuxChecked.prod (MuxChecked.prod (MuxChecked.vector 4)
      (MuxChecked.list MuxChecked.val slot.ood.length)) (MuxChecked.prod MuxChecked.val MuxChecked.val))
      (ι := Nat × Nat × Nat) (value := fun j rd => (rd.1.2.take j.1, rd.2.1, rd.2.2))
      (pre := fun w j => j.1 ≤ slot.ood.length ∧ slot.ood.map (eval w) = ones slot.ood.length j.1)
      (post := fun _ j rd => rd.1.2.drop j.1 = List.replicate (slot.ood.length - j.1) 0)
      (p := fun _ j => stockNext j.2.1 j.2.2 j.1)
      (added := fun _ j rd => [(rd.1.1, j.2.1, j.2.2)]) hb₂ hu₂ (valBound_grow hnext s₂)
      ⟨⟨fun i hi => Nat.lt_of_lt_of_le (hb.root i hi) s₂, ⟨by simp, fun x hx => by
        obtain rfl := List.eq_of_mem_replicate hx; exact constant_bound _ _⟩⟩, constant_bound _ _, hf₁⟩
      (Appends.nextStep _ _)
      (nextStep_kept hb₂ hu₂ (valBound_grow hnext s₂) (listBound_grow hoods s₂))
      (nextStep_kept (t := { u₂ with cursor := { proof := [] }, reads := false }) hb₂ hu₂
        (valBound_grow hnext s₂) (listBound_grow hoods s₂)))
    fun ⟨⟨⟨root₁, ood₁⟩, value₁, first⟩, u₃⟩ b₃ hb₃ sb₃ ⟨⟨⟨hroot₁, hood₁l, hood₁b⟩, hv₁, hfirst⟩, hu₃⟩ => ?_
  have s₃ : s.values.size ≤ b₃.values.size := s₂.trans sb₃
  rw [StateT.run_bind]
  refine Checked.seq (queries_keptU hb₃ hu₃ shape hslot hfirst (hslotb.grow s₃))
    fun ⟨positions, u₄⟩ b₄ hb₄ sb₄ ⟨hu₄, hposb, hposl⟩ => ?_
  have s₄ : s.values.size ≤ b₄.values.size := s₃.trans sb₄
  dsimp only at hpt hptb hptl hc₁ hresl hresb hf₁ hroot₁ hood₁l hood₁b hv₁ hfirst hposb hposl
  have htopMem : top ∈ opening.ladder.configs.flatten := by
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? hc⟩
  have hsum : top.folds.sum + 2 ≤ top.logN := config_sum_le shape htopMem
  have hfolds₁ : folds₁.length = (top.folds.take (k + 1)).sum := by
    rw [hpt, List.length_append, hfolds, hptl, List.sum_take_succ _ _ hkt]
  have hoodLength : slot.next ≠ .constant 0 → folds₁.length + ood₁.length = top.logN := by
    intro ne
    have take := congrArg List.sum (List.take_append_drop (k + 1) top.folds)
    rw [List.sum_append] at take
    rw [hfolds₁, hood₁l, hood k slot hslot ne, classMu]
    omega
  have tail := fun (rowWords : OneHot) (hrow : OneHotBound rowWords b₄) =>
    levelTail_kept merkle hb₄ hu₄ st pool k top.folds[k] slot claim₁ folds₁ res root₁ ood₁ value₁ positions rowWords
      (hb.grow s₄) (valBound_grow hc₁ (sb₂.trans (sb₃.trans sb₄))) (by
        rw [hpt]; intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact valBound_grow (hb.folds x hx) s₄
        · exact valBound_grow (hptb x hx) (sb₂.trans (sb₃.trans sb₄)))
      (listBound_grow hresb (sb₃.trans sb₄)) (by rw [hresl]; exact (shape.slots slot (List.mem_of_getElem? hslot)).2)
      (fun i hi => Nat.lt_of_lt_of_le (hroot₁ i hi) sb₄) (listBound_grow hood₁b sb₄) hoodLength
      (valBound_grow hv₁ sb₄) hposb (hslotb.grow s₄) hrow (hpool.grow s₄)
  have hrowB : OneHotBound (if k = 0 then opening.ladder.lanes
      else ⟨3 * 2 ^ top.folds[k], 3 * 2 ^ top.folds[k], [.constant 1]⟩) b₄ := by
    split
    · exact cells.2.2.1.grow s₄
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound _ _
  refine Checked.walk_eq (g := levelTail st pool k top.folds[k] top.logN slot claim₁ folds₁ res root₁ ood₁ value₁
      positions (if k = 0 then opening.ladder.lanes
        else ⟨3 * 2 ^ top.folds[k], 3 * 2 ^ top.folds[k], [.constant 1]⟩))
    (by split <;> rename_i hk0 <;>
      simp only [levelTail, levelEnd, OneHot.new_point, liftM_pure, pure_bind, hk0, ↓reduceIte] <;> rfl)
    ((Checked.impBound (tail _ hrowB) fun w r b hB base hP => ?_).imp
      (fun r b _ _ h => ⟨h.1, h.2.1, by rw [h.2.2.1, hfolds₁], h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
      fun _ _ _ h => h)
  intro hQ hN hR hF c lanes hc hlanesR hpk hpL
  dsimp only at hQ hN hR hF hB hP
  subst hpt
  obtain ⟨-, fb, hf, hroot', -, -, -, hzero, hpush⟩ := hB
  obtain ⟨lambda, values, u, hvl, hlamP, hrowsP, hclaim', hglued₀, hglued, hresidual', normalized, hcoords, hnl,
    hsums⟩ := hP
  rw [List.drop_left] at hF hrowsP
  have hl : LevelReads w c k slot := hc.levels k slot hslot
  obtain ⟨rate, -, hrate⟩ := hc.rate
  have hcmem := configAt_mem hrate
  obtain ⟨⟨rest, hrest⟩, hclog⟩ := hcfg c hcmem
  have hcsum := config_sum_le shape hcmem
  have hshape := shape.levels k slot hslot c hcmem
  have hqne : slot.queries ≠ [] := (shape.slots slot (List.mem_of_getElem? hslot)).1
  have hresFits : res.length ≤ st.residual.length := by
    rw [hresl, hb.residual.2]
    exact (shape.slots slot (List.mem_of_getElem? hslot)).2
  have act01 : eval w slot.active = 0 ∨ eval w slot.active = 1 := by rw [hl.active]; split <;> simp
  have last01 : eval w slot.last = 0 ∨ eval w slot.last = 1 := by rw [hl.last]; split <;> simp
  have next01 : eval w slot.next = 0 ∨ eval w slot.next = 1 := by rw [hl.next]; split <;> simp
  have hresZero : eval w slot.last = 0 → ∀ x ∈ res, eval w x = 0 := fun l0 x hx => by
    have e := congrArg Prod.fst ((hR last01).1 l0)
    simp only [List.map_replicate, eval_constant] at e
    exact List.eq_of_mem_replicate (e ▸ List.mem_map_of_mem hx)
  have resRun : eval w slot.last = 0 → ∀ roots, BackRunU w u₁ u₂ roots [] [] (Pure.pure ()) () := by
    intro l0
    have h := (hR last01).2 slot.blocks.length ⟨le_rfl, by
      rw [hl.blocks]; simp [show k + 1 ≠ c.folds.length by simpa [hl.last] using l0]⟩
    simp only [l0, zero_ne_one, ↓reduceIte] at h
    exact fun roots => (BackRunU.pure_eq (h.2 roots)).2
  have nextRun : eval w slot.next = 0 → ∀ roots, BackRunU w u₂ u₃ roots [] [] (Pure.pure ()) () := by
    intro n0
    have h := (hN next01).2 (slot.ood.length, 0, 0) ⟨le_rfl, by
      rw [hl.ood]; simp [show ¬ k + 1 < c.folds.length by simpa [hl.next] using n0]⟩
    simp only [n0, zero_ne_one, ↓reduceIte] at h
    exact fun roots => (BackRunU.pure_eq (h.2 roots)).2
  have lamRun : eval w slot.next = 0 → ∀ roots, BackRunU w u₄ u roots [] [] (Pure.pure ()) () := by
    intro n0
    have h := (hlamP next01).2
    simp only [n0, zero_ne_one, ↓reduceIte] at h
    exact fun roots => (BackRunU.pure_eq (h roots)).2
  have hresidual0 : eval w slot.last = 0 → r.1.1.residual.map (eval w) = st.residual.map (eval w) := by
    intro l0
    have := zipWith_add_zeros (st.residual.map (eval w)) (res.map (eval w)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hresZero l0 y hy
    rw [List.length_map] at this
    rw [hresidual', List.map_drop, this]
  have hvne : values ≠ [] := by
    rw [← List.length_pos_iff, hvl, hposl]
    exact List.length_pos_iff.mpr hqne
  have hkeep : eval w slot.last = 0 → r.1.1.values.map (eval w) = st.values.map (eval w) ∧
      r.1.1.normalized.map (List.map (eval w)) = st.normalized.map (List.map (eval w)) := fun l0 =>
    sums_keep l0 hvne (by rw [hnl, hvl]) (by rw [fb.values.2, hb.values.2])
      (by rw [fb.normalized.2, hb.normalized.2]) (by rw [hb.normalized.2, hb.values.2]) hsums
  have hafter : c.folds.length ≤ k → ∀ last, LastMatchU w c st last →
      (∀ roots, BackRunU w t r.2 roots [] [] (Pure.pure ()) ()) ∧ LastMatchU w c r.1.1 last := by
    intro hkL last hm
    have a0 : eval w slot.active = 0 := by simp [hl.active, show ¬ k < c.folds.length by omega]
    have l0 : eval w slot.last = 0 := by simp [hl.last, show k + 1 ≠ c.folds.length by omega]
    have n0 : eval w slot.next = 0 := by simp [hl.next, show ¬ k + 1 < c.folds.length by omega]
    obtain ⟨hpt0, fold⟩ : (List.replicate top.folds[k] 0, eval w st.claim) = (pt.map (eval w), eval w claim₁) ∧
        ∀ roots, BackRunU w t u₁ roots [] [] (Pure.pure ()) () := by
      have h := fun roots => hF act01 roots
      simp only [a0, zero_ne_one, ↓reduceIte] at h
      exact ⟨(BackRunU.pure_eq (h [])).1, fun roots => (BackRunU.pure_eq (h roots)).2⟩
    have queryRun : ∀ roots, BackRunU w u₃ u₄ roots [] [] (Pure.pure ()) () :=
      BackRunU.ofFront ((hQ c hcmem hl).1 hkL)
    have hlam0 : eval w lambda = 0 := (hlamP next01).1 n0
    obtain ⟨hvalues, hnormalized⟩ := hkeep l0
    have hpt0' : pt.map (eval w) = List.replicate top.folds[k] 0 := (congrArg Prod.fst hpt0).symm
    have hclaim0 : eval w claim₁ = eval w st.claim := (congrArg Prod.snd hpt0).symm
    refine ⟨fun roots => (fold roots).skip ((resRun l0 roots).skip ((nextRun n0 roots).skip
      ((queryRun roots).skip ((lamRun n0 roots).skip ((hrowsP act01).1 roots))))),
      { claim := ?_, length := ?_, alphas := ?_, zeros := ?_, glued := ?_, folded := hm.folded,
        residual := ?_, words := hm.words, queries := ?_ }⟩
    · rw [hclaim', hlam0, zero_mul, add_zero, hclaim0, hm.claim]
    · rw [hf, List.length_append]
      have := hm.length
      omega
    · rw [hf, List.take_append_of_le_length hm.length]
      exact hm.alphas
    · rw [hf, List.drop_append_of_le_length hm.length]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hm.zeros x hx
      · exact List.eq_of_mem_replicate (hpt0' ▸ List.mem_map_of_mem hx)
    · by_cases hz : lambda = .constant 0
      · rw [hglued₀ hz]
        exact hm.glued
      · obtain ⟨normalized, weights, hg, -⟩ := hglued hz
        rw [hg]
        exact GluedReadsU.zero base hm.glued _ hlam0
    · obtain ⟨n, hn⟩ := hm.residual
      exact ⟨n, by rw [hresidual0 l0, hn]⟩
    · intro j q row hq hrow
      obtain ⟨v, cs, hv, hcs, ev, n, extra, hn, ecs⟩ := hm.queries j q row hq hrow
      have hv' : (r.1.1.values.map (eval w))[j]? = some (eval w v) := by
        rw [hvalues, List.getElem?_map, hv]
        rfl
      have hcs' : (r.1.1.normalized.map (List.map (eval w)))[j]? = some (cs.map (eval w)) := by
        rw [hnormalized, List.getElem?_map, hcs]
        rfl
      rw [List.getElem?_map] at hv' hcs'
      obtain ⟨v', hv'', ev'⟩ := Option.map_eq_some_iff.mp hv'
      obtain ⟨cs', hcs'', ecs'⟩ := Option.map_eq_some_iff.mp hcs'
      exact ⟨v', cs', hv'', hcs'', by rw [ev', ev], n, extra, hn, by rw [ecs', ecs]⟩
  by_cases hA : slot.active = .constant 0
  · have hpool := hzero hA
    have hkL : c.folds.length ≤ k := by
      have := hl.active
      rw [hA, eval_constant] at this
      by_contra h
      simp [show k < c.folds.length by omega] at this
    refine ⟨fun h => absurd h (by omega), [], by simp [hpool], ⟨by simp, by rw [hpool]; simp, by rw [hpool]; simp⟩,
      by simp, fun back _ => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), hafter⟩⟩
  obtain ⟨cells, hcells⟩ := hpush hA
  obtain ⟨height, hheight', hheightEq⟩ : ∃ height, OneHotReads w slot.height height ∧
      (k < c.folds.length → height = classHeight c k) := by
    by_cases hkL : k < c.folds.length
    · exact ⟨_, hl.height hkL, fun _ => rfl⟩
    · obtain ⟨height, h⟩ := hl.anyHeight
      exact ⟨height, h, fun h' => absurd h' hkL⟩
  have hrowR : OneHotReads w (if k = 0 then opening.ladder.lanes
      else ⟨3 * 2 ^ top.folds[k], 3 * 2 ^ top.folds[k], [.constant 1]⟩)
      (if k = 0 then lanes else 3 * 2 ^ top.folds[k]) := by
    split
    · exact hlanesR
    · exact ⟨le_rfl, by simp, by simp [indicator]⟩
  obtain ⟨bound, o, ho, part, hadds, hoff, hon⟩ := (hrowsP act01).2.2 hA (decide (k < c.folds.length)) height _
    (by rw [hl.active]; by_cases h : k < c.folds.length <;> simp [h]) hheight' hrowR
  have capacity : (if k = 0 then opening.ladder.lanes else
      ⟨3 * 2 ^ top.folds[k], 3 * 2 ^ top.folds[k], [.constant 1]⟩ : OneHot).high ≤
      (if k = 0 then 2 ^ top.folds[k] else 3 * 2 ^ top.folds[k]) := by
    by_cases h : k = 0
    · rw [if_pos h, if_pos h]
      have cap := bound h
      rw [if_pos h, hptl] at cap
      exact cap
    · simp [h, OneHot.high]
  rw [hcells, Array.back?_push, Option.mem_def, Option.some.injEq] at ho
  have hoq : o.queries = positions := by rw [← ho]
  have hotree : o.tree = ⟨k, st.root, slot.height, slot.active⟩ := by rw [← ho]
  have hfk : k < c.folds.length → c.folds[k]! = top.folds[k] := fun hkL => by
    have e : top.folds[k]? = c.folds[k]? := by rw [← hrest, List.getElem?_append_left hkL]
    rw [List.getElem?_eq_getElem hkt, List.getElem?_eq_getElem hkL] at e
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some, Option.some.inj e]
  have hleafEq : k < c.folds.length →
      (if k = 0 then 2 ^ top.folds[k] else 3 * 2 ^ top.folds[k]) = classLeaf c k := fun hkL => by
    rw [classLeaf, hfk hkL]
    by_cases h0 : k = 0
    · simp only [ite_eq_left h0, one_mul]
    · simp only [ite_eq_right h0]
  have hrowEq : k < c.folds.length → (if k = 0 then lanes else 3 * 2 ^ top.folds[k]) = classRow c lanes k :=
    fun hkL => by
    rw [classRow, classLeaf, hfk hkL]
    by_cases h0 : k = 0
    · simp only [ite_eq_left h0]
    · simp only [ite_eq_right h0]
  refine ⟨fun _ => by simp [hcells], [part], by simp [hcells],
    ⟨fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact hadds.nodes, by simpa using hadds.gives,
      by simpa using hadds.takes⟩, fun o' p' ho' hp' => ?_, fun back hback => ?_⟩
  · have e : o' = o := by
      rw [hcells, Array.getElem?_push_size] at ho'
      exact (Option.some.inj ho').symm.trans ho
    subst e
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp'
    subst hp'
    refine ⟨fun hiL => ?_, fun hiL => ?_⟩
    · have hkL : c.folds.length ≤ k := by
        by_contra h
        have := hpk (by omega)
        omega
      exact ⟨by rw [hotree]; simp [hl.active, show ¬ k < c.folds.length by omega], hoff (by simp; omega)⟩
    have hkL : k < c.folds.length := by
      by_contra h
      have := hpL (by omega)
      omega
    obtain ⟨htrees, hhAt, hrAt, hnum, hdeep, -, hfirsts, hcap, hshapeL, -⟩ := hon (by simpa using hkL)
    replace hcap := And.intro hcap.1 (hcap.2.trans capacity)
    rw [hheightEq hkL] at htrees hhAt hdeep
    rw [hpk hkL]
    refine ⟨by rw [hotree], htrees, by rw [hotree]; simp [hl.active, hkL], hhAt, by rw [hrAt, hrowEq hkL], hnum,
      hdeep, hfirsts, by rwa [hrowEq hkL, hleafEq hkL] at hcap, hshapeL⟩
  have common : k < c.folds.length → ∀ l, c.levels[k]? = some l → ∃ xs : List Nat,
      FrontRunU w u₃ u₄ (sampleQueriesFrom (classHeight c k) l.queries (eval w first)) xs ∧ 0 < l.queries ∧
      xs.length = l.queries ∧ c.queries[k]! = l.queries ∧
      positions.map (eval w) = (xs ++ List.replicate (slot.queries.length - l.queries) xs[0]!).map eOfNat ∧
      slot.queries.map (eval w) = ones slot.queries.length xs.length ∧
      (∀ roots', roots'[k]? = some (((st.root.map w), (classHeight c k), (classRow c lanes k))) →
        BackRunU w r.2 r.2 roots' [] back (VerifierProgram.queryOpenings k xs) (xs.map (openingTree w o (classHeight c k)).leafAt)) ∧
      values.map (eval w) = (xs ++ List.replicate (slot.queries.length - l.queries) xs[0]!).map (fun q =>
        foldRow (lanesOf k l.fold ((openingTree w o (classHeight c k)).leafAt q)) (pt.map (eval w))) ∧
      ∀ roots, BackRunU w t u₁ roots [] [] (sumcheck (eval w st.claim) 3 (List.replicate l.fold none))
        (pt.map (eval w), eval w claim₁) := by
    intro hkL l hlk
    have hlfold : l.fold = top.folds[k] := by
      rw [← hfk hkL]
      simp [Config.folds, List.getElem!_eq_getElem?_getD, hlk]
    have hlq : c.queries[k]! = l.queries := by simp [Config.queries, List.getElem!_eq_getElem?_getD, hlk]
    obtain ⟨rate', -, hlad⟩ := shape.stock c hcmem
    have hqpos : 0 < l.queries := (ladder_levels hlad).2 l (List.mem_of_getElem? hlk)
    have a1 : eval w slot.active = 1 := by simp [hl.active, hkL]
    obtain ⟨xs, hxsRun, hxs, hxsLt, hposEq⟩ := (hQ c hcmem hl).2 hkL
    rw [hlq] at hxsRun hxs hposEq
    obtain ⟨htrees, -, hrAt, -, hdeep, -, -, hcap, hshapeL, hvalsRaw⟩ := hon (by simpa using hkL)
    replace hcap := And.intro hcap.1 (hcap.2.trans capacity)
    rw [hheightEq hkL] at htrees hdeep hvalsRaw
    have hfirst : xs[0]! ∈ xs := by
      cases xs with
      | nil => simp at hxs; omega
      | cons x xs => simp
    have hposAt : positionsAt w o = xs ++ List.replicate (slot.queries.length - l.queries) xs[0]! := by
      have lt : ∀ x ∈ xs ++ List.replicate (slot.queries.length - l.queries) xs[0]!, x < 2 ^ 64 := by
        intro x hx
        have hx' : x ∈ xs := by
          rcases List.mem_append.mp hx with hx | hx
          · exact hx
          · rw [List.eq_of_mem_replicate hx]
            exact hfirst
        exact lt_of_lt_of_le (hxsLt x hx') (Nat.pow_le_pow_right (by omega) hdeep)
      have e : positions.map (fun query => (eval w query).c0.lane.toNat) =
          (positions.map (eval w)).map fun x => x.c0.lane.toNat := by simp [Function.comp_def]
      rw [positionsAt, hoq, e, hposEq, List.map_map]
      exact (List.map_congr_left fun x hx => eOfNat_toNat (lt x hx)).trans (List.map_id _)
    have horow : o.rowWords = (if k = 0 then opening.ladder.lanes
        else ⟨3 * 2 ^ top.folds[k], 3 * 2 ^ top.folds[k], [.constant 1]⟩) := by rw [← ho]
    have hrounds : l.fold = (pt.map (eval w)).length := by rw [hlfold, List.length_map, hptl]
    obtain ⟨opens, free⟩ := hback part (openingTree w o (classHeight c k)) rfl htrees
    refine ⟨xs, hxsRun, hqpos, hxs, hlq, hposEq, by rw [hl.queries]; simp [hkL, hlq, hxs], fun roots' hr => ?_, ?_,
      fun roots => ?_⟩
    · refine BackRunU.queryPad r.2 (slot.queries.length - l.queries) (by omega) hposAt ?_ opens
      rw [hr, openingTree, hotree]
    · rw [hvalsRaw free, hposAt]
      rw [← horow, hrounds]
      refine List.map_congr_left fun q hq => ?_
      simp only [openingTree, hrAt, Option.getD_some]
      refine foldRow_rowLanes k _ _ (hshapeL q (hposAt ▸ hq)) hcap.1 ?_ ?_
      · intro h
        rw [List.length_map, hptl]
        simpa only [ite_eq_left h] using hcap.2
      · intro h
        rw [List.length_map, hptl]
        simp only [ite_eq_right h] at hcap ⊢
        exact ⟨le_antisymm hcap.2 hcap.1, trivial⟩
    · have h := hF act01 roots
      simp only [a1, ↓reduceIte] at h
      rw [hlfold]
      exact h
  refine ⟨fun hk1 l next ss roots hlk hnk hm => ?_, fun hk1 l ss roots hlk hm => ?_, hafter⟩
  · have hkL : k < c.folds.length := by omega
    obtain ⟨xs, hxsRun, hqpos, hxs, hlq, hposEq, hmask, hopen, hvals, foldRun⟩ := common hkL l hlk
    have l0 : eval w slot.last = 0 := by simp [hl.last, show k + 1 ≠ c.folds.length by omega]
    have n1 : eval w slot.next = 1 := by simp [hl.next, hk1]
    have hnext0 : slot.next ≠ .constant 0 := fun e => by
      rw [e, eval_constant] at n1
      exact zero_ne_one n1
    obtain ⟨-, -, -, -, -, q₆, -⟩ := hshape hkL
    have hood₁len : ood₁.length = top.logN - (st.folds ++ pt).length := by
      rw [hood₁l, hood k slot hslot hnext0, classMu, hfolds₁]
    have takeEq : (top.folds.take (k + 1)).sum = (c.folds.take (k + 1)).sum := by
      rw [← hrest, List.take_append_of_le_length (by omega)]
    have takeLe : (c.folds.take (k + 1)).sum ≤ c.folds.sum := by
      have := congrArg List.sum (List.take_append_drop (k + 1) c.folds)
      rw [List.sum_append] at this
      omega
    have hstartC : (st.folds ++ pt).length + classMu c k = c.logN := by
      rw [hfolds₁, takeEq, classMu]
      omega
    have hmuTop : classMu c k ≤ top.logN - (st.folds ++ pt).length := by
      rw [hfolds₁, takeEq, classMu]
      omega
    have hnRun := (hN next01).2 (classMu c k, classHeight c (k + 1), classLeaf c (k + 1))
      ⟨q₆ hk1, by rw [hl.ood]; simp [hk1]⟩
    simp only [n1, ↓reduceIte, true_implies] at hnRun
    obtain ⟨hoodZero, nRun⟩ := hnRun
    obtain ⟨hvalues, hnormalized⟩ := hkeep l0
    have lam := (hlamP next01).2
    simp only [n1, ↓reduceIte] at lam
    refine levelRuns_step base hlk hnk hm hstartC hmuTop (foldRun roots) (resRun l0 roots) (hresZero l0)
      (nRun roots) hood₁len (by rw [hoodZero, ← hood₁l, hood₁len]) hxsRun hqpos hposEq hposl hmask lam
      (hrowsP act01).1 (fun roots' e => hopen roots' (e.trans hm.root)) hvals hclaim' hglued₀ hglued hf hroot'
      hresidual' (fun x hx => ?_) (fun cs hcs x hx => ?_)
    · have hx' := List.mem_map_of_mem (f := eval w) hx
      rw [hvalues] at hx'
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hx'
      rw [← e]
      exact hm.values y hy
    · have hcs' := List.mem_map_of_mem (f := List.map (eval w)) hcs
      rw [hnormalized] at hcs'
      obtain ⟨cs₀, hcs₀, e⟩ := List.mem_map.mp hcs'
      have hx' := List.mem_map_of_mem (f := eval w) hx
      rw [← e] at hx'
      obtain ⟨y, hy, e'⟩ := List.mem_map.mp hx'
      rw [← e']
      exact hm.normalized cs₀ hcs₀ y hy
  · have hkL : k < c.folds.length := by omega
    obtain ⟨xs, hxsRun, hqpos, hxs, hlq, hposEq, -, hopen, hvals, foldRun⟩ := common hkL l hlk
    have l1 : eval w slot.last = 1 := by simp [hl.last, hk1]
    have n0 : eval w slot.next = 0 := by simp [hl.next, show ¬ k + 1 < c.folds.length by omega]
    have hlast0 : slot.last ≠ .constant 0 := fun e => by
      rw [e, eval_constant] at l1
      exact zero_ne_one l1
    obtain ⟨q₁, -, -, -, -, -, q₇⟩ := hshape hkL
    obtain ⟨hmu, hblocksLe⟩ := q₇ hk1
    have h4 : 4 * (2 ^ classMu c k / 4) = 2 ^ classMu c k :=
      Nat.mul_div_cancel' (by simpa using Nat.pow_dvd_pow 2 hmu)
    have hresRun := (hR last01).2 (2 ^ classMu c k / 4) ⟨hblocksLe, by rw [hl.blocks]; simp [hk1]⟩
    simp only [l1, ↓reduceIte, true_implies] at hresRun
    obtain ⟨hresDrop, rRun⟩ := hresRun
    have hfirstEq : eval w first = eval w first₁ := by
      have := (hN next01).1 n0
      simp only [Prod.mk.injEq] at this
      exact this.2.2
    have takeAll : (top.folds.take (k + 1)).sum = c.folds.sum := by
      rw [← hrest, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hslotsLe : slot.queries.length ≤ ladderSlots opening.ladder :=
      List.le_max?_getD_of_mem (List.mem_map.mpr ⟨slot, List.mem_filter.mpr
        ⟨List.mem_of_getElem? hslot, by simpa using hlast0⟩, rfl⟩)
    have hcountLe : xs.length ≤ slot.queries.length := by
      rw [hxs, ← hlq]
      exact q₁
    refine levelRuns_head base hk1 hlk hm (by rw [hfolds₁, takeAll]) hmu
      (by rw [hfolds₁, takeAll, classMu, List.take_of_length_le (by omega)]; omega)
      (by rw [classMu, List.take_of_length_le (by omega)]; exact shape.rounds c hcmem) (foldRun roots) (rRun roots)
      (by rw [hresl]; omega) (fun x hx => ?_) hresFits (nextRun n0 roots) hfirstEq hxsRun hqpos hposEq
      (lamRun n0 roots) ((hlamP next01).1 n0) ((hrowsP act01).1 roots) (hopen roots hm.root) hvl hvals
      (by rw [hclaim', (hlamP next01).1 n0, zero_mul, add_zero]) hglued₀
      (fun ne => let ⟨_, _, hg, _⟩ := hglued ne; ⟨_, hg, rfl⟩) hf hresidual' l1
      (by rw [hb.values.2]; omega) (by rw [hb.normalized.2]; omega) (fun cs hcs => (hb.normalized.1 cs hcs).2)
      ⟨normalized, hcoords, hnl, hsums⟩
    have hx' := List.mem_map_of_mem (f := eval w) hx
    rw [List.map_drop, ← h4, hresDrop] at hx'
    exact List.eq_of_mem_replicate hx'

end VerifierCircuit.Proof
