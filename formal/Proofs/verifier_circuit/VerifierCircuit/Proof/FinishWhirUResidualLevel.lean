module

public import VerifierCircuit.Proof.FinishWhirUPorts

public import VerifierCircuit.Proof.FinishWhirUResidualSteps
import Batteries.Control.Lemmas

/-! # The levels of WHIR give the residual entries new cells

A level adds the outputs of its residual branch to the residual of the fold state (`zipAdd_new`). The outputs are new
entries past the old ones, so the first limbs stay pairwise different and allocated (`levelU_residual`). After the level
that writes a block for each four entries, with a last selector and block masks that are not the constant 0, each entry
has cells (`residualCells_of`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

private theorem walkLift_run {α : Type} {f : Build α} {t u : Transcript} {s b : Builder} {x : α}
    (run : ((liftM f : Walk α).run t).run s = some ((x, u), b)) : f.run s = some (x, b) ∧ u = t := by
  obtain ⟨⟨y, c⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp run
  cases h₂
  exact ⟨h₁, rfl⟩

private theorem firstLimbs_cons (x : Val) (xs : List Val) :
    firstLimbs (x :: xs) = (x.cells.map (·[0])).toList ++ firstLimbs xs := by
  cases h : x.cells <;> simp [firstLimbs, h]

/-- A sum has the first limb of a side or a new first limb, and it has cells where a side has cells and the first limbs
of the sides differ. -/
private theorem add_first {a c y : Val} {s b : Builder} (run : (a.add c).run s = some (y, b)) :
    (∀ Y, y.cells = some Y → a.cells.map (·[0]) = some Y[0] ∨ c.cells.map (·[0]) = some Y[0] ∨
      s.values.size ≤ Y[0] ∧ Y[0] < b.values.size) ∧
    ((a.cells.map (·[0])) ≠ (c.cells.map (·[0])) → (a.cells.isSome ∨ c.cells.isSome) → y.cells.isSome) := by
  rcases add_cases run with ⟨hc, e⟩ | ⟨ha, e⟩ | ⟨same, e⟩ | ⟨x, z, P, ha, hc, -, e, -, lo, hi⟩
  · exact ⟨fun Y h => .inl (by rw [← e, h]; rfl), fun _ some => by rw [e]; simpa [hc] using some⟩
  · exact ⟨fun Y h => .inr (.inl (by rw [← e, h]; rfl)), fun _ some => by rw [e]; simpa [ha] using some⟩
  · exact ⟨fun Y h => (by rw [e] at h; cases h), fun ne _ => absurd (by rw [same]) ne⟩
  · exact ⟨fun Y h => .inr (.inr (by rw [e] at h; cases h; exact ⟨lo, hi _ (by simp)⟩)), fun _ _ => by simp [e]⟩

/-- The sums of the old entries with the new entries of an interval past them, with the old entries past the new ones,
have pairwise different first limbs. Each first limb is a first limb of the inputs or new. Each sum has cells where
each old entry has cells, or where each new entry has cells and there are as many new entries as old ones. -/
private theorem zipAdd_new {f : Val × Val → Walk Val} (hf : ∀ a c, f (a, c) = liftM (a.add c)) {n m : Nat}
    (nm : n ≤ m) :
    ∀ (olds rs : List Val) {s b : Builder} {t u : Transcript} {ys : List Val},
      (((olds.zip rs).mapM f).run t).run s = some ((ys, u), b) →
      (∀ i ∈ firstLimbs olds, i < n) → (firstLimbs olds).Nodup → (∀ i ∈ firstLimbs rs, n ≤ i ∧ i < m) →
      (firstLimbs rs).Nodup → m ≤ s.values.size →
      RecordingGrowth s b ∧ (ys ++ olds.drop rs.length).length = olds.length ∧
        (∀ i ∈ firstLimbs (ys ++ olds.drop rs.length),
          i ∈ firstLimbs olds ∨ i ∈ firstLimbs rs ∨ s.values.size ≤ i ∧ i < b.values.size) ∧
        (firstLimbs (ys ++ olds.drop rs.length)).Nodup ∧
        ((∀ x ∈ olds, x.cells.isSome) ∨ (∀ x ∈ rs, x.cells.isSome) ∧ olds.length ≤ rs.length →
          ∀ y ∈ ys ++ olds.drop rs.length, y.cells.isSome)
  | [], rs, s, b, t, u, ys, hrun, _, _, _, _, _ => by
    simp only [List.zip_nil_left, List.mapM_nil, StateT.run_pure] at hrun
    cases hrun
    exact ⟨growthInvariant.refl _, by simp, by simp [firstLimbs], by simp [firstLimbs], by simp⟩
  | o :: os, [], s, b, t, u, ys, hrun, _, nlo, _, _, _ => by
    simp only [List.zip_nil_right, List.mapM_nil, StateT.run_pure] at hrun
    cases hrun
    refine ⟨growthInvariant.refl _, by simp, fun i m => .inl (by simpa using m), by simpa using nlo, ?_⟩
    rintro (all | ⟨-, le⟩)
    · simpa using all
    · simp at le
  | o :: os, r :: rr, s, b, t, u, ys, hrun, lo, nlo, lr, nr, ms => by
    simp only [List.zip_cons_cons, List.mapM_cons, StateT.run_bind, hf] at hrun
    obtain ⟨⟨⟨y, t₁⟩, s₁⟩, h₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨⟨zs, t₂⟩, s₂⟩, h₂, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    replace h₁ := (walkLift_run h₁).1
    have g₁ : RecordingGrowth s s₁ := (KeepsPorts.add _ _).eq h₁
    rw [firstLimbs_cons] at lo nlo lr nr
    obtain ⟨-, nos, dos⟩ := List.nodup_append.mp nlo
    obtain ⟨-, nrr, drr⟩ := List.nodup_append.mp nr
    obtain ⟨g₂, len, src, nd, cells⟩ := zipAdd_new hf nm os rr h₂ (fun i m => lo i (List.mem_append_right _ m)) nos
      (fun i m => lr i (List.mem_append_right _ m)) nrr (ms.trans g₁.size)
    obtain ⟨first, has⟩ := add_first h₁
    have size := g₁.size
    -- The first limb of the sum is the first limb of a side or new, and no later output has it.
    have fresh : ∀ Y, y.cells = some Y → Y[0] ∉ firstLimbs (zs ++ os.drop rr.length) := by
      intro Y hY mem
      rcases src _ mem with m' | m' | ⟨late, -⟩ <;> rcases first Y hY with e | e | ⟨early, early'⟩
      · exact dos _ (by simp [e]) _ m' rfl
      · exact absurd (lr Y[0] (by simp [e])).1 (Nat.not_le.mpr (lo Y[0] (List.mem_append_right _ m')))
      · exact absurd early (Nat.not_le.mpr ((lo Y[0] (List.mem_append_right _ m')).trans_le (nm.trans ms)))
      · exact absurd (lr Y[0] (List.mem_append_right _ m')).1 (Nat.not_le.mpr (lo Y[0] (by simp [e])))
      · exact drr _ (by simp [e]) _ m' rfl
      · exact absurd early (Nat.not_le.mpr ((lr Y[0] (List.mem_append_right _ m')).2.trans_le ms))
      · exact absurd late (Nat.not_le.mpr ((lo Y[0] (by simp [e])).trans_le (nm.trans (ms.trans size))))
      · exact absurd late (Nat.not_le.mpr ((lr Y[0] (by simp [e])).2.trans_le (ms.trans size)))
      · exact absurd late (Nat.not_le.mpr early')
    refine ⟨growthInvariant.trans g₁ g₂, by simpa using len, fun i m => ?_, ?_, fun h z m => ?_⟩
    · simp only [List.length_cons, List.drop_succ_cons, List.cons_append] at m
      rw [firstLimbs_cons] at m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨Y, hY, rfl⟩ : ∃ Y, y.cells = some Y ∧ Y[0] = i := by
          cases h : y.cells <;> simp_all
        rcases first Y hY with e | e | ⟨a, c⟩
        · exact .inl (by rw [firstLimbs_cons]; simp [e])
        · exact .inr (.inl (by rw [firstLimbs_cons]; simp [e]))
        · exact .inr (.inr ⟨a, c.trans_le g₂.size⟩)
      · rcases src i m with m | m | ⟨a, c⟩
        · exact .inl (by rw [firstLimbs_cons]; exact List.mem_append_right _ m)
        · exact .inr (.inl (by rw [firstLimbs_cons]; exact List.mem_append_right _ m))
        · exact .inr (.inr ⟨size.trans a, c⟩)
    · simp only [List.length_cons, List.drop_succ_cons, List.cons_append]
      rw [firstLimbs_cons]
      cases hY : y.cells with
      | none => simpa using nd
      | some Y => simpa using ⟨fresh Y hY, nd⟩
    · simp only [List.length_cons, List.drop_succ_cons, List.cons_append] at m
      rcases List.mem_cons.mp m with rfl | m
      · refine has (fun e => ?_) ?_
        · cases ho : o.cells with
          | none => rw [ho] at e; cases hr : r.cells <;> simp_all
          | some O =>
            rw [ho] at e
            exact absurd (lr O[0] (by rw [← e]; simp)).1 (Nat.not_le.mpr (lo O[0] (by simp [ho])))
        · rcases h with all | ⟨all, -⟩
          · exact .inl (all o List.mem_cons_self)
          · exact .inr (all r List.mem_cons_self)
      · refine cells ?_ z m
        rcases h with all | ⟨all, le⟩
        · exact .inl fun x m => all x (List.mem_cons_of_mem _ m)
        · exact .inr ⟨fun x m => all x (List.mem_cons_of_mem _ m), by simpa using le⟩

private theorem optionR {α β : Type} {s : Builder} {t : Transcript} {o : Option α} {g : α → Walk β}
    {Q : β → Builder → Prop} (h : ∀ a, o = some a → Recorder.Result s t (g a) Q) :
    Recorder.Result s t (liftM o >>= g) Q := by
  constructor; intro u b x run
  cases e : o with
  | none => simp [e] at run
  | some a =>
    simp only [e] at run
    exact (h a e).check run

private theorem iteR {α : Type} {s : Builder} {t : Transcript} {c : Prop} [Decidable c] {f g : Walk α}
    {Q : α → Builder → Prop} (yes : Recorder.Result s t f Q) (no : Recorder.Result s t g Q) :
    Recorder.Result s t (if c then f else g) Q := by
  split
  · exact yes
  · exact no

/-- A level keeps the first limbs of the residual pairwise different and allocated, and keeps its length. Each entry
has cells after it where each entry had cells before it, or where the level has a last selector and block masks that
are not the constant 0 and a block for each four entries. -/
private theorem levelU_residual {merkle : Whir.Openings} (openings : OpeningsPorts growthInvariant merkle)
    (state : Whir.FoldState) (pool : merkle.Pool) (ladder : Whir.Ladder) (k : Nat) {s : Builder} (t : Transcript)
    (inv : ∀ i ∈ firstLimbs state.residual, i < s.values.size) (nodup : (firstLimbs state.residual).Nodup) :
    Recorder.Result s t (state.level merkle pool ladder k) fun out b =>
      out.1.residual.length = state.residual.length ∧ (∀ i ∈ firstLimbs out.1.residual, i < b.values.size) ∧
        (firstLimbs out.1.residual).Nodup ∧
        ((∀ x ∈ state.residual, x.cells.isSome) ∨ (∀ slot, ladder.levels[k]? = some slot →
          slot.last ≠ .constant 0 ∧ (∀ x ∈ slot.blocks, x ≠ .constant 0) ∧
            state.residual.length ≤ 4 * slot.blocks.length) → ∀ x ∈ out.1.residual, x.cells.isSome) := by
  have val (sel : Val) : ∀ a b : Val, PortsKept (Mux.mux a sel b) := fun a b => Mux.val_ports a sel b
  unfold Whir.FoldState.level
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine optionR fun top _ => optionR fun slot hslot => optionR fun count _ => ?_
  refine Recorder.skipR (keepPorts_for _ _ fun _ acc => PortActions.bind (switched_ports _ _
    (PortActions.bind (sumcheckRoundPoly_ports ..) fun _ => PortActions.bind sample_ports fun _ =>
      PortActions.bind (transcript_lift (polyEval_ports ..)) fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (val _) (val _) a _) fun _ => PortActions.pure _) fun _ u₁ b₁ g₁ => ?_
  refine Recorder.bindR (P := fun p b => p.1.length = 4 * slot.blocks.length ∧
      NewEntries b₁.values.size b.values.size p.1 ∧
      (slot.last ≠ .constant 0 → (∀ x ∈ slot.blocks, x ≠ .constant 0) → ∀ x ∈ p.1, x.cells.isSome))
    ⟨fun h => residualBranch_new h⟩ fun p u₂ b₂ g₂ hp => ?_
  obtain ⟨rs, first⟩ := p
  obtain ⟨lenR, newR, cellsR⟩ := hp
  have hm : b₂.values.size ≤ b₂.values.size := le_rfl
  dsimp only
  refine Recorder.skipR (switched_ports _ _ (PortActions.bind digest_ports fun _ =>
      PortActions.bind (keepPorts_list _ fun sel => switched_ports sel _ sample_ports fun a => val sel a _) fun _ =>
        PortActions.bind scalar_ports fun _ => PortActions.bind (grindCheckIf_ports _ _) fun _ =>
          PortActions.bind sample_ports fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.prod_ports (fun a b => Mux.vector_ports a _ b) (Mux.list_ports (val _)))
      (Mux.prod_ports (val _) (val _)) a _) fun ⟨⟨_, _⟩, _, _⟩ _ _ g => ?_
  replace hm := hm.trans g.size
  clear g
  dsimp only
  refine Recorder.skipR (queriesU_ports _ _) fun positions _ _ g => ?_
  replace hm := hm.trans g.size
  clear g
  refine iteR (Recorder.skipR (PortActions.pure _) fun _ _ _ g => ?_)
    (Recorder.skipR (transcript_lift (OneHot.new_ports ..)) fun _ _ _ g => ?_)
  all_goals
    replace hm := hm.trans g.size
    clear g
    refine Recorder.skipR (transcript_lift (eqKernel_ports _)) fun _ _ _ g => ?_
    replace hm := hm.trans g.size
    clear g
    refine Recorder.skipR (switched_ports _ _ sample_ports fun a => val _ a _) fun lambda _ _ g => ?_
    replace hm := hm.trans g.size
    clear g
    refine Recorder.skipR (transcript_lift (levelWeights_ports ..)) fun _ _ _ g => ?_
    replace hm := hm.trans g.size
    clear g
    refine Recorder.skipR (switched_ports _ _ (openings.open _ _ _ _ _ fun ws => ?_) fun a =>
      Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) a _)
      fun ⟨_, _⟩ _ _ g => ?_
    · split
      · exact PortActions.bind (PortActions.pure _) fun _ => dot_ports _ _
      · exact PortActions.bind (keepPorts_list _ fun g => by repeat port_step) fun _ => dot_ports _ _
    replace hm := hm.trans g.size
    clear g
    dsimp only
    refine Recorder.skipR (transcript_lift (coordinates_ports _ _)) fun _ _ _ g => ?_
    replace hm := hm.trans g.size
    clear g
    refine iteR ?_ ?_
    on_goal 1 =>
      iterate 7
        refine Recorder.skipR (by repeat first
          | with_reducible apply transcript_lift | with_reducible apply keepPorts_list
          | with_reducible apply powers_ports | with_reducible apply dot_ports | port_step) fun _ _ _ g => ?_
        replace hm := hm.trans g.size
        clear g
  all_goals
    have nm : s.values.size ≤ b₂.values.size := g₁.size.trans g₂.size
    refine Recorder.bindR ⟨fun h => zipAdd_new (fun _ _ => rfl) nm _ _ h inv nodup
      (fun i m => let ⟨lo, hi⟩ := newR.firstLimbs i m; ⟨g₁.size.trans lo, hi⟩) newR.2 hm⟩
      fun ys _ b₅ g₅ ⟨len, src, nd, cells⟩ => ?_
    refine Recorder.skipR (by repeat first
        | with_reducible apply PortActions.bind | with_reducible apply transcript_lift
        | with_reducible apply PortActions.pure | with_reducible apply keepPorts_list
        | with_reducible apply keepPorts_for | exact transcript_lift (keepPorts_option _) | port_step)
      fun _ _ b₆ g₆ => Recorder.pureR ?_
    refine ⟨len, fun i m => ?_, nd, fun h => cells (h.imp_right fun all => ?_)⟩
    · rcases src i m with m | m | ⟨-, hi⟩
      · exact (inv i m).trans_le (nm.trans (hm.trans (g₅.size.trans g₆.size)))
      · exact (newR.firstLimbs i m).2.trans_le (hm.trans (g₅.size.trans g₆.size))
      · exact hi.trans_le g₆.size
    · obtain ⟨last, blocks, room⟩ := all slot hslot
      exact ⟨cellsR last blocks, by rw [lenR]; exact room⟩

/-- Where each value has cells, the list of the first limbs of the cells is the list of the first limbs. -/
private theorem firstCells_of {xs : List Val} {n : Nat} (cells : ∀ x ∈ xs, x.cells.isSome)
    (below : ∀ i ∈ firstLimbs xs, i < n) (nodup : (firstLimbs xs).Nodup) : FirstCells xs n := by
  have e : xs.map (fun x => x.cells.map (·[0])) = (firstLimbs xs).map some := by
    clear below nodup
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (cells x List.mem_cons_self)
      simp [firstLimbs_cons, hX, ih fun y m => cells y (List.mem_cons_of_mem _ m)]
  refine ⟨fun x m => ?_, e ▸ nodup.map (Option.some_injective _)⟩
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (cells x m)
  exact ⟨X, hX, below _ (List.mem_filterMap.mpr ⟨x, m, by simp [hX]⟩)⟩

/-- A fold of `Recorder.Result` steps: each step from the state after `done` gives the state after `done ++ [x]`. -/
private theorem foldR {α β : Type} {f : β → α → Walk β} (P : List α → β → Builder → Prop)
    (step : ∀ done x y s t, P done y s → Recorder.Result s t (f y x) (P (done ++ [x]))) :
    ∀ (xs done : List α) (y : β) (s : Builder) (t : Transcript), P done y s →
      Recorder.Result s t (xs.foldlM f y) (P (done ++ xs))
  | [], done, y, s, t, h => by simpa using Recorder.pureR h
  | x :: xs, done, y, s, t, h => by
    rw [List.foldlM_cons]
    refine Recorder.bindR (step done x y s t h) fun z u b _ hz => ?_
    simpa using foldR P step xs (done ++ [x]) z b u hz

/-- After the levels, the residual entries have allocated cells with pairwise different first limbs, where the Merkle
openings keep the growth of the recording and some level has a last selector and block masks that are not the
constant 0 and a block for each four entries. -/
theorem residualCells_of {merkle : Whir.Openings} (openings : OpeningsPorts growthInvariant merkle)
    {opening : Universal.Opening}
    (wide : ∃ (k : Nat) (slot : Universal.Whir.Level), opening.ladder.levels[k]? = some slot ∧ slot.last ≠ .constant 0 ∧
      (∀ x ∈ slot.blocks, x ≠ .constant 0) ∧ 2 ^ opening.ladder.rounds.length ≤ 4 * slot.blocks.length) :
    ResidualCells merkle opening := by
  intro s b t u state pool run
  obtain ⟨L, slot, hslot, last, blocks, room⟩ := wide
  let P : List Nat → Whir.FoldState × merkle.Pool → Builder → Prop := fun done y c =>
    y.1.residual.length = 2 ^ opening.ladder.rounds.length ∧ (∀ i ∈ firstLimbs y.1.residual, i < c.values.size) ∧
      (firstLimbs y.1.residual).Nodup ∧ (L ∈ done → ∀ x ∈ y.1.residual, x.cells.isSome)
  have start : P [] (Whir.FoldState.new opening, merkle.default) s := by
    refine ⟨by simp [Whir.FoldState.new], ?_, ?_, by simp⟩ <;>
      simp [Whir.FoldState.new, firstLimbs, Val.constant]
  suffices step : ∀ done k (y : Whir.FoldState × merkle.Pool) c t, P done y c →
      Recorder.Result c t (y.1.level merkle y.2 opening.ladder k) (P (done ++ [k])) by
    obtain ⟨-, -, below, nodup, cells⟩ := (foldR P (fun done k y c t h => by
      obtain ⟨state, pool⟩ := y
      exact step done k (state, pool) c t h) _ [] _ s t start).check run
    exact firstCells_of (cells (by simpa using (List.getElem?_eq_some_iff.mp hslot).1)) below nodup
  rintro done k ⟨state, pool⟩ c t ⟨len, below, nodup, cells⟩
  refine (levelU_residual openings state pool opening.ladder k t below nodup).imp
    fun out b ⟨len', below', nodup', cells'⟩ => ⟨len'.trans len, below', nodup', fun mem => cells' ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact .inl (cells mem)
  · obtain rfl := List.mem_singleton.mp mem
    refine .inr fun slot' hslot' => ?_
    rw [hslot] at hslot'
    cases hslot'
    exact ⟨last, blocks, by rw [len]; exact room⟩

end VerifierCircuit.Proof
