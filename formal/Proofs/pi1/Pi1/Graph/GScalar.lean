module

public import Pi1.Graph.Tactic

/-!
# The generic helpers simulate: `Scalar.lean`

`crates/leanvm/statement/src/scalar.rs`'s default methods and `multilinear.rs`, as `Spec.Pi1` writes them once for
both readings: on the recorder each simulates the verifier's on `E`.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field

variable {env : Env}

/-- `zero` on the recorder simulates `zero` on `E`. -/
theorem sim_zero {w : Val} : SimAt env w (zero (S := Nat) (M := RecordM)) (zero (S := E) (M := ChannelM Id)) :=
  sim_const 0

/-- `one` on the recorder simulates `one` on `E`. -/
theorem sim_one {w : Val} : SimAt env w (one (S := Nat) (M := RecordM)) (one (S := E) (M := ChannelM Id)) :=
  sim_const 1

/-- `square` on the recorder simulates `square` on `E`. -/
theorem sim_square {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') :
    SimAt env w (square (M := RecordM) a) (square (M := ChannelM Id) a') :=
  sim_mul h h

/-- `squareN` on the recorder simulates `squareN` on `E`. -/
theorem sim_squareN : ∀ (k : Nat) {w : Val} {a : Nat} {a' : E}, Rel.R w a a' →
    SimAt env w (squareN (M := RecordM) a k) (squareN (M := ChannelM Id) a' k)
  | 0, _, _, _, h => SimAt.pure h
  | k + 1, _, _, _, h => SimAt.bind (sim_square h) fun _ _ _ _ hb ↦ sim_squareN k hb

theorem sim_powLoop : ∀ (fuel : Nat) {w : Val} {base out : Nat} {base' out' : E} (n : Nat),
    Rel.R w base base' → Rel.R w out out' →
    SimAt env w (powLoop (M := RecordM) fuel base out n) (powLoop (M := ChannelM Id) fuel base' out' n)
  | 0, _, _, _, _, _, _, _, ho => SimAt.pure ho
  | fuel + 1, w, base, out, base', out', n, hb, ho => by
    unfold powLoop
    by_cases hn : n = 0
    · rw [ite_pos hn, ite_pos hn]; exact SimAt.pure ho
    · rw [ite_neg hn, ite_neg hn]
      dsimp only
      refine SimAt.jp_ite (n % 2 = 1) (SimAt.ite _ (fun _ ↦ sim_mul ho hb) (fun _ ↦ SimAt.pure ho))
        fun w1 o o' hw1 hoo ↦ ?_
      · rel_up hw1
        exact SimAt.bind (sim_square hb) fun w2 b b' hw2 hbb ↦ by
          rel_up hw2
          exact sim_powLoop fuel (n / 2) hbb hoo

/-- `pow` on the recorder simulates `pow` on `E`. -/
theorem sim_pow {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') (n : Nat) :
    SimAt env w (pow (M := RecordM) a n) (pow (M := ChannelM Id) a' n) :=
  SimAt.bind sim_one fun _ _ _ hw ho ↦ sim_powLoop (n + 1) n (Rel.mono hw h) ho

/-- `sumList` on the recorder simulates `sumList` on `E`. -/
theorem sim_sumList {w : Val} {l : List Nat} {l' : List E} (h : Rel.R w l l') :
    SimAt env w (sumList (M := RecordM) l) (sumList (M := ChannelM Id) l') :=
  SimAt.bind sim_zero fun _ _ _ hw hz ↦
    SimAt.foldlM (fun _ _ _ _ _ _ ha hx ↦ sim_add ha hx) (Rel.mono hw h) hz

/-- `sumMap` of simulating functions over related lists simulates on the recorder. -/
theorem sim_sumMap {w : Val} {ι ι' : Type} [Rel ι ι'] {items : List ι} {items' : List ι'}
    (hi : Rel.R w items items') {f : ι → RecordM Nat} {g : ι' → ChannelM Id E}
    (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x')) :
    SimAt env w (sumMap (M := RecordM) items f) (sumMap (M := ChannelM Id) items' g) :=
  SimAt.bind sim_zero fun _ _ _ hw hz ↦
    SimAt.foldlM (fun w' _ _ x x' hw' ha hx ↦
      SimAt.bind (hf w' x x' (hw.trans hw') hx) fun _ _ _ hw'' hy ↦ sim_add (Rel.mono hw'' ha) hy)
      (Rel.mono hw hi) hz

theorem sim_powers {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') (count : Nat) :
    SimAt env w (powers (M := RecordM) a count) (powers (M := ChannelM Id) a' count) := by
  unfold powers
  refine SimAt.bind sim_one fun w1 o o' hw1 ho ↦ ?_
  rel_up hw1
  refine SimAt.bind (SimAt.foldlM (σ := Array Nat × Nat) (σ' := Array E × E)
    (fun w2 p p' x x' hw2 hp _ ↦ ?_) (rel_data_list _) ⟨List.Forall₂.nil, ho⟩)
    fun w3 p p' _ hp ↦ ?_
  · obtain ⟨out, power⟩ := p
    obtain ⟨out', power'⟩ := p'
    obtain ⟨hout, hpow⟩ := hp
    rel_up hw2
    exact SimAt.bind (sim_mul hpow h) fun _ _ _ hw hm ↦ SimAt.pure ⟨rel_push (Rel.mono hw hout)
      (Rel.mono hw hpow), hm⟩
  · obtain ⟨out, power⟩ := p
    obtain ⟨out', power'⟩ := p'
    exact SimAt.pure hp.1

/-- `squares` on the recorder simulates `squares` on `E`. -/
theorem sim_squares {w : Val} {a : Nat} {a' : E} (h : Rel.R w a a') :
    ∀ count : Nat, SimAt env w (squares (M := RecordM) a count) (squares (M := ChannelM Id) a' count)
  | 0 => SimAt.pure List.Forall₂.nil
  | count + 1 => by
    unfold squares
    refine SimAt.bind (SimAt.foldlM (σ := Array Nat × Nat) (σ' := Array E × E)
      (fun w2 p p' x x' hw2 hp _ ↦ ?_) (rel_data_list _) ⟨rel_push List.Forall₂.nil h, h⟩)
      fun w3 p p' _ hp ↦ ?_
    · obtain ⟨out, last⟩ := p
      obtain ⟨out', last'⟩ := p'
      obtain ⟨hout, hlast⟩ := hp
      dsimp only
      sstep (sim_square hlast)
      sdone
    · obtain ⟨out, last⟩ := p
      obtain ⟨out', last'⟩ := p'
      exact SimAt.pure hp.1

theorem sim_eqKernelStage {w : Val} {out : Array Nat} {out' : Array E} {a : Nat} {a' : E}
    (hout : Rel.R w out out') (ha : Rel.R w a a') :
    SimAt env w (eqKernelStage (M := RecordM) out a) (eqKernelStage (M := ChannelM Id) out' a') := by
  unfold eqKernelStage
  dsimp only
  refine SimAt.bind (SimAt.forIn_arr (σ := Array Nat × Array Nat) (σ' := Array E × Array E)
    (fun w1 v v' p p' hw1 hv hp ↦ ?_) hout ⟨List.Forall₂.nil, List.Forall₂.nil⟩) fun w2 p p' _ hp ↦ ?_
  · obtain ⟨lo, hi⟩ := p
    obtain ⟨lo', hi'⟩ := p'
    obtain ⟨hlo, hhi⟩ := hp
    rel_up hw1
    dsimp only
    sstep (sim_mul hv ha)
    sstep (sim_add hv (by assumption))
    sdone
  · obtain ⟨lo, hi⟩ := p
    obtain ⟨lo', hi'⟩ := p'
    exact SimAt.pure (rel_arr_append hp.1 hp.2)

/-- `eqKernel` on the recorder simulates `eqKernel` on `E`. -/
theorem sim_eqKernel {w : Val} {point : List Nat} {point' : List E} (h : Rel.R w point point') :
    SimAt env w (eqKernel (M := RecordM) point) (eqKernel (M := ChannelM Id) point') := by
  unfold eqKernel
  sstep sim_zero
  sstep sim_one
  exact SimAt.foldlM (fun _ _ _ _ _ _ ha hx ↦ sim_eqKernelStage ha hx) (by assumption) (rel_push rel_nil
    (by assumption))

/-- `eqEval` on the recorder simulates `eqEval` on `E`. -/
theorem sim_eqEval {w : Val} {l m : List Nat} {l' m' : List E} (hl : Rel.R w l l') (hm : Rel.R w m m') :
    SimAt env w (eqEval (M := RecordM) l m) (eqEval (M := ChannelM Id) l' m') := by
  unfold eqEval
  sstep sim_one
  refine SimAt.foldlM (fun w1 acc acc' p p' hw1 hacc hp ↦ ?_) (rel_zip hl hm) (by assumption)
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨hx, hy⟩ := hp
  dsimp only
  sstep sim_one
  sstep (sim_add (by assumption) hx)
  sstep (sim_add (by assumption) hy)
  exact sim_mul (by assumption) (by assumption)

/-- `dot` on the recorder simulates `dot` on `E`. -/
theorem sim_dot {w : Val} {l m : List Nat} {l' m' : List E} (hl : Rel.R w l l') (hm : Rel.R w m m') :
    SimAt env w (dot (M := RecordM) l m) (dot (M := ChannelM Id) l' m') := by
  unfold dot
  sstep sim_zero
  refine SimAt.foldlM (fun w1 acc acc' p p' hw1 hacc hp ↦ ?_) (rel_zip hl hm) (by assumption)
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨hx, hy⟩ := hp
  dsimp only
  sstep (sim_mul hx hy)
  exact sim_add hacc (by assumption)

/-- `polyEval` on the recorder simulates `polyEval` on `E`. -/
theorem sim_polyEval {w : Val} {l : List Nat} {l' : List E} (hl : Rel.R w l l') {a : Nat} {a' : E}
    (ha : Rel.R w a a') : SimAt env w (polyEval (M := RecordM) l a) (polyEval (M := ChannelM Id) l' a') := by
  unfold polyEval
  sstep sim_zero
  refine SimAt.foldlM (fun w1 acc acc' c c' hw1 hacc hc ↦ ?_) (rel_reverse hl) (by assumption)
  rel_up hw1
  sstep (sim_mul hacc ha)
  exact sim_add (by assumption) hc

/-- `nextScalars` on the recorder simulates `nextScalars` on `E`. -/
theorem sim_nextScalars {w : Val} (count : Nat) :
    SimAt env w (nextScalars (S := Nat) (M := RecordM) count) (nextScalars (S := E) (M := ChannelM Id) count) :=
  SimAt.mapM (fun _ _ _ _ _ ↦ sim_nextScalar) (rel_data_list _)

theorem sim_samples {w : Val} (count : Nat) :
    SimAt env w (samples (S := Nat) (M := RecordM) count) (samples (S := E) (M := ChannelM Id) count) :=
  SimAt.mapM (fun _ _ _ _ _ ↦ sim_sample) (rel_data_list _)

/-! ## `Domain.lean` -/

theorem sim_successorsTake {w : Val} {first : Nat} {first' : E} (h : Rel.R w first first')
    {next : Nat → RecordM Nat} {next' : E → ChannelM Id E}
    (hn : ∀ w' a a', w.Le w' → Rel.R w' a a' → SimAt env w' (next a) (next' a')) (count : Nat) :
    SimAt env w (successorsTake (M := RecordM) first next count)
        (successorsTake (M := ChannelM Id) first' next' count) := by
  unfold successorsTake
  refine SimAt.ite _ (fun _ ↦ SimAt.pure List.Forall₂.nil) fun _ ↦ ?_
  refine SimAt.bind (SimAt.foldlM (σ := Array Nat × Nat) (σ' := Array E × E)
    (fun w2 p p' x x' hw2 hp _ ↦ ?_) (rel_data_list _) ⟨List.Forall₂.nil, h⟩) fun w3 p p' _ hp ↦ ?_
  · obtain ⟨out, cur⟩ := p
    obtain ⟨out', cur'⟩ := p'
    obtain ⟨hout, hcur⟩ := hp
    dsimp only
    sstep (hn w2 cur cur' hw2 hcur)
    sdone
  · obtain ⟨out, cur⟩ := p
    obtain ⟨out', cur'⟩ := p'
    exact SimAt.pure hp.1

/-- `digits` on the recorder simulates `digits` on `E`. -/
theorem sim_digits {w : Val} {t : Nat} {t' : E} (h : Rel.R w t t') (count : Nat) :
    SimAt env w (digits (M := RecordM) t count) (digits (M := ChannelM Id) t' count) :=
  sim_successorsTake h (fun _ _ _ _ ha ↦ by
    sstep (sim_mul ha ha)
    exact sim_add (by assumption) (by assumption)) count

/-- `coordinatesAt` on the recorder simulates `coordinatesAt` on `E`. -/
theorem sim_coordinatesAt {w : Val} {t : Nat} {t' : E} (h : Rel.R w t t') (functionals : Array (Array K)) :
    SimAt env w (coordinatesAt (M := RecordM) t functionals) (coordinatesAt (M := ChannelM Id) t' functionals) := by
  unfold coordinatesAt
  sstep (sim_successorsTake h (fun _ _ _ _ ha ↦ sim_square ha) _)
  refine SimAt.mapM (fun w1 row row' hw1 hrow ↦ ?_) (rel_data_list _)
  rel_up hw1
  obtain rfl := Rel.Data.eq hrow
  refine sim_sumMap (rel_filter (rel_zip (rel_data_list _) (by assumption)) fun a b hab ↦ ?_)
    fun w2 p p' hw2 hp ↦ ?_
  · obtain ⟨x, y⟩ := a
    obtain ⟨x', y'⟩ := b
    obtain ⟨hx, -⟩ := hab
    obtain rfl := Rel.Data.eq hx
    rfl
  · obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := p'
    obtain ⟨hx, hy⟩ := hp
    obtain rfl := Rel.Data.eq hx
    dsimp only
    sstep (sim_const _)
    exact sim_mul (by assumption) hy

/-- `activeVanishingFromBits` on the recorder simulates it on `E`. -/
theorem sim_activeVanishingFromBits {w : Val} {ws bs : List Nat} {ws' bs' : List E} (hw : Rel.R w ws ws')
    (hb : Rel.R w bs bs') (r : Nat) :
    SimAt env w (activeVanishingFromBits (M := RecordM) ws bs r)
        (activeVanishingFromBits (M := ChannelM Id) ws' bs' r) := by
  unfold activeVanishingFromBits
  sstep sim_one
  sstep (sim_add (rel_getElem! Rel.default (by assumption) r) (by assumption))
  sstep (sim_mul (rel_getElem! Rel.default (by assumption) r) (by assumption))
  sstep (sim_add (by assumption) (by assumption))
  refine SimAt.foldlM (fun w1 acc acc' b b' hw1 hacc hb ↦ ?_) (rel_data_list _) (by assumption)
  obtain rfl := Rel.Data.eq hb
  rel_up hw1
  sstep (sim_const _)
  sstep (sim_add (rel_getElem! Rel.default (by assumption) _) (by assumption))
  sstep (sim_mul (rel_getElem! Rel.default (by assumption) _) (by assumption))
  sstep (sim_add (by assumption) (by assumption))
  exact sim_mul (by assumption) (by assumption)

/-- `vanishingRatio` on the recorder simulates `vanishingRatio` on `E`. -/
theorem sim_vanishingRatio {w : Val} {ws : List Nat} {ws' : List E} (hw : Rel.R w ws ws') (r m : Nat) :
    SimAt env w (vanishingRatio (M := RecordM) ws r m) (vanishingRatio (M := ChannelM Id) ws' r m) := by
  unfold vanishingRatio
  sstep sim_one
  refine SimAt.foldlM (fun w1 acc acc' j j' hw1 hacc hj ↦ ?_) (rel_data_list _) (by assumption)
  obtain rfl := Rel.Data.eq hj
  rel_up hw1
  sstep sim_one
  sstep (sim_add (rel_getElem! Rel.default (by assumption) _) (by assumption))
  exact sim_mul (by assumption) (by assumption)

macro_rules | `(tactic| ssum) => `(tactic|
    ((refine SimAt.bind (sim_sumMap (by srel) (fun _ _ _ hw hg ↦ ?_))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| ssum) => `(tactic|
    ((refine SimAt.bind (sim_sumMap (rel_data_list _) (fun _ _ _ hw hg ↦ ?_))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (cases Rel.Data.eq hg; rel_up hw; sauto) | (rel_up hw'; rel_split)))

end Pi1.Graph

end
