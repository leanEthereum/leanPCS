module

public import Pi1.Graph.Tactic

/-!
# The generic helpers simulate: `Scalar.lean`

`crates/leanvm/statement/src/scalar.rs`'s default methods and `multilinear.rs`, as `Spec.Pi1` writes them once for
both readings: on the paired run each simulates the verifier's on `E`.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-- The paired scalar's machine. -/
abbrev P (env : Env) := PM env

theorem sim_zero {w : Val} : SimAt env w (zero (S := Nat × E) (M := PM env)) (zero (S := E) (M := ChannelM Id)) :=
  sim_const 0

theorem sim_one {w : Val} : SimAt env w (one (S := Nat × E) (M := PM env)) (one (S := E) (M := ChannelM Id)) :=
  sim_const 1

theorem sim_square {w : Val} {a : Nat × E} {a' : E} (h : Rel.R w a a') :
    SimAt env w (square (M := PM env) a) (square (M := ChannelM Id) a') :=
  sim_mul h h

theorem sim_squareN : ∀ (k : Nat) {w : Val} {a : Nat × E} {a' : E}, Rel.R w a a' →
    SimAt env w (squareN (M := PM env) a k) (squareN (M := ChannelM Id) a' k)
  | 0, _, _, _, h => SimAt.pure h
  | k + 1, _, _, _, h => SimAt.bind (sim_square h) fun _ _ _ _ hb ↦ sim_squareN k hb

theorem sim_powLoop : ∀ (fuel : Nat) {w : Val} {base out : Nat × E} {base' out' : E} (n : Nat),
    Rel.R w base base' → Rel.R w out out' →
    SimAt env w (powLoop (M := PM env) fuel base out n) (powLoop (M := ChannelM Id) fuel base' out' n)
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

theorem sim_pow {w : Val} {a : Nat × E} {a' : E} (h : Rel.R w a a') (n : Nat) :
    SimAt env w (pow (M := PM env) a n) (pow (M := ChannelM Id) a' n) :=
  SimAt.bind sim_one fun _ _ _ hw ho ↦ sim_powLoop (n + 1) n (Rel.mono hw h) ho

theorem sim_sumList {w : Val} {l : List (Nat × E)} {l' : List E} (h : Rel.R w l l') :
    SimAt env w (sumList (M := PM env) l) (sumList (M := ChannelM Id) l') :=
  SimAt.bind sim_zero fun _ _ _ hw hz ↦
    SimAt.foldlM (fun _ _ _ _ _ _ ha hx ↦ sim_add ha hx) (Rel.mono hw h) hz

theorem sim_sumMap {w : Val} {ι ι' : Type} [Rel ι ι'] {items : List ι} {items' : List ι'}
    (hi : Rel.R w items items') {f : ι → PM env (Nat × E)} {g : ι' → ChannelM Id E}
    (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x')) :
    SimAt env w (sumMap (M := PM env) items f) (sumMap (M := ChannelM Id) items' g) :=
  SimAt.bind sim_zero fun _ _ _ hw hz ↦
    SimAt.foldlM (fun w' _ _ x x' hw' ha hx ↦
      SimAt.bind (hf w' x x' (hw.trans hw') hx) fun _ _ _ hw'' hy ↦ sim_add (Rel.mono hw'' ha) hy)
      (Rel.mono hw hi) hz

theorem sim_powers {w : Val} {a : Nat × E} {a' : E} (h : Rel.R w a a') (count : Nat) :
    SimAt env w (powers (M := PM env) a count) (powers (M := ChannelM Id) a' count) := by
  unfold powers
  refine SimAt.bind sim_one fun w1 o o' hw1 ho ↦ ?_
  rel_up hw1
  refine SimAt.bind (SimAt.foldlM (σ := Array (Nat × E) × (Nat × E)) (σ' := Array E × E)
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

theorem sim_squares {w : Val} {a : Nat × E} {a' : E} (h : Rel.R w a a') :
    ∀ count : Nat, SimAt env w (squares (M := PM env) a count) (squares (M := ChannelM Id) a' count)
  | 0 => SimAt.pure List.Forall₂.nil
  | count + 1 => by
    unfold squares
    refine SimAt.bind (SimAt.foldlM (σ := Array (Nat × E) × (Nat × E)) (σ' := Array E × E)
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

theorem sim_eqKernelStage {w : Val} {out : Array (Nat × E)} {out' : Array E} {a : Nat × E} {a' : E}
    (hout : Rel.R w out out') (ha : Rel.R w a a') :
    SimAt env w (eqKernelStage (M := PM env) out a) (eqKernelStage (M := ChannelM Id) out' a') := by
  unfold eqKernelStage
  dsimp only
  refine SimAt.bind (SimAt.forIn_arr (σ := Array (Nat × E) × Array (Nat × E)) (σ' := Array E × Array E)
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

theorem sim_eqKernel {w : Val} {point : List (Nat × E)} {point' : List E} (h : Rel.R w point point') :
    SimAt env w (eqKernel (M := PM env) point) (eqKernel (M := ChannelM Id) point') := by
  unfold eqKernel
  sstep sim_zero
  sstep sim_one
  exact SimAt.foldlM (fun _ _ _ _ _ _ ha hx ↦ sim_eqKernelStage ha hx) (by assumption) (rel_push rel_nil
    (by assumption))

end Pi1.Graph

end
