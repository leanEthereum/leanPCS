module

public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import VerifierCircuit.Proof.WalkMask
public import VerifierCircuit.Proof.KeccakUMask
public import VerifierCircuit.Proof.StackUReads
public import Spec.VerifierCircuit.Universal.Walk
public import VerifierCircuit.Proof.WhirQueriesUAt

/-! # The out-of-domain sample with a sample count that is data

`Universal.readOod` takes one switched sample for each entry of the mask of the stack. A sample whose selector is off
is zero. Selectors that read `1^n 0^k` give the stock challenges of `n` coordinates followed by `k` zeros
(`switchedChallenges_prefix`). A satisfying assignment where the one-hot of the stack reads `n` reads the run as the
stock sample over the active front words and the claim as the stock claim (`readOodU_at`). The first entry of the mask
is the constant one, so the first sample runs alone and leaves no pending value. Each later switched sample then
records (`readOodU_stage`).

`WalkRelU` is the relational form of a walk with no switched step over the active front words.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- One sample for each selector. A sample whose selector is off is zero. -/
def switchedSamples (sels : List Val) : Walk (List Val) :=
  sels.mapM fun sel => Transcript.switched sel (Val.constant 0) Transcript.sample

/-- The stock program of `switchedSamples`. It samples a challenge where the selector is on and gives zero where it is
off. -/
def switchedChallenges : List Bool → VerifierProgram (List E)
  | [] => pure []
  | on :: ons => do
    let x ← if on then VerifierProgram.sampleChallenge else pure 0
    let xs ← switchedChallenges ons
    pure (x :: xs)

/-- Selectors that read `1^n 0^k` sample `n` challenges and give `k` zeros after them. -/
theorem switchedChallenges_prefix (n k : Nat) :
    switchedChallenges (List.replicate n true ++ List.replicate k false) =
      (do let z ← VerifierProgram.sampleChallenges n; pure (z ++ List.replicate k 0)) := by
  induction n with
  | zero =>
    have zeros : switchedChallenges (List.replicate k false) = pure (List.replicate k 0) := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ, switchedChallenges, Bool.false_eq_true, ↓reduceIte, ih]; rfl
    rw [List.replicate_zero, List.nil_append, zeros]
    rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, switchedChallenges, ↓reduceIte, ih,
      VerifierProgram.sampleChallenges, program_bind_assoc]
    rfl

/-- A front run of a program followed by an injective map is a front run of the program. -/
theorem FrontRunU.unmap {β γ : Type} {w : Word → UInt64} {t u : Transcript} {p : VerifierProgram β} {g : β → γ}
    {x : γ} (inj : Function.Injective g) (h : FrontRunU w t u (p >>= fun y => Pure.pure (g y)) x) :
    ∃ y, g y = x ∧ FrontRunU w t u p y := by
  obtain ⟨cells, units, scalars, hu, hus, inside, run⟩ := h
  have each (rest : Bytes) (roots : Roots) (log : Read) : ∃ y, g y = x ∧
      stockRun p (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
        some (y, stockState w u rest roots {log with scalars := log.scalars ++ scalars}) := by
    have r := run rest roots log
    rw [stockRun_bind] at r
    obtain ⟨⟨y, σ⟩, hy, e⟩ := Option.bind_eq_some_iff.mp r
    change some (g y, σ) = some _ at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨y, rfl, hy⟩
  obtain ⟨y, hy, -⟩ := each [] [] {}
  refine ⟨y, hy, cells, units, scalars, hu, hus, inside, fun rest roots log => ?_⟩
  obtain ⟨y', hy', run'⟩ := each rest roots log
  rwa [inj (hy'.trans hy.symm)] at run'

/-- `WalkRel` over the active front words. -/
def WalkRelU {α β : Type} (w : Word → UInt64) (f : Walk α) (p : VerifierProgram β) (R : α → β → Prop) : Prop :=
  ∀ t, Reads w (f.run t) (fun (a, u) => ∃ b, FrontRunU w t u p b ∧ R a b)

/-- A present relational lemma of a walk with no switched step holds over the active front words. -/
theorem WalkRel.toU {α β : Type} {w : Word → UInt64} {f : Walk α} {p : VerifierProgram β} {R : α → β → Prop}
    (h : WalkRel w f p R) (keeps : KeepsUnits f) : WalkRelU w f p R :=
  fun t => ⟨fun {_ _ _} run raw =>
    let ⟨back, b, front, rel⟩ := (h t).read run raw
    ⟨back, b, front.toU (keeps.run run).1, rel⟩⟩

/-- With boolean selectors under `w`, the switched samples read as `switchedChallenges` at the selectors that read
one. -/
theorem switchedSamples_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) (sels : List Val) (bounds : ListBound sels s) :
    CheckedAtU w s t (switchedSamples sels) (switchedChallenges (sels.map fun sel => decide (eval w sel = 1)))
      (List.map (eval w)) (fun z b => ListBound z b ∧ z.length = sels.length)
      (∀ sel ∈ sels, eval w sel = 0 ∨ eval w sel = 1) (fun _ => True) := by
  induction sels generalizing s t with
  | nil => exact CheckedAtU.pure hs ht ⟨(fun _ h => nomatch h), rfl⟩ fun _ => ⟨trivial, rfl⟩
  | cons sel sels ih =>
    have program : switchedChallenges ((sel :: sels).map fun sel => decide (eval w sel = 1)) =
        (if eval w sel = 1 then VerifierProgram.sampleChallenge else pure (eval w (Val.constant 0))) >>= fun x =>
          switchedChallenges (sels.map fun sel => decide (eval w sel = 1)) >>= fun xs => pure (x :: xs) := by
      simp only [List.map_cons, switchedChallenges, decide_eq_true_eq, eval_constant]
      split <;> rfl
    rw [switchedSamples, List.mapM_cons, program]
    have sample (t' : Transcript) (ht' : Ready t' s) :
        CheckedAtU w s t' Transcript.sample VerifierProgram.sampleChallenge (eval w) ValBound True (fun _ => True) :=
      (CheckedWalk.ofStage (sample_stage hs ht'.1) (p := fun _ => VerifierProgram.sampleChallenge)
        (v := fun w => eval w) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w base True
    have head := switched_at MuxChecked.val base hs ht (bounds sel (by simp)) (keep := Val.constant 0)
      (fun _ h => nomatch h) (post := fun _ => True) (sample t ht) (sample _ ht)
    refine (head.weaken fun ok => ⟨trivial, ok sel (by simp)⟩).bind fun x u b hb sb hu hx => ?_
    refine ((ih hb hu (listBound_grow (fun y hy => bounds y (by simp [hy])) sb)).weaken
      fun ⟨ok, _⟩ y hy => ok y (by simp [hy])).plainBind fun xs v d hd bd hv ⟨hxs, len⟩ => ?_
    exact CheckedAtU.pure hd hv ⟨List.forall_mem_cons.mpr ⟨valBound_grow hx bd, hxs⟩, by simp [len]⟩
      fun _ => ⟨trivial, rfl⟩

/-- From a sponge with no pending value, the switched samples record and leave no pending value. -/
theorem switchedSamples_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (sels : List Val) (bounds : ListBound sels s) :
    EmptyStage s t (switchedSamples sels) (fun z b => ListBound z b ∧ z.length = sels.length) := by
  induction sels generalizing s t with
  | nil => exact Replay.pure hs ⟨ht, ⟨(fun _ h => nomatch h), rfl⟩, empty⟩
  | cons sel sels ih =>
    have head := switched_stage MuxReplay.val (fun h size => valBound_grow h size) hs ht empty
      (bounds sel (by simp)) (keep := Val.constant 0) (fun _ h => nomatch h) (sample_empty hs ht)
      (sample_empty (t := { t with cursor := { proof := [] }, reads := false }) hs ht)
    unfold EmptyStage at head ⊢
    rw [switchedSamples, List.mapM_cons, StateT.run_bind]
    refine head.bind fun ⟨x, u⟩ b hb sb ⟨hu, hx, drained⟩ => ?_
    rw [StateT.run_bind]
    exact (ih hb hu drained (fun y hy => (bounds y (by simp [hy])).lift sb)).bind fun ⟨xs, v⟩ d hd bd
      ⟨hv, ⟨hxs, len⟩, drained'⟩ =>
        Replay.pure hd ⟨hv, ⟨List.forall_mem_cons.mpr ⟨hx.lift bd, hxs⟩, by simp [len]⟩, drained'⟩

/-- The samples and the value of `Universal.readOod`, before its weight. -/
def oodPoint (stack : OneHot) : Walk (List Val × Val) := do
  let z ← switchedSamples (← stack.mask)
  return (z, ← Transcript.nextScalar)

theorem readOod_samples (stack : OneHot) :
    Universal.readOod stack = (do
      let m ← liftM stack.mask
      let z ← switchedSamples m
      let v ← Transcript.nextScalar
      pure (eqEval z, v)) := rfl

theorem readOod_point (stack : OneHot) :
    Universal.readOod stack = (do let q ← oodPoint stack; pure (eqEval q.1, q.2)) := by
  simp [Universal.readOod, oodPoint, switchedSamples]

private theorem maskValues_bits (high n : Nat) (le : n ≤ high) :
    (maskValues high n).map (fun e => decide (e = 1)) = List.replicate n true ++ List.replicate (high - n) false := by
  simp [maskValues_split high n le]

/-- Where the one-hot of the stack reads `n`, the samples read as `n` stock challenges followed by zeros up to the
largest stack log, and the value as the stock scalar. -/
theorem oodPoint_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) (stack : OneHot) (n : Nat) (bound : OneHotBound stack s) :
    CheckedAtU w s t (oodPoint stack)
      (do
        let z ← VerifierProgram.sampleChallenges n
        let v ← VerifierProgram.readScalar
        pure (z ++ List.replicate (stack.high - n) 0, v))
      (fun q => (q.1.map (eval w), eval w q.2)) (fun q b => ListBound q.1 b ∧ ValBound q.2 b)
      (OneHotReads w stack n) (fun q => q.1.length = stack.high) := by
  let bits := List.replicate n true ++ List.replicate (stack.high - n) false
  let reading := fun (m : List Val) => m.map (eval w) = maskValues stack.high n
  have program : (do
      let z ← VerifierProgram.sampleChallenges n
      let v ← VerifierProgram.readScalar
      pure (z ++ List.replicate (stack.high - n) 0, v)) = (Pure.pure bits >>= fun bs =>
        switchedChallenges bs >>= fun z => VerifierProgram.readScalar >>= fun v => Pure.pure (z, v)) := by
    show _ = switchedChallenges bits >>= _
    rw [switchedChallenges_prefix, program_bind_assoc]
    rfl
  rw [program]
  have mask : CheckedAtU w s t (liftM stack.mask) (Pure.pure bits) (fun m => m.map fun sel => decide (eval w sel = 1))
      ListBound (OneHotReads w stack n) reading :=
    lift_at base ht (oneHot_mask_reads hs bound) fun m onehot hm =>
      ⟨hm n onehot, by
        calc m.map (fun sel => decide (eval w sel = 1)) = (m.map (eval w)).map (fun e => decide (e = 1)) := by simp
          _ = bits := by rw [hm n onehot]; exact maskValues_bits _ _ onehot.high⟩
  refine mask.bind fun m u b hb sb hu hm => ?_
  have bools (hr : reading m) (sel : Val) (hsel : sel ∈ m) : eval w sel = 0 ∨ eval w sel = 1 := by
    have mem : eval w sel ∈ m.map (eval w) := List.mem_map_of_mem hsel
    rw [hr] at mem
    obtain ⟨j, -, hj⟩ := List.mem_map.mp mem
    split at hj
    · exact .inr hj.symm
    · exact .inl hj.symm
  refine ((switchedSamples_at hb hu base m hm).weaken fun ok => bools ok.2).plainBind
    fun z v d hd bd hv ⟨hz, len⟩ => ?_
  have next := (CheckedWalk.ofStage (nextScalar_stage hd hv) (p := fun _ => VerifierProgram.readScalar)
    (v := fun w => eval w) fun w h => nextScalar_stock w h.zero h.oneExt).atU KeepsUnits.nextScalar w base
      (OneHotReads w stack n ∧ reading m)
  refine next.plainBind fun x v' e he de hv' hx => ?_
  refine CheckedAtU.pure he hv' ⟨listBound_grow hz de, hx⟩ fun ⟨_, hr⟩ => ⟨?_, rfl⟩
  rw [len, ← List.length_map (f := eval w), hr, maskValues, List.length_map, List.length_range]

private theorem eqEval_replicate : ∀ a b : Nat,
    LeanVM.Protocol.Verifier.eqEval (List.replicate a 0) (List.replicate b 0) = 1
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    have h := eqEval_replicate a b
    unfold LeanVM.Protocol.Verifier.eqEval at h ⊢
    simpa [List.replicate_succ] using h

/-- The weight `eq(z, ·)` at a point `z` that reads as `zs` followed by zeros reads as the stock weight of `zs`. -/
theorem eqEval_readsU {w : Word → UInt64} (base : BaseWords w) {z : List Val} {zs : List E} {k : Nat}
    (point : z.map (eval w) = zs ++ List.replicate k 0) :
    WeightReadsU w zs.length (eqEval z) (LeanVM.Protocol.Verifier.eqEval zs) := by
  intro xs y hy len
  refine (eqEval_reads w base z xs).imp fun v hv => ?_
  rw [hv, point, hy.2, eqEval_append _ _ _ _ len.symm, eqEval_replicate, mul_one]

/-- **The extract direction of the out-of-domain sample.** Where the one-hot of the stack reads `n`, the run reads as
the stock sample of `n` coordinates over the active front words, and its claim reads as the stock claim. -/
theorem readOodU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) (stack : OneHot) (n : Nat) (bound : OneHotBound stack s) {c : StackClaim} {u : Transcript}
    {b : Builder} (run : ((Universal.readOod stack).run t).run s = some ((c, u), b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ ValBound c.2 b ∧
      (Holds w b → Holds w s ∧ (OneHotReads w stack n →
        ∃ d, FrontRunU w t u (LeanVM.Protocol.Verifier.readOod n) d ∧ StackReadsU w n c d)) := by
  rw [readOod_point] at run
  change (((oodPoint stack).run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨q, u'⟩, b'⟩, first, last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  obtain ⟨hb, sb, hu, ⟨-, hv⟩, law⟩ := (oodPoint_at hs ht base stack n bound).check first
  refine ⟨hb, sb, hu, hv, fun sat => (law sat).imp_right fun go onehot => ?_⟩
  obtain ⟨len, front⟩ := go onehot
  let pad := fun (p : List E × E) => (p.1 ++ List.replicate (stack.high - n) 0, p.2)
  have inj : Function.Injective pad := fun p p' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (List.append_cancel_right h₁) h₂
  let point := (do
    let z ← VerifierProgram.sampleChallenges n
    let v ← VerifierProgram.readScalar
    pure (z, v) : VerifierProgram (List E × E))
  have shape : (do
      let z ← VerifierProgram.sampleChallenges n
      let v ← VerifierProgram.readScalar
      pure (z ++ List.replicate (stack.high - n) 0, v)) = point >>= fun p => Pure.pure (pad p) := by
    simp only [point, program_bind_assoc]
    rfl
  have stock : LeanVM.Protocol.Verifier.readOod n = point >>= fun p => Pure.pure ((fun x =>
                                                                                        LeanVM.Protocol.Verifier.eqEval
                                                                                            p.1 x), p.2) := by
    simp only [point, program_bind_assoc]
    rfl
  rw [shape] at front
  obtain ⟨⟨zs, x⟩, hp, front⟩ := front.unmap inj
  obtain ⟨hz, hx⟩ : zs ++ List.replicate (stack.high - n) 0 = q.1.map (eval w) ∧ x = eval w q.2 := Prod.mk.inj hp
  have zlen : zs.length = n := by
    have size := congrArg List.length hz
    simp only [List.length_append, List.length_replicate, List.length_map, len] at size
    have := onehot.high
    omega
  refine ⟨((fun y => LeanVM.Protocol.Verifier.eqEval zs y), x), ?_, zlen ▸ eqEval_readsU base hz.symm, hx.symm⟩
  rw [stock]
  exact front.bind (k := fun p => Pure.pure ((fun y => LeanVM.Protocol.Verifier.eqEval p.1 y), p.2)) (FrontRunU.pure w
                                                                                                       u _)

/-- The mask of a one-hot is bounded and starts with `low` constant ones. -/
theorem maskPrefix_replay {s : Builder} (hs : Allocated s) (o : OneHot) (ho : OneHotBound o s) :
    Replay s o.mask (fun m b => ListBound m b ∧ ∃ above, m = List.replicate o.low (Val.constant 1) ++ above) := by
  have ones : BuildReturns o.mask (fun m => ∃ above, m = List.replicate o.low (Val.constant 1) ++ above) := by
    unfold OneHot.mask
    exact BuildReturns.skip _ fun ⟨above, _⟩ => BuildReturns.pure ⟨above, rfl⟩
  obtain ⟨m, b, run, hb, sb, hm⟩ := mask_replay hs o ho
  exact ⟨m, b, run, hb, sb, hm, ones.run run⟩

/-- A first selector that is the constant one runs its sample alone, which leaves no pending value. Each later
switched sample then records. -/
theorem firstSamples_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (rest : List Val)
    (bounds : ListBound rest s) :
    EmptyStage s t (switchedSamples (Val.constant 1 :: rest))
      (fun z b => ListBound z b ∧ z.length = rest.length + 1) := by
  unfold EmptyStage
  rw [switchedSamples, List.mapM_cons, switched_one, StateT.run_bind]
  refine (sample_empty hs ht).bind fun ⟨x, u⟩ b hb sb ⟨hu, hx, drained⟩ => ?_
  rw [StateT.run_bind]
  exact (switchedSamples_stage hb hu drained rest (fun y hy => (bounds y hy).lift sb)).bind fun ⟨xs, v⟩ d hd bd
    ⟨hv, ⟨hxs, len⟩, drained'⟩ =>
      Replay.pure hd ⟨hv, ⟨List.forall_mem_cons.mpr ⟨hx.lift bd, hxs⟩, by simp [len]⟩, drained'⟩

end VerifierCircuit.Proof
