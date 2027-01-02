module

public import VerifierCircuit.Proof.WalkOodU
public import VerifierCircuit.Proof.WalkSwitchForward

/-! # The out-of-domain sample from an accepting stock run

Where the hints read the one-hot of the stack as `n`, `Universal.readOod` replays the stock sample of `n` coordinates
and its claim reads as the stock claim (`readOodU_forward`). The first sample runs alone. The later samples replay
`switchedChallenges` at the hints of their selectors (`switchedSamples_forward`), which is the stock sample followed by
zeros. `ForwardU.unmap_bind` and `ForwardU.map` move a map of the stock output between the program and the relation.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A replay against a program followed by a map is a replay against the program. -/
theorem ForwardU.unmap_bind {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {g : β → γ} {B : α → Builder → Prop} {R : (Word → UInt64) → α → γ → Prop}
    (h : ForwardU s t f (p >>= fun y => Pure.pure (g y)) B R) : ForwardU s t f p B (fun w a y => R w a (g y)) := by
  constructor
  intro q q' y sync run
  exact h.replay sync (by rw [stockRun_bind, run]; rfl)

/-- A replay against a program is a replay against the program followed by a map. -/
theorem ForwardU.map {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R) (g : β → γ) :
    ForwardU s t f (p >>= fun y => Pure.pure (g y)) B (fun w a z => ∃ y, g y = z ∧ R w a y) := by
  constructor
  intro q q' z sync run
  rw [stockRun_bind] at run
  obtain ⟨⟨y, σ⟩, hy, e⟩ := Option.bind_eq_some_iff.mp run
  change some (g y, σ) = some _ at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨a, u, b, re, pre, sync', ha, hr⟩ := h.replay sync hy
  exact ⟨a, u, b, re, pre, sync', ha, fun w hw => ⟨y, rfl, hr w hw⟩⟩

/-- From a sponge with no pending value and boolean hints of the selectors, the switched samples replay
`switchedChallenges` at the selectors whose hint is one. -/
theorem switchedSamples_forward {s : Builder} (t : Transcript) (empty : t.sponge.pending = []) (sels : List Val)
    (bounds : ListBound sels s) (bools : ∀ sel ∈ sels, eval (hints s) sel = 0 ∨ eval (hints s) sel = 1) :
    ForwardU s t (switchedSamples sels) (switchedChallenges (sels.map fun sel => decide (eval (hints s) sel = 1)))
      (fun z b => ListBound z b ∧ z.length = sels.length) (fun w z y => z.map (eval w) = y) := by
  induction sels generalizing s t with
  | nil => exact ForwardU.pure [] [] ⟨(fun _ h => nomatch h), rfl⟩ fun _ _ => rfl
  | cons sel sels ih =>
    have hsel := bounds sel (by simp)
    have tail : ListBound sels s := fun y hy => bounds y (by simp [hy])
    have program : switchedChallenges ((sel :: sels).map fun sel => decide (eval (hints s) sel = 1)) =
        (if eval (hints s) sel = 1 then VerifierProgram.sampleChallenge else pure 0) >>= fun x =>
          switchedChallenges (sels.map fun sel => decide (eval (hints s) sel = 1)) >>= fun xs => pure (x :: xs) := by
      simp only [List.map_cons, switchedChallenges, decide_eq_true_eq]
      split <;> rfl
    rw [switchedSamples, List.mapM_cons, program]
    have stage (hs : Allocated s) (ht : Ready t s) :=
      And.intro (sample_empty hs ht) (sample_empty (t := { t with cursor := { proof := [] }, reads := false }) hs ht)
    have head := switched_forwardU MuxChecked.val MuxReplay.val (keep := Val.constant 0) (y₀ := (0 : E)) empty hsel
      (fun _ h => nomatch h) (fun w _ => by simp) (bools sel (by simp))
      (fun _ => (sample_forward s t).toU KeepsUnits.sample) stage KeepsUnits.sample.appends
    constructor
    intro q q' y sync run
    obtain ⟨⟨_, u₀⟩, b₀, run₀, -, -, -, -, drained⟩ := switched_stage MuxReplay.val (keep := Val.constant 0)
      (fun h size => valBound_grow h size) sync.allocated sync.ready empty hsel (fun _ h => nomatch h)
      (stage sync.allocated sync.ready).1 (stage sync.allocated sync.ready).2
    refine (head.bindRun fun x u b x' first pre hx names => ?_).replay sync run
    have drained' : u.sponge.pending = [] := by
      rw [(Prod.mk.inj (Prod.mk.inj (Option.some.inj (first.symm.trans run₀))).1).2]
      exact drained
    have agrees : Agrees (hints b) s := pre.agrees _ fun _ _ => rfl
    have same : sels.map (fun sel => decide (eval (hints s) sel = 1)) =
        sels.map (fun sel => decide (eval (hints b) sel = 1)) :=
      List.map_congr_left fun y hy => by rw [eval_agrees (tail y hy) agrees]
    rw [same]
    refine (ih u drained' (listBound_grow tail pre.size)
      (fun y hy => eval_agrees (tail y hy) agrees ▸ bools y (by simp [hy]))).bind
      fun xs v d xs' pre' ⟨hxs, len⟩ vals => ForwardU.pure _ _
        ⟨List.forall_mem_cons.mpr ⟨valBound_grow hx pre'.size, hxs⟩, by simp [len]⟩ fun w hw => ?_
    simp [vals w hw, names w (pre'.agrees w hw)]

/-- **The replay of the out-of-domain sample.** Where the hints read the one-hot of the stack as `n`, the walk replays
the stock sample of `n` coordinates, and its claim reads as the stock claim. The mask starts with the constant one
(`1 ≤ stack.low`), so the first sample runs alone and the switched samples after it start with no pending value. -/
theorem readOodU_forward {s : Builder} (t : Transcript) (stack : OneHot) (n : Nat) (bound : OneHotBound stack s)
    (low : 1 ≤ stack.low) (reads : OneHotReads (hints s) stack n) :
    ForwardU s t (Universal.readOod stack) (LeanVM.Protocol.Verifier.readOod n) (fun q b => ValBound q.2 b)
      (fun w c d => StackReadsU w n c d) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := reads.1; omega⟩
  have le := reads.high
  have stock : LeanVM.Protocol.Verifier.readOod (n' + 1) = (Pure.pure () : VerifierProgram Unit) >>= fun _ =>
      VerifierProgram.sampleChallenge >>= fun x => VerifierProgram.sampleChallenges n' >>= fun zs =>
        VerifierProgram.readScalar >>= fun v => Pure.pure ((fun y => LeanVM.Protocol.Verifier.eqEval (x :: zs) y), v)
                                                                      := by
    simp only [LeanVM.Protocol.Verifier.readOod, VerifierProgram.sampleChallenges, program_bind_assoc]
    rfl
  rw [stock, readOod_samples]
  have onehot (w : Word → UInt64) (hw : Agrees w s) : OneHotAt w stack (n' + 1) := by
    refine ⟨reads.1, by have := reads.1; have := reads.2.1; omega, ?_⟩
    rw [List.map_congr_left fun x hx => eval_agrees (bound x hx) hw]
    exact reads.2.2
  have mask : ForwardU s t (liftM stack.mask) (Pure.pure ())
      (fun m b => ListBound m b ∧ ∃ above, m = List.replicate stack.low (Val.constant 1) ++ above)
      (fun w m _ => m.map (eval w) = maskValues stack.high (n' + 1)) :=
    ForwardU.lift _ _ (fun hs => maskPrefix_replay hs stack bound) fun w base hw =>
      (mask_reads w base stack).imp fun m hm => by rw [hm, (onehot w hw).mask]
  refine mask.bind ?_
  rintro m u b - pre ⟨hm, above, rfl⟩ masked
  obtain ⟨j, hj⟩ : ∃ j, stack.low = j + 1 := ⟨stack.low - 1, by omega⟩
  rw [hj, List.replicate_succ, List.cons_append] at masked hm ⊢
  let rest := List.replicate j (Val.constant 1) ++ above
  have values : rest.map (eval (hints b)) = List.replicate n' 1 ++ List.replicate (stack.high - (n' + 1)) 0 := by
    have all := masked (hints b) fun _ _ => rfl
    rw [maskValues_split _ _ le, List.replicate_succ, List.map_cons, List.cons_append] at all
    exact (List.cons.inj all).2
  have walk : switchedSamples (Val.constant 1 :: rest) = (do
      let x ← Transcript.sample
      let xs ← switchedSamples rest
      pure (x :: xs)) := by
    rw [switchedSamples, List.mapM_cons, switched_one]
    rfl
  rw [walk]
  simp only [bind_assoc, pure_bind]
  constructor
  intro q q' y sync run
  obtain ⟨⟨_, u₀⟩, b₀, run₀, -, -, -, -, drained⟩ := sample_empty sync.allocated sync.ready
  refine (((sample_forward b u).toU KeepsUnits.sample).bindRun fun x u₁ b₁ x' first pre₁ hx named => ?_).replay
    sync run
  have drained' : u₁.sponge.pending = [] := by
    rw [(Prod.mk.inj (Prod.mk.inj (Option.some.inj (first.symm.trans run₀))).1).2]
    exact drained
  have restBound : ListBound rest b := fun y hy => hm y (List.mem_cons_of_mem _ hy)
  have agrees : Agrees (hints b₁) b := pre₁.agrees _ fun _ _ => rfl
  have values₁ : rest.map (eval (hints b₁)) = rest.map (eval (hints b)) :=
    List.map_congr_left fun y hy => eval_agrees (restBound y hy) agrees
  have bits : rest.map (fun sel => decide (eval (hints b₁) sel = 1)) =
      List.replicate n' true ++ List.replicate (stack.high - (n' + 1)) false := by
    calc rest.map (fun sel => decide (eval (hints b₁) sel = 1))
        = (rest.map (eval (hints b₁))).map (fun e => decide (e = 1)) := by simp
      _ = _ := by rw [values₁, values]; simp
  have samples := switchedSamples_forward u₁ drained' rest (listBound_grow restBound pre₁.size) fun sel hsel => by
    have mem : eval (hints b₁) sel ∈ rest.map (eval (hints b₁)) := List.mem_map_of_mem hsel
    rw [values₁, values] at mem
    rcases List.mem_append.mp mem with h | h <;> simp [List.eq_of_mem_replicate h]
  rw [bits, switchedChallenges_prefix] at samples
  refine samples.unmap_bind.bind fun xs u₂ b₂ zs pre₂ ⟨hxs, len⟩ vals => ?_
  refine ((nextScalar_forward b₂ u₂).toU KeepsUnits.nextScalar).bind fun v u₃ b₃ v' pre₃ hv value => ?_
  constructor
  intro q q' y sync run
  refine (ForwardU.pure (B := fun (c : StackClaim) b => ValBound c.2 b) _ _ hv fun w hw => ⟨?_, value w hw⟩).replay
    sync run
  have base : BaseWords w := ⟨(base_reads sync.allocated hw).2, (base_reads sync.allocated hw).1⟩
  have point : (x :: xs).map (eval w) = (x' :: zs) ++ List.replicate (stack.high - (n' + 1)) 0 := by
    rw [List.map_cons, vals w (pre₃.agrees w hw), named w (pre₂.agrees w (pre₃.agrees w hw)), List.cons_append]
  have zlen : (x' :: zs).length = n' + 1 := by
    have size := congrArg List.length (vals w (pre₃.agrees w hw))
    simp only [List.length_map, List.length_append, List.length_replicate, len, rest] at size
    have total := congrArg List.length (masked (hints b) fun _ _ => rfl)
    simp only [List.length_map, List.length_cons, List.length_append, List.length_replicate, maskValues,
      List.length_range] at total
    simp only [List.length_cons]
    omega
  exact zlen ▸ eqEval_readsU base point
