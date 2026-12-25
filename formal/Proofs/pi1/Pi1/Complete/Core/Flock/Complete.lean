-- New here: Flock's verifier on the honest prover's stream, composed.
module

public import Pi1.Complete.Core.Flock.Main
public import Pi1.Complete.Core.Flock.Term.Eq

/-!
# Flock's verifier on the honest prover's stream

**`flock_complete`**: on the stream `Spec.Pi1.Prover.flockProve` writes from a written channel, the verifier's
`Spec.Pi1.verifyWalked (17 + κ) 3 c'` at the reader of any stream it is a prefix of reads every message, draws the
prover's challenges, requires zero a value that is zero, and returns the prover's point and slices; given `ZcInit` and
`LinInit` (`Main.lean`) and `TermEqL` (`termEqL_holds`).

The verifier is put in steps over any lawful monad (`verifyWalked_steps`: the coset values, the skip's challenge, the
zerocheck's rounds, `v_a`, `v_b`, `α`, the lincheck's rounds, the slices, the required zero), the prover likewise
(`wrun_zerocheckProve`, `wrun_lincheckProve`, `wrun_flockProve`); then each step is synchronised (`Run.lean`,
`Rounds.lean`). The column marginal's size (`columnMarginal_size`) goes through two shape lemmas (`shape_size`,
`step_size`): rewriting `Id.run_bind` inside `columnMarginal` itself makes the kernel recurse too deeply.
-/

@[expose] public section

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Prover Finset UniSound

variable (g : KeccakState → KeccakState)

/-! ## Sizes and lengths -/

/-- A loop in `Id` whose every step keeps an array's size keeps it. -/
theorem forIn_size {α : Type} (l : List α) (init : Array E) (f : α → Array E → Id (ForInStep (Array E)))
    (hf : ∀ a x, (Id.run (f a x)).value.size = x.size) : (Id.run (forIn l init f)).size = init.size :=
  forIn_inv (fun x ↦ x.size = init.size) l init f rfl fun a s hs ↦ (hf a s).trans hs

/-- `columnMarginal`'s shape: two loops from `2^n` zeros, then one `modify`. -/
theorem shape_size (N : Nat) (F G : Nat → Array E → Id (ForInStep (Array E))) (c : Nat) (h : E → E)
    (hF : ∀ s x, (Id.run (F s x)).value.size = x.size) (hG : ∀ s x, (Id.run (G s x)).value.size = x.size) :
    (Id.run (do
      let o ← forIn (List.range N) (Array.replicate N (0 : E)) F
      let o2 ← forIn (List.range N) o G
      pure (o2.modify c h))).size = N := by
  show (Array.modify (Id.run (forIn (List.range N) (Id.run (forIn (List.range N) (Array.replicate N (0 : E)) F)) G))
    c h).size = N
  rw [Array.size_modify, forIn_size _ _ _ hG, forIn_size _ _ _ hF, Array.size_replicate]

/-- `columnMarginal`'s step's shape: a loop, a join point, a second loop. -/
theorem step_size (c1 c2 : List Nat) (b1 b2 : Bool) (u1 u2 : Nat → Array E → Id (ForInStep (Array E)))
    (m1 m2 : Array E → Array E) (x : Array E)
    (hu1 : ∀ a y, (Id.run (u1 a y)).value.size = y.size) (hu2 : ∀ a y, (Id.run (u2 a y)).value.size = y.size)
    (hm1 : ∀ y, (m1 y).size = y.size) (hm2 : ∀ y, (m2 y).size = y.size) :
    (Id.run (do
      let s1 ← forIn c1 x u1
      let jp : Unit → Array E → Id (ForInStep (Array E)) := fun _ out ↦ do
        let s2 ← forIn c2 out u2
        if b2 = true then pure (ForInStep.yield (m2 s2)) else pure (ForInStep.yield s2)
      if b1 = true then jp () (m1 s1) else jp () s1)).value.size = x.size := by
  have h1 := forIn_size c1 x u1 hu1
  have h2 := fun init ↦ forIn_size c2 init u2 hu2
  cases b1 <;> cases b2 <;>
    simp only [Id.run_bind, Id.run_pure, Bool.false_eq_true, ↓reduceIte, ForInStep.value, h2, hm1, hm2, h1]

theorem columnMarginal_size (alpha : E) (e : Array E) : (columnMarginal alpha e).size = 2 ^ Keccak.logSize := by
  unfold columnMarginal
  generalize (2 : ℕ) ^ Keccak.logSize = N
  refine shape_size N _ _ _ _ (fun s x ↦ ?_) (fun s x ↦ Array.size_modify ..)
  generalize FlockBlock.rowForm s = p
  obtain ⟨fa, fb⟩ := p
  exact step_size fa.columns fb.columns fa.one fb.one _ _ _ _ x (fun _ _ ↦ Array.size_modify ..)
    (fun _ _ ↦ Array.size_modify ..) (fun _ ↦ Array.size_modify ..) (fun _ ↦ Array.size_modify ..)

/-- The zerocheck's rounds draw one challenge a coordinate. -/
theorem zcRounds_length : ∀ (r chis : List E) (a b c : Array E) (c0 : KeccakChannel),
    (wrun (zcRounds (permOf g) r chis a b c) c0).1.1.length = chis.length + r.length
  | [], chis, a, b, c, c0 => by simp [zcRounds, wrun]
  | r0 :: rest, chis, a, b, c, c0 => by
    rw [wrun_zcRounds_cons, zcRounds_length rest]; simp only [List.length_cons]; omega

/-- The lincheck's rounds draw one challenge a round. -/
theorem linRounds_length : ∀ (count : Nat) (rs : List E) (u v : Array E) (c0 : KeccakChannel),
    (wrun (linRounds (permOf g) count rs u v) c0).1.1.length = rs.length + count
  | 0, rs, u, v, c0 => by simp [linRounds, wrun]
  | count + 1, rs, u, v, c0 => by
    rw [wrun_linRounds_succ, linRounds_length count]; simp only [List.length_cons]; omega

/-! ## The verifier and the prover, in steps -/

/-- `stepV` over any monad. -/
def stepVm {m : Type → Type} [Monad m] (count : Nat) (narrowed : Bool) :
    Array E × E → Option E → ChannelM m (Array E × E) :=
  fun (point, claim) equality ↦ do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← if narrowed then Channel.sampleNarrow else Channel.sample
    pure (point.push challenge, ← polyEval message challenge)

theorem stepVm_id (count : Nat) (narrowed : Bool) : stepVm (m := Id) count narrowed = stepV count narrowed := rfl

theorem sumcheckDrawn_eqm {m : Type → Type} [Monad m] (claim : E) (count : Nat) (eqs : List (Option E))
    (narrowed : Bool) :
    (sumcheckDrawn claim count eqs narrowed : ChannelM m (List E × E)) =
      (do let (p, c) ← eqs.foldlM (stepVm count narrowed) (#[], claim); pure (p.toList, c)) := rfl

theorem verifyWalked_steps {m : Type → Type} [Monad m] [LawfulMonad m] (κ : Nat) (c' : E) :
    (verifyWalked (keccakR1csLogSize + κ) skip c' : ChannelM m (List E × List E)) = (do
      let coset ← nextScalars (S := E) (M := ChannelM m) 8
      let z ← Channel.sample (S := E) (M := ChannelM m)
      let pr ← ((zcR (14 + κ) c').map some).foldlM (stepVm 3 false)
        (#[], UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 z) (List.replicate 8 0 ++ coset))
      let vA ← Channel.nextScalar (S := E) (M := ChannelM m)
      let vB ← Channel.nextScalar (S := E) (M := ChannelM m)
      let alpha ← Channel.sample (S := E) (M := ChannelM m)
      let lr ← (List.replicate (Keccak.logSize - packing) none).foldlM (stepVm 3 false)
        (#[], vA + alpha * vB + Pi1.Sound.Code.powE alpha 2 * (pr.2 + vA * vB) + Pi1.Sound.Code.powE alpha 3)
      let slices ← nextScalars (S := E) (M := ChannelM m) 64
      Channel.requireZero (S := E) (M := ChannelM m)
        (KeccakFlock.Terminal.structuredTerminal (some z) (pr.1.toList.take (packing - 3))
          ((pr.1.toList.drop (packing - 3)).take (Keccak.logSize - packing)) lr.1.toList.reverse slices alpha +
          lr.2)
      pure (lr.1.toList.reverse ++ chiRest pr.1.toList, slices)) := by
  have hr : Spec.Pi1.fixedChallenges ++
      Pi1.Sound.Code.squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges) = zcR (14 + κ) c' := by
    rw [zcR, powSquares_eq]
    congr 2
    simp only [keccakR1csLogSize, skip]
    omega
  unfold verifyWalked zerocheck lagrangeInterpolate sumcheck
  have hc : List.mapM (Channel.const (S := E) (M := ChannelM m)) Spec.Pi1.fixedChallenges =
      pure Spec.Pi1.fixedChallenges := Pi1.Flock.mapM_congr_pure _ id (fun _ ↦ rfl) _
  simp only [hc, Pi1.Sound.Code.squares_eq, Pi1.Flock.zero_eq, pure_bind, show (skip > 0) = True from by decide,
    ite_true, Pi1.Flock.lagrangeWeights_eq, Pi1.Flock.dot_eq, sumcheckDrawn_eqm,
    Pi1.Sound.Code.pow_eq, Pi1.Flock.structuredTerminal_eq, Pi1.Flock.add_eq, Pi1.Flock.mul_eq,
    show 2 ^ skip = 8 from rfl, show 2 ^ (skip + 1) = 16 from rfl, show kBits = 64 from rfl, bind_assoc, hr]
  rfl

/-- **The prover's zerocheck, run** from a channel `c`: the coset values written (`c1`), the skip's challenge
(`p2`), the rounds (`W`), `v_a` and `v_b` written (`c4`). -/
theorem wrun_zerocheckProve (κ : Nat) (c' : E) (words : Array UInt64) (c c1 c4 : KeccakChannel)
    (p2 : E × KeccakChannel) (W : (List E × E × E × E) × KeccakChannel)
    (hc1 : c1 = c.write ((cosetValues (14 + κ) (zcR (14 + κ) c') (FlockBlock.abWords words).1
      (FlockBlock.abWords words).2 words).flatMap scalarBytes))
    (hp2 : p2 = Id.run (c1.sampleWith (permOf g)))
    (hW : W = wrun (zcRounds (permOf g) (zcR (14 + κ) c') [] (hatOf p2.1 (14 + κ) (FlockBlock.abWords words).1)
      (hatOf p2.1 (14 + κ) (FlockBlock.abWords words).2) (hatOf p2.1 (14 + κ) words)) p2.2)
    (hc4 : c4 = W.2.write ([W.1.2.1, W.1.2.2.1].flatMap scalarBytes)) :
    wrun (zerocheckProve (permOf g) (keccakR1csLogSize + κ) c' words) c =
      ((p2.1, W.1.1, W.1.2.1, W.1.2.2.1, W.1.2.2.2), c4) := by
  rw [zerocheckProve_eq, logN_sub, wrun_bind, wrun_sendAll, ← hc1]
  dsimp only
  rw [wrun_bind, wrun_sampleW, ← hp2]
  rw [wrun_bind, ← hW]
  rw [wrun_bind, wrun_send, wrun_bind, wrun_send, wrun_pure, write_write, hc4]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

set_option linter.unusedTactic false in
/-- **The prover's lincheck, run** from a channel `c4`: `α` (`p5`), the rounds (`L`), the slices written. -/
theorem wrun_lincheckProve (zSkip : E) (chi : List E) (words : Array UInt64) (c4 : KeccakChannel)
    (p5 : E × KeccakChannel) (L : (List E × Array E) × KeccakChannel)
    (hp5 : p5 = Id.run (c4.sampleWith (permOf g)))
    (hL : L = wrun (linRounds (permOf g) (Keccak.logSize - packing) [] (columnMarginal p5.1 (rowWeights zSkip chi))
      (zFold words (FlockProver.eqTable (chiRest chi)))) p5.2) :
    wrun (lincheckProve (permOf g) zSkip chi words) c4 =
      ((L.1.1.reverse ++ chiRest chi, L.1.2.toList), L.2.write (L.1.2.toList.flatMap scalarBytes)) := by
  rw [lincheckProve_eq, wrun_bind, wrun_sampleW, ← hp5]
  try dsimp only
  rw [wrun_bind, ← hL]
  try dsimp only
  rw [wrun_bind, wrun_sendAll, wrun_pure]

set_option linter.unusedTactic false in
/-- **The prover's Flock, run** from a channel `c`: its zerocheck (`wrun_zerocheckProve`), then its lincheck
(`wrun_lincheckProve`). -/
theorem wrun_flockProve (κ : Nat) (hκ : 3 ≤ κ) (c' : E) (z : Array K)
    (hz : z.size = 2 ^ (keccakR1csLogSize + κ - packing)) (c c1 c4 : KeccakChannel) (p2 p5 : E × KeccakChannel)
    (W : (List E × E × E × E) × KeccakChannel) (L : (List E × Array E) × KeccakChannel)
    (hc1 : c1 = c.write ((cosetValues (14 + κ) (zcR (14 + κ) c') (FlockBlock.abWords (z.map (·.lane))).1
      (FlockBlock.abWords (z.map (·.lane))).2 (z.map (·.lane))).flatMap scalarBytes))
    (hp2 : p2 = Id.run (c1.sampleWith (permOf g)))
    (hW : W = wrun (zcRounds (permOf g) (zcR (14 + κ) c') []
      (hatOf p2.1 (14 + κ) (FlockBlock.abWords (z.map (·.lane))).1)
      (hatOf p2.1 (14 + κ) (FlockBlock.abWords (z.map (·.lane))).2) (hatOf p2.1 (14 + κ) (z.map (·.lane)))) p2.2)
    (hc4 : c4 = W.2.write ([W.1.2.1, W.1.2.2.1].flatMap scalarBytes))
    (hp5 : p5 = Id.run (c4.sampleWith (permOf g)))
    (hL : L = wrun (linRounds (permOf g) (Keccak.logSize - packing) [] (columnMarginal p5.1 (rowWeights p2.1 W.1.1))
      (zFold (z.map (·.lane)) (FlockProver.eqTable (chiRest W.1.1)))) p5.2) :
    wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c =
      (some (L.1.1.reverse ++ chiRest W.1.1, L.1.2.toList), L.2.write (L.1.2.toList.flatMap scalarBytes)) := by
  have hif : ¬ (z.size ≠ 2 ^ (keccakR1csLogSize + κ - packing) ∨ keccakR1csLogSize + κ < Keccak.logSize + 3) := by
    simp only [hz, ne_eq, not_true_eq_false, false_or, not_lt, keccakR1csLogSize, Keccak.logSize]
    omega
  unfold flockProve
  simp only [hif, ↓reduceIte]
  try dsimp only
  rw [wrun_bind, wrun_zerocheckProve g κ c' _ c c1 c4 p2 W hc1 hp2 hW hc4]
  try dsimp only
  rw [wrun_map, wrun_lincheckProve g p2.1 W.1.1 _ c4 p5 L hp5 hL]

/-- **The prover's Flock, run, its stages named**: `q_flock`'s words and their two halves, the coset values written
(`c1`), the skip's challenge (`p2`), the zerocheck's rounds (`W`), `v_a, v_b` written (`c4`), `α` (`p5`), the lincheck's
tables (`U`, `V`) and rounds (`L`); the run's result and channel from them (`wrun_flockProve`). -/
theorem flockProve_stages (κ : Nat) (hκ : 3 ≤ κ) (c' : E) (z : Array K)
    (hz : z.size = 2 ^ (keccakR1csLogSize + κ - packing)) (c : KeccakChannel) :
    ∃ (words A B : Array UInt64) (c1 c4 : KeccakChannel) (p2 p5 : E × KeccakChannel)
      (W : (List E × E × E × E) × KeccakChannel) (U V : Array E) (L : (List E × Array E) × KeccakChannel),
      words = z.map (·.lane) ∧ A = (FlockBlock.abWords words).1 ∧ B = (FlockBlock.abWords words).2 ∧
      c1 = c.write ((cosetValues (14 + κ) (zcR (14 + κ) c') A B words).flatMap scalarBytes) ∧
      p2 = Id.run (c1.sampleWith (permOf g)) ∧
      W = wrun (zcRounds (permOf g) (zcR (14 + κ) c') [] (hatOf p2.1 (14 + κ) A) (hatOf p2.1 (14 + κ) B)
        (hatOf p2.1 (14 + κ) words)) p2.2 ∧
      c4 = W.2.write ([W.1.2.1, W.1.2.2.1].flatMap scalarBytes) ∧ p5 = Id.run (c4.sampleWith (permOf g)) ∧
      U = columnMarginal p5.1 (rowWeights p2.1 W.1.1) ∧ V = zFold words (FlockProver.eqTable (chiRest W.1.1)) ∧
      L = wrun (linRounds (permOf g) (Keccak.logSize - packing) [] U V) p5.2 ∧
      wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c =
        (some (L.1.1.reverse ++ chiRest W.1.1, L.1.2.toList), L.2.write (L.1.2.toList.flatMap scalarBytes)) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    wrun_flockProve g κ hκ c' z hz c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

/-- **The prover's channels along Flock are written**, and each is a prefix of any stream the last one is. -/
theorem flockStages_pre {c c1 c4 : KeccakChannel} {p2 p5 : E × KeccakChannel}
    {W : (List E × E × E × E) × KeccakChannel} {L : (List E × Array E) × KeccakChannel} {r : List E}
    {a b d U V : Array E} {n : Nat} {bs S : Bytes} (hc : Written c) (hc1 : c1 = c.write bs)
    (hp2 : p2 = Id.run (c1.sampleWith (permOf g))) (hW : W = wrun (zcRounds (permOf g) r [] a b d) p2.2)
    (hc4 : c4 = W.2.write ([W.1.2.1, W.1.2.2.1].flatMap scalarBytes)) (hp5 : p5 = Id.run (c4.sampleWith (permOf g)))
    (hL : L = wrun (linRounds (permOf g) n [] U V) p5.2) (hS : Pre (L.2.write (L.1.2.toList.flatMap scalarBytes)) S) :
    (Written c1 ∧ Written p2.2 ∧ Written W.2 ∧ Written c4 ∧ Written p5.2 ∧ Written L.2) ∧
      (Pre c1 S ∧ Pre W.2 S ∧ Pre c4 S ∧ Pre L.2 S) := by
  have w1 : Written c1 := by rw [hc1]; exact hc.write _
  have w2 : Written p2.2 := by rw [hp2]; exact sampleWith_written g w1
  obtain ⟨w3, pre23⟩ := zcRounds_written g r [] a b d p2.2 w2
  rw [← hW] at w3 pre23
  have w4 : Written c4 := by rw [hc4]; exact w3.write _
  have w5 : Written p5.2 := by rw [hp5]; exact sampleWith_written g w4
  obtain ⟨w6, pre56⟩ := linRounds_written g n [] U V p5.2 w5
  rw [← hL] at w6 pre56
  have pre6 : Pre L.2 S := Pre.of_write hS
  have pre4 : Pre c4 S := Pre.of_sample g (by rw [← hp5]; exact pre56.trans pre6)
  have pre3 : Pre W.2 S := Pre.of_write (by rw [← hc4]; exact pre4)
  have pre1 : Pre c1 S := Pre.of_sample g (by rw [← hp2]; exact pre23.trans pre3)
  exact ⟨⟨w1, w2, w3, w4, w5, w6⟩, pre1, pre3, pre4, pre6⟩

/-- **The zerocheck's outputs**: its `14 + κ` challenges, and the three tables' values at them. -/
theorem zcStage_out {κ : Nat} {c' : E} {a b d : Array E} {p : KeccakChannel} {W : (List E × E × E × E) × KeccakChannel}
    (hW : W = wrun (zcRounds (permOf g) (zcR (14 + κ) c') [] a b d) p) :
    W.1.1.length = 14 + κ ∧ W.1.2.1 = lowAt a W.1.1 ∧ W.1.2.2.1 = lowAt b W.1.1 ∧ W.1.2.2.2 = lowAt d W.1.1 := by
  have hrlen : (zcR (14 + κ) c').length = 14 + κ := zcR_length (14 + κ) c' (by simp only [nFixedChallenges]; omega)
  obtain ⟨new0, hout⟩ := zcRounds_out g (zcR (14 + κ) c') [] a b d p
  rw [← hW] at hout
  have hW1 : W.1.1 = new0 := by rw [hout]; simp
  refine ⟨by rw [hW, zcRounds_length]; simp [hrlen], ?_, ?_, ?_⟩ <;> rw [hW1, hout]

/-! ## The end theorem -/

/-- **Flock's completeness on the honest prover**: on the stream `flockProve` writes from a written channel `c`
(`q_flock`'s `2^(11 + κ)` words, at least eight blocks), the verifier's `verifyWalked (17 + κ) 3 c'`, at the reader
of any stream `S` the written one is a prefix of, returns the prover's point and slices, requires zero a value that
is zero, and stops where the prover's channel stops; given `ZcInit` and `LinInit` (`TermEqL` is `termEqL_holds`). -/
theorem flock_complete (κ : Nat) (hκ : 3 ≤ κ) (c' : E) (z : Array K)
    (hz : z.size = 2 ^ (keccakR1csLogSize + κ - packing))
    (hZ : ZcInit κ c' (z.map (·.lane))) (hL : LinInit κ (z.map (·.lane))) (hT : TermEqL)
    {c : KeccakChannel} (hc : Written c) {S : Bytes}
    (hS : Pre (wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c).2 S) (Zs : Array E) :
    ∃ point slices : List E,
      (wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c).1 = some (point, slices) ∧
      Written (wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c).2 ∧ Pre c S ∧
      vrun g (verifyWalked (keccakR1csLogSize + κ) skip c') (c.on S Zs) =
        (.ok (point, slices), (wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c).2.on S (Zs.push 0)) := by
  obtain ⟨words, A, B, c1, c4, p2, p5, W, U, V, L, hw, hA, hB, hc1, hp2, hW, hc4, hp5, hU, hV, hL', hrun⟩ :=
    flockProve_stages g κ hκ c' z hz c
  rw [hrun] at hS ⊢
  rw [← hw] at hZ hL
  -- The channels written, and the stream's prefixes.
  obtain ⟨⟨w1, w2, w3, w4, w5, w6⟩, pre1, pre3, pre4, pre6⟩ := flockStages_pre g hc hc1 hp2 hW hc4 hp5 hL' hS
  -- Lengths, sizes, and the zerocheck's outputs.
  have hrlen : (zcR (14 + κ) c').length = 14 + κ := zcR_length (14 + κ) c' (by simp only [nFixedChallenges]; omega)
  obtain ⟨hchi, hvA, hvB, hvC⟩ := zcStage_out g hW
  have hUs : U.size = 2 ^ ((Keccak.logSize - packing) + 6) := by rw [hU, columnMarginal_size]; rfl
  have hVs : V.size = U.size := by rw [hV, zFold_size, hUs]; rfl
  refine ⟨L.1.1.reverse ++ chiRest W.1.1, L.1.2.toList, rfl, w6.write _, Pre.of_write (by rw [← hc1]; exact pre1), ?_⟩
  rw [verifyWalked_steps (m := Id), stepVm_id]
  -- The coset values and the skip's challenge.
  have v1 := vrun_nextScalars g hc (cosetValues (14 + κ) (zcR (14 + κ) c') A B words) (by rw [← hc1]; exact pre1) Zs
  rw [cosetValues_length, ← hc1] at v1
  rw [vrun_bind g v1]
  have v2 := vrun_sample g w1 pre1 Zs
  rw [vrun_bind g (by rw [← hp2] at v2; exact v2)]
  -- The zerocheck's rounds.
  obtain ⟨new, hnew, hv3⟩ := zc_rounds g (zcR (14 + κ) c') [] (hatOf p2.1 (14 + κ) A) (hatOf p2.1 (14 + κ) B)
    (hatOf p2.1 (14 + κ) words) p2.2 S Zs #[]
    (UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 p2.1)
      (List.replicate 8 0 ++ cosetValues (14 + κ) (zcR (14 + κ) c') A B words)) w2 (by rw [← hW]; exact pre3)
    (by rw [hatOf_size, hrlen]) (by rw [hatOf_size, hrlen]) (by rw [hatOf_size, hrlen])
    (by rw [hA, hB]; exact hZ p2.1)
  rw [← hW] at hnew hv3
  rw [vrun_bind g hv3]
  -- `v_a`, `v_b`, `α`.
  have hpre4' : Pre ((W.2.write (scalarBytes W.1.2.1)).write (scalarBytes W.1.2.2.1)) S := by
    rw [write_write]; simpa [hc4, List.flatMap_cons] using pre4
  rw [vrun_bind g (vrun_nextScalar g w3 W.1.2.1 (Pre.of_write hpre4') Zs),
    vrun_bind g (vrun_nextScalar g (w3.write _) W.1.2.2.1 hpre4' Zs)]
  have hc4' : (W.2.write (scalarBytes W.1.2.1)).write (scalarBytes W.1.2.2.1) = c4 := by
    rw [write_write, hc4]; simp [List.flatMap_cons]
  have v4 := vrun_sample g w4 pre4 Zs
  rw [hc4', vrun_bind g (by rw [← hp5] at v4; exact v4)]
  -- The lincheck's rounds.
  have hnew' : new = W.1.1 := by rw [hnew]; simp
  have hclaim : W.1.2.1 + p5.1 * W.1.2.2.1 +
      Pi1.Sound.Code.powE p5.1 2 * ((#[] ++ new.toArray, W.1.2.1 * W.1.2.2.1 + W.1.2.2.2).2 +
        W.1.2.1 * W.1.2.2.1) + Pi1.Sound.Code.powE p5.1 3 = linSum U V := by
    rw [hU, hV, hL p2.1 p5.1 W.1.1 hchi, ← hA, ← hB, ← hvA, ← hvB, ← hvC]
    dsimp only
    linear_combination Pi1.Sound.Code.powE p5.1 2 * (W.1.2.1 * W.1.2.2.1) * Base.two_eq_zero_E
  obtain ⟨new2, hrs, hvs, hv6⟩ := lin_rounds g 6 (Keccak.logSize - packing) [] U V p5.2 S Zs #[] _ w5
    (by rw [← hL']; exact pre6) hUs hVs hclaim
  rw [← hL'] at hrs hvs hv6
  rw [vrun_bind g hv6]
  -- The slices.
  have hlen2 : new2.length = Keccak.logSize - packing := by
    have := linRounds_length g (Keccak.logSize - packing) [] U V p5.2
    rw [← hL', hrs] at this; simpa using this
  have hsl : (new2.foldl foldTop V).toList.length = 64 := by
    rw [Array.length_toList, foldTops_size, hVs, hUs, hlen2]; rfl
  have v7 := vrun_nextScalars g w6 (new2.foldl foldTop V).toList (by rw [← hvs]; exact hS) Zs
  rw [hsl] at v7
  rw [vrun_bind g v7, ← hvs]
  -- The required zero.
  have ht := hT p2.1 p5.1 new new2 V (by rw [hnew', hchi]; omega) hlen2 (by rw [hVs, hUs]; rfl)
  rw [hnew', ← hU, ← hvs] at ht
  rw [vrun_bind g (vrun_requireZero g _ _ S Zs)]
  have hl1 : (#[] ++ new.toArray).toList = W.1.1 := by rw [← hnew']; simp
  have hl2 : (#[] ++ new2.toArray).toList = new2 := by simp
  have hl3 : L.1.1 = new2 := by rw [hrs]; simp
  simp only [hl1, hl2, hl3, ht, Base.add_self_E, vrun_pure]

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.columnMarginal_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.columnMarginal_size

/-- info: 'Pi1.Complete.FlockCore.verifyWalked_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.verifyWalked_steps

/-- info: 'Pi1.Complete.FlockCore.wrun_flockProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.wrun_flockProve

/-- info: 'Pi1.Complete.FlockCore.flock_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.flock_complete
