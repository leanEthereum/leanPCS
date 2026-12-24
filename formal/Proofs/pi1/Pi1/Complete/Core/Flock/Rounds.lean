-- New here: the verifier's sumchecks on the honest prover's rounds (Flock's zerocheck and lincheck).
module

public import Pi1.Complete.Core.Flock.Algebra

/-!
# The rounds, synchronised

The verifier's sumcheck (`Spec.Pi1.sumcheckDrawn`, one step a round: `stepV`) on the stream the honest prover's
rounds wrote reads every message, draws the prover's challenges and ends on the claim the rounds stand for:

* **the zerocheck** (`zc_rounds`): on `FlockProver.zcRounds`' stream, its eq factors the coordinates `r`, from the
  claim `zcSum r a b c`, the last claim is `â b̂ + ĉ` at the point (the tables' last entries);
* **the lincheck** (`lin_rounds`): on `FlockProver.linRounds`' stream, with no eq factor, from the claim
  `linSum u v`, the last claim is `linSum` of the tables folded at the challenges.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

variable (g : KeccakState → KeccakState)

/-- **`sumcheck_drawn`'s step**: the round polynomial, the challenge, the polynomial at it. -/
def stepV (count : Nat) (narrowed : Bool) : Array E × E → Option E → ChannelM Id (Array E × E) :=
  fun (point, claim) equality ↦ do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← if narrowed then Channel.sampleNarrow else Channel.sample
    pure (point.push challenge, ← polyEval message challenge)

theorem sumcheckDrawn_eq (claim : E) (count : Nat) (eqs : List (Option E)) (narrowed : Bool) :
    (sumcheckDrawn claim count eqs narrowed : ChannelM Id (List E × E)) =
      (do let (p, c) ← eqs.foldlM (stepV count narrowed) (#[], claim); pure (p.toList, c)) := rfl

theorem polyEval3 (c0 c1 c2 x : E) :
    (polyEval [c0, c1, c2] x : ChannelM Id E) = pure (c0 + c1 * x + c2 * x ^ 2) := by
  simp only [polyEval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Pi1.Flock.zero_eq, Pi1.Flock.mul_eq, Pi1.Flock.add_eq, pure_bind, List.foldlM_cons, List.foldlM_nil]
  congr 1
  ring

theorem esum2 (x y : E) : UniStatement.esum [x, y] = x + y := by simp [UniStatement.esum]

theorem esum1 (x : E) : UniStatement.esum [x] = x := by simp [UniStatement.esum]

/-! ## The zerocheck -/

/-- **One zerocheck round's run** of the verifier on the prover's `G(0) + G(1) + G_∞` and `G_∞`. -/
theorem vrun_zcStep (r0 claim s1 s2 : E) (pt : Array E) {c0 : KeccakChannel} (h : Written c0) {S : Bytes}
    (hS : Pre (Id.run ((c0.write ([s1, s2].flatMap scalarBytes)).sampleWith (pg g))).2 S) (Z : Array E) :
    vrun g (stepV 3 false (pt, claim) (some r0)) (c0.on S Z) =
      (.ok (pt.push (Id.run ((c0.write ([s1, s2].flatMap scalarBytes)).sampleWith (pg g))).1,
          claim + r0 * (s1 + s2) + s1 * (Id.run ((c0.write ([s1, s2].flatMap scalarBytes)).sampleWith (pg g))).1 +
            s2 * (Id.run ((c0.write ([s1, s2].flatMap scalarBytes)).sampleWith (pg g))).1 ^ 2),
        (Id.run ((c0.write ([s1, s2].flatMap scalarBytes)).sampleWith (pg g))).2.on S Z) := by
  have hR : vrun g (nextScalars 2 : ChannelM Id (List E)) (c0.on S Z) = _ :=
    vrun_nextScalars g h [s1, s2] (Pre.of_sample g hS) Z
  unfold stepV
  simp only [sumcheckRoundPoly, bind_assoc, show (3 - 1 : ℕ) = 2 from rfl]
  rw [vrun_bind g hR]
  simp only [Pi1.Flock.sumList_eq, Pi1.Flock.mul_eq, Pi1.Flock.add_eq, pure_bind, esum2, Bool.false_eq_true,
    ↓reduceIte, List.singleton_append]
  rw [vrun_bind g (vrun_sample g (h.write _) (Pre.of_sample g hS) Z)]
  simp only [polyEval3, pure_bind]
  rfl

/-- The prover's zerocheck round, run. -/
theorem wrun_zcRounds_cons (r0 : E) (rest chis : List E) (a b c : Array E) (c0 : KeccakChannel) :
    wrun (zcRounds (pg g) (r0 :: rest) chis a b c) c0 =
      wrun (zcRounds (pg g) rest
          ((Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 + (roundMessage a b c (eqTable rest)).2.1 +
            (roundMessage a b c (eqTable rest)).2.2, (roundMessage a b c (eqTable rest)).2.2].flatMap
              scalarBytes)).sampleWith (pg g))).1 :: chis)
          (foldLow a (Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 +
            (roundMessage a b c (eqTable rest)).2.1 + (roundMessage a b c (eqTable rest)).2.2,
              (roundMessage a b c (eqTable rest)).2.2].flatMap scalarBytes)).sampleWith (pg g))).1)
          (foldLow b (Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 +
            (roundMessage a b c (eqTable rest)).2.1 + (roundMessage a b c (eqTable rest)).2.2,
              (roundMessage a b c (eqTable rest)).2.2].flatMap scalarBytes)).sampleWith (pg g))).1)
          (foldLow c (Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 +
            (roundMessage a b c (eqTable rest)).2.1 + (roundMessage a b c (eqTable rest)).2.2,
              (roundMessage a b c (eqTable rest)).2.2].flatMap scalarBytes)).sampleWith (pg g))).1))
        (Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 + (roundMessage a b c (eqTable rest)).2.1 +
            (roundMessage a b c (eqTable rest)).2.2, (roundMessage a b c (eqTable rest)).2.2].flatMap
              scalarBytes)).sampleWith (pg g))).2 := by
  simp only [zcRounds]
  generalize roundMessage a b c (eqTable rest) = msg
  obtain ⟨g0, g1, gInf⟩ := msg
  dsimp only
  rw [wrun_bind, wrun_send, wrun_bind, wrun_send, wrun_bind, wrun_sampleW]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, write_write]

/-- The prover's rounds keep the stream's prefix: the final stream extends every intermediate one. -/
theorem zcRounds_written : ∀ (r chis : List E) (a b c : Array E) (c0 : KeccakChannel), Written c0 →
    Written (wrun (zcRounds (pg g) r chis a b c) c0).2 ∧
      Pre c0 (wrun (zcRounds (pg g) r chis a b c) c0).2.stream.toList
  | [], _, _, _, _, _, h => ⟨h, List.prefix_refl _⟩
  | r0 :: rest, chis, a, b, c, c0, h => by
    rw [wrun_zcRounds_cons]
    obtain ⟨h1, h2⟩ := zcRounds_written rest _ _ _ _ _ (sampleWith_written g (h.write _))
    refine ⟨h1, ?_⟩
    refine List.IsPrefix.trans ?_ h2
    show c0.stream.toList <+: (c0.write _).stream.toList
    rw [write_stream]
    exact List.prefix_append _ _

/-- **The zerocheck's rounds, synchronised**: from the claim `zcSum r a b c`, the verifier's steps on the prover's
stream read its messages, draw its challenges, and end on `â b̂ + ĉ` at the point. -/
theorem zc_rounds : ∀ (r chis : List E) (a b c : Array E) (c0 : KeccakChannel) (S : Bytes) (Z : Array E)
    (pt : Array E) (claim : E), Written c0 → Pre (wrun (zcRounds (pg g) r chis a b c) c0).2 S →
    a.size = 2 ^ r.length → b.size = 2 ^ r.length → c.size = 2 ^ r.length → claim = zcSum r a b c →
    ∃ new : List E, (wrun (zcRounds (pg g) r chis a b c) c0).1.1 = chis.reverse ++ new ∧
      vrun g ((r.map some).foldlM (stepV 3 false) (pt, claim)) (c0.on S Z) =
        (.ok (pt ++ new.toArray, (wrun (zcRounds (pg g) r chis a b c) c0).1.2.1 *
            (wrun (zcRounds (pg g) r chis a b c) c0).1.2.2.1 + (wrun (zcRounds (pg g) r chis a b c) c0).1.2.2.2),
          (wrun (zcRounds (pg g) r chis a b c) c0).2.on S Z)
  | [], chis, a, b, c, c0, S, Z, pt, claim, _, _, ha, _, _, hc => by
    refine ⟨[], by simp [zcRounds, wrun], ?_⟩
    subst hc
    simp only [List.map_nil, List.foldlM_nil, Array.append_empty]
    show (Except.ok (pt, zcSum [] a b c), c0.on S Z) = (Except.ok (pt, _), c0.on S Z)
    simp only [zcSum, List.length_nil, pow_zero, Finset.range_one, Finset.sum_singleton, cubeEq,
      Finset.prod_range_zero, one_mul]
    simp [zcRounds, wrun, Array.getElem!_eq_getD, Pi1.Flock.default_E]
  | r0 :: rest, chis, a, b, c, c0, S, Z, pt, claim, h, hS, ha, hb, hc, hcl => by
    rw [wrun_zcRounds_cons] at hS ⊢
    have hstep := vrun_zcStep g r0 claim ((roundMessage a b c (eqTable rest)).1 +
      (roundMessage a b c (eqTable rest)).2.1 + (roundMessage a b c (eqTable rest)).2.2)
      (roundMessage a b c (eqTable rest)).2.2 pt h (S := S)
    have hW := sampleWith_written g (h.write ([(roundMessage a b c (eqTable rest)).1 +
      (roundMessage a b c (eqTable rest)).2.1 + (roundMessage a b c (eqTable rest)).2.2,
      (roundMessage a b c (eqTable rest)).2.2].flatMap scalarBytes))
    generalize hM : roundMessage a b c (eqTable rest) = M at hS hstep hW ⊢
    generalize hp : Id.run ((c0.write ([M.1 + M.2.1 + M.2.2, M.2.2].flatMap scalarBytes)).sampleWith (pg g)) = p
      at hS hstep hW ⊢
    have hsz : ∀ t : Array E, t.size = 2 ^ (r0 :: rest).length → (foldLow t p.1).size = 2 ^ rest.length := by
      intro t ht
      rw [foldLow_size, ht, List.length_cons, pow_succ]
      omega
    obtain ⟨_, hpre⟩ := zcRounds_written g rest (p.1 :: chis) (foldLow a p.1) (foldLow b p.1) (foldLow c p.1) p.2 hW
    rw [List.map_cons, List.foldlM_cons, vrun_bind g (hstep (hpre.trans hS) Z)]
    have hclaim : claim + r0 * (M.1 + M.2.1 + M.2.2 + M.2.2) + (M.1 + M.2.1 + M.2.2) * p.1 + M.2.2 * p.1 ^ 2 =
        zcSum rest (foldLow a p.1) (foldLow b p.1) (foldLow c p.1) := by
      have ha' : a.size = 2 ^ (rest.length + 1) := by rw [ha, List.length_cons]
      have hb' : b.size = 2 ^ (rest.length + 1) := by rw [hb, List.length_cons]
      have hc' : c.size = 2 ^ (rest.length + 1) := by rw [hc, List.length_cons]
      rw [zcSum_fold rest a b c _ ha' hb' hc', hcl, zcSum_cons, hM]
      linear_combination (r0 * M.1 + r0 * M.2.1 + r0 * M.2.2) * h2
    obtain ⟨new, hnew, hv⟩ := zc_rounds rest (p.1 :: chis) (foldLow a p.1) (foldLow b p.1) (foldLow c p.1) p.2 S Z
      (pt.push p.1) _ hW hS (hsz a ha) (hsz b hb) (hsz c hc) hclaim
    refine ⟨p.1 :: new, by rw [hnew]; simp, ?_⟩
    rw [hv]
    have e : pt.push p.1 ++ new.toArray = pt ++ (p.1 :: new).toArray := by
      apply Array.toList_inj.mp; simp
    rw [e]

/-! ## The lincheck -/

/-- **One lincheck round's run** of the verifier on the prover's `q(0)` and `q_∞`. -/
theorem vrun_linStep (claim e0 eInf : E) (pt : Array E) {c0 : KeccakChannel} (h : Written c0) {S : Bytes}
    (hS : Pre (Id.run ((c0.write ([e0, eInf].flatMap scalarBytes)).sampleWith (pg g))).2 S) (Z : Array E) :
    vrun g (stepV 3 false (pt, claim) none) (c0.on S Z) =
      (.ok (pt.push (Id.run ((c0.write ([e0, eInf].flatMap scalarBytes)).sampleWith (pg g))).1,
          e0 + (claim + eInf) * (Id.run ((c0.write ([e0, eInf].flatMap scalarBytes)).sampleWith (pg g))).1 +
            eInf * (Id.run ((c0.write ([e0, eInf].flatMap scalarBytes)).sampleWith (pg g))).1 ^ 2),
        (Id.run ((c0.write ([e0, eInf].flatMap scalarBytes)).sampleWith (pg g))).2.on S Z) := by
  have hS' : Pre ((c0.write (scalarBytes e0)).write ([eInf].flatMap scalarBytes)) S := by
    have := Pre.of_sample g hS
    simpa [List.flatMap_cons, write_write] using this
  have hR1 := vrun_nextScalar g h e0 hS'.of_write Z
  have hR2 : vrun g (nextScalars 1 : ChannelM Id (List E)) _ = _ :=
    vrun_nextScalars g (h.write _) [eInf] hS' Z
  unfold stepV
  simp only [sumcheckRoundPoly, bind_assoc, show (3 - 2 : ℕ) = 1 from rfl]
  rw [vrun_bind g hR1]
  rw [vrun_bind g hR2]
  simp only [Pi1.Flock.sumList_eq, Pi1.Flock.add_eq, pure_bind, esum1, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append]
  have hw : (c0.write (scalarBytes e0)).write ([eInf].flatMap scalarBytes) =
      c0.write ([e0, eInf].flatMap scalarBytes) := by simp [List.flatMap_cons, write_write]
  rw [hw, vrun_bind g (vrun_sample g (h.write _) (Pre.of_sample g hS) Z)]
  simp only [polyEval3, pure_bind]
  rfl

/-- The prover's lincheck round, run. -/
theorem wrun_linRounds_succ (count : ℕ) (rs : List E) (u v : Array E) (c0 : KeccakChannel) :
    wrun (linRounds (pg g) (count + 1) rs u v) c0 =
      wrun (linRounds (pg g) count
          ((Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap scalarBytes)).sampleWith
            (pg g))).1 :: rs)
          (foldTop u (Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap
            scalarBytes)).sampleWith (pg g))).1)
          (foldTop v (Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap
            scalarBytes)).sampleWith (pg g))).1))
        (Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap scalarBytes)).sampleWith
          (pg g))).2 := by
  simp only [linRounds]
  generalize topMessage u v = msg
  obtain ⟨e0, e1, eInf⟩ := msg
  dsimp only
  rw [wrun_bind, wrun_send, wrun_bind, wrun_send, wrun_bind, wrun_sampleW]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, write_write]

theorem linRounds_written : ∀ (count : ℕ) (rs : List E) (u v : Array E) (c0 : KeccakChannel), Written c0 →
    Written (wrun (linRounds (pg g) count rs u v) c0).2 ∧
      Pre c0 (wrun (linRounds (pg g) count rs u v) c0).2.stream.toList
  | 0, _, _, _, _, h => ⟨h, List.prefix_refl _⟩
  | count + 1, rs, u, v, c0, h => by
    rw [wrun_linRounds_succ]
    obtain ⟨h1, h2⟩ := linRounds_written count _ _ _ _ (sampleWith_written g (h.write _))
    refine ⟨h1, List.IsPrefix.trans ?_ h2⟩
    show c0.stream.toList <+: (c0.write _).stream.toList
    rw [write_stream]
    exact List.prefix_append _ _

/-- **The lincheck's rounds, synchronised**: from the claim `linSum u v` (`u`, `v` of `2^(count + k)` entries),
the verifier's steps (no eq factor) on the prover's stream read its messages, draw its challenges, and end on
`linSum` of both tables folded at them; the prover's `v` is the folded `v`. -/
theorem lin_rounds (k : ℕ) : ∀ (count : ℕ) (rs : List E) (u v : Array E) (c0 : KeccakChannel) (S : Bytes)
    (Z : Array E) (pt : Array E) (claim : E), Written c0 → Pre (wrun (linRounds (pg g) count rs u v) c0).2 S →
    u.size = 2 ^ (count + k) → v.size = u.size → claim = linSum u v →
    ∃ new : List E, (wrun (linRounds (pg g) count rs u v) c0).1.1 = rs.reverse ++ new ∧
      (wrun (linRounds (pg g) count rs u v) c0).1.2 = new.foldl foldTop v ∧
      vrun g ((List.replicate count none).foldlM (stepV 3 false) (pt, claim)) (c0.on S Z) =
        (.ok (pt ++ new.toArray, linSum (new.foldl foldTop u) (new.foldl foldTop v)),
          (wrun (linRounds (pg g) count rs u v) c0).2.on S Z)
  | 0, rs, u, v, c0, S, Z, pt, claim, _, _, _, _, hc => by
    refine ⟨[], by simp [linRounds, wrun], by simp [linRounds, wrun], ?_⟩
    subst hc
    simp only [List.replicate_zero, List.foldlM_nil, Array.append_empty, List.foldl_nil]
    rfl
  | count + 1, rs, u, v, c0, S, Z, pt, claim, h, hS, hu, hv, hcl => by
    rw [wrun_linRounds_succ] at hS ⊢
    have hstep := vrun_linStep g claim (topMessage u v).1 (topMessage u v).2.2 pt h (S := S)
    have hW := sampleWith_written g (h.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap scalarBytes))
    have hev : u.size % 2 = 0 := by
      rw [hu, show count + 1 + k = count + k + 1 by omega, pow_succ]; omega
    have hcl' := hcl
    rw [linSum_split u v hev] at hcl'
    have hfold := linSum_fold u v
    generalize hM : topMessage u v = M at hS hstep hW hcl' hfold ⊢
    generalize hp : Id.run ((c0.write ([M.1, M.2.2].flatMap scalarBytes)).sampleWith (pg g)) = p
      at hS hstep hW ⊢
    have hu' : (foldTop u p.1).size = 2 ^ (count + k) := by
      rw [foldTop_size, hu, show count + 1 + k = count + k + 1 by omega, pow_succ]; omega
    obtain ⟨_, hpre⟩ := linRounds_written g count (p.1 :: rs) (foldTop u p.1) (foldTop v p.1) p.2 hW
    rw [List.replicate_succ, List.foldlM_cons, vrun_bind g (hstep (hpre.trans hS) Z)]
    obtain ⟨new, hnew, hvv, hrun⟩ := lin_rounds k count (p.1 :: rs) (foldTop u p.1) (foldTop v p.1) p.2 S Z
      (pt.push p.1) (M.1 + (claim + M.2.2) * p.1 + M.2.2 * p.1 ^ 2) hW hS hu'
      (by rw [foldTop_size, foldTop_size, hv]) (by rw [hfold p.1 hv, hcl'])
    refine ⟨p.1 :: new, by rw [hnew]; simp, by rw [hvv]; rfl, ?_⟩
    rw [hrun]
    have e : pt.push p.1 ++ new.toArray = pt ++ (p.1 :: new).toArray := by
      apply Array.toList_inj.mp; simp
    rw [e]
    rfl

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.zc_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.zc_rounds

/-- info: 'Pi1.Complete.FlockCore.lin_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.lin_rounds
