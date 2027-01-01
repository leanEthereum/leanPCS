-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Link/Bound.lean` of
-- `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Verifier
public import Pi1.Proof.FiatShamir.Game

/-!
# The rounds' break, on the game of the setup, the adversary and the verifier

`gameV` is the setup and the adversary, recorded, then π1's verifier. It decides the rounds' break before the openings
are verified (`Reach`, `Pr_roundsBreak_le_reach`). On each path of `gameV` recorded, a reached outcome has a
capacity-bad step or a chain that is lost at the start and won at the end (`always_reach`). This follows from the trace
of the verifier (`always_verify`), its chain (`chainIn_of_trace`) and the link of π1's instance (`Parts.link`). Thus the
rounds' break has a probability of at most `capTerm Q' + chainBound L B n Q'`, with `Q' = 2^40 + Q + Qv`
(`Pr_roundsBreak_le`).
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters Pi2.Rounds PcsUse.Rate Pi2.Chain Security.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Always SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

section Game

variable (m : Protocol)

/-- **The setup, the adversary, recorded, then π1's verifier.** -/
def gameV (a : Root → Rpm.Comp Attempt) :
    Rpm.Comp (((Option Root × Attempt) × Rpm.Log) × Option (Vector Bytes 3)) :=
  recorded (game m a) >>= fun p ↦ (fun b ↦ (p, b)) <$> preU m p.1

/-- **What the rounds' break decides of `gameV`'s outcome.** -/
def Reach (extract : Extractor) (q : ((Option Root × Attempt) × Rpm.Log) × Option (Vector Bytes 3)) : Prop :=
  ∃ root cl, q.1.1.1 = some root ∧ q.2 = some cl ∧ q.1.1.2.openings.toList.map Prod.fst = cl.toList ∧
    (∀ i < 3, ∀ op, q.1.1.2.openings.toList[i]? = some op →
      PcsUse.ClaimExtracted LeanPcs.pcsExtractor q.1.2 op.1) ∧
    LeanPcs.pcsExtractor m.fixedShape root q.1.2 = some m.fixedWords ∧
    ¬ Extracts m q.1.1.2.input (extract root q.1.1.2.input q.1.1.2.stream q.1.2)

theorem experimentO_eq (a : Root → Rpm.Comp Attempt) :
    experimentO m a = gameV m a >>= fun pb ↦
      (if gate pb.1.1 pb.2 then (openingsOf pb.1.1).mapM (PcsUse.verifyOpening) else pure []) >>= fun vs ↦
        post pb.1.1 pb.2 vs >>= fun c ↦ pure (⟨pb.1.1, pb.1.2, pb.2, vs, c⟩ : GOutcome) := by
  unfold experimentO PcsUse.openingExperiment gameV
  simp only [bind_assoc, bind_map_left]

/-- **The rounds' break is decided by `gameV`.** -/
theorem Pr_roundsBreak_le_reach (extract : Extractor) (a : Root → Rpm.Comp Attempt) :
    Rpm.Pr (Rpm.run (experimentO m a)) (RoundsBreak m extract) ≤
      Rpm.Pr (Rpm.run (gameV m a)) (Reach m extract) := by
  rw [experimentO_eq]
  refine PcsUse.Pr_bind_le_prefix _ _ _ _ fun pb hpb ↦ ?_
  refine PcsUse.always_bind (always_true _) fun vs _ ↦ PcsUse.always_bind (always_true _) fun c _ ↦ ?_
  intro hb
  apply hpb
  obtain ⟨hv, hob, hsn, root, hroot, hkv⟩ := hb
  obtain ⟨⟨x, Lg⟩, b⟩ := pb
  simp only at hv hob hsn hroot hkv ⊢
  rcases b with _ | cl
  · simp [verdict, gate] at hv
  simp only [verdict, gate, Bool.and_eq_true, beq_iff_eq] at hv
  refine ⟨root, cl, hroot, rfl, hv.1.1, fun i hi op hop ↦ ?_, ?_, hkv⟩
  · by_contra hno
    exact hob ⟨by simp [verdict, gate, hv.1.1, hv.1.2, hv.2], i, hi, op, hop, hno⟩
  · by_contra hno
    exact hsn ⟨root, hroot, hno⟩

/-- The capacity-bad steps' bound at `Q` calls (`PcsUse.capBad_le`). -/
def capTerm (Q : ℕ) : ℚ := (Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508

theorem gameV_cost {Qv : ℕ} (hv : VerifierCost m Qv) {a : Root → Rpm.Comp Attempt} {Q : ℕ} (h : Budget a Q) :
    (gameV m a).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q + Qv) :=
  cost_bind (PcsUse.queryCostAtMost_recorded (game_cost m h)) fun p ↦ cost_map _ (preU_cost m hv p.1)

end Game

/-! ## The chain of an accepted run -/

theorem drop_label {iv pi : Bytes} (h : pi.length = 32) :
    labelOf (ascii "leanVM-middle-v1" ++ iv ++ pi) = some pi := by
  unfold labelOf
  rw [List.length_append, h, Nat.add_sub_cancel, List.drop_left]

/-- `doneOf`'s entries: each round's message read off its chunk, and its draw's challenges. -/
theorem getElem_doneOf (L : ChainLayout) (rounds : List RoundSpec) (xs : List (Bytes × SpSt))
    (hl : xs.length = rounds.length) (k : ℕ) (hk : k < (doneOf L [] rounds xs).length) :
    (doneOf L [] rounds xs)[k] =
      (parseRound L k (rounds.getD k ⟨false, 0, 0⟩) ((xs.map fun p ↦ p.1.drop stateBytes).getD k []),
      drawChals (L.draw k) (xs[k]'(by simp [doneOf, hl] at hk; omega)).2.1) := by
  have hk' : k < xs.length := by simp [doneOf, hl] at hk; omega
  simp [doneOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
    List.getElem?_eq_getElem (show k < rounds.length by omega)]

/-- **A traced transcript is its chunks parsed**: round `k`'s message is its chunk parsed, the chunk of the layout's
length, its challenges a draw of the layout's. -/
theorem doneOf_parsed (L : ChainLayout) (rounds : List RoundSpec) (xs : List (Bytes × SpSt)) (stream : Bytes)
    (hxl : xs.length = rounds.length) (hch : xs.map (fun p ↦ p.1.drop stateBytes) = chunksFrom L 0 rounds stream)
    (hchl : ∀ k (hk : k < xs.length),
      (xs[k].1.drop stateBytes).length = L.roundBytes (0 + k) (rounds.getD k ⟨false, 0, 0⟩)) :
    ∀ k (hk : k < (doneOf L [] rounds xs).length),
      ((doneOf L [] rounds xs)[k]).1 = parseRound L k (rounds.getD k ⟨false, 0, 0⟩)
          ((chunksFrom L 0 rounds stream).getD k []) ∧
        ((chunksFrom L 0 rounds stream).getD k []).length = L.roundBytes k (rounds.getD k ⟨false, 0, 0⟩) ∧
        ∃ a, ((doneOf L [] rounds xs)[k]).2 = drawChals (L.draw k) a := by
  intro k hk
  have hk' : k < xs.length := by simp [doneOf, hxl] at hk; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [getElem_doneOf L rounds xs hxl, ← hch]
  · rw [← hch, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
      Option.getD_some, hchl k hk', Nat.zero_add]
  · rw [getElem_doneOf L rounds xs hxl]
    exact ⟨_, rfl⟩

/-- Words on a round's chunk (its message past the state) are the words at its message. -/
theorem wordsAt_of_on {S : ChainSpec Bytes} {log : Rpm.Log} {k : ℕ} {x : Bytes} {w : Option Words}
    (h : WordsOn S log k (x.drop stateBytes) w) : WordsAt S log k x w := by
  unfold WordsAt
  split
  · next h' => exact h.1 h'
  · next sh cm h' => exact h.2 sh cm h'

/-- The claims of an accepted attempt are its openings' claims, so they are extracted when those are. -/
theorem claimExtracted_of_mem {x : Attempt} {cl : Vector Bytes 3} {log : Rpm.Log}
    (hmap : x.openings.toList.map Prod.fst = cl.toList)
    (hext : ∀ i < 3, ∀ op, x.openings.toList[i]? = some op → PcsUse.ClaimExtracted LeanPcs.pcsExtractor log op.1)
    {c : Bytes} (hc : c ∈ cl.toList) : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log c := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  have hi3 : i < 3 := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  rw [← hmap, List.getElem?_map] at hi
  obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact hext i hi3 op hop

variable {m : Protocol} {layoutAt : Root → Spec.Pi1.Layout} {extract : Extractor} (pa : Parts m layoutAt extract)

/-- **On every path of `gameV` recorded, a reached outcome has a capacity-bad step or a chain lost at the start and
won at the end.** -/
theorem always_reach
    (hreduce : ∀ root iv i stream,
      (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
        Pi1.Statement.claimsWith Rpm.queryPermutation (layoutAt root) iv i.toList stream)
    (a : Root → Rpm.Comp Attempt) :
    Always (recorded (gameV m a)) fun r ↦
      Reach m extract r.1 → PcsUse.CapBad (LeanPcs.commitQueries r.2) ∨
        LostWonIn pa.spec pa.R (LeanPcs.commitQueries r.2) := by
  unfold gameV
  have hrr : Always (recorded (recorded (game m a))) fun q ↦ q.2 = q.1.2 := by
    rw [PcsUse.recorded_recorded]
    exact always_map (PcsUse.Always.mono (fun _ _ ↦ rfl) (always_true _))
  refine always_recorded_bind hrr fun q hq ↦ ?_
  rw [PcsUse.recorded_map]
  refine always_map ?_
  obtain ⟨⟨⟨setupO, x⟩, Lg⟩, Lg'⟩ := q
  simp only at hq ⊢
  subst hq
  unfold preU
  rcases setupO with _ | root
  · simp only [PcsUse.recorded_pure]
    exact always_pure fun hr ↦ by obtain ⟨_, _, h, -⟩ := hr; cases h
  simp only
  unfold Protocol.claimsWith
  refine always_recorded_bind (always_true _) fun p _ ↦ ?_
  have hfit : pa.layout.Fits (pa.prog root x.input).rounds := by rw [pa.prog_rounds]; exact pa.fits
  have hv := always_verify (pa.prog root x.input) pa.layout (layoutAt root) p.1 x.input.toList x.stream
    (pa.obs root x.input) hfit
  rw [← hreduce, PcsUse.recorded_map] at hv
  refine (PcsUse.always_of_map hv).mono fun r hr hE ↦ ?_
  obtain ⟨root', cl, hroot, hcl, hmap, hext, hsetup, hkv⟩ := hE
  simp only [Option.some.injEq] at hroot hcl hmap hext hsetup hkv
  subst hroot
  obtain ⟨t₀, xs, done, c₁, h₀, htr, hle, hz₁, hzt, hcl'⟩ := hr cl.toList (by rw [hcl]; rfl)
  by_cases hcap : PcsUse.CapBad (LeanPcs.commitQueries (Lg' ++ (p.2 ++ r.2)))
  · exact Or.inl hcap
  right
  have hT : ∀ e ∈ LeanPcs.commitQueries r.2, e ∈ LeanPcs.commitQueries (Lg' ++ (p.2 ++ r.2)) := fun e he ↦ by
    rw [PcsUse.commitQueries_append, PcsUse.commitQueries_append]
    exact List.mem_append_right _ (List.mem_append_right _ he)
  have hs : (KeccakChannel.start ((rateOf t₀.1).take stateBytes) x.stream).state.length = stateBytes :=
    length_rateOf_take _
  obtain ⟨hxl, hdone⟩ := trace_done (pa.prog root x.input) pa.layout r.2 htr hs
  rw [pa.prog_rounds] at hxl
  obtain ⟨hch, hchl⟩ := trace_chunks (pa.prog root x.input) pa.layout r.2 htr hs
  have hrest : rest (KeccakChannel.start ((rateOf t₀.1).take stateBytes) x.stream) = x.stream := by
    simp [rest, KeccakChannel.start]
  rw [hrest, pa.prog_rounds] at hch
  simp only [List.length_nil] at hch hchl hdone
  rw [pa.prog_rounds] at hdone hchl
  have hzv : (pa.prog root x.input).ZerosVanish done (scalarsAt (rest c₁) (pa.prog root x.input).tail) := by
    obtain ⟨-, -, h3⟩ := trace_zeros (pa.prog root x.input) pa.layout r.2 htr hz₁
    exact ⟨fun j hj z hz ↦ h3 j hj (Nat.zero_le _) z hz, hzt⟩
  have hdl : done.length = pa.rounds.length := by
    rw [hdone]; simp [doneOf, hxl]
  have hclaims : ∀ c ∈ ((pa.prog root x.input).out done (scalarsAt (rest c₁) (pa.prog root x.input).tail)).map
      Pi1.Statement.claimBytes, PcsUse.ClaimExtracted LeanPcs.pcsExtractor Lg' c := fun c hc ↦
    claimExtracted_of_mem hmap hext (hcl' ▸ hc)
  obtain ⟨ws, hws, hlw⟩ := pa.link root x.input x.stream Lg' done (scalarsAt (rest c₁) (pa.prog root x.input).tail)
    hdl (fun k hk ↦ by subst hdone; exact doneOf_parsed pa.layout pa.rounds xs x.stream hxl hch hchl k hk)
    (by simp only [scalarsAt, List.length_map, List.length_range]) hzv hclaims hsetup hkv
  refine ⟨ascii "leanVM-middle-v1" ++ p.1 ++ x.input.toList, xs.map fun p ↦ (p.1, p.2.1), x.input.toList, Lg',
    (LeanPcs.commitQueries Lg').length, ws, chainIn_of_trace (pa.prog root x.input) pa.layout r.2 hcap hT h₀ htr,
    by simp [Parts.spec, specOf, hxl], drop_label (by simp), by rw [PcsUse.commitQueries_append, List.take_left],
    by simp [PcsUse.commitQueries_append], fun k hk ↦ ?_, ?_⟩
  · have hk' : k < xs.length := by simpa using hk
    have := hws k (by omega)
    rw [← hch, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
      Option.getD_some] at this
    simp only [List.getElem_map]
    exact wordsAt_of_on this
  · have ho : pa.spec.opened ws (xs.map fun p ↦ (p.1, p.2.1)) = openedOf ws done := by
      rw [hdone]
      exact opened_eq pa.layout pa.rounds pa.shapes labelOf ws xs hxl
    rw [ho]
    exact hlw

/-! ## The bound -/

/-- **The rounds' break's bound**, from π1's instance: the capacity-bad steps' and the chain theorem's, on the game of
the setup, the adversary and the verifier. -/
theorem Pr_roundsBreak_le
    (hreduce : ∀ root iv i stream,
      (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
        Pi1.Statement.claimsWith Rpm.queryPermutation (layoutAt root) iv i.toList stream)
    {Qv : ℕ} (hv : VerifierCost m Qv) {L B : ℕ → ℕ} (hL : ListBound pa.spec L)
    (hB : ∀ j < pa.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ pa.R.pre s p mm ∧ pa.R.post s p mm (pa.spec.chals j a)}.ncard ≤ B j)
    (a : Root → Rpm.Comp Attempt) {Q : ℕ} (h : Budget a Q) :
    Rpm.Pr (Rpm.run (experimentO m a)) (RoundsBreak m extract) ≤
      capTerm (2 ^ 40 + Q + Qv) + chainBound L B pa.rounds.length (2 ^ 40 + Q + Qv) := by
  refine (Pr_roundsBreak_le_reach m extract a).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_reach pa hreduce a) fun _ hP hE ↦ hP hE).trans
    ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add ?_ ?_))
  · exact PcsUse.capBad_le _ (gameV_cost m hv h)
  · exact Pr_lostWon_le pa.spec pa.R _ (gameV_cost m hv h) hL hB

end Pi1.Proof.FiatShamir

end
