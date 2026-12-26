-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Rounds

/-!
# The rounds' break, on the game of the setup, the adversary and the verifier

The rounds' break (`RoundsBreak`, `End.lean`) is decided by the game's first part and π1's verifier (`gameV`: the
setup, the adversary, recorded, then the capped verifier), before the openings are verified: an accepted attempt on
32 bytes, its first three openings' claims and the setup's words extracted, its decoded witness not valid (`Reach`;
`Pr_roundsBreak_le_reach`). On `gameV` recorded, such an outcome has, on every path, a capacity-bad step or a chain
lost at the start and won at the end (`always_reach`), through the verifier's trace (`always_verify`), its chain
(`chainIn_of_trace`) and π1's link (`Parts.link`).
-/

@[expose] public section

open Security

namespace Pi1.Sound.Link

open Spec Spec.Pi1 Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Rate Pi1.Sound.Chain Security.Pi1
open PcsUse (Always SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

variable (deployment : Deployment)

/-- **The setup, the adversary, recorded, then π1's verifier** on public inputs of 32 bytes. -/
def gameV (adversary : Adversary) :
    Rpm.Comp (((Option Spec.LeanPcs.Commitment × Attempt) × Rpm.Log) × Option (List Bytes)) :=
  recorded (game deployment adversary) >>= fun p ↦ (fun b ↦ (p, b)) <$> preC deployment p.1

/-- **What the rounds' break decides of `gameV`'s outcome.** -/
def Reach (decode : Decode) (q : ((Option Spec.LeanPcs.Commitment × Attempt) × Rpm.Log) × Option (List Bytes)) : Prop :=
  ∃ cl, q.2 = some cl ∧ q.1.1.2.openings.map Prod.fst = cl ∧
    (∀ i < 3, ∀ op, q.1.1.2.openings[i]? = some op → PcsUse.ClaimExtracted LeanPcs.pcsExtractor q.1.2 op.1) ∧
    q.1.1.2.publicInput.length = 32 ∧
    (∀ setup, q.1.1.1 = some setup → LeanPcs.pcsExtractor (setupShape deployment.shape) setup q.1.2 =
      some (setupWords deployment.program deployment.shape)) ∧
    ¬ Spec.KeccakVm.KvHolds deployment.program q.1.1.2.publicInput
      (extractor LeanPcs.pcsExtractor decode deployment q.1.1.2.publicInput q.1.1.2.stream q.1.2)

theorem experimentO_eq (adversary : Adversary) :
    experimentO deployment (preC deployment) adversary = gameV deployment adversary >>= fun pb ↦
      (if gate pb.1.1 pb.2 then (openingsOf pb.1.1).mapM (PcsUse.verifyOpening) else pure []) >>= fun vs ↦
        post pb.1.1 pb.2 vs >>= fun c ↦ pure (⟨pb.1.1, pb.1.2, pb.2, vs, c⟩ : GOutcome) := by
  unfold experimentO PcsUse.openingExperiment gameV
  simp only [bind_assoc, bind_map_left]

/-- **The rounds' break is decided by `gameV`.** -/
theorem Pr_roundsBreak_le_reach (decode : Decode) (adversary : Adversary) :
    Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) (RoundsBreak deployment decode) ≤
      Rpm.Pr (Rpm.run (gameV deployment adversary)) (Reach deployment decode) := by
  rw [experimentO_eq]
  refine PcsUse.Pr_bind_le_prefix _ _ _ _ fun pb hpb ↦ ?_
  refine PcsUse.always_bind (Pi1.Sound.always_true _) fun vs _ ↦
    PcsUse.always_bind (Pi1.Sound.always_true _) fun c _ ↦ ?_
  intro hb
  apply hpb
  obtain ⟨hv, hlen, hob, hsn, hkv⟩ := hb
  obtain ⟨⟨a, Lg⟩, b⟩ := pb
  simp only at hv hlen hob hsn hkv ⊢
  rcases b with _ | cl
  · simp [verdict] at hv
  simp only [verdict, Bool.and_eq_true, beq_iff_eq] at hv
  refine ⟨cl, rfl, hv.1.1, fun i hi op hop ↦ ?_, hlen, fun setup hs ↦ ?_, hkv⟩
  · by_contra hno
    exact hob ⟨by simp [verdict, hv.1.1, hv.1.2, hv.2], i, hi, op, hop, hno⟩
  · by_contra hno
    exact hsn ⟨setup, hs, hno⟩

variable {deployment} (pa : Parts deployment)

theorem drop_label {iv pi : Bytes} (h : pi.length = 32) : labelOf (name ++ iv ++ pi) = some pi := by
  unfold labelOf
  rw [List.length_append, h, Nat.add_sub_cancel, List.drop_left]

/-- `doneOf`'s entries: each round's message read off its chunk, and its draw's challenges. -/
theorem getElem_doneOf (L : Layout) (rounds : List RoundSpec) (xs : List (Bytes × SpSt))
    (hl : xs.length = rounds.length) (k : ℕ) (hk : k < (doneOf L [] rounds xs).length) :
    (doneOf L [] rounds xs)[k] =
      (parseRound L k (rounds.getD k ⟨false, 0, 0⟩) ((xs.map fun p ↦ p.1.drop stateBytes).getD k []),
      drawChals (L.draw k) (xs[k]'(by simp [doneOf, hl] at hk; omega)).2.1) := by
  have hk' : k < xs.length := by simp [doneOf, hl] at hk; omega
  simp [doneOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
    List.getElem?_eq_getElem (show k < rounds.length by omega)]

/-- **A traced transcript is its chunks parsed**: round `k`'s message is its chunk parsed, the chunk of the layout's
length, its challenges a draw of the layout's. -/
theorem doneOf_parsed (L : Layout) (rounds : List RoundSpec) (xs : List (Bytes × SpSt)) (stream : Bytes)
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

/-- **On every path of `gameV` recorded, a reached outcome has a capacity-bad step or a chain lost at the start and
won at the end.** -/
theorem always_reach (adversary : Adversary) :
    Always (recorded (gameV deployment adversary)) fun r ↦
      Reach deployment pa.decode r.1 → PcsUse.CapBad (LeanPcs.commitQueries r.2) ∨
        LostWonIn pa.spec pa.R (LeanPcs.commitQueries r.2) := by
  unfold gameV
  have hrr : Always (recorded (recorded (game deployment adversary))) fun q ↦ q.2 = q.1.2 := by
    rw [PcsUse.recorded_recorded]
    exact always_map (PcsUse.Always.mono (fun _ _ ↦ rfl) (Pi1.Sound.always_true _))
  refine always_recorded_bind hrr fun q hq ↦ ?_
  rw [PcsUse.recorded_map]
  refine always_map ?_
  obtain ⟨⟨⟨setupO, a⟩, Lg⟩, Lg'⟩ := q
  simp only at hq ⊢
  subst hq
  unfold preC
  by_cases h32 : a.publicInput.length = 32
  swap
  · simp only [h32, ↓reduceIte, PcsUse.recorded_pure]
    exact always_pure fun hr ↦ by obtain ⟨cl, hcl, -⟩ := hr; cases hcl
  simp only [h32, ↓reduceIte]
  unfold preU
  rcases setupO with _ | setup
  · simp only [PcsUse.recorded_pure]
    exact always_pure fun hr ↦ by obtain ⟨cl, hcl, -⟩ := hr; cases hcl
  simp only
  set pw := publicWords a.publicInput
  have hfit : pa.layout.Fits (pa.prog pw).rounds := by rw [pa.prog_rounds]; exact pa.fits
  refine (always_verify (pa.prog pw) pa.layout deployment.shape setup deployment.programIv a.publicInput a.stream
    (pa.obs pw) hfit).mono fun r hr hE ↦ ?_
  obtain ⟨cl, hcl, hmap, hext, -, hsetup, hkv⟩ := hE
  simp only at hcl hmap hext hsetup hkv
  obtain ⟨iv, t₀, xs, done, c₁, h₀, htr, hle, hz₁, hzt, hcl'⟩ := hr cl hcl
  by_cases hcap : PcsUse.CapBad (LeanPcs.commitQueries (Lg' ++ r.2))
  · exact Or.inl hcap
  right
  have hT : ∀ e ∈ LeanPcs.commitQueries r.2, e ∈ LeanPcs.commitQueries (Lg' ++ r.2) := fun e he ↦ by
    rw [PcsUse.commitQueries_append]; exact List.mem_append_right _ he
  have hs : (KeccakChannel.start ((rateOf t₀.1).take stateBytes) a.stream).state.length = stateBytes :=
    length_rateOf_take _
  obtain ⟨hxl, hdone⟩ := trace_done (pa.prog pw) pa.layout r.2 htr hs
  rw [pa.prog_rounds] at hxl
  obtain ⟨hch, hchl⟩ := trace_chunks (pa.prog pw) pa.layout r.2 htr hs
  have hrest : rest (KeccakChannel.start ((rateOf t₀.1).take stateBytes) a.stream) = a.stream := by
    simp [rest, KeccakChannel.start]
  rw [hrest, pa.prog_rounds] at hch
  simp only [List.length_nil] at hch hchl hdone
  rw [pa.prog_rounds] at hdone hchl
  have hzv : (pa.prog pw).ZerosVanish done (scalarsAt (rest c₁) (pa.prog pw).tail) := by
    obtain ⟨-, -, h3⟩ := trace_zeros (pa.prog pw) pa.layout r.2 htr hz₁
    exact ⟨fun j hj z hz ↦ h3 j hj (Nat.zero_le _) z hz, hzt⟩
  have hdl : done.length = pa.rounds.length := by
    rw [hdone]; simp [doneOf, hxl]
  obtain ⟨ws, hws, hlw⟩ := pa.link a.publicInput a.stream setup Lg' done (scalarsAt (rest c₁) (pa.prog pw).tail)
    h32 hdl
    (fun k hk ↦ by subst hdone; exact doneOf_parsed pa.layout pa.rounds xs a.stream hxl hch hchl k hk)
    (by simp only [scalarsAt, List.length_map, List.length_range]; rfl) hzv
    (fun i hi c hc ↦ by
      rw [← hcl', ← hmap, List.getElem?_map] at hc
      obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact hext i hi op hop)
    (hsetup setup rfl) hkv
  refine ⟨name ++ iv ++ a.publicInput, xs.map fun p ↦ (p.1, p.2.1), a.publicInput, Lg',
    (LeanPcs.commitQueries Lg').length, ws, chainIn_of_trace (pa.prog pw) pa.layout r.2 hcap hT h₀ htr,
    by simp [Parts.spec, specOf, hxl], drop_label h32, by rw [PcsUse.commitQueries_append, List.take_left],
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

/-- The capacity-bad steps' bound at `Q` calls (`PcsUse.capBad_le`). -/
def capTerm (Q : ℕ) : ℚ := (Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508

theorem gameV_cost {Qv : ℕ} (hv : VerifierCost Qv) (hd : deployment.shape ∈ shapes) {adversary : Adversary}
    {Q : ℕ}
    (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    (gameV deployment adversary).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q + Qv) :=
  Pi1.Sound.cost_bind (PcsUse.queryCostAtMost_recorded (game_cost deployment h)) fun p ↦
    Pi1.Sound.cost_map _ (preC_cost deployment hv hd p.1)

/-- **The rounds' break's bound** at a deployment, from π1's instance: the capacity-bad steps' and the chain
theorem's, on the game of the setup, the adversary and the verifier. -/
theorem Pr_roundsBreak_le {Qv : ℕ} (hv : VerifierCost Qv) (hd : deployment.shape ∈ shapes) {L B : ℕ → ℕ}
    (hL : ListBound pa.spec L) {Lc nmax : ℕ} (hsb : ShapesBound pa.spec Lc nmax)
    (hB : ∀ j < pa.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ pa.R.pre s p mm ∧ pa.R.post s p mm (pa.spec.chals j a)}.ncard ≤ B j)
    (adversary : Adversary) {Q : ℕ} (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) (RoundsBreak deployment pa.decode) ≤
      capTerm (2 ^ 40 + Q + Qv) + (chainBound L B pa.rounds.length (2 ^ 40 + Q + Qv) +
        oodChainBound pa.spec.shapes.length pa.rounds.length Lc nmax (2 ^ 40 + Q + Qv)) := by
  refine (Pr_roundsBreak_le_reach deployment pa.decode adversary).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_reach pa adversary) fun _ hP hE ↦ hP hE).trans
    ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add ?_ ?_))
  · exact PcsUse.capBad_le _ (gameV_cost hv hd h)
  · exact Pr_lostWon_le pa.spec pa.R _ (gameV_cost hv hd h) hL hsb hB

/-- **The rounds' bound** (`RoundsBound`) from π1's instance at each deployment in scope, every instance decoding
alike, its two terms within `err`. -/
theorem roundsBound_of {Qv : ℕ} (hv : VerifierCost Qv) (decode : Decode)
    (pa : ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid → Parts deployment)
    (hdec : ∀ deployment hd hval, (pa deployment hd hval).decode = decode) (L B : Spec.Pi1.Shape → ℕ → ℕ)
    (hL : ∀ deployment hd hval, ListBound (pa deployment hd hval).spec (L deployment.shape)) (Lc nmax : ℕ)
    (hsb : ∀ deployment hd hval, ShapesBound (pa deployment hd hval).spec Lc nmax) (ns : Spec.Pi1.Shape → ℕ)
    (hns : ∀ deployment hd hval, (pa deployment hd hval).spec.shapes.length ≤ ns deployment.shape)
    (hB : ∀ deployment hd hval, ∀ j < (pa deployment hd hval).rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ (pa deployment hd hval).R.pre s p mm ∧
        (pa deployment hd hval).R.post s p mm ((pa deployment hd hval).spec.chals j a)}.ncard ≤ B deployment.shape j)
    (n : Spec.Pi1.Shape → ℕ)
    (hn : ∀ deployment hd hval, (pa deployment hd hval).rounds.length = n deployment.shape)
    {err : ℕ → ℚ}
    (herr : ∀ shape ∈ shapes, ∀ Q, capTerm (2 ^ 40 + Q + Qv) + (chainBound (L shape) (B shape) (n shape)
      (2 ^ 40 + Q + Qv) + oodChainBound (ns shape) (n shape) Lc nmax (2 ^ 40 + Q + Qv)) ≤ err Q) :
    RoundsBound decode err := by
  intro deployment hd hval adversary Q h
  have := Pr_roundsBreak_le (pa deployment hd hval) hv hd (hL deployment hd hval) (hsb deployment hd hval)
    (hB deployment hd hval) adversary h
  rw [hdec, hn] at this
  refine this.trans (le_trans ?_ (herr _ hd Q))
  gcongr
  exact oodChainBound_mono (hns deployment hd hval) le_rfl le_rfl le_rfl _

end Pi1.Sound.Link

end
