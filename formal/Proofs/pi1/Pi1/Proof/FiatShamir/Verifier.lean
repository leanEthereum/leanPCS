-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Link/LeanVM.Protocol.Verifier.lean` and
-- `Pi1/Sound/Link/Rounds.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Trace
public import Pi1.Proof.Parts.Deployment
public import PcsUse.Multi

/-!
# π1's verifier, accepted, traced

π1's verifier reading (`Pi1.Statement.claimsWith`) starts the channel at the seed, runs `Spec.Pi1.verify`, and
accepts when the stream is consumed and each value required zero is zero. It reads the run only through `obsOf`
(`claimsWith_eq`). Thus a chain program that is observationally equal to the verifier gives the same reading
(`claimsWith_eq_of_obsEq`). In a recorded game, the claims of an accepted run are those of the chain program's result,
and the seed's sponge run and the trace of the rounds are in the calls (`always_verify`).

`Parts` is what π1's instance of the chain provides. It is a chain program that the verifier is (the code link), a
round-by-round PIOP on its rounds, and the link from an accepted run with a failed extraction to a transcript that is
lost at the start and won at the end.
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash Pi2.Rounds PcsUse.Rate Pi2.Chain Security.Pi1
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (Always SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

section Generic

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- What the verifier accepts of an observed run: its value, when it succeeded, every value required zero is zero
and the stream is consumed. -/
def acc {α : Type} (x : Except Error α × Option (Array UInt8 × Nat × Nat × Bytes × Bool)) : Option α :=
  match x with
  | (.ok r, some (s, cur, _, _, true)) => if cur = s.size then some r else none
  | _ => none

/-- **π1's verifier reading reads the run of the verifier only through `obsOf`.** -/
theorem claimsWith_eq (layout : Spec.Pi1.Layout) (iv publicInput stream : Bytes) :
    Pi1.Statement.claimsWith π layout iv publicInput stream =
      Spec.Pi1.seedWith π iv publicInput >>= fun seed ↦
        (fun x ↦ (acc (obsOf x)).map (·.map Pi1.Statement.claimBytes)) <$>
          runC (Spec.Pi1.verify layout (Spec.Record.publicWords publicInput)) π
            (KeccakChannel.start seed stream) := by
  unfold Pi1.Statement.claimsWith
  refine bind_congr fun seed ↦ ?_
  rw [map_eq_bind_pure_comp]
  show runC _ π _ >>= _ = _
  refine bind_congr fun r ↦ ?_
  obtain ⟨_ | claims, c⟩ := r
  · rfl
  · show pure _ = pure _
    congr 1
    unfold acc obsOf
    cases hz : c.zeros.all (· == 0) <;> by_cases h : c.cursor = c.stream.size <;> simp [hz, h]

/-- **An observationally equal program gives the same reading.** -/
theorem claimsWith_eq_of_obsEq {layout : Spec.Pi1.Layout} {publicInput : Bytes}
    {q : ChannelM m (List (Spec.Pi1.Claim E))}
    (h : ObsEq (Spec.Pi1.verify layout (Spec.Record.publicWords publicInput)) q) (iv stream : Bytes) :
    Pi1.Statement.claimsWith π layout iv publicInput stream =
      Spec.Pi1.seedWith π iv publicInput >>= fun seed ↦
        (fun x ↦ (acc (obsOf x)).map (·.map Pi1.Statement.claimBytes)) <$>
          runC q π (KeccakChannel.start seed stream) := by
  rw [claimsWith_eq]
  refine bind_congr fun seed ↦ ?_
  simpa only [Functor.map_map, Function.comp_def] using
    congrArg ((fun o ↦ (acc o).map (·.map Pi1.Statement.claimBytes)) <$> ·) (h π (KeccakChannel.start seed stream))

end Generic

/-! ## The accepted run in a recorded game -/

section Verified

variable (P : ChainProg (List (Spec.Pi1.Claim E))) (L : ChainLayout)

/-- **A verified run**, in the calls `Lg`: the seed's sponge run, the rounds' trace from the channel at the seed, the
tail, every value required zero zero, and the claims those of the chain program's result. -/
def Verified (Lg : Rpm.Log) (iv publicInput stream : Bytes) (claims' : List Bytes) : Prop :=
  ∃ t₀ xs done c₁, Drawn Lg (ascii "leanVM-middle-v1" ++ iv ++ publicInput) t₀ ∧
    RoundsTrace P L Lg P.rounds [] (KeccakChannel.start ((rateOf t₀.1).take stateBytes) stream) xs done c₁ ∧
    24 * P.tail ≤ c₁.stream.size - c₁.cursor ∧ (∀ z ∈ c₁.zeros.toList, z = 0) ∧
    (∀ z ∈ P.tailZeros done (scalarsAt (rest c₁) P.tail), z = 0) ∧
    claims' = (P.out done (scalarsAt (rest c₁) P.tail)).map Pi1.Statement.claimBytes

theorem all_beq_zero {zs : Array E} (h : zs.all (· == 0) = true) : ∀ z ∈ zs.toList, z = 0 := by
  intro z hz
  have := Array.all_eq_true_iff_forall_mem.mp h z (Array.mem_toList_iff.mp hz)
  simpa using this

/-- **An accepted run is verified**: in a recorded game over the model's permutation, at a layout whose verifier is
observationally equal to the chain program `P` laid out by `L`. -/
theorem always_verify (layout : Spec.Pi1.Layout) (iv publicInput stream : Bytes)
    (hobs : ObsEq (m := Rpm.Comp) (Spec.Pi1.verify layout (Spec.Record.publicWords publicInput)) (runW P L))
    (hfit : L.Fits P.rounds) :
    Always (recorded (Pi1.Statement.claimsWith Rpm.queryPermutation layout iv publicInput stream)) fun q ↦
      ∀ cl, q.1 = some cl → Verified P L q.2 iv publicInput stream cl := by
  rw [claimsWith_eq_of_obsEq Rpm.queryPermutation hobs]
  unfold Spec.Pi1.seedWith Spec.Transcript.seedWith
  refine always_recorded_bind (always_recorded_chainStateWith _) fun q hq ↦ ?_
  obtain ⟨t₀, ht₀, he⟩ := hq
  rw [PcsUse.recorded_map]
  refine always_map (PcsUse.Always.mono (fun r hr ↦ ?_) (ok_runW P L _ rfl hfit))
  intro cl hcl
  dsimp only at hcl ⊢
  obtain ⟨⟨res, c'⟩, Lr⟩ := r
  cases res with
  | error e => simp [obsOf, acc] at hcl
  | ok red =>
    obtain ⟨xs, done, c₁, htr, hle, hc', hred⟩ := hr red rfl
    simp only [obsOf, Option.map_eq_some_iff] at hcl
    obtain ⟨red', hacc, rfl⟩ := hcl
    have hz : c'.zeros.all (· == 0) = true := by
      revert hacc; unfold acc; cases c'.zeros.all (· == 0) <;> simp
    have hred' : red' = red := by
      revert hacc; unfold acc; rw [hz]; dsimp only; split_ifs <;> simp [eq_comm]
    subst hred'
    have hz' := all_beq_zero hz
    subst hc'
    rw [zeros_foldl_pushZero] at hz'
    rw [he] at htr
    refine ⟨t₀, xs, done, c₁, Drawn.append_right (L := q.2) ht₀ Lr, ?_, hle,
      fun z h ↦ hz' z (List.mem_append_left _ h), fun z h ↦ hz' z (List.mem_append_right _ h), by rw [hred]⟩
    exact RoundsTrace.mono P L (fun e he ↦ by
      rw [PcsUse.commitQueries_append]
      exact List.mem_append_right _ he) htr

end Verified

/-! ## π1's instance of the chain -/

/-- The statement a label names: its last 32 bytes (the public input, after the name and the IV). -/
def labelOf (lab : Bytes) : Option Bytes := some (lab.drop (lab.length - 32))

/-- **Round `k`'s words under its chunk's commitment**, as leanPCS's extractor reads them from `log` (the chain's
`WordsAt`, on the chunk). -/
def WordsOn (S : ChainSpec Bytes) (log : Rpm.Log) (k : ℕ) (chunk : Bytes) (w : Option Words) : Prop :=
  (S.commit k chunk = none → w = none) ∧
    ∀ sh cm, S.commit k chunk = some (sh, cm) →
      ∃ W, LeanPcs.pcsExtractor sh cm log = some W ∧ w = some ⟨sh.n, W⟩

/-- What π1's instance of the chain provides, at the layouts `layoutAt` of `F`'s roots and the extractor `extract`. -/
structure Parts (m : Protocol) (layoutAt : Root → Spec.Pi1.Layout) (extract : Extractor) where
  /-- The rounds. -/
  rounds : List RoundSpec
  /-- Their layout in the stream. -/
  layout : ChainLayout
  /-- The chain program at the root of `F` and the public input. -/
  prog : Root → Input → ChainProg (List (Spec.Pi1.Claim E))
  prog_rounds : ∀ root i, (prog root i).rounds = rounds
  fits : layout.Fits rounds
  /-- The code link: π1's verifier is the chain program, observationally. -/
  obs : ∀ root (i : Input), ObsEq (m := Rpm.Comp)
    (Spec.Pi1.verify (layoutAt root) (Spec.Record.publicWords i.toList)) (runW (prog root i) layout)
  /-- Round `k`'s commitment's shape, if it has one. -/
  shapes : ℕ → Option Spec.LeanPcs.Shape
  /-- The round-by-round PIOP. -/
  R : RbrPiop rounds Bytes Words
  /-- The link: an accepted run whose claims and setup are extracted and whose extracted proof fails is lost at the
  start and won at the end, with the words the extractor reads under its commitments. -/
  link : ∀ (root : Root) (i : Input) (stream : Bytes) (log : Rpm.Log) (done : Done) (tl : List E),
    done.length = rounds.length →
    (∀ k (hk : k < done.length), (done[k]).1 = parseRound layout k (rounds.getD k ⟨false, 0, 0⟩)
        ((chunksFrom layout 0 rounds stream).getD k []) ∧
      ((chunksFrom layout 0 rounds stream).getD k []).length = layout.roundBytes k (rounds.getD k ⟨false, 0, 0⟩) ∧
      ∃ a, (done[k]).2 = drawChals (layout.draw k) a) →
    tl.length = (prog root i).tail →
    (prog root i).ZerosVanish done tl →
    (∀ cl ∈ ((prog root i).out done tl).map Pi1.Statement.claimBytes,
      PcsUse.ClaimExtracted LeanPcs.pcsExtractor log cl) →
    LeanPcs.pcsExtractor m.fixedShape root log = some m.fixedWords →
    ¬ Extracts m i (extract root i stream log) →
    ∃ ws : List (Option Words), (∀ k < rounds.length,
        WordsOn (specOf rounds layout shapes labelOf) log k ((chunksFrom layout 0 rounds stream).getD k [])
          (ws.getD k none)) ∧ R.LostWon i.toList (openedOf ws done)

variable {m : Protocol} {layoutAt : Root → Spec.Pi1.Layout} {extract : Extractor}

/-- The chain specification of the instance. -/
def Parts.spec (pa : Parts m layoutAt extract) : ChainSpec Bytes := specOf pa.rounds pa.layout pa.shapes labelOf

end Pi1.Proof.FiatShamir

end
