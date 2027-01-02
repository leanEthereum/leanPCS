module

public import Pi1.Proof.HonestStream

/-!
# The verifier reads the honest stream

π1's verifier as a chain program (`Knowledge.prog`) reads on a stream written round by round (`writeRound`,
`writeRounds`) the writer's messages and challenges, then the stacks' values. If the last check holds on that
transcript, it returns the transcript's claims at the end of the stream with no nonzero value
(**`runW_written`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open Pi1.Proof.Knowledge
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.Scalar (nextScalars)

variable (π : KeccakState → Id KeccakState)

/-- π1's rounds start with round `0` and round `1`. -/
theorem roundsOf_cons (L : Layout) : roundsOf L = roundAt L 0 :: roundAt L 1 ::
    (List.range (7 + L.rows + L.packs.tables.length + L.slots)).map fun j ↦ roundAt L (j + 2) := by
  rw [roundsOf, show 9 + L.rows + L.packs.tables.length + L.slots =
      7 + L.rows + L.packs.tables.length + L.slots + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

/-- **The verifier reads the written stream.** Round `0` with a root and the ports' values, round `1` with a root,
then the tail's rounds with messages of the rounds' lengths, then the stacks' values. If the last check holds, the
chain program returns the transcript's claims, at the end of the stream with the one zero of its check. -/
theorem runW_written {s : Setup} (pw : List E) {seed root₁ root₂ : Bytes} (h₁ : root₁.length = 40)
    (h₂ : root₂.length = 40) {ports : List E} (hp : ports.length = s.layout.bytecode.vars + 1) (msg : Done → List E)
    (hmsg : ∀ i < 7 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots, ∀ d : Done, d.length = 2 + i →
      DrawsFit chainLayout d → (msg d).length = (roundAt s.layout (i + 2)).nv)
    {values : List E} (hv : values.length = 3) :
    let w₀ := Id.run (writeRound π root₁ ports (.wide 5) (KeccakChannel.start seed []))
    let w₁ := Id.run (writeRound π root₂ [] (.wide 2) w₀.2)
    let w := Id.run (writeRounds π chainLayout msg (7 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots)
      [((some (rootHalves root₁), ports), w₀.1), ((some (rootHalves root₂), []), w₁.1)] w₁.2)
    let c := writeBytes w.2 (scalarsBytes values)
    check s pw w.1 values = true →
    runC (runW (prog s pw) chainLayout) π (KeccakChannel.start seed c.stream.toList) =
      pure (.ok (Knowledge.claimsOf s pw w.1 values), readerAt c c.stream.toList #[0]) := by
  intro w₀ w₁ w c hcheck
  set L := s.layout
  set rest := (List.range (7 + L.rows + L.packs.tables.length + L.slots)).map fun j ↦ roundAt L (j + 2)
  set sv := scalarsBytes values
  have hrest : rest.length = 7 + L.rows + L.packs.tables.length + L.slots := by simp [rest]
  set c₀ := KeccakChannel.start seed []
  have hc₀ : Written c₀ := rfl
  have hc₁ : Written w₀.2 := written_writeRound π _ _ _ hc₀
  have hc₂ : Written w₁.2 := written_writeRound π _ _ _ hc₁
  have hc₃ : Written w.2 := written_writeRounds π _ _ _ _ _ hc₂
  obtain ⟨b, hb⟩ := stream_writeRounds π chainLayout msg (7 + L.rows + L.packs.tables.length + L.slots)
    [((some (rootHalves root₁), ports), w₀.1), ((some (rootHalves root₂), []), w₁.1)] w₁.2
  have hs₁ : w₁.2.stream.toList = w₀.2.stream.toList ++ root₂ := by
    rw [show w₁.2.stream.toList = _ from stream_writeRound π root₂ [] (.wide 2) w₀.2]
    simp
  have hm₀ : readMsg (roundAt L 0) root₁ ports = (some (rootHalves root₁), ports) := by simp [readMsg, roundAt]
  have hm₁ : readMsg (roundAt L 1) root₂ [] = (some (rootHalves root₂), []) := by simp [readMsg, roundAt]
  have hr₀ : runC (runRoundsW (prog s pw) chainLayout (roundAt L 0 :: roundAt L 1 :: rest) []) π
      (readerAt c₀ (w₀.2.stream.toList ++ (root₂ ++ (b ++ sv))) #[]) =
      runC (runRoundsW (prog s pw) chainLayout (roundAt L 1 :: rest) [((some (rootHalves root₁), ports), w₀.1)]) π
        (readerAt w₀.2 (w₀.2.stream.toList ++ (root₂ ++ (b ++ sv))) #[]) := by
    have h := runRoundsW_cons_written π (prog s pw) chainLayout (roundAt L 0) (roundAt L 1 :: rest) [] ⟨rfl, rfl⟩
      root₁ ports (by simp [roundAt, h₁]) (by simp [roundAt, hp]) rfl hc₀ (root₂ ++ (b ++ sv)) #[]
    rw [hm₀] at h
    exact h
  have hr₁ : runC (runRoundsW (prog s pw) chainLayout (roundAt L 1 :: rest) [((some (rootHalves root₁), ports), w₀.1)])
      π (readerAt w₀.2 (w₀.2.stream.toList ++ (root₂ ++ (b ++ sv))) #[]) =
      runC (runRoundsW (prog s pw) chainLayout rest
        [((some (rootHalves root₁), ports), w₀.1), ((some (rootHalves root₂), []), w₁.1)]) π
        (readerAt w₁.2 (w₁.2.stream.toList ++ (b ++ sv)) #[]) := by
    have h := runRoundsW_cons_written π (prog s pw) chainLayout (roundAt L 1) rest
      [((some (rootHalves root₁), ports), w₀.1)] ⟨rfl, rfl⟩ root₂ [] (by simp [roundAt, h₂]) (by simp [roundAt]) rfl
      hc₁ (b ++ sv) #[]
    rw [hm₁] at h
    rw [← List.append_assoc, ← hs₁]
    exact h
  have hfit : DrawsFit chainLayout
      [((some (rootHalves root₁), ports), w₀.1), ((some (rootHalves root₂), []), w₁.1)] := by
    intro k hk
    rcases k with _ | _ | k
    · exact length_drawWith π (.wide 5) _
    · exact length_drawWith π (.wide 2) _
    · simp at hk
  have hrs : runC (runRoundsW (prog s pw) chainLayout rest
      [((some (rootHalves root₁), ports), w₀.1), ((some (rootHalves root₂), []), w₁.1)]) π
      (readerAt w₁.2 (w₁.2.stream.toList ++ (b ++ sv)) #[]) =
      pure (.ok w.1, readerAt w.2 (w.2.stream.toList ++ sv) #[]) := by
    have h := runRoundsW_writeRounds π (prog s pw) chainLayout msg (fun _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ rfl) rest _ w₁.2
      hc₂ hfit (by
        simp only [rest, List.mem_map, List.mem_range]
        rintro _ ⟨j, -, rfl⟩
        unfold roundAt
        split_ifs <;> first | rfl | omega) (fun i hi d hd hdf ↦ by
        rw [hmsg i (by omega) d (by simpa using hd) hdf]
        simp [rest]) sv #[]
    rw [hrest] at h
    rw [← List.append_assoc, ← hb]
    exact h
  have hscalars : runC (nextScalars (S := E) (M := ChannelM Id) 3) π (readerAt w.2 (w.2.stream.toList ++ sv) #[]) =
      pure (.ok values, readerAt c c.stream.toList #[]) := by
    have h := runC_nextScalars_readerAt π values w.2 hc₃ [] #[]
    rw [hv, List.append_nil, List.append_nil] at h
    exact h
  have hstart : KeccakChannel.start seed c.stream.toList =
      readerAt c₀ (w₀.2.stream.toList ++ (root₂ ++ (b ++ sv))) #[] := by
    rw [show c.stream.toList = w.2.stream.toList ++ sv from stream_writeBytes _ _, hb, hs₁]
    simp only [List.append_assoc]
    rfl
  have hzeros : (prog s pw).tailZeros w.1 values = [0] := by simp [prog, hcheck]
  unfold runW
  rw [runC_bind, hstart, show (prog s pw).rounds = roundsOf L from rfl, roundsOf_cons, hr₀, hr₁, hrs]
  simp only [pure_bind]
  rw [runC_bind, show (prog s pw).tail = 3 from rfl, hscalars]
  simp only [pure_bind]
  rw [runC_bind, hzeros, runC_requireZeros]
  rfl

end Pi1.Proof.Honest

end
