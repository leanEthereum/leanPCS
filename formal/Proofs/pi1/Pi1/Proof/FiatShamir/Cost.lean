-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Link/Cost.lean` of
-- `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Verifier
public import Pi1.Proof.FiatShamir.Game
public import Pi2.Sound.Openings

/-!
# The verifier's calls

Over the model's permutation, a laid-out chain program makes one chain hash for each round, of the state and the bytes
of the round (`calls_runW`, `roundsCost`, one call for each block of 136 bytes). Its reads and checks make no call
(`Free0`). An observationally equal program makes the same calls (`calls_of_obsEq`). π1's verifier adds the hash of its
IV and the hash of the seed (`verifierCost_of`).
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash Pi2.Rounds Security.Pi1
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (Always always_bind always_pure always_map)
open Pi2.Sound (Calls calls_map_iff calls_bind chainStateWith_calls always_chainStateWith_length)

/-! ## Reads and checks make no call -/

/-- **A channel program that makes no call**, from every channel. -/
def Free0 {α : Type} (p : ChannelM Rpm.Comp α) : Prop := ∀ c, Calls (runC p Rpm.queryPermutation c) 0

theorem free0_pure {α : Type} (a : α) : Free0 (pure a : ChannelM Rpm.Comp α) := fun _ ↦ trivial

theorem free0_bind {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → ChannelM Rpm.Comp β} (hp : Free0 p)
    (hf : ∀ a, Free0 (f a)) : Free0 (p >>= f) := fun c ↦ by
  rw [runC_bind]
  refine calls_bind (b := 0) (hp c) fun r ↦ ?_
  rcases r with ⟨_ | a, c'⟩
  · exact trivial
  · exact hf a c'

theorem free0_map {α β : Type} (f : α → β) {p : ChannelM Rpm.Comp α} (hp : Free0 p) : Free0 (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact free0_bind hp fun _ ↦ free0_pure _

theorem free0_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) : Free0 (ChannelM.read f) :=
  fun c ↦ by rw [runC_read]; exact trivial

theorem free0_mapM {α β : Type} (f : α → ChannelM Rpm.Comp β) (hf : ∀ a, Free0 (f a)) :
    ∀ l : List α, Free0 (l.mapM f)
  | [] => free0_pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact free0_bind (hf x) fun _ ↦ free0_bind (free0_mapM f hf xs) fun _ ↦ free0_pure _

theorem free0_nextScalars (n : ℕ) : Free0 (nextScalars (S := E) (M := ChannelM Rpm.Comp) n) :=
  free0_mapM _ (fun _ ↦ free0_read _) _

theorem free0_readRound (L : ChainLayout) (j : ℕ) (s : RoundSpec) : Free0 (readRound (m := Rpm.Comp) L j s) := by
  unfold readRound
  refine free0_bind (free0_mapM _ (fun _ ↦ free0_read _) _) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ ?_
  dsimp only
  split <;> first
    | exact free0_bind (free0_map _ (free0_read _)) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ free0_pure _
    | exact free0_bind (free0_pure _) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ free0_pure _

theorem free0_requireZeros (zs : List E) : Free0 (requireZeros (m := Rpm.Comp) zs) :=
  fun c ↦ by rw [runC_requireZeros]; exact trivial

theorem calls_draw (d : Draw) (c : KeccakChannel) :
    Calls (runC (d.run (m := Rpm.Comp)) Rpm.queryPermutation c) (LeanPcs.Sound.Calls.blocks c.absorbing.length) := by
  cases d with
  | plain => rw [runC_drawPlain]; exact (calls_map_iff _ _ _).mpr (chainStateWith_calls _)
  | wide n => rw [runC_drawWide]; exact (calls_map_iff _ _ _).mpr (Pi2.Sound.chainRateWith_calls _)

/-- **What a successful run did**, without its calls. -/
theorem always_of_ok {α : Type} {p : ChannelM Rpm.Comp α} {c : KeccakChannel}
    {Post : α → KeccakChannel → Rpm.Log → Prop} (h : Ok p c Post) :
    Always (runC p Rpm.queryPermutation c) fun r ↦ ∀ a, r.1 = .ok a → ∃ L, Post a r.2 L := by
  rw [← PcsUse.fst_recorded (runC p Rpm.queryPermutation c)]
  exact always_map (PcsUse.Always.mono (fun q hq a ha ↦ ⟨q.2, hq a ha⟩) h)

/-! ## The rounds -/

/-- **The rounds' calls**: one chain hash a round, of the state and the round's bytes. -/
def roundsCost (L : ChainLayout) : ℕ → List RoundSpec → ℕ
  | _, [] => 0
  | j, s :: rs => LeanPcs.Sound.Calls.blocks (stateBytes + L.roundBytes j s) + roundsCost L (j + 1) rs

theorem calls_runRoundsW {α : Type} (P : ChainProg α) (L : ChainLayout) :
    ∀ (rs : List RoundSpec) (done : Done) (c : KeccakChannel), c.absorbed = c.cursor →
      c.state.length = stateBytes →
      (∀ k (h : k < rs.length), L.ints (done.length + k) + L.pre (done.length + k) ≤ rs[k].nv) →
      Calls (runC (runRoundsW (m := Rpm.Comp) P L rs done) Rpm.queryPermutation c) (roundsCost L done.length rs)
  | [], _, _, _, _, _ => trivial
  | s :: rs, done, c, ha, hs, hfit => by
    unfold runRoundsW
    rw [runC_bind, ← Nat.zero_add (roundsCost L _ _)]
    refine PcsUse.Chain.cost_bind_always (free0_readRound L done.length s c)
      (always_of_ok (ok_readRound L done.length s (hfit 0 (by simp)) c)) fun r hr ↦ ?_
    obtain ⟨_ | msg, c₁⟩ := r
    · exact trivial
    obtain ⟨_, hle, -, rfl⟩ := hr msg rfl
    show Calls (runC (requireZeros _ >>= _) _ _) _
    rw [runC_bind, runC_requireZeros, pure_bind]
    show Calls (runC (_ >>= _) _ _) _
    rw [runC_bind, roundsCost]
    refine PcsUse.Chain.cost_bind_always (cost_mono (calls_draw _ _) (le_of_eq ?_)) (always_of_ok (ok_draw _ _))
      fun r hr ↦ ?_
    · rw [absorbing_advance _ _ _ ha, List.length_append, hs, bytesAt_eq, List.length_take, length_rest]
      congr 2
      omega
    obtain ⟨_ | chs, c₃⟩ := r
    · exact trivial
    obtain ⟨_, t, -, -, rfl⟩ := hr chs rfl
    have e : (done ++ [(msg, chs)]).length = done.length + 1 := by simp
    rw [← e]
    exact calls_runRoundsW P L rs _ _ (by simp [afterDraw])
      (length_rateOf_take _) fun k hk ↦ by
        have h1 := hfit (k + 1) (by simp; omega)
        have e : ∀ x : UMsg × List E, (done ++ [x]).length + k = done.length + (k + 1) := fun x ↦ by
          simp only [List.length_append, List.length_singleton]; omega
        rw [e]
        exact h1

/-- A chain program makes at most `roundsCost` calls. -/
theorem calls_runW {α : Type} (P : ChainProg α) (L : ChainLayout) (c : KeccakChannel) (ha : c.absorbed = c.cursor)
    (hs : c.state.length = stateBytes) (hfit : L.Fits P.rounds) :
    Calls (runC (runW (m := Rpm.Comp) P L) Rpm.queryPermutation c) (roundsCost L 0 P.rounds) := by
  unfold runW
  rw [runC_bind, ← Nat.add_zero (roundsCost L 0 P.rounds)]
  refine calls_bind (calls_runRoundsW P L P.rounds [] c ha hs fun k hk ↦ by simpa using (hfit k hk).1) fun r ↦ ?_
  obtain ⟨_ | done, c₁⟩ := r
  · exact trivial
  · exact free0_bind (free0_nextScalars _) (fun _ ↦ free0_bind (free0_requireZeros _) fun _ ↦ free0_pure _) c₁

/-- **An observationally equal program makes the same calls.** -/
theorem calls_of_obsEq {α : Type} {p q : ChannelM Rpm.Comp α} (h : ObsEq p q) (c : KeccakChannel) {n : ℕ}
    (hq : Calls (runC q Rpm.queryPermutation c) n) : Calls (runC p Rpm.queryPermutation c) n := by
  rw [← calls_map_iff obsOf, h Rpm.queryPermutation c, calls_map_iff]
  exact hq

/-! ## π1's verifier -/

/-- **π1's verifier's calls**: the hash of its IV, the hash of the seed (one block of the name, a 40-byte IV and a
32-byte input), and the rounds' calls of the chain program that the verifier is. -/
theorem verifierCost_of {m : Protocol} {layoutAt : Root → Spec.Pi1.Layout} {extract : Extractor}
    (hreduce : ∀ root iv i stream,
      (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
        Pi1.Statement.claimsWith Rpm.queryPermutation (layoutAt root) iv i.toList stream)
    (pa : Parts m layoutAt extract) {ivInput : Root → Bytes}
    (hiv : ∀ root, m.ivWith Rpm.queryPermutation m.programIv m.capacity root =
      Spec.Chain.chainStateWith Rpm.queryPermutation (ivInput root)) {ivBlocks : ℕ}
    (hivLen : ∀ root, (ivInput root).length + 1 ≤ 136 * ivBlocks) :
    VerifierCost m (ivBlocks + 1 + roundsCost pa.layout 0 pa.rounds) := by
  intro root i stream
  unfold Protocol.claimsWith
  rw [hiv, Nat.add_assoc]
  refine PcsUse.Chain.cost_bind_always (cost_mono (chainStateWith_calls _) ?_) (always_chainStateWith_length _)
    fun iv hivl ↦ ?_
  · have := hivLen root
    unfold LeanPcs.Sound.Calls.blocks
    omega
  refine (calls_map_iff (·.map Vector.toList) _ _).mp ?_
  rw [hreduce, claimsWith_eq_of_obsEq Rpm.queryPermutation (pa.obs root i)]
  unfold Spec.Pi1.seedWith Spec.Transcript.seedWith
  refine PcsUse.Chain.cost_bind_always (cost_mono (chainStateWith_calls _) ?_) (always_chainStateWith_length _)
    fun st hst ↦ ?_
  · have hname : (ascii "leanVM-middle-v1").length = 16 := by decide
    simp only [List.length_append, hname, hivl, Vector.length_toList]
    decide
  have h := calls_runW (pa.prog root i) pa.layout (KeccakChannel.start st stream) rfl hst
    (by rw [pa.prog_rounds]; exact pa.fits)
  rw [pa.prog_rounds] at h
  exact (calls_map_iff _ _ _).mpr h

end Pi1.Proof.FiatShamir

end
