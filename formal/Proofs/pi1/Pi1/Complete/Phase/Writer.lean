-- New here: the calls of π1's honest prover's writer over the random permutation.
module

public import Pi1.Complete.Sync
public import Pi1.Sound.Link.Cost

/-!
# The writer's calls

A writer program over the random permutation (`WriterM Rpm.Comp`) calls the permutation only at its challenges, one
Keccak-256 of the state and of the bytes written since the last challenge (`pending`). **`WCost p S W C`**: from every
channel whose state is a digest and with at most `u` bytes pending, `p` draws at most `S` challenges, writes at most
`W` bytes and makes at most `C` other calls, so its calls are at most `S · blocks(32 + u + W) + C`; it leaves a digest
as the state and at most `u + W` bytes pending. It composes (`wcost_bind`), and holds of the writer's operations
(`wcost_send`, `wcost_sampleW`, …) and of their loops.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1
open PcsUse (Always always_bind always_pure always_map)
open Pi1.Sound.Link (Calls calls_mono calls_bind calls_bind_always keccak256With_calls keccak256RateWith_calls
  length_keccak256With length_rateBytes)

/-- A Keccak-256's calls on `len` bytes. -/
abbrev blocks (len : Nat) : Nat := LeanPcs.VCalls.blocks len

theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b := by
  unfold blocks LeanPcs.VCalls.blocks
  exact Nat.add_le_add_right (Nat.div_le_div_right h) 1

/-- **The bytes written and not yet absorbed.** -/
def pending (c : KeccakChannel) : Nat := c.cursor - c.absorbed

/-- **A writer program's calls**: at most `S` challenges, `W` bytes written, `C` other calls. -/
def WCost {α : Type} (p : WriterM Rpm.Comp α) (S W C : Nat) : Prop :=
  ∀ (c : KeccakChannel) (u : Nat), c.state.length = 32 → pending c ≤ u →
    Calls (p.run c) (S * blocks (32 + u + W) + C) ∧
      Always (p.run c) fun r ↦ r.2.state.length = 32 ∧ pending r.2 ≤ u + W

theorem WCost.mono {α : Type} {p : WriterM Rpm.Comp α} {S W C S' W' C' : Nat} (h : WCost p S W C) (hS : S ≤ S')
    (hW : W ≤ W') (hC : C ≤ C') : WCost p S' W' C' := by
  intro c u hs hu
  obtain ⟨h1, h2⟩ := h c u hs hu
  refine ⟨calls_mono h1 ?_, PcsUse.Always.mono (fun r hr ↦ ⟨hr.1, by omega⟩) h2⟩
  have hb := blocks_mono (show 32 + u + W ≤ 32 + u + W' by omega)
  have := Nat.mul_le_mul hS hb
  omega

theorem wcost_pure {α : Type} (a : α) : WCost (pure a : WriterM Rpm.Comp α) 0 0 0 := fun c u hs hu ↦
  ⟨trivial, ⟨hs, by omega⟩⟩

theorem wcost_bind {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {S1 W1 C1 S2 W2 C2 : Nat}
    (hp : WCost p S1 W1 C1) (hf : ∀ a, WCost (f a) S2 W2 C2) : WCost (p >>= f) (S1 + S2) (W1 + W2) (C1 + C2) := by
  intro c u hs hu
  obtain ⟨h1, h2⟩ := hp c u hs hu
  rw [StateT.run_bind]
  refine ⟨?_, always_bind h2 fun r hr ↦ ?_⟩
  · have e : (S1 + S2) * blocks (32 + u + (W1 + W2)) + (C1 + C2) ≥
        (S1 * blocks (32 + u + W1) + C1) + (S2 * blocks (32 + (u + W1) + W2) + C2) := by
      have b1 := blocks_mono (show 32 + u + W1 ≤ 32 + u + (W1 + W2) by omega)
      have b2 : blocks (32 + (u + W1) + W2) = blocks (32 + u + (W1 + W2)) := by congr 1; omega
      rw [b2, Nat.add_mul]
      have := Nat.mul_le_mul_left S1 b1
      omega
    exact calls_mono (calls_bind_always h1 h2 fun r hr ↦ ((hf r.1) r.2 (u + W1) hr.1 hr.2).1) e
  · exact PcsUse.Always.mono (fun r' hr' ↦ ⟨hr'.1, by omega⟩) ((hf r.1) r.2 (u + W1) hr.1 hr.2).2

theorem wcost_bind' {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {S1 W1 C1 S2 W2 C2 S W C : Nat}
    (hp : WCost p S1 W1 C1) (hf : ∀ a, WCost (f a) S2 W2 C2) (hS : S1 + S2 ≤ S) (hW : W1 + W2 ≤ W) (hC : C1 + C2 ≤ C) :
    WCost (p >>= f) S W C :=
  (wcost_bind hp hf).mono hS hW hC

theorem always_and {α : Type} {P Q : α → Prop} : ∀ {c : Rpm.Comp α}, Always c P → Always c Q →
    Always c fun a ↦ P a ∧ Q a
  | .pure _, hp, hq => ⟨hp, hq⟩
  | .query _ k, hp, hq => fun r ↦ always_and (c := k r) (hp r) (hq r)

/-- A bind whose continuation's costs hold on the values the first part can take. -/
theorem wcost_bind_always {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {Q : α → Prop}
    {S1 W1 C1 S2 W2 C2 S W C : Nat} (hp : WCost p S1 W1 C1) (ha : ∀ c, Always (p.run c) fun r ↦ Q r.1)
    (hf : ∀ a, Q a → WCost (f a) S2 W2 C2) (hS : S1 + S2 ≤ S) (hW : W1 + W2 ≤ W) (hC : C1 + C2 ≤ C) :
    WCost (p >>= f) S W C := by
  refine WCost.mono ?_ hS hW hC
  intro c u hs hu
  obtain ⟨h1, h2⟩ := hp c u hs hu
  have h12 := always_and h2 (ha c)
  rw [StateT.run_bind]
  refine ⟨?_, always_bind h12 fun r hr ↦ ?_⟩
  · have e : (S1 + S2) * blocks (32 + u + (W1 + W2)) + (C1 + C2) ≥
        (S1 * blocks (32 + u + W1) + C1) + (S2 * blocks (32 + (u + W1) + W2) + C2) := by
      have b1 := blocks_mono (show 32 + u + W1 ≤ 32 + u + (W1 + W2) by omega)
      have b2 : blocks (32 + (u + W1) + W2) = blocks (32 + u + (W1 + W2)) := by congr 1; omega
      rw [b2, Nat.add_mul]
      have := Nat.mul_le_mul_left S1 b1
      omega
    exact calls_mono (calls_bind_always h1 h12 fun r hr ↦ ((hf r.1 hr.2) r.2 (u + W1) hr.1.1 hr.1.2).1) e
  · exact PcsUse.Always.mono (fun r' hr' ↦ ⟨hr'.1, by omega⟩) ((hf r.1 hr.2) r.2 (u + W1) hr.1.1 hr.1.2).2

theorem wcost_map {α β : Type} (g : α → β) {p : WriterM Rpm.Comp α} {S W C : Nat} (hp : WCost p S W C) :
    WCost (g <$> p) S W C := by
  have h := wcost_bind hp fun a ↦ wcost_pure (g a)
  simp only [Nat.add_zero] at h
  rw [map_eq_bind_pure_comp]
  exact h

theorem wcost_ite {α : Type} (P : Prop) [Decidable P] {p q : WriterM Rpm.Comp α} {S W C : Nat} (hp : WCost p S W C)
    (hq : WCost q S W C) : WCost (if P then p else q) S W C := by
  split
  · exact hp
  · exact hq

/-! ## The operations -/

theorem pending_write (c : KeccakChannel) (b : Bytes) : pending (c.write b) ≤ pending c + b.length := by
  unfold pending KeccakChannel.write
  dsimp only
  omega

theorem wcost_writeBytes (b : Bytes) {W : Nat} (h : b.length ≤ W) :
    WCost (writeBytes b : WriterM Rpm.Comp Unit) 0 W 0 := fun c u hs hu ↦ by
  rw [writeBytes_run]
  refine ⟨trivial, hs, ?_⟩
  have := pending_write c b
  show pending (c.write b) ≤ u + W
  omega

theorem wcost_send (x : E) : WCost (send x : WriterM Rpm.Comp Unit) 0 24 0 :=
  wcost_writeBytes _ (le_of_eq (length_scalarBytes x))

theorem wcost_sendRoot (root : Bytes) {W : Nat} (h : root.length ≤ W) :
    WCost (sendRoot root : WriterM Rpm.Comp Unit) 0 W 0 :=
  wcost_writeBytes _ h

theorem wcost_sendInteger (value bytes : Nat) : WCost (sendInteger value bytes : WriterM Rpm.Comp Unit) 0 bytes 0 :=
  wcost_writeBytes _ (le_of_eq (length_integerBytes value bytes))

theorem wcost_sendAll : ∀ (xs : List E), WCost (sendAll xs : WriterM Rpm.Comp Unit) 0 (24 * xs.length) 0
  | [] => wcost_pure ()
  | x :: xs => by
    unfold sendAll
    show WCost (send x >>= fun _ ↦ xs.forM send) _ _ _
    have h := wcost_bind (wcost_send x) fun _ ↦ wcost_sendAll xs
    refine h.mono (le_refl _) ?_ (le_refl _)
    simp only [List.length_cons]
    omega

theorem length_absorbing (c : KeccakChannel) : c.absorbing.length ≤ c.state.length + pending c := by
  unfold KeccakChannel.absorbing pending
  simp only [List.length_append, Array.length_toList, Array.size_extract]
  omega

theorem wcost_sampleW : WCost (sampleW Rpm.queryPermutation) 1 0 0 := fun c u hs hu ↦ by
  rw [sampleW_run, sampleWith_eq]
  refine ⟨?_, always_map (PcsUse.Always.mono (fun st hst ↦ ⟨hst, by simp [pending]⟩) (length_keccak256With _))⟩
  rw [Pi1.Sound.Link.calls_map_iff]
  refine calls_mono (keccak256With_calls _) ?_
  have := blocks_mono (show c.absorbing.length ≤ 32 + u + 0 by have := length_absorbing c; omega)
  simpa using this

theorem length_rate_take (d : Bytes) :
    Always (keccak256RateWith Rpm.queryPermutation d) fun out ↦ (out.take 32).length = 32 := by
  unfold keccak256RateWith
  exact always_map (PcsUse.Always.mono (fun s _ ↦ by simp) (Pi1.Sound.always_true _))

theorem wcost_sampleWideW (count : Nat) : WCost (sampleWideW Rpm.queryPermutation count) 1 0 0 := fun c u hs hu ↦ by
  rw [sampleWideW_run, sampleWideWith_eq]
  refine ⟨?_, always_map (PcsUse.Always.mono (fun out hout ↦ ⟨hout, by simp [pending]⟩) (length_rate_take _))⟩
  rw [Pi1.Sound.Link.calls_map_iff]
  refine calls_mono (keccak256RateWith_calls _) ?_
  have := blocks_mono (show c.absorbing.length ≤ 32 + u + 0 by have := length_absorbing c; omega)
  simpa using this

theorem wcost_sampleNarrowW : WCost (sampleNarrowW Rpm.queryPermutation) 1 0 0 := by
  unfold sampleNarrowW
  exact wcost_map _ wcost_sampleW

/-- A computation lifted into the writer: its calls, the channel unchanged. -/
theorem wcost_lift {α : Type} {x : Rpm.Comp α} {C : Nat} (h : Calls x C) :
    WCost (StateT.lift x : WriterM Rpm.Comp α) 0 0 C := fun c u hs hu ↦ by
  rw [StateT.run_lift]
  refine ⟨?_, always_bind (Pi1.Sound.always_true x) fun _ _ ↦ ⟨hs, by omega⟩⟩
  exact calls_mono (calls_bind (f := fun a ↦ (pure (a, c) : Rpm.Comp (α × KeccakChannel))) (b := 0) h
    fun _ ↦ trivial) (by simp)

theorem wcost_get : WCost (get : WriterM Rpm.Comp KeccakChannel) 0 0 0 := fun c u hs hu ↦ ⟨trivial, ⟨hs, by omega⟩⟩

/-! ## Loops -/

/-- `forM` of a list, each step within the same costs. -/
theorem wcost_forM {α : Type} (f : α → WriterM Rpm.Comp PUnit) {S W C : Nat} (hf : ∀ a, WCost (f a) S W C) :
    ∀ l : List α, WCost (l.forM f) (l.length * S) (l.length * W) (l.length * C)
  | [] => by simpa using wcost_pure ()
  | a :: l => by
    show WCost (f a >>= fun _ ↦ l.forM f) _ _ _
    refine (wcost_bind (hf a) fun _ ↦ wcost_forM f hf l).mono ?_ ?_ ?_ <;>
      simp only [List.length_cons, Nat.succ_mul] <;> omega

/-- `forIn` of a list, each step within the same costs. -/
theorem wcost_forIn {α β : Type} (f : α → β → WriterM Rpm.Comp (ForInStep β)) {S W C : Nat}
    (hf : ∀ a b, WCost (f a b) S W C) :
    ∀ (l : List α) (b : β), WCost (forIn l b f) (l.length * S) (l.length * W) (l.length * C)
  | [], b => by simpa using wcost_pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    have hk : ∀ r : ForInStep β, WCost (match r with
        | .done b => pure b
        | .yield b => forIn l b f) (l.length * S) (l.length * W) (l.length * C) := fun r ↦ by
      rcases r with b' | b'
      · exact (wcost_pure b').mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      · exact wcost_forIn f hf l b'
    refine (wcost_bind (hf a b) hk).mono ?_ ?_ ?_ <;> simp only [List.length_cons, Nat.succ_mul] <;> omega

end Pi1.Complete

end
