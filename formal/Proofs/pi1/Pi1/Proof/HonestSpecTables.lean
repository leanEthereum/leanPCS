module

public import Pi1.Proof.HonestSpecBasic
public import Pi1.Proof.HonestStream
public import Pi1.Proof.HonestSetup
public import Pi1.Proof.HonestSpecTablesTrace
public import Pi1.Proof.HonestSpecTablesSecond

/-!
# The Spec prover's stacks are the model's

The Spec prover's words of `C1` (`Prover.c1Words`) are the model's (`c1Words`): its trace is `honestTrace`
(`trace_getD`), and each column is the same basis-`B` write. Its public values are `portsOf` (`ports_eq`). Its words
of `C2` (`Prover.secondStack`) are the model's (`c2Words`) at the stacks of `C1` and `F`: it reads each column at the
points by the additive transform, and the model by `polyAt` (`secondStack_getD`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit)

/-- The Spec prover's words of `C1` are the model's below the height of the trace and `C1`. -/
theorem c1Words_agrees (s : Setup) (c : Circuit) (w : Array UInt64) :
    Agrees (Prover.trace s.layout.packs (Prover.inputState c w) ++ Array.replicate
      (2 ^ s.layout.stacks.getD c1 0 - (Prover.trace s.layout.packs (Prover.inputState c w)).size) 0).size
      (Prover.c1Words s c w) (c1Words s c w) := by
  set keccak := Prover.trace s.layout.packs (Prover.inputState c w)
  set words := keccak ++ Array.replicate (2 ^ s.layout.stacks.getD c1 0 - keccak.size) 0
  have hk (y : ℕ) : keccak.getD y 0 = honestTrace s.layout.packs (inputsOf c w) y := trace_getD _ _ y
  have hcol {A : Array K} {W : ℕ → K} (h : Agrees words.size A W) (col : Column) {f g : ℕ → K}
      (hfg : ∀ i, f i = g i) :
      Agrees words.size (Prover.write A col (Prover.basisWords col.vars f)) (put col (basisWords col.vars g) W) :=
    basisWords_toList (fun i _ ↦ hfg i) ▸ h.write col _
  simp only [Prover.c1Words, c1Words]
  refine hcol ?_ _ fun _ ↦ rfl
  refine List.foldl_rel ?_ fun _ _ _ _ h ↦ List.foldl_rel h fun ⟨col, _⟩ _ _ _ h ↦ hcol h col fun _ ↦ rfl
  refine List.foldl_rel ?_ fun ⟨col, _⟩ _ _ _ h ↦ hcol h col fun _ ↦ rfl
  refine List.foldl_rel ?_ fun _ _ _ _ h ↦ List.foldl_rel h fun ⟨col, _⟩ _ _ _ h ↦ hcol h col fun _ ↦ rfl
  refine List.foldl_rel ?_ fun ⟨lane, raw⟩ _ _ _ h ↦ hcol h lane fun i ↦ hk (raw.offset + i)
  exact ⟨rfl, fun y _ ↦ by rw [getD_append_replicate, hk]⟩

theorem c1Words_getD (s : Setup) (c : Circuit) (w : Array UInt64) {x : ℕ} (hx : x < 2 ^ s.layout.stacks.getD c1 0) :
    (Prover.c1Words s c w).getD x 0 = c1Words s c w x :=
  (c1Words_agrees s c w).2 x (by simp only [Array.size_append, Array.size_replicate]; omega)

theorem ports_eq (c : Circuit) (w : Array UInt64) : Prover.ports c w = portsOf c w := rfl

theorem secondStack_getD {c : Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
    (hnew : Setup.new c bytecode shape root = some s) (hfits : SetupFits s) (W1 : Array K) (α ζ γ : E) {x : ℕ}
    (hx : x < 2 ^ s.layout.stacks.getD c2 0) :
    (Prover.secondStack s W1 α ζ γ).getD x 0 = c2Words s (baseStacks s fun y ↦ W1.getD y 0) α ζ γ x := by
  obtain ⟨hL, hvars⟩ := setup_c2 hnew hfits
  have hshape := setupShape hnew
  obtain ⟨hX, hbq, hord, -, hm, hq⟩ := hL.vars
  have hG : s.layout.gateVars ≤ 36 := by
    obtain ⟨X, hXm, hXg⟩ := hshape.gateBlock
    exact hXg ▸ (hX X hXm).2.2.le
  have hin (col : Column) (hc : col ∈ c2Columns s.layout) (hcT : col ∈ columnsAtT s.layout) {k : ℕ}
      (hk : k < 2 ^ col.vars) : col.offset + k < 2 ^ s.layout.stacks.getD c2 0 := by
    have h := (hfits.inStacks.2 col (by simp [allColumns, hcT])).2
    rw [hL.stack col hc] at h
    omega
  have hbX (X : Block) (hXm : X ∈ s.layout.blocks) (col : Column) (hc : col ∈ X.b) :
      col ∈ c2Columns s.layout ∧ col ∈ columnsAtT s.layout := by
    simp only [c2Columns, columnsAtT, List.mem_append, List.mem_flatMap]
    exact ⟨Or.inl (Or.inl (Or.inl ⟨X, hXm, Or.inl hc⟩)),
      Or.inl (Or.inl (Or.inl (Or.inr ⟨X, hXm, Or.inl (Or.inl (Or.inl hc))⟩)))⟩
  have hbT (col : Column) (hc : col ∈ s.layout.records.b) :
      col ∈ c2Columns s.layout ∧ col ∈ columnsAtT s.layout := by
    simp only [c2Columns, columnsAtT, List.mem_append]
    exact ⟨Or.inl (Or.inl (Or.inr hc)), Or.inl (Or.inl (Or.inr hc))⟩
  simp only [Prover.secondStack, c2Words]
  set n := 2 ^ s.layout.stacks.getD c2 0
  set S : ℕ → Array K := fun g ↦ if g = c1 then W1 else if g = c2 then Array.replicate n 0 else s.fixed
  have hS : baseStacks s (fun y ↦ W1.getD y 0) = arrayStacks S := by
    funext g y
    unfold baseStacks baseWords arrayStacks
    split_ifs with h1 h2
    · simp [S, h1]
    · simp only [S, h2, show c2 ≠ c1 by decide, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> simp
    · simp [S, h1, h2]
  rw [hS]
  set W2 := Prover.writeLimbs (List.foldl (fun W X ↦ Prover.writeLimbs W X.b (Prover.basisWords X.vars)
    fun i ↦ (Prover.blockB S α X).getD i 0) (Array.replicate n 0) s.layout.blocks) s.layout.records.b
    (Prover.basisWords s.layout.records.vars) fun i ↦ (Prover.shuffleB S α ζ s.layout).getD i 0
  set M2 := putLimbs s.layout.records.b (basisWords s.layout.records.vars) (bShuffle s (arrayStacks S) α ζ)
    (List.foldl (fun W X ↦ putLimbs X.b (basisWords X.vars) (bValue (arrayStacks S) α X) W) (fun _ ↦ 0)
      s.layout.blocks)
  have hb : Agrees n W2 M2 := by
    refine Agrees.writeBasis ?_ _ fun i hi ↦ shuffleB_getD S α ζ s hord hm hi
    refine List.foldl_rel ?_ fun X hXm _ _ h ↦ h.writeBasis _ fun i hi ↦ blockB_getD S α (hX X hXm) hi
    exact ⟨Array.size_replicate, fun y hy ↦ by simp [hy]⟩
  set Sb : ℕ → Array K := fun g ↦ if g = c1 then W1 else if g = c2 then W2 else s.fixed
  set Sb' : ℕ → ℕ → E := fun g ↦ if g = c2 then fun x ↦ ofK (M2 x) else arrayStacks S g
  have hSb (col : Column) (hc : col ∈ c2Columns s.layout ∧ col ∈ columnsAtT s.layout) :
      polyAt Sb' col = polyAt (arrayStacks Sb) col :=
    polyAt_congr fun k hk ↦ by
      rw [hL.stack col hc.1]
      simp only [Sb', Sb, arrayStacks, ↓reduceIte, show c2 ≠ c1 by decide]
      rw [hb.2 _ (hin col hc.1 hc.2 hk)]
  refine (?_ : Agrees n _ _).2 x hx
  refine Agrees.writeCoset ?_ _ fun i hi ↦
    gateQuotient_getD S α ζ s.layout γ hG hvars hq (hshape.raw_vars hfits.shape.2.2.1) hi
  refine Agrees.writeCoset ?_ _ fun i hi ↦ shuffleQ_getD S α ζ s Sb hbq hord hm (fun c hc ↦ hSb c (hbT c hc)) hi
  exact List.foldl_rel hb fun X hXm _ _ h ↦
    h.writeCoset _ fun i hi ↦ blockQ_getD S α Sb (hX X hXm) (fun c hc ↦ hSb c (hbX X hXm c hc)) hi

end Pi1.Proof.Honest

end
