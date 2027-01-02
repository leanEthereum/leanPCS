module

public import VerifierCircuit.Proof.ComposePinsPool
public import VerifierCircuit.Proof.ComposePinsWhirURows
public import VerifierCircuit.Proof.FinishPoolOpenings
public import VerifierCircuit.Proof.WhirOpeningUOpenEntries

/-! # Pins of the Merkle openings of the pool

The universal opening keeps the sponge (`open_sponge`) and returns one value for each query slot (`open_length`).
With the frames of `open` and `Pool.close`, the Merkle openings of the pool have the pin facts that the level loop of
WHIR reads (`poolOpeningsPins`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal.Merkle Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem mapM_returns {α β : Type} (f : α → Build β) (xs : List α) :
    BuildReturns (xs.mapM f) (fun ys => ys.length = xs.length) :=
  ⟨fun run => mapM_length run⟩

private theorem foldlM_count {γ σ : Type} {f : σ → γ → Build σ} (count : σ → Nat)
    (step : ∀ b x, BuildReturns (f b x) (fun c => count c = count b + 1)) :
    ∀ (xs : List γ) (init : σ), BuildReturns (xs.foldlM f init) (fun b => count b = count init + xs.length)
  | [], _ => BuildReturns.pure rfl
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact (step init x).bind fun b h => (foldlM_count count step xs b).imp fun c hc => by
      rw [hc, h, List.length_cons]; omega

private theorem shuffle_length (rows : List (Val × Val)) (dest : List Nat) :
    BuildReturns (shuffle rows dest) (fun ys => ys.length = rows.length) := by
  unfold shuffle assignShuffle
  refine BuildReturns.skip _ fun b => (mapM_returns _ _).bind fun dst h =>
    BuildReturns.skip _ fun _ => BuildReturns.pure ?_
  rw [h, shuffleHints_length]

/-- An opening returns one value for each query slot. -/
theorem opening_length (pool : Pool) (tree : Tree) (queries : List Val) (entries : List Entry) (rowWords : OneHot)
    (fold : List Word → Build Val) :
    BuildReturns (opening pool tree queries entries rowWords fold)
      (fun r => r.1.length = queries.length) := by
  unfold opening
  refine (⟨fun run => (guard_run run).1⟩ : BuildReturns (guard _ : Build Unit) _).bind fun _ ⟨ne, same⟩ => ?_
  dsimp only
  iterate 3 refine BuildReturns.skip _ fun _ => ?_
  have nonempty : 0 < entries.length := same ▸ List.length_pos_iff.mpr ne
  unfold booleans
  refine BuildReturns.bind (P := fun repeats => repeats.length = entries.length - 1)
    ((mapM_returns _ _).bind fun bits h => BuildReturns.skip _ fun _ => BuildReturns.pure (by simp [h])) ?_
  intro repeats hrep
  refine BuildReturns.skip _ fun _ => ?_
  refine (foldlM_count (·.2.2.1.length) (fun ⟨_, _, _, _⟩ _ => ?step) _ _).bind fun st hst => ?_
  case step =>
    repeat refine BuildReturns.skip _ fun _ => ?_
    exact BuildReturns.pure (by simp)
  obtain ⟨_, _, rows, _⟩ := st
  dsimp only at hst ⊢
  iterate 3 refine BuildReturns.skip _ fun _ => ?_
  refine (shuffle_length _ _).bind fun moved hm => (mapM_returns _ _).bind fun values hv => BuildReturns.pure ?_
  simp only [hv, List.length_zip, hm, hst, List.length_cons, hrep] at *
  omega

/-- The universal opening returns one value for each query slot. -/
theorem open_length (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) :
    WalkReturns («open» pool tree queries rowWords fold) (fun r => r.1.length = queries.length) := by
  unfold «open»
  exact WalkReturns.skip _ fun ⟨entries, pool⟩ =>
    (opening_length pool tree queries entries rowWords fold).liftWalk

/-- The universal opening keeps the sponge. -/
theorem open_sponge (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) {s : Builder} {tr : Transcript} :
    WEnds s tr («open» pool tree queries rowWords fold) (fun _ u _ => u.sponge = tr.sponge) := by
  unfold «open» entries
  refine WEnds.bind (P := fun _ u _ => u.sponge = tr.sponge) ?_ fun ⟨entries, pool⟩ u b h => WEnds.lift ⟨fun _ => h⟩
  refine WEnds.bind ⟨fun run => ?_⟩ fun values u b (h : u = tr) => ?_
  · rw [lanes_run] at run
    cases run
    rfl
  subst h
  refine WEnds.bind ⟨fun run => (paths_same run).2.1.1.symm⟩ fun paths u b h => ?_
  exact WEnds.bind (WEnds.lift ⟨fun _ => h⟩) fun _ _ _ h => WEnds.pure h

/-- The Merkle openings of the pool have the pin facts that the level loop of WHIR reads. -/
theorem poolOpeningsPins : Pins.OpeningsPins Universal.Merkle.openings where
  «open» pool tree queries rowWords fold _ _ st hfold hq :=
    (Pins.WEnds.and (Pins.WEnds.and (Pins.Pool.open_frame st hfold hq)
      (open_sponge pool tree queries rowWords fold))
      ⟨fun run => (open_length pool tree queries rowWords fold).run run⟩).imp
      fun _ _ _ ⟨⟨⟨reach, opened⟩, sponge⟩, length⟩ => ⟨reach, sponge, opened, length⟩
  close pool sizes _ _ _ run st := ((Pins.Pool.close_frame (p := pool) (sizes := sizes) st).run run).state

end VerifierCircuit.Proof
