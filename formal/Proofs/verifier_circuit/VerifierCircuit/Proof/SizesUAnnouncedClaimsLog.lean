module

public import VerifierCircuit.Proof.SizesUAnnouncedClaims
public import VerifierCircuit.Proof.WhirLevelULadderActiveStack
import LeanPcs.Field
import LeanVM.Parameters.Generator
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsLog

/-! # Constant stack one-hots and constant products

A stack one-hot of `logSize` with two or more entries has a product of the bits as its first entry. Where the power of
the total has cells, the bits are words, so that entry has cells (`logSize_constant`). A product of values that are
nonzero where they are constants is a constant only where each factor is (`product_none`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem booleans_cells (vs : List Bool) :
    BuildReturns (booleans vs) (fun bs => ∀ b ∈ bs, b.cells.isSome) := by
  unfold booleans
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.pure fun b m => by obtain ⟨w, -, rfl⟩ := List.mem_map.mp m; rfl

private theorem mul_cells {a b : Val} (ha : a.cells.isSome) (hb : b.cells.isSome) :
    BuildReturns (a.mul b) (fun v => v.cells.isSome) := by
  obtain ⟨_ | x, k⟩ := a
  · simp at ha
  obtain ⟨_ | y, l⟩ := b
  · simp at hb
  unfold Val.mul
  dsimp only
  repeat (first | exact BuildReturns.pure rfl | refine BuildReturns.skip _ fun _ => ?_ | split)

/-- The products of bits with cells have cells. -/
private theorem products_cells {bits : List Val} (hb : ∀ b ∈ bits, b.cells.isSome) :
    ∀ {ks : List Nat} {acc : List Val × Val} {s t : Builder} {r : List Val × Val},
    (ks.foldlM (fun (x : List Val × Val) k => do
        let product ← x.2.mul (← (Val.constant 1).add (← liftM bits[k]?))
        pure (product :: x.1, product)) acc).run s = some (r, t) →
    (∀ x ∈ acc.1, x.cells.isSome) → (acc.2 = .constant 1 ∨ acc.2.cells.isSome) → ∀ x ∈ r.1, x.cells.isSome
  | [], _, _, _, _, hrun, h1, _ => by cases hrun; exact h1
  | k :: ks, acc, s, t, r, hrun, h1, h2 => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨next, u, step, hrun⟩ := Pins.Front.build_bind hrun
    obtain ⟨bit, u1, hbit, step⟩ := Pins.Front.build_bind step
    obtain ⟨one, u2, hone, step⟩ := Pins.Front.build_bind step
    obtain ⟨product, u3, hprod, ret⟩ := Pins.Front.build_bind step
    cases ret
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb bit (List.mem_of_getElem? ((liftM_returns _).run hbit)))
    obtain ⟨rfl, -⟩ := Pins.add_none_left hone rfl
    have cells : product.cells.isSome := by
      rcases h2 with e | h2
      · rw [e] at hprod
        rcases Pins.mul_none_left hprod rfl with ⟨h, -⟩ | ⟨z, hz, hsc⟩
        · simp [hy] at h
        · simp only [Val.constant] at hsc
          rw [(Pins.Front.scale_one hsc).1]
          rfl
      · exact (mul_cells h2 (by simp [hy])).run hprod
    exact products_cells hb hrun (fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact cells
      · exact h1 x m) (.inr cells)

/-- A stack one-hot of `logSize` with two or more entries that are constants comes from a total whose power is a
constant. -/
theorem logSize_constant {total : Total} {floor : Nat} {s t : Builder} {o : OneHot} {bits : List Val}
    (run : (logSize total floor).run s = some ((o, bits), t)) (two : 2 ≤ o.entries.length)
    (constant : ∀ x ∈ o.entries, x.cells = none) : total.power.cells = none := by
  unfold logSize at run
  dsimp only at run
  obtain ⟨pw, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨bits', u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨⟨below, last⟩, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨first, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨entries, u5, h5, run⟩ := Pins.Front.build_bind run
  cases run
  have hfirst := (liftM_returns _).run h4
  dsimp only at two constant
  have entriesLength := mapM_run_length _ _ h5
  obtain ⟨x0, rest, rfl⟩ : ∃ x0 rest, below = x0 :: rest := by
    cases below with
    | nil => simp at entriesLength; simp [entriesLength] at two
    | cons x0 rest => exact ⟨x0, rest, rfl⟩
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
  subst hfirst
  have powerNone : pw.cells = none := by
    unfold exponentBits at h2
    obtain ⟨pv, _, -, h2⟩ := Pins.Front.build_bind h2
    split at h2
    · rename_i e
      rw [e]
      rfl
    · exfalso
      obtain ⟨hs, _, hh, h2⟩ := Pins.Front.build_bind h2
      obtain ⟨_, _, -, h2⟩ := Pins.Front.build_bind h2
      obtain ⟨_, _, -, h2⟩ := Pins.Front.build_bind h2
      cases h2
      unfold Universal.hints at hh
      obtain ⟨_, _, -, hh⟩ := Pins.Front.build_bind hh
      obtain ⟨bs, _, hb, ret⟩ := Pins.Front.build_bind hh
      cases ret
      have bitCells : ∀ b ∈ List.replicate 0 (Val.constant 0) ++ bs, b.cells.isSome := by
        intro b m
        simp only [List.replicate_zero, List.nil_append] at m
        exact (booleans_cells _).run hb b m
      have := products_cells bitCells h3 (by simp) (.inl rfl) x0 (by simp)
      simp [constant x0 (by simp)] at this
  exact ((mul_constant_cells total.power gen_inv_ne_zero).run h1 powerNone).1

/-- A product of two values that are nonzero where they have no cells has no cells only where neither has, and then it
is nonzero. -/
private theorem mul_none {a b v : Val} {s t : Builder} (run : (a.mul b).run s = some (v, t))
    (ha : a.cells = none → a.offset ≠ 0) (hb : b.cells = none → b.offset ≠ 0) :
    v.cells = none → a.cells = none ∧ b.cells = none ∧ v.offset ≠ 0 := by
  intro hv
  have scaled : ∀ {x : Ext} {k l : E}, l ≠ 0 → (Val.scale x k l).run s = some (v, t) → False := fun l0 sc => by
    rcases Pins.Front.scale_run sc with ⟨e, -⟩ | ⟨-, rfl, -⟩ | ⟨_, _, _, -, -, rfl⟩
    · exact l0 e
    all_goals simp at hv
  cases ea : a.cells with
  | some x =>
    cases eb : b.cells with
    | some y =>
      have := (mul_cells (by simp [ea]) (by simp [eb])).run run
      simp [hv] at this
    | none =>
      rcases Pins.mul_none_right run eb with ⟨e, -⟩ | ⟨x', -, sc⟩
      · simp [ea] at e
      · exact (scaled (hb eb) sc).elim
  | none =>
    rcases Pins.mul_none_left run ea with ⟨eb, rfl, -⟩ | ⟨y, -, sc⟩
    · exact ⟨rfl, eb, mul_ne_zero (ha ea) (hb eb)⟩
    · exact (scaled (ha ea) sc).elim

/-- A product of values that are nonzero where they have no cells has no cells only where no factor has. -/
theorem product_none : ∀ {xs : List Val} {acc r : Val} {s t : Builder},
    (xs.foldlM Val.mul acc).run s = some (r, t) → (acc.cells = none → acc.offset ≠ 0) →
    (∀ x ∈ xs, x.cells = none → x.offset ≠ 0) → r.cells = none → acc.cells = none ∧ ∀ x ∈ xs, x.cells = none
  | [], _, _, _, _, hrun, _, _, constant => by cases hrun; exact ⟨constant, by simp⟩
  | x :: rest, acc, r, s, t, hrun, ha, hx, constant => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨a, u, h, hrun⟩ := Pins.Front.build_bind hrun
    have step := mul_none h ha (hx x List.mem_cons_self)
    obtain ⟨aNone, restNone⟩ := product_none hrun (fun e => (step e).2.2)
      (fun z m => hx z (List.mem_cons_of_mem _ m)) constant
    refine ⟨(step aNone).1, fun z m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact (step aNone).2.1
    · exact restNone z m

end VerifierCircuit.Proof
