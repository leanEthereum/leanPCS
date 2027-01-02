module

public import VerifierCircuit.Proof.FinishUTopologySizes
public import VerifierCircuit.Proof.FinishUTopology
import VerifierCircuit.Proof.BusGeometry
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishUTopologyPlacements

/-! # Topology of the kappas and their comparisons

`Order.new` records the same cells for each value of the sizes, and the two orders have like kappas
(`orderNew_topology`). A comparison of two kappas reads them only through their least value, their entries and their
masks, so it records the same cells and returns the same value from like orders (`greater_topology`). Blocks laid
out from like orders agree up to their indices (`layOut_topology`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

theorem power_erase (kappa : OneHot) (count : Nat) : power (Erase.oneHot kappa) count = power kappa count := rfl

theorem power_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) (count : Nat) :
    power a count = power b count := by
  rw [← power_erase a, h, power_erase]

/-- `x^(count 2^kappa)` records a topology that the hints do not change. -/
theorem power_topology (kappa : OneHot) (count : Nat) : FixedBuild (power kappa count) := select_topology _ _

private theorem shift_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) (offset : Nat) :
    Erase.oneHot { a with low := a.low + offset, value := a.value + offset } =
      Erase.oneHot { b with low := b.low + offset, value := b.value + offset } := by
  obtain ⟨low, v, entries⟩ := a
  obtain ⟨low', v', entries'⟩ := b
  simp only [Erase.oneHot, OneHot.mk.injEq, true_and] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The kappas of two sizes that agree up to their values are like. -/
theorem orderNew_topology {memory memory' : OneHot} {heights heights' : List OneHot}
    (hm : Erase.oneHot memory = Erase.oneHot memory') (hh : heights.map Erase.oneHot = heights'.map Erase.oneHot)
    (sources : Std.TreeSet Source) :
    SameRuns (Order.new memory heights sources) (Order.new memory' heights' sources) OrderLike := by
  unfold Order.new
  apply SameRuns.bind
    (SameRuns.mapM (X := Eq) (Q := fun (a b : Source × Kappa) => (a.1, Erase.kappa a.2) = (b.1, Erase.kappa b.2)) ?_
      (List.forall₂_same.mpr fun _ _ => rfl))
  · intro xs ys rel
    apply SameRuns.pure
    refine ⟨KappasLike.ofList ?_, rfl⟩
    induction rel with
    | nil => rfl
    | cons head _ ih => simp only [List.map_cons, head, ih]
  · rintro ⟨source, offset⟩ _ rfl
    apply SameRuns.bind (R := fun a b => Erase.oneHot a = Erase.oneHot b)
    · dsimp only
      split
      · exact oneHotNew_topology _ _ _ _
      · split
        · apply SameRuns.bind (SameRuns.pure (R := fun a b => Erase.oneHot a = Erase.oneHot b) (a := memory) hm)
          intro a b h
          apply SameRuns.pure; exact shift_like h offset
        · apply SameRuns.bind (SameRuns.option (E := Erase.oneHot) ?_); intro a b h
          · apply SameRuns.pure; exact shift_like h offset
          · rw [← List.getElem?_map, ← List.getElem?_map, hh]
    intro o o' h
    rw [OneHot.mask_like h, power_like h]
    apply SameRuns.bind (mask_topology o').sameRuns; rintro mask _ rfl
    apply SameRuns.bind (power_topology o' 1).sameRuns; rintro step _ rfl
    apply SameRuns.pure
    simp only [Erase.kappa, h]

/-- A comparison of two kappas from like orders returns the same value, and the orders stay like. -/
theorem greater_topology (a b : Source) : StatePair OrderLike (Order.greater a b) (Order.greater a b) Eq := by
  unfold Order.greater
  split
  · exact .pure rfl
  apply StatePair.get.bind; intro o o' like
  rw [show o'.compared = o.compared from (congrArg Order.compared like.2).symm]
  split
  · exact .pure rfl
  apply StatePair.get.bind; intro o₁ o₁' like₁
  apply (StatePair.lift (SameRuns.option (like₁.1.getElem? a))).bind; intro kA kA' hA
  obtain ⟨oneA, maskA, stepA⟩ := kA
  obtain ⟨oneA', maskA', stepA'⟩ := kA'
  obtain ⟨hOneA, rfl, rfl⟩ := kappa_parts hA
  apply StatePair.get.bind; intro o₂ o₂' like₂
  apply (StatePair.lift (SameRuns.option (like₂.1.getElem? b))).bind; intro kB kB' hB
  obtain ⟨hOneB, -, -⟩ := kappa_parts hB
  simp only [OneHot.high_like hOneA.symm, OneHot.low_like hOneB.symm, OneHot.high_like hOneB.symm,
    OneHot.select_like hOneB.symm]
  apply (StatePair.mapEq (X := Eq) (fun k _ e => ?_) (List.forall₂_same.mpr fun _ _ => rfl)).bindEq
  · intro below
    apply (StatePair.lift (select_topology _ _).sameRuns).bindEq; intro greater
    apply (StatePair.modify ?_).bind; intro _ _ _
    · exact .pure rfl
    · intro x y like
      have same := like.2
      simp only [Erase.order, Order.mk.injEq, true_and] at same
      exact ⟨like.1, by simp [Erase.order, same]⟩
  · subst e
    split
    · exact StatePair.lift (fixed_option _).sameRuns
    · exact .pure rfl

private theorem option_mapM_map {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) :
    (xs.mapM f).map (List.map g) = xs.mapM (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, ← ih]
    cases f x <;> cases xs.mapM f <;> rfl

private theorem mapM_like {m n : Std.TreeMap Source Kappa} (like : KappasLike m n) (kappas : List Source) :
    (kappas.mapM fun kappa => (·.oneHot) <$> m[kappa]?).map (List.map Erase.oneHot) =
      (kappas.mapM fun kappa => (·.oneHot) <$> n[kappa]?).map (List.map Erase.oneHot) := by
  rw [option_mapM_map, option_mapM_map]
  congr 1; funext k
  have e := congrArg (Option.map (·.oneHot)) (like.getElem? k)
  simp only [Option.map_map, Function.comp_def] at e
  simpa only [Functor.map, Option.map_map, Function.comp_def, Erase.kappa] using e

private theorem zip_fst {α β γ : Type} (f : α → γ) (xs : List α) {I J : List β} (h : I.length = J.length) :
    (xs.zip I).map (fun x => f x.1) = (xs.zip J).map (fun x => f x.1) := by
  induction xs generalizing I J with
  | nil => rfl
  | cons x xs ih =>
    cases I <;> cases J
    · rfl
    · simp at h
    · simp at h
    · simp only [List.zip_cons_cons, List.map_cons, ih (Nat.succ.inj h)]

private theorem sums_like {a b : List OneHot} (h : a.map Erase.oneHot = b.map Erase.oneHot) :
    (a.map fun k => 2 ^ k.low) = (b.map fun k => 2 ^ k.low) ∧
      (a.map fun k => 2 ^ k.high) = (b.map fun k => 2 ^ k.high) := by
  have l := congrArg (List.map fun k => 2 ^ k.low) h
  have r := congrArg (List.map fun k => 2 ^ OneHot.high k) h
  simp only [List.map_map, Function.comp_def, Erase.oneHot] at l r
  exact ⟨l, r⟩

/-- Blocks laid out from like orders agree up to their indices, their totals agree up to the total of the class, and
the orders stay like. -/
theorem layOut_topology (kappas : List Source) :
    StatePair OrderLike (Order.layOut kappas) (Order.layOut kappas)
      (fun a b => a.1.map Erase.block = b.1.map Erase.block ∧ Erase.total a.2 = Erase.total b.2) := by
  unfold Order.layOut
  apply StatePair.get.bind; intro o o' like
  apply StatePair.bind (R := fun a b => a.map Erase.oneHot = b.map Erase.oneHot)
    (StatePair.lift (SameRuns.option (mapM_like like.1 kappas)))
  intro sizes sizes' hs
  dsimp only
  apply (StatePair.lift (fixed_option _).sameRuns).bindEq; intro groups
  apply (StatePair.mapEq (X := Eq) (fun x _ e => ?_) (List.forall₂_same.mpr fun _ _ => rfl)).bindEq
  · intro spans
    apply (StatePair.loop (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl ?_).bind
    · intro powers _ rfl
      apply (StatePair.lift (product_topology spans).sameRuns).bindEq; intro p
      apply StatePair.pure
      obtain ⟨low, high⟩ := sums_like hs
      have len : (LeanVM.Protocol.Verifier.stackOffsets (sizes.map (·.value))).1.length =
          (LeanVM.Protocol.Verifier.stackOffsets (sizes'.map (·.value))).1.length := by
        rw [(stackOffsets_dimensions _).1, (stackOffsets_dimensions _).1, List.length_map, List.length_map,
          ← List.length_map (f := Erase.oneHot), hs, List.length_map]
      refine ⟨?_, by simp only [Erase.total, low, high]⟩
      simp only [List.map_map, Function.comp_def, Erase.block]
      exact zip_fst (fun (x : Source × Val) => ({ kappa := x.1, power := x.2, index := 0 } : Block)) _ len
    · rintro x _ rfl c _ rfl
      apply (StatePair.fold (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl ?_).bind
      · intro start _ rfl
        apply StatePair.bind (StatePair.lift (SameRuns.option (like.1.getElem? x.1.1))); intro k k' hk
        rw [(kappa_parts hk).2.2]
        simp only [Std.Legacy.Range.forIn_eq_forIn_range']
        apply (StatePair.loop (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl ?_).bind
        · intro r _ rfl; exact .pure (.yield rfl)
        · rintro _ _ rfl d _ rfl
          exact (StatePair.lift (mul_topology _ _).sameRuns).bindEq fun _ => .pure (.yield rfl)
      · rintro start _ rfl y _ rfl
        split
        · exact (greater_topology _ _).bindEq fun _ => (StatePair.lift (add_topology _ _).sameRuns).bindEq fun _ =>
            (StatePair.lift (mux_topology _ _ _).sameRuns).bindEq fun _ => StatePair.lift (mul_topology _ _).sameRuns
        · exact (greater_topology _ _).bindEq fun _ => (StatePair.lift (mux_topology _ _ _).sameRuns).bindEq fun _ =>
            StatePair.lift (mul_topology _ _).sameRuns
  · subst e
    apply StatePair.bind (StatePair.lift (SameRuns.option (like.1.getElem? x.1))); intro k k' hk
    rw [power_like (kappa_parts hk).1]
    exact StatePair.lift (power_topology _ _).sameRuns
end VerifierCircuit.Proof
