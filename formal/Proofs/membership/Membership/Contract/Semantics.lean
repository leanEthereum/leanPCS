-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Contract.Program
public import Base.QuotientSecurity.Cantor

/-!
# What the program's nodes hold

The deployed graph's node `k` stands for the element `V data k` (`Base.Evm.V`), and the operations of
`Program.lean` mean what the verifier's do (`Base.Evm.add_val`, `Base.Evm.mul_val`, `Base.Evm.cnst_spec`,
`frob_spec`), and so do its blocks: the `w` chain (`wChain_spec`), the folds and maps, the inversion by the norm
(`inverse_spec`: `x⁻¹`, `0` at `0`), the prefix products and the batch inversion (`prefixes_spec`, `backInv_spec`).
Statements about a program `p : Option α` are `Holds p Q`: whatever `p` gives meets `Q`.
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm LeanVM.Parameters Base.Evm Program
open QuotientSecurity (sq)

variable {data : Bytes}

attribute [local irreducible] Base.Evm.W

local notation "V" => Base.Evm.V Spec.Membership.Data.graph
local notation "MUL" => mul_val replayable nodeIndex_sound data
local notation "ADD" => add_val replayable nodeIndex_sound data

/-! ## The operations of `Program.lean` -/

theorem frob_spec {ix : Base.Evm.Index} (hix : ix.Sound nodesL) (a : Nat) (ha : isWord nodesL a = true) :
    Holds (Program.frob ix a) fun k ↦ V data k = E.frobenius (V data a) ∧ isWord nodesL k = true := by
  intro k h
  unfold Program.frob at h
  split at h
  · rename_i x hx
    obtain ⟨h1, h2⟩ := cnst_spec replayable hix data _ k h
    rw [h1, constAt_val replayable hix data hx]
    exact ⟨rfl, h2⟩
  · have hl := look_spec hix h
    exact ⟨V_frob replayable data hl ha, by simp [isWord, hl]⟩

/-- **The inversion is `x⁻¹`** (`0` at `0`). -/
theorem inverse_spec (x : Nat) (hx : isWord nodesL x = true) :
    Holds (inverse x) fun r ↦ V data r = (V data x)⁻¹ :=
  (inverseWith_spec replayable nodeIndex_sound data (fun a ha ↦ frob_spec nodeIndex_sound a ha) hx).weaken fun _ h ↦ h.1

/-! ## The blocks -/

/-- `wChain t n` gives `n + 1` nodes, the `k`-th holding `sq^[k]` of node `t`'s value. -/
theorem wChain_spec (t : Nat) : ∀ n, Holds (wChain t n) fun ws ↦
    ws.length = n + 1 ∧ ∀ k < n + 1, V data (ws.getD k 0) = sq^[k] (V data t)
  | 0 => Holds.some ⟨rfl, fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      simp⟩
  | n + 1 => by
    unfold wChain
    apply Holds.bind
    refine (wChain_spec t n).weaken fun ws hws ↦ ?_
    obtain ⟨hlen, hw⟩ := hws
    apply Holds.bind
    refine (MUL _ _).weaken fun s hs ↦ ?_
    apply Holds.bind
    refine (ADD _ _).weaken fun w' hw' ↦ ?_
    apply Holds.pure
    have hlast : ws.getLastD 0 = ws.getD n 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hlen]
      simp
    refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
    by_cases hkn : k < n + 1
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hw k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [hw', hs, hlast, hw n (by omega), Function.iterate_succ_apply']
      rfl

/-- `foldO` computes the left fold of `g` when each step computes `g`. -/
theorem foldO_spec {f : Nat → Nat → Option Nat} (g : E → Nat → E) (ks : List Nat)
    (hf : ∀ acc, ∀ k ∈ ks, Holds (f acc k) fun r ↦ V data r = g (V data acc) k) :
    ∀ acc : Nat, Holds (foldO f acc ks) fun r ↦ V data r = ks.foldl g (V data acc) := by
  induction ks with
  | nil => exact fun acc ↦ Holds.some rfl
  | cons k ks ih =>
    intro acc
    unfold foldO
    apply Holds.bind
    refine (hf acc k List.mem_cons_self).weaken fun acc' h' ↦ ?_
    refine (ih (fun a j hj ↦ hf a j (List.mem_cons_of_mem _ hj)) acc').weaken fun r hr ↦ ?_
    rw [hr, h', List.foldl_cons]

/-- `mapO` computes the map of `g` when each step computes `g`. -/
theorem mapO_spec {f : Nat → Option Nat} (g : Nat → E) (ks : List Nat)
    (hf : ∀ k ∈ ks, Holds (f k) fun r ↦ V data r = g k) :
    Holds (mapO f ks) fun rs ↦ rs.map (V data) = ks.map g := by
  induction ks with
  | nil => exact Holds.some (by simp)
  | cons k ks ih =>
    unfold mapO
    apply Holds.bind
    refine (hf k List.mem_cons_self).weaken fun r hr ↦ ?_
    apply Holds.bind
    refine (ih fun j hj ↦ hf j (List.mem_cons_of_mem _ hj)).weaken fun rs hrs ↦ ?_
    apply Holds.pure
    simp [hr, hrs]

/-- `prefixes` gives the running products of the factors, starting from `acc`. -/
theorem prefixes_spec : ∀ (ds : List Nat) (acc : Nat), Holds (prefixes acc ds) fun ps ↦
    ps.length = ds.length + 1 ∧
      ∀ i ≤ ds.length, V data (ps.getD i 0) = V data acc * ((ds.take i).map (V data)).prod
  | [], acc => Holds.some ⟨rfl, fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      simp⟩
  | d :: ds, acc => by
    unfold prefixes
    apply Holds.bind
    refine (MUL _ _).weaken fun acc' h' ↦ ?_
    apply Holds.bind
    refine (prefixes_spec ds acc').weaken fun ps hps ↦ ?_
    apply Holds.pure
    obtain ⟨hlen, hp⟩ := hps
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.prod_cons]
      rw [hp i (by simpa using hi), h', mul_assoc]

/-- The batch inversion: from the last, `inverses[i] = running · prefix[i]`, `running ·= d_i`. -/
theorem backInv_spec (pre den : Nat → Nat) (P : Nat → E)
    (hP : ∀ i, P (i + 1) = P i * V data (den i)) (n : Nat) :
    ∀ (running : Nat), (∀ i < n, V data (pre i) = P i) → V data running = (P n)⁻¹ → P n ≠ 0 →
      Holds (backInv running ((List.range n).reverse.map fun i ↦ (pre i, den i))) fun r ↦
        r.length = n ∧ ∀ i < n, V data (r.reverse.getD i 0) = (V data (den i))⁻¹ := by
  induction n with
  | zero => exact fun _ _ _ _ ↦ Holds.some ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro running hpre hr hn
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    unfold backInv
    have hd : V data (den n) ≠ 0 := by rw [hP] at hn; exact right_ne_zero_of_mul hn
    have hpn : P n ≠ 0 := by rw [hP] at hn; exact left_ne_zero_of_mul hn
    apply Holds.bind
    refine (MUL _ _).weaken fun inv hinv ↦ ?_
    apply Holds.bind
    refine (MUL _ _).weaken fun r' hr' ↦ ?_
    apply Holds.bind
    refine (ih r' (fun i hi ↦ hpre i (by omega)) ?_ hpn).weaken fun tail ht ↦ ?_
    · rw [hr', hr, hP, mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · apply Holds.pure
      obtain ⟨hlen, htail⟩ := ht
      refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
      rw [List.reverse_cons]
      by_cases hin : i < n
      · rw [List.getD_append _ _ _ _ (by simp [hlen, hin])]
        exact htail i hin
      · obtain rfl : i = n := by omega
        rw [List.getD_append_right _ _ _ _ (by simp [hlen]), List.length_reverse, hlen,
          Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [hinv, hr, hpre i (by omega), hP, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpn,
          one_mul]

/-- info: 'Membership.Contract.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.inverse_spec

/-- info: 'Membership.Contract.backInv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.backInv_spec

end Membership.Contract

end
