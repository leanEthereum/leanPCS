module

public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.SwitchChecked
import LeanPcs.Field
import Batteries.Control.Lemmas
import Mathlib.Data.List.GetD

/-! # The group of a run of blocks in the extract direction

Steps of `StateT Placements Build` that keep the placements read as their `Build` runs (`Checked.stateSeq`,
`Checked.liftSeq`, `Checked.stateMapM`, `Checked.stateFold`). `group_checked` reads `Placements.group`: the bits of each
candidate `U_c` are boolean and zero below `v + width`, the window bits `W` and the carry `c` of each block are boolean,
and `x^(U_c + W 2^v) = x^index` with all exponents below `2^63` gives `index = U_c + W 2^v`. `group_one` is its run of
one block in the stack.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement gpow prodE)

attribute [local instance] lexOrd

/-- A step that keeps the placements, then the rest at its value. -/
theorem Checked.stateSeq {α β : Type} {s : Builder} {P : Placements} {f : StateT Placements Build α}
    {g : α → StateT Placements Build β} {B : α × Placements → Builder → Prop}
    {Q : (Word → UInt64) → α × Placements → Prop} {C : β × Placements → Builder → Prop}
    {R : (Word → UInt64) → β × Placements → Prop} (hf : Checked s (f.run P) B Q) (keep : ∀ r t, B r t → r.2 = P)
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B (a, P) t →
      Checked t ((g a).run P) C (fun w r => Q w (a, P) → R w r)) :
    Checked s ((f >>= g).run P) C R := by
  rw [StateT.run_bind]
  refine Checked.seq hf fun r t ht st hb => ?_
  obtain ⟨a, P'⟩ := r
  obtain rfl : P' = P := keep _ _ hb
  exact hg a t ht st hb

/-- A lifted build step, then the rest at its value. -/
theorem Checked.liftSeq {α β : Type} {s : Builder} {P : Placements} {f : Build α}
    {g : α → StateT Placements Build β} {B : α → Builder → Prop} {Q : (Word → UInt64) → α → Prop}
    {C : β × Placements → Builder → Prop} {R : (Word → UInt64) → β × Placements → Prop} (hf : Checked s f B Q)
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t →
      Checked t ((g a).run P) C (fun w r => Q w a → R w r)) :
    Checked s ((liftM f >>= g).run P) C R := by
  rw [StateT.run_bind, run_liftM, bind_assoc]
  simp only [pure_bind]
  exact Checked.seq hf hg

/-- A lifted build step keeps the placements. -/
theorem Checked.lifted {α : Type} {s : Builder} {P : Placements} {f : Build α} {B : α → Builder → Prop}
    {Q : (Word → UInt64) → α → Prop} (h : Checked s f B Q) :
    Checked s ((liftM f : StateT Placements Build α).run P) (fun r t => r.2 = P ∧ B r.1 t) (fun w r => Q w r.1) := by
  rw [run_liftM]
  exact h.bind (fun a t ht _ hb => Checked.pure ht (P := fun _ r => r = (a, P)) ⟨rfl, hb⟩ fun _ _ => rfl)
    fun w a r _ q e => e ▸ q

/-- `mapM` of steps that keep the placements. -/
theorem Checked.stateMapM {α β : Type} (f : α → StateT Placements Build β) (B : α → β → Builder → Prop)
    (Q : (Word → UInt64) → α → β → Prop) (mono : ∀ x y t u, B x y t → t.values.size ≤ u.values.size → B x y u)
    (xs : List α) {s : Builder} {P : Placements} (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size →
      Checked t ((f x).run P) (fun r u => r.2 = P ∧ B x r.1 u) (fun w r => Q w x r.1)) :
    Checked s ((xs.mapM f).run P) (fun r t => r.2 = P ∧ List.Forall₂ (fun x y => B x y t) xs r.1)
      (fun w r => List.Forall₂ (Q w) xs r.1) := by
  induction xs generalizing s with
  | nil => exact Checked.pure hs ⟨rfl, .nil⟩ fun _ _ => .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine Checked.stateSeq (step x List.mem_cons_self s hs (Nat.le_refl _)) (fun _ _ h => h.1)
      fun y t ht st hy => ?_
    refine Checked.stateSeq (ih ht fun x' hx' u hu tu => step x' (List.mem_cons_of_mem _ hx') u hu (st.trans tu))
      (fun _ _ h => h.1) fun ys u hu tu hys => ?_
    exact Checked.pure hu ⟨rfl, .cons (mono _ _ _ _ hy.2 tu) hys.2⟩ fun _ _ all one => .cons one all

/-- `foldlM` of steps that keep the placements, with an invariant of the processed prefix. -/
theorem Checked.stateFold {α β : Type} (xs : List α) {s : Builder} {P : Placements} (init : β)
    (body : β → α → StateT Placements Build β) (B : List α → β → Builder → Prop)
    (R : (Word → UInt64) → List α → β → Prop) (hs : Allocated s) (h0 : B [] init s)
    (r0 : ∀ w, BaseWords w → R w [] init)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → B pre b q →
      Checked q ((body b x).run P) (fun r q' => r.2 = P ∧ B (pre ++ [x]) r.1 q')
        (fun w r => R w pre b → R w (pre ++ [x]) r.1)) :
    Checked s ((xs.foldlM body init).run P) (fun r t => r.2 = P ∧ B xs r.1 t) (fun w r => R w xs r.1) := by
  suffices h : ∀ (ys pre : List α) (b : β) (q : Builder), xs = pre ++ ys → Allocated q →
      s.values.size ≤ q.values.size → B pre b q →
      Checked q ((ys.foldlM body b).run P) (fun r t => r.2 = P ∧ B (pre ++ ys) r.1 t)
        (fun w r => R w pre b → R w (pre ++ ys) r.1) by
    exact (h xs [] init s rfl hs (Nat.le_refl _) h0).imp (fun _ _ _ _ h => h) fun w _ base h => h (r0 w base)
  intro ys
  induction ys with
  | nil =>
    intro pre b q _ hq _ hb
    exact Checked.pure hq (B := fun (r : β × Placements) t => r.2 = P ∧ B (pre ++ []) r.1 t)
      (P := fun w (r : β × Placements) => R w pre b → R w (pre ++ []) r.1) ⟨rfl, by simpa using hb⟩
      fun _ _ h => by simpa using h
  | cons x ys ih =>
    intro pre b q hxs hq sq hb
    rw [List.foldlM_cons]
    refine Checked.stateSeq (step pre x ys b q hxs hq sq hb) (fun _ _ h => h.1) fun b' c hc qc hb' => ?_
    have k := ih (pre ++ [x]) b' c (by simp [hxs]) hc (sq.trans qc) hb'.2
    simp only [List.append_assoc, List.cons_append, List.nil_append] at k
    exact k.imp (fun _ _ _ _ h => h) fun _ _ _ h p q => h (p q)

/-- A run of `hints` has a value below `2^stop` and constant zeros below `start`. -/
private theorem hints_run {value start stop : Nat} {s t : Builder} {bits : List Val}
    (run : (Universal.hints value start stop).run s = some (bits, t)) :
    value < 2 ^ stop ∧ bits.take start = List.replicate start (.constant 0) := by
  unfold Universal.hints at run
  by_cases h : value < 2 ^ stop ∧ value % 2 ^ start = 0
  · simp only [h, and_self, guard, ite_true, pure_bind, StateT.run_bind] at run
    obtain ⟨⟨bs, u⟩, _, e⟩ := Option.bind_eq_some_iff.mp run
    cases e
    exact ⟨h.1, by simp⟩
  · simp [guard, h, StateT.run_failure] at run

/-- Boolean values are the bits of a number below `2^length`. -/
private theorem bits_number : ∀ bs : List E, (∀ b ∈ bs, b = 0 ∨ b = 1) →
    ∃ N, N < 2 ^ bs.length ∧ bs = natBits N bs.length
  | [], _ => ⟨0, by simp, by simp [natBits]⟩
  | b :: bs, h => by
    obtain ⟨N, lt, e⟩ := bits_number bs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb := h b List.mem_cons_self
    refine ⟨(if b = 1 then 1 else 0) + 2 * N, ?_, ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      generalize 2 ^ bs.length = a at lt
      split <;> omega
    · rw [natBits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · rcases hb with rfl | rfl <;> simp [Nat.testBit_zero]
      · conv_lhs => rw [e]
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, Nat.testBit_succ]
        rw [show ((if b = 1 then 1 else 0) + 2 * N) / 2 = N by split <;> omega]

/-- A number below `2^n` whose bits below `m` are zero is a multiple of `2^m`. -/
private theorem dvd_of_bits {U n m : Nat} (fits : U < 2 ^ n) (zero : ∀ k, k < m → k < n → U.testBit k = false) :
    2 ^ m ∣ U := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hk : k < m
  · by_cases hn : k < n
    · simp [zero k hk hn]
    · simp [hk, Nat.testBit_lt_two_pow (lt_of_lt_of_le fits (Nat.pow_le_pow_right (n := 2) (by decide)
        (show n ≤ k by omega)))]
  · simp [hk]

/-- Boolean cells that read as zero below `m`, with `powerOf` reading as `power`, hold the bits of a multiple `U` of
`2^m`, and `power` reads as `x^U`. -/
private theorem candidate_value {w : Word → UInt64} {bits : List Val} {power : Val} {m : Nat}
    (boolean : ∀ b ∈ bits, eval w b = 0 ∨ eval w b = 1) (zero : ∀ k b, k < m → bits[k]? = some b → eval w b = 0)
    (product : eval w power = prodE (((bits.map (eval w)).zipIdx).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1))) :
    ∃ U, U < 2 ^ bits.length ∧ bits.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint U bits.length ∧ 2 ^ m ∣ U ∧
      eval w power = gpow U := by
  obtain ⟨U, fits, e⟩ := bits_number (bits.map (eval w)) (by simpa using boolean)
  rw [List.length_map] at fits e
  have point : bits.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint U bits.length := by rw
                                                                                               [selectorPoint_natBits];
                                                                                                   exact e
  refine ⟨U, fits, point, dvd_of_bits fits fun k hk hn => ?_, ?_⟩
  · have at_k := congrArg (·[k]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hn, natBits, List.getElem?_range hn, Option.map_some,
      Option.some.injEq, zero k _ hk (List.getElem?_eq_getElem hn)] at at_k
    by_contra set
    simp [set] at at_k
  · have power := power_of_bits 0 bits.length U (Nat.mod_one U) (by simpa using fits)
    rw [Nat.shiftRight_zero] at power
    rw [product, point, power]

private theorem gpow_pow (a b : Nat) : gpow a ^ b = gpow (a * b) := by
  simp only [gpow, pow_mul]

/-- The products of the window bits with the steps `x^(2^(v + k))` from `k = a` on. -/
theorem zip_steps (w : Word → UInt64) (v : Nat) : ∀ (window steps : List Val) (a : Nat),
    steps.map (eval w) = (List.range' a window.length).map (fun k => gpow (2 ^ (v + k))) →
    (window.zip steps).map (fun p => 1 + eval w p.1 * (eval w p.2 + 1)) =
      ((window.map (eval w)).zipIdx (v + a)).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1)
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | b :: bs, st :: ss, a, h => by
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq] at h
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.zipIdx_cons, List.map_cons, h.1,
      zip_steps w v bs ss (a + 1) h.2, Nat.add_assoc]

/-- Boolean window cells with the steps `x^(2^(v + m))` hold the bits of a number `W` below `2^length`, and their
product reads as `x^(W 2^v)`. -/
private theorem window_value {w : Word → UInt64} {window steps : List Val} {v : Nat}
    (boolean : ∀ b ∈ window, eval w b = 0 ∨ eval w b = 1)
    (hsteps : steps.map (eval w) = (List.range window.length).map fun m => gpow (2 ^ v) ^ 2 ^ m) :
    ∃ W, W < 2 ^ window.length ∧ window.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint W window.length ∧
      prodE ((window.zip steps).map fun p => 1 + eval w p.1 * (eval w p.2 + 1)) = gpow (W * 2 ^ v) := by
  obtain ⟨W, fits, e⟩ := bits_number (window.map (eval w)) (by simpa using boolean)
  rw [List.length_map] at fits e
  have point : window.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint W window.length := by
    rw [selectorPoint_natBits]; exact e
  refine ⟨W, fits, point, ?_⟩
  have power := power_of_bits v window.length (W * 2 ^ v) (Nat.mul_mod_left _ _) (by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ v)]
    exact Nat.mul_lt_mul_of_pos_right fits (Nat.two_pow_pos v))
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _), ← point] at power
  rw [← power, zip_steps w v window steps 0 (by
    rw [hsteps, List.range_eq_range']
    exact List.map_congr_left fun m _ => by rw [gpow_pow, ← Nat.pow_add]), Nat.add_zero]

/-- A grouped place reads as the stock placement `p` where its candidate `U` and its window `W` give
`x^U x^(W 2^size) = x^index`. -/
private theorem grouped_reads {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {g : Nat}
    {group : Group} (hg : groups[g]? = some group) {window : List Val} {carry : Val} {p : Placement} (c : Fin 2)
    (U W : Nat) (size : value group.kappa = p.variableCount) (width : group.width = window.length)
    (nonempty : group.high[c] ≠ []) (carryRead : eval w carry = if c = 1 then 1 else 0)
    (highRead : group.high[c].map (eval w) = LeanVM.Protocol.Verifier.selectorPoint U group.high[c].length)
    (dvd : 2 ^ (p.variableCount + window.length) ∣ U) (fitsU : U < 2 ^ 62)
    (windowRead : window.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint W window.length) (fitsW : W < 2 ^
                                                                                                  window.length)
    (fitsV : p.variableCount + window.length ≤ 62) (small : p.index < 2 ^ 32)
    (power : gpow U * gpow (W * 2 ^ p.variableCount) = gpow p.index) :
    PlaceReads w value groups (.grouped g group.kappa window carry) p := by
  refine ⟨size, group, c, U, W, hg, nonempty, carryRead, highRead, windowRead, fitsW, by omega, dvd, ?_⟩
  have below : W * 2 ^ p.variableCount < 2 ^ 62 :=
    calc W * 2 ^ p.variableCount < 2 ^ window.length * 2 ^ p.variableCount :=
          Nat.mul_lt_mul_of_pos_right fitsW (Nat.two_pow_pos _)
      _ = 2 ^ (p.variableCount + window.length) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) fitsV
  rw [gpow, gpow, ← pow_add, ← gpow] at power
  exact (gpow_inj (by omega) (by omega) power).symm

/-- Relations that pair each element of `xs` with an element of `ys` and of `zs` pair `ys` with `zs`. -/
theorem forall₂_pair {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {T : β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, (∀ x y z, z ∈ zs → R x y → S x z → T y z) →
      List.Forall₂ R xs ys → List.Forall₂ S xs zs → List.Forall₂ T ys zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, each, .cons r rs, .cons s ss => .cons (each _ _ _ List.mem_cons_self r s)
      (forall₂_pair (fun x y z m => each x y z (List.mem_cons_of_mem _ m)) rs ss)

private theorem setIfInBounds_eq_set {α : Type} {n : Nat} (xs : Vector α n) {i : Nat} (hi : i < n) (x : α) :
    xs.setIfInBounds i x = xs.set i x hi := by
  ext j hj
  rw [Vector.getElem_setIfInBounds hj, Vector.getElem_set]

/-- Pairs of a list zipped with a longer list keep their relation with the first elements. -/
private theorem forall₂_zip_left {α β γ : Type} {R : α × β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, xs.length ≤ ys.length → List.Forall₂ R (xs.zip ys) zs →
      List.Forall₂ (fun x z => ∃ y, R (x, y) z) xs zs
  | [], _, _, _, h => by cases h; exact .nil
  | _ :: _, [], _, len, _ => by simp at len
  | _ :: _, y :: _, _, len, .cons r rs => .cons ⟨y, r⟩ (forall₂_zip_left (by simpa using len) rs)

/-- Each element of the right list is related to an element of the left list. -/
theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons r rs, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, rx⟩ := forall₂_exists_left rs y h
      exact ⟨x, List.mem_cons_of_mem _ hx, rx⟩

/-- Groups appended to a cube keep the placements bounded. -/
theorem PlacementsBound.appendGroups {P : Placements} {t : Builder} (h : PlacementsBound P t) {cube : Nat}
    (hc : cube < 3) {more : List Group} (hm : ∀ group ∈ more, ∀ c : Fin 2, ListBound group.high[c] t) :
    PlacementsBound { P with groups := P.groups.set cube (P.groups[cube] ++ more) } t := by
  refine ⟨h.kappas, h.above, fun gs mem group mg c => ?_, h.columns, h.sides, h.pushed⟩
  rw [Vector.toList_set] at mem
  rcases List.mem_or_eq_of_mem_set mem with mem | rfl
  · exact h.groups gs mem group mg c
  · rcases List.mem_append.mp mg with mg | mg
    · exact h.groups _ (by simp) group mg c
    · exact hm group mg c

/-- The bits of a candidate are boolean, and zero below `v + width` where the window above reads as `[k ≥ v]`. -/
private abbrev CandReads (w : Word → UInt64) (kappa : OneHot) (above : List Val) (width : Nat) (bits : List Val) :
    Prop :=
  (∀ b ∈ bits, eval w b = 0 ∨ eval w b = 1) ∧ ∀ v, kappa.low ≤ v → v ≤ kappa.high →
    above.map (eval w) = (List.range above.length).map (fun k => if v ≤ k then 1 else 0) →
    ∀ k b, k < v + width → bits[k]? = some b → eval w b = 0

/-- `Placements.group` appends one group to cube `cube` and gives one bounded place for each block of the run. The
place of a run of one block has an empty window and the constant carry zero. A satisfying assignment reads each place
as the stock placement of its block. The kappas are at most 32, `top` is between 1 and 32 and the run has at most `2^8`
blocks, so each exponent of `x` stays below `2^63` and two equal powers give equal exponents. -/
theorem group_checked {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s) {cube : Nat}
    (hcube : cube < 3) (first : Block) (rest : List Block) (same : ∀ b ∈ rest, b.kappa = first.kappa)
    (few : rest.length + 1 ≤ 2 ^ 8) {top : Nat} (positive : 1 ≤ top) (small : top ≤ LeanVM.Parameters.Whir.maxLogStack)
    (kappas : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
      kappa.oneHot.high ≤ LeanVM.Parameters.Whir.maxLogStack)
    (powers : ∀ b ∈ first :: rest, ValBound b.power s) :
    Checked s ((Placements.group cube (first :: rest) top).run P)
      (fun r t => PlacementsBound r.2 t ∧
        (∃ group, r.2 = { P with groups := P.groups.set cube (P.groups[cube] ++ [group]) }) ∧
        r.1.length = rest.length + 1 ∧ (∀ place ∈ r.1, PlaceBound place t) ∧
        (rest = [] → r.1 = [.grouped P.groups[cube].length first.kappa [] (.constant 0)]))
      (fun w r => ∀ value ps, KappasRead w value P → List.Forall₂ (BlockReads w value) (first :: rest) ps →
        (∀ p ∈ ps, p.index < 2 ^ 32) → List.Forall₂ (PlaceReads w value r.2.groups[cube]) r.1 ps) := by
  unfold Placements.group
  refine Checked.quietState rfl ?_
  refine Checked.liftOption fun ⟨kappa, mask, step⟩ hk => ?_
  refine Checked.quietState rfl ?_
  refine Checked.liftOption fun above ha => ?_
  dsimp -zeta only
  extract_lets width start candidate carried
  have hkappa := hP.kappas _ _ hk
  have habove := hP.above _ _ ha
  have highMax : kappa.high ≤ 32 := kappas _ _ hk
  have widthMax : width ≤ 8 := (log2Ceil_le _ 8).mpr (by simpa using few)
  replace small : top ≤ 32 := small
  have hcand : ∀ (carry length : Nat) (t : Builder), Allocated t → s.values.size ≤ t.values.size →
      Checked t ((candidate carry length).run P)
        (fun r u => r.2 = P ∧ ListBound r.1 u ∧ r.1.length = kappa.low + width + (length - (kappa.low + width)) ∧
          (start >>> width + carry) <<< (kappa.value + width) < 2 ^ length)
        (fun w r => CandReads w kappa above width r.1) := by
    intro carry length t ht st
    simp only [candidate]
    refine Checked.liftSeq ((hints_checked ht _ _ _).withFact hints_run)
      fun bits u hu tu ⟨⟨hb, hlen⟩, fits, zeros⟩ => ?_
    refine Checked.stateSeq (Checked.stateLoop _ _ (fun _ Q _ => Q = P) (fun w pre _ => ∀ k ∈ pre, ∃ a b,
        above[k - width]? = some a ∧ bits[k]? = some b ∧ (1 + eval w a) * (eval w b + 0) = 0) hu rfl
        (fun _ _ k hk => nomatch hk) fun pre k rest' Q q split hq uq hQ => ?_) (fun _ _ h => h)
      fun _ v hv uv _ => ?_
    · subst hQ
      refine Checked.liftOption fun a hav => ?_
      have haq : ValBound a q := valBound_grow (habove a (List.mem_of_getElem? hav)) (st.trans (tu.trans uq))
      refine Checked.liftSeq (add_checked hq (constant_bound 1 q) haq) fun b q₁ hq₁ sq₁ hbv => ?_
      refine Checked.liftOption fun c hc => ?_
      have hcq : ValBound c q₁ := valBound_grow (hb c (List.mem_of_getElem? hc)) (uq.trans sq₁)
      refine Checked.liftSeq (assertEqIf_checked hq₁ hbv hcq (constant_bound 0 q₁)) fun _ q₂ hq₂ _ _ => ?_
      refine Checked.pure hq₂ ⟨rfl, rfl⟩ fun w _ ⟨e, _⟩ eb prev j hj => ?_
      rcases List.mem_append.mp hj with hj | hj
      · exact prev j hj
      · obtain rfl := List.mem_singleton.mp hj
        refine ⟨a, c, hav, hc, ?_⟩
        rw [eb, eval_constant, eval_constant] at e
        exact e
    · refine Checked.pure hv ⟨rfl, listBound_grow hb uv, hlen, fits⟩ fun w _ loop boolean =>
        ⟨boolean, fun v lowV highV aboveR k b hk hbk => ?_⟩
      by_cases inside : k < kappa.low + width
      · rw [← List.getElem?_take_of_lt inside, zeros, List.getElem?_replicate] at hbk
        simp only [inside, ite_true, Option.some.injEq] at hbk
        rw [← hbk, eval_constant]
      · obtain ⟨a, b', hav, hb', e⟩ := loop k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hbk)
        have ea := congrArg (·[k - width]?) aboveR
        simp only [List.getElem?_map, hav, Option.map_some] at ea
        rw [List.getElem?_range (List.getElem?_eq_some_iff.mp hav).1] at ea
        simp only [Option.map_some, Option.some.injEq, show ¬v ≤ k - width by omega, ite_false] at ea
        rw [ea, add_zero, one_mul, add_zero] at e
        exact e
  refine Checked.stateSeq (hcand 0 top s hs (Nat.le_refl _)) (fun _ _ h => h.1)
    fun low t ht st ⟨_, hlow, lowLength, _⟩ => ?_
  extract_lets jp
  replace lowLength : low.length = kappa.low + width + (top - (kappa.low + width)) := lowLength
  have widthNil : rest = [] → width = 0 := by
    rintro rfl
    rfl
  have carriedOne : rest ≠ [] → carried = 1 := fun more => by
    have : rest.length + 1 > 1 := by
      cases rest with
      | nil => exact absurd rfl more
      | cons _ _ => simp
    simp only [carried, List.length_cons, this, ite_true]
  have carriedNil : rest = [] → carried = 0 := by
    rintro rfl
    rfl
  clear_value width start carried
  have hjp : ∀ (high : List Val) (u : Builder), Allocated u → t.values.size ≤ u.values.size → ListBound high u →
      width ≤ top → (rest = [] → high = []) →
      (rest ≠ [] → high.length = kappa.low + width + (top + 1 - (kappa.low + width))) →
      Checked u ((jp high).run P)
        (fun r t => PlacementsBound r.2 t ∧
          (∃ group, r.2 = { P with groups := P.groups.set cube (P.groups[cube] ++ [group]) }) ∧
          r.1.length = rest.length + 1 ∧ (∀ place ∈ r.1, PlaceBound place t) ∧
          (rest = [] → r.1 = [.grouped P.groups[cube].length first.kappa [] (.constant 0)]))
        (fun w r => CandReads w kappa above width high → CandReads w kappa above width low →
          ∀ value ps, KappasRead w value P → List.Forall₂ (BlockReads w value) (first :: rest) ps →
            (∀ p ∈ ps, p.index < 2 ^ 32) → List.Forall₂ (PlaceReads w value r.2.groups[cube]) r.1 ps) := by
    intro high u hu tu hhigh widthTop highNil highLength
    dsimp only [jp]
    refine Checked.liftSeq (powerOf_checked hu (listBound_grow hlow tu)) fun lowPower u₁ hu₁ su₁ hlp => ?_
    refine Checked.liftSeq (powerOf_checked hu₁ (listBound_grow hhigh su₁)) fun highPower u₂ hu₂ su₂ hhp => ?_
    have hstep : ValBound step u₂ := valBound_grow hkappa.2.2 (st.trans (tu.trans (su₁.trans su₂)))
    refine Checked.stateSeq (Checked.stateFold (List.range width) ([], step) _
      (fun pre r q => ListBound r.1 q ∧ ValBound r.2 q ∧ r.1.length = pre.length)
      (fun w pre r => r.1.map (eval w) = (List.range pre.length).map (fun m => eval w step ^ 2 ^ m) ∧
        eval w r.2 = eval w step ^ 2 ^ pre.length) hu₂ ⟨fun _ h => (nomatch h), hstep, rfl⟩
      (fun w _ => ⟨rfl, by simp⟩) fun pre m rest' b q _ hq _ ⟨hb₁, hb₂, hb₃⟩ => ?_) (fun _ _ h => h.1)
      fun ⟨steps, last⟩ u₃ hu₃ su₃ ⟨_, hsteps, _, hslen⟩ => ?_
    · refine Checked.liftSeq (mul_checked hq hb₂ hb₂) fun d q₁ hq₁ sq₁ hd => ?_
      refine Checked.pure hq₁ ⟨rfl, fun x hx => ?_, hd, by simp [hb₃]⟩ fun w _ e ⟨e₁, e₂⟩ => ⟨?_, ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact valBound_grow (hb₁ x hx) sq₁
        · rw [List.mem_singleton.mp hx]
          exact valBound_grow hb₂ sq₁
      · rw [List.map_append, e₁, List.length_append, List.length_singleton, List.range_succ, List.map_append,
          List.map_singleton, List.map_singleton, e₂]
      · rw [e, e₂, List.length_append, List.length_singleton, ← pow_two, ← pow_mul, pow_succ]
    refine Checked.quietState rfl ?_
    refine Checked.liftOption fun groups hg => ?_
    have hgroups : P.groups[cube] = groups := by
      rw [Vector.getElem?_eq_getElem hcube] at hg
      exact Option.some.inj hg
    have hlp' := valBound_grow hlp (su₂.trans su₃)
    have hhp' := valBound_grow hhp su₃
    refine Checked.stateSeq (Checked.stateMapM _
      (fun x pl q => PlaceBound pl q ∧ (rest = [] → pl = .grouped groups.length first.kappa [] (.constant 0)))
      (fun w x pl => x.1.kappa = first.kappa ∧ ∃ window carry, pl = .grouped groups.length first.kappa window carry ∧
        window.length = width ∧ (∀ b ∈ window, eval w b = 0 ∨ eval w b = 1) ∧
        (eval w carry = 0 ∨ eval w carry = 1 ∧ rest ≠ []) ∧
        (eval w carry * (eval w highPower + eval w lowPower) + eval w lowPower) *
          prodE ((window.zip steps).map fun p => 1 + eval w p.1 * (eval w p.2 + 1)) = eval w x.1.power)
      (fun _ _ _ _ h g => ⟨h.1.grow g, h.2⟩) _ hu₃ fun x hx q hq sq => ?_) (fun _ _ h => h.1)
      fun places u₄ hu₄ su₄ ⟨_, hplaces⟩ => ?_
    · obtain ⟨block, position⟩ := x
      have hblock : block ∈ first :: rest := (List.of_mem_zip hx).1
      have kappaSame : block.kappa = first.kappa := by
        rcases List.mem_cons.mp hblock with rfl | m
        · rfl
        · exact same _ m
      refine Checked.liftSeq (hints_checked hq position 0 (width + carried)) fun bits q₁ hq₁ sq₁ ⟨hb, hlen⟩ => ?_
      have hwin : ListBound (bits.take width) q₁ := fun b m => hb b (List.mem_of_mem_take m)
      refine Checked.stateSeq (Checked.stateFold ((bits.take width).zip steps) (Val.constant 1) _
        (fun _ acc q => ValBound acc q)
        (fun w pre acc => eval w acc = prodE (pre.map fun p => 1 + eval w p.1 * (eval w p.2 + 1)))
        hq₁ (constant_bound 1 q₁) (fun w _ => by simp [prodE]) fun pre pr rest' acc q' split hq' sq' hacc => ?_)
        (fun _ _ h => h.1) fun within q₂ hq₂ sq₂ ⟨_, hwithin⟩ => ?_
      · obtain ⟨bit, st'⟩ := pr
        have mem : (bit, st') ∈ (bits.take width).zip steps := by
          rw [split]
          simp
        have hbit : ValBound bit q' := valBound_grow (hwin _ (List.of_mem_zip mem).1) sq'
        have hst : ValBound st' q' := valBound_grow (hsteps _ (List.of_mem_zip mem).2) (sq.trans (sq₁.trans sq'))
        refine Checked.liftSeq (add_checked hq' hst (constant_bound 1 q')) fun a q₃ hq₃ sq₃ ha => ?_
        refine Checked.liftSeq (mul_checked hq₃ (valBound_grow hbit sq₃) ha) fun b q₄ hq₄ sq₄ hb' => ?_
        refine Checked.liftSeq (add_checked hq₄ (constant_bound 1 q₄) hb') fun c q₅ hq₅ sq₅ hc => ?_
        exact (Checked.lifted (mul_checked hq₅ (valBound_grow hacc (sq₃.trans (sq₄.trans sq₅))) hc)).imp
          (fun _ _ _ _ h => h) fun w r _ e ec eb ea prev => by
            rw [e, prev, ec, eb, ea, List.map_append, prodE, prodE, List.foldl_append]
            simp
      have bitsLength : bits.length = width + carried := by omega
      have carryBound : ValBound (bits.getD width (.constant 0)) q₂ := by
        rw [List.getD_eq_getElem?_getD]
        cases h : bits[width]? with
        | none => exact constant_bound 0 q₂
        | some b => exact valBound_grow (hb b (List.mem_of_getElem? h)) sq₂
      have grown := sq.trans (sq₁.trans sq₂)
      refine Checked.liftSeq (mux_checked hq₂ carryBound (valBound_grow hhp' grown) (valBound_grow hlp' grown))
        fun m q₃ hq₃ sq₃ hm => ?_
      refine Checked.liftSeq (mul_checked hq₃ hm (valBound_grow hwithin sq₃)) fun e q₄ hq₄ sq₄ he => ?_
      have hpower : ValBound block.power q₄ := valBound_grow (powers block hblock)
        ((st.trans (tu.trans (su₁.trans (su₂.trans su₃)))).trans (grown.trans (sq₃.trans sq₄)))
      refine Checked.liftSeq (Checked.assertEq hq₄ he hpower) fun _ q₅ hq₅ sq₅ _ => ?_
      have grown' := sq₂.trans (sq₃.trans (sq₄.trans sq₅))
      refine Checked.pure hq₅ ⟨rfl, ⟨listBound_grow hwin grown', valBound_grow carryBound (sq₃.trans (sq₄.trans sq₅))⟩,
        fun nil => ?_⟩ fun w _ eq emul emux ewithin hbool => ⟨kappaSame, _, _, rfl, ?_, fun b m => hbool b
          (List.mem_of_mem_take m), ?_, by rw [← eq, emul, emux, ewithin]⟩
      · have empty : bits = [] := List.eq_nil_of_length_eq_zero (by rw [bitsLength, widthNil nil, carriedNil nil])
        simp [empty, widthNil nil]
      · simp only [List.length_take]
        omega
      · by_cases nil : rest = []
        · left
          rw [List.getD_eq_default _ _ (by rw [bitsLength, carriedNil nil]; omega), eval_constant]
        · have inside : width < bits.length := by
            rw [bitsLength, carriedOne nil]
            omega
          rw [List.getD_eq_getElem _ _ inside]
          rcases hbool _ (List.getElem_mem inside) with h | h
          · exact .inl h
          · exact .inr ⟨h, nil⟩
    have zipLength : ((first :: rest).zip (List.range' (start % 2 ^ width) (first :: rest).length)).length =
        rest.length + 1 := by simp
    have growU := (st.trans (tu.trans (su₁.trans (su₂.trans (su₃.trans su₄)))))
    have highU : ListBound high u₄ := listBound_grow hhigh (su₁.trans (su₂.trans (su₃.trans su₄)))
    have lowU : ListBound low u₄ := listBound_grow hlow (tu.trans (su₁.trans (su₂.trans (su₃.trans su₄))))
    simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
    refine Checked.pure hu₄ ⟨?_, ⟨⟨first.kappa, width, #v[low, high]⟩, ?_⟩, hplaces.length_eq.symm.trans zipLength,
      fun pl m => ?_, fun nil => ?_⟩
      fun w _ mapR stepsR hpR lpR candH candL value ps kread blocks idx => ?_
    · rw [setIfInBounds_eq_set _ hcube, ← hgroups]
      refine (hP.grow growU).appendGroups hcube fun g m c => ?_
      obtain rfl := List.mem_singleton.mp m
      match c with
      | 0 => exact lowU
      | 1 => exact highU
    · rw [setIfInBounds_eq_set _ hcube, hgroups]
    · obtain ⟨_, _, hpl, _⟩ := forall₂_exists_left hplaces pl m
      exact hpl
    · subst nil
      obtain ⟨pl, more, ⟨_, hpl⟩, hmore, rfl⟩ := List.forall₂_cons_left_iff.mp hplaces
      rw [List.forall₂_nil_left_iff.mp hmore, hpl rfl, hgroups]
    dsimp only
    rw [Vector.getElem_setIfInBounds_self hcube]
    obtain ⟨hv, stepR⟩ := kread.1 first.kappa _ hk
    have aboveR := kread.2 first.kappa above ha
    have lowV : kappa.low ≤ value first.kappa := hv.1
    have highV : value first.kappa ≤ kappa.high := hv.high
    obtain ⟨U₀, fits₀, read₀, dvd₀, power₀⟩ := candidate_value candL.1 (candL.2 _ lowV highV aboveR) lpR
    have stepsRead : steps.map (eval w) = (List.range width).map fun m => gpow (2 ^ value first.kappa) ^ 2 ^ m := by
      rw [stepsR.1, List.length_range, stepR]
    have fits : ∀ {bits : List Val} {U : Nat}, U < 2 ^ bits.length → bits.length ≤ 62 → U < 2 ^ 62 := fun f l =>
      lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) l)
    have lowNonempty : low ≠ [] := fun e => by
      rw [e, List.length_nil] at lowLength
      omega
    refine forall₂_pair (fun x pl p mem ⟨_, kappaSame, window, carry, hpl, wlen, wbool, carryR, eqn⟩ ⟨size, power⟩ =>
        ?_)
      (forall₂_zip_left (by simp) mapR) blocks
    subst hpl
    have size' : value first.kappa = p.variableCount := kappaSame ▸ size
    obtain ⟨W, fitsW, readW, prodW⟩ := window_value wbool (by rw [stepsRead, wlen])
    rw [prodW] at eqn
    replace eqn := eqn.trans power
    rcases carryR with c0 | ⟨c1, more⟩
    · rw [c0, zero_mul, zero_add, power₀] at eqn
      exact grouped_reads List.getElem?_concat_length 0 U₀ W size' wlen.symm lowNonempty (by simp [c0]) read₀
        (by rw [← size', wlen]; exact dvd₀) (fits fits₀ (by omega)) readW fitsW (by omega) (idx p mem)
        (by rw [← size']; exact eqn)
    · obtain ⟨U₁, fits₁, read₁, dvd₁, power₁⟩ := candidate_value candH.1 (candH.2 _ lowV highV aboveR) hpR
      rw [c1, one_mul, add_assoc, LeanPcs.Field.add_self_E, add_zero, power₁] at eqn
      have hl := highLength more
      have highNonempty : high ≠ [] := fun e => by
        rw [e, List.length_nil] at hl
        omega
      exact grouped_reads List.getElem?_concat_length 1 U₁ W size' wlen.symm highNonempty (by simp [c1]) read₁
        (by rw [← size', wlen]; exact dvd₁) (fits fits₁ (by omega)) readW fitsW (by omega) (idx p mem)
        (by rw [← size']; exact eqn)
  split
  · rename_i more
    have nonnil : rest ≠ [] := by
      rintro rfl
      simp at more
    refine Checked.stateSeq (hcand 1 (top + 1) t ht st) (fun _ _ h => h.1)
      fun high u hu tu ⟨_, hhigh, highLength, guard⟩ => ?_
    have widthTop : width ≤ top := by
      have below : 2 ^ (kappa.value + width) < 2 ^ (top + 1) := lt_of_le_of_lt (by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) guard
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp below
      omega
    exact hjp high u hu tu hhigh widthTop (fun e => absurd e nonnil) fun _ => highLength
  · rename_i one
    have nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at one
    rw [pure_bind]
    exact (hjp [] t ht (Nat.le_refl _) (fun _ h => nomatch h) (by rw [widthNil nil]; omega) (fun _ => rfl)
      fun h => absurd nil h).imp (fun _ _ _ _ h => h)
      fun w r _ h => h ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ _ h => by simp at h⟩

/-- The run of one block of `Placements.group` in the stack. -/
theorem group_one : GroupOne := by
  intro qk top q Q positive small hq hQ power kappas
  refine ((group_checked hq hQ (by decide) qk [] (fun _ h => nomatch h) (by decide) positive small kappas
    fun b m => by rw [List.mem_singleton.mp m]; exact power).impBound
      fun w r t ⟨_, _, _, _, single⟩ _ reads value pq kread block idx => ?_).imp
    (fun ⟨_, R⟩ _ _ _ ⟨hb, ⟨g, e⟩, _, _, single⟩ => by
      subst e
      exact ⟨hb, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨g, rfl⟩, single rfl⟩) fun _ _ _ h => h
  have all := reads value [pq] kread (.cons block .nil) (fun p m => by rw [List.mem_singleton.mp m]; exact idx)
  rw [single rfl] at all
  exact (List.forall₂_cons.mp all).1

end VerifierCircuit.Proof
