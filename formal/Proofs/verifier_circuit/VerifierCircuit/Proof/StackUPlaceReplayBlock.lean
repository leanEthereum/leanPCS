module

public import VerifierCircuit.Proof.StackUPlaceReplaySteps
public import VerifierCircuit.Proof.StackUPlaceReplayCells
public import VerifierCircuit.Proof.SizesULogReplay
import VerifierCircuit.Proof.StackUGroup
import Batteries.Control.Lemmas
import LeanPcs.Field

/-! # The honest candidates and places of a group

A candidate of a group (`groupCandidate_honestly`) and the place of one block of its run (`groupBlock_honestly`)
record for any hints. Their checks hold where the windows above, the candidate powers, the steps and the power of the
block read their honest values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow prodE)

/-- A power of bits that read as the bits of `N` reads as `x^N`. -/
theorem powerOf_eval {w : Word → UInt64} {bits : List Val} {p : Val} {N n : Nat}
    (read : bits.map (eval w) = natBits N n) (fits : N < 2 ^ n)
    (product : eval w p = prodE (((bits.map (eval w)).zipIdx).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1))) :
    eval w p = gpow N := by
  have whole := power_of_bits 0 n N (Nat.mod_one _) (by simpa using fits)
  rw [Nat.shiftRight_zero, selectorPoint_natBits] at whole
  rw [product, read]
  exact whole

/-- Window bits that read as the bits of `W`, with the steps `x^(2^(v + m))`, give the weight `x^(W 2^v)`. -/
private theorem windowWeight_value {w : Word → UInt64} {window steps : List Val} {v W : Nat}
    (read : window.map (eval w) = natBits W window.length) (fits : W < 2 ^ window.length)
    (hsteps : steps.map (eval w) = (List.range window.length).map fun m => gpow (2 ^ (v + m))) :
    prodE ((window.zip steps).map fun p => 1 + eval w p.1 * (eval w p.2 + 1)) = gpow (W * 2 ^ v) := by
  have power := power_of_bits v window.length (W * 2 ^ v) (Nat.mul_mod_left _ _) (by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ v)]
    exact Nat.mul_lt_mul_of_pos_right fits (Nat.two_pow_pos v))
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _), selectorPoint_natBits, ← read] at power
  rw [← power, zip_steps w v window steps 0 (by rw [hsteps, List.range_eq_range']), Nat.add_zero]

/-- The first `w` bits of `N` are the bits of `N % 2^w`. -/
private theorem natBits_take (N w c : Nat) : (natBits N (w + c)).take w = natBits (N % 2 ^ w) w := by
  unfold natBits
  rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_add_right _ _)]
  refine List.map_congr_left fun k hk => ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hk), Bool.true_and]

/-- A mux at the constant zero records nothing and gives its second value. -/
private theorem mux_zero_run (on off : Val) (s : Builder) : (mux (.constant 0) on off).run s = some (off, s) := by
  have ne : Val.constant 0 ≠ Val.constant 1 := by simp [Val.constant]
  simp [mux, ne]

/-- The candidate of a group holds hints of the bits of `N` from `start` on, each checked against the window above. -/
theorem groupCandidate_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {P : Placements}
    (N start length width : Nat) (ks : List Nat) {above : List Val} (ha : ListBound above s)
    (fits : N < 2 ^ length) (aligned : N % 2 ^ start = 0)
    (inside : ∀ k ∈ ks, start ≤ k ∧ k < length ∧ k - width < above.length)
    (aboveRead : ∀ w, Agrees w s → pre w → ∀ k ∈ ks, N.testBit k → ∀ a, above[k - width]? = some a → eval w a = 1) :
    Honestly s ((do
        let bits ← liftM (Universal.hints N start length)
        forIn ks PUnit.unit fun k _ => do
          let a ← liftM above[k - width]?
          let a ← liftM ((Val.constant 1).add a)
          let bit ← liftM bits[k]?
          liftM (assertEqIf a bit (Val.constant 0))
          pure (ForInStep.yield PUnit.unit)
        pure bits : StateT Placements Build (List Val)).run P)
      (fun r t => r.2 = P ∧ ListBound r.1 t ∧ ∃ ids : List Word,
        r.1 = List.replicate start (.constant 0) ++ ids.map Val.ofWord ∧ ids.length = length - start)
      (fun w r => r.1.map (eval w) = natBits N (start + (length - start))) pre := by
  refine Honestly.liftSeq (hints_honestly hs N start length fits aligned) fun bits t ht kt ⟨hb, ids, hbits, hlen⟩ => ?_
  subst hbits
  refine Honestly.stateSeq (Honestly.stateLoop ks _ (fun _ Q _ => Q = P) ht rfl
    fun done k rest Q q split hq kq hQ => ?_) fun r u hu ku hr => ?_
  · subst hQ
    have hk := inside k (by rw [split]; simp)
    obtain ⟨a, haq⟩ : ∃ a, above[k - width]? = some a := ⟨_, List.getElem?_eq_getElem hk.2.2⟩
    refine Honestly.stateOption haq ?_
    have haq' : ValBound a q := valBound_grow (ha a (List.mem_of_getElem? haq)) (kt.size.trans kq.size)
    refine Honestly.liftSeq (Honestly.ofCheckedReplay (add_checked hq (constant_bound 1 q) haq')
      (add_replay hq _ _ (constant_bound 1 q) haq')) fun sel q₁ hq₁ kq₁ ⟨hsel, _⟩ => ?_
    have at_k : (List.replicate start (Val.constant 0) ++ ids.map Val.ofWord)[k]? =
        some (Val.ofWord (ids[k - start]'(by omega))) := by
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]
      rfl
    refine Honestly.stateOption at_k ?_
    have hi : ids[k - start]'(by omega) < q₁.values.size := by
      have hv := hb _ (List.mem_of_getElem? at_k) _ rfl
      exact Nat.lt_of_lt_of_le (hv _ (by simp)) (kq.size.trans kq₁.size)
    refine Honestly.liftSeq (candidateBit_honestly hq₁ hsel hi fun w hw ⟨⟨hpre, read⟩, e⟩ => ?_)
      fun _ q₂ hq₂ _ _ => Honestly.pure hq₂ ⟨rfl, rfl⟩ fun _ _ _ => trivial
    have agrees := (kt.trans (kq.trans kq₁)).agrees hw
    have bit : eval w (Val.ofWord (ids[k - start]'(by omega))) = if N.testBit k then 1 else 0 := by
      have e' := congrArg (·[k]?) read
      simp only [List.getElem?_map, at_k, Option.map_some, natBits,
        List.getElem?_range (show k < start + (length - start) by omega)] at e'
      exact Option.some.inj e'
    rw [e, bit, eval_constant]
    by_cases tb : N.testBit k
    · rw [aboveRead w agrees hpre k (by rw [split]; simp) tb a haq, LeanPcs.Field.add_self_E]
      simp
    · simp [tb]
  · obtain ⟨_, Q⟩ := r
    simp only at hr
    subst hr
    exact Honestly.pure hu ⟨rfl, listBound_grow hb ku.size, ids, rfl, hlen⟩ fun _ _ h => h.1.2

/-- The mux of the candidates at the carry bit `position / 2^width` reads as the candidate of the carry. -/
private theorem mux_value {w : Word → UInt64} {carry on off : Val} {A v width position : Nat}
    (bit : eval w carry = if position.testBit width then 1 else 0) (small : position < 2 ^ (width + 1))
    (onValue : eval w on = gpow ((A + 1) <<< (v + width))) (offValue : eval w off = gpow (A <<< (v + width))) :
    eval w carry * (eval w on + eval w off) + eval w off = gpow ((A + position / 2 ^ width) <<< (v + width)) := by
  have div : position / 2 ^ width = if position.testBit width then 1 else 0 := by
    have : position / 2 ^ width < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    rw [Nat.testBit_eq_decide_div_mod_eq]
    generalize position / 2 ^ width = d at this ⊢
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> decide
  rw [bit, div, onValue, offValue]
  split
  · rw [one_mul, add_assoc, LeanPcs.Field.add_self_E, add_zero]
  · rw [zero_mul, zero_add, Nat.add_zero]

/-- The place of a block at `position` in a group of candidates `lP` and `hP`, whose window has `width` bits and
whose carry has `carried ≤ 1` bits. It records for any hints where the first step is not the constant 1, the carry
makes the mux new, and a block of a run of one with the constant candidate 1 has the constant power 1. Its check holds
where the candidates read `x^(A 2^(v + width))` and `x^((A + 1) 2^(v + width))`, the steps read `x^(2^(v + m))` and
the power of the block reads `x^index` for the index `(A + c) 2^(v + width) + W 2^v` of its carry `c` and window `W`. -/
theorem groupBlock_honestly {q : Builder} (hq : Allocated q) {pre : (Word → UInt64) → Prop} (Q : Placements)
    (group : Nat) (source : Source) (block : Block) {position width carried A v n : Nat} {steps : List Val}
    {lP hP : Val} (hsteps : ListBound steps q) (stepsLen : steps.length = width)
    (stepsHead : ∀ x ∈ steps.head?, x ≠ .constant 1) (hlP : ValBound lP q) (hhP : ValBound hP q)
    (hpow : ValBound block.power q) (carriedLe : carried ≤ 1) (posFits : position < 2 ^ (width + carried))
    (lPone : OneOrCells lP) (lPold : lP = .constant 1 ∨ ∃ y, lP.cells = some y ∧ y[0] < n)
    (hPnew : carried = 1 → NewCells n hP) (nq : n ≤ q.values.size)
    (fixedOne : carried = 0 → width = 0 → lP = .constant 1 → block.power.cells = none →
      block.power = .constant 1)
    (values : ∀ w, Agrees w q → pre w → eval w lP = gpow (A <<< (v + width)) ∧
      (carried = 1 → eval w hP = gpow ((A + 1) <<< (v + width))) ∧
      steps.map (eval w) = (List.range width).map (fun m => gpow (2 ^ (v + m))) ∧
      eval w block.power = gpow ((A + position / 2 ^ width) <<< (v + width) + position % 2 ^ width * 2 ^ v)) :
    Honestly q ((do
        let bits ← Universal.hints position 0 (width + carried)
        let (window, carry) := (bits.take width, bits.getD width (.constant 0))
        let within ← (window.zip steps).foldlM (fun within (bit, step) => do
          within.mul (← (Val.constant 1).add (← bit.mul (← step.add (.constant 1))))) (Val.constant 1)
        (← (← mux carry hP lP).mul within).assertEq block.power
        return Place.grouped group source window carry : StateT Placements Build Place).run Q)
      (fun r u => r.2 = Q ∧ PlaceBound r.1 u ∧ ∃ window carry,
        r.1 = .grouped group source window carry ∧ window.length = width) (fun _ _ => True) pre := by
  refine Honestly.liftSeq (hints_honestly hq position 0 (width + carried) posFits (Nat.mod_one _))
    fun bits q₁ hq₁ kq₁ ⟨hbits, ids, hbitsE, hidsLen⟩ => ?_
  simp only [List.replicate_zero, List.nil_append, Nat.sub_zero] at hbitsE hidsLen
  have bitsLen : bits.length = width + carried := by rw [hbitsE, List.length_map, hidsLen]
  have takeLen : (bits.take width).length = width := by rw [List.length_take, bitsLen]; omega
  have hstepsq : ListBound steps q₁ := listBound_grow hsteps kq₁.size
  refine Honestly.stateSeq (Honestly.stateFold ((bits.take width).zip steps) (Val.constant 1) _
    (fun done acc q' => ValBound acc q' ∧ OneOrCells acc ∧ (done = [] → acc = .constant 1) ∧
      ((∃ x ∈ done, x.2 ≠ .constant 1) → acc.cells.isSome))
    (fun w done acc => eval w acc = prodE (done.map fun p => 1 + eval w p.1 * (eval w p.2 + 1)))
    hq₁ (by refine ⟨constant_bound 1 q₁, .inl rfl, fun _ => rfl, fun ⟨_, h, _⟩ => by simp at h⟩)
    (fun w _ _ => by simp [prodE]) ?_) fun r q₂ hq₂ kq₂ ⟨hr, hwithin, withinOne, _, withinCells⟩ => ?_
  · intro done x rest' acc q' split hq' kq' hacc'
    obtain ⟨hacc, accOne, -, accCells⟩ := hacc'
    have hxmem : x ∈ (bits.take width).zip steps := by rw [split]; simp
    obtain ⟨i, hxi, hilt⟩ : ∃ i, x.1 = Val.ofWord i ∧ i < q'.values.size := by
      have h1 := List.mem_of_mem_take (List.of_mem_zip hxmem).1
      have hv := hbits _ h1
      rw [hbitsE] at h1
      obtain ⟨i, -, e⟩ := List.mem_map.mp h1
      rw [← e] at hv
      exact ⟨i, e.symm, Nat.lt_of_lt_of_le (hv _ rfl i (by simp)) kq'.size⟩
    have hx2 : ValBound x.2 q' := valBound_grow (hstepsq _ (List.of_mem_zip hxmem).2) kq'.size
    refine Honestly.liftSeq ((Honestly.ofCheckedReplay (add_checked hq' hx2 (constant_bound 1 q'))
      (add_replay hq' _ _ hx2 (constant_bound 1 q'))).withRun fun _ _ h => (Pins.add_none_right h rfl).1)
      fun a q₃ hq₃ kq₃ ⟨⟨ha', _⟩, ea⟩ => ?_
    have hx1 : ValBound x.1 q₃ := by
      rw [hxi]
      exact ofWord_bound hq₃ (Nat.lt_of_lt_of_le hilt kq₃.size)
    refine Honestly.liftSeq ((Honestly.ofCheckedReplay (mul_checked hq₃ hx1 ha') (mul_replay hq₃ _ _ hx1 ha')).withRun
      fun v _ h => bitMul_cells (a := a) (v := v) hq₃.size (by rw [hxi] at h; exact h))
      fun b q₄ hq₄ kq₄ ⟨⟨hb', _⟩, bcells⟩ => ?_
    refine Honestly.liftSeq ((Honestly.ofCheckedReplay (add_checked hq₄ (constant_bound 1 q₄) hb')
      (add_replay hq₄ _ _ (constant_bound 1 q₄) hb')).withRun fun _ _ h => (Pins.add_none_left h rfl).1)
      fun c q₅ hq₅ kq₅ ⟨⟨hc', _⟩, ec⟩ => ?_
    have hacc5 : ValBound acc q₅ := valBound_grow hacc (kq₃.trans (kq₄.trans kq₅)).size
    have cOne : OneOrCells c := by
      rw [ec]
      rcases bcells.1 with e | e
      · left
        rw [e]
        simp [Val.constant]
      · exact .inr e
    have aNe : x.2 ≠ .constant 1 → a ≠ .constant 0 := fun ne e => ne (by
      rw [ea] at e
      simp only [Val.constant, Val.mk.injEq] at e
      rw [show x.2 = ⟨x.2.cells, x.2.offset⟩ from rfl, e.1, CharTwo.add_eq_zero.mp e.2]
      rfl)
    refine (Honestly.lifted Q ((Honestly.ofCheckedReplay (mul_checked hq₅ hacc5 hc')
      (mul_replay hq₅ _ _ hacc5 hc')).withRun fun _ _ h => oneOrCells_mul hq₅.size h accOne cOne)).imp
      (fun _ _ h => h) (fun r _ _ _ h => ?_) fun w r _ hp h => ?_
    · obtain ⟨hr, ⟨hm, _⟩, mOne, mCells⟩ := h
      refine ⟨hr, hm, mOne, fun e => by simp at e, fun ⟨y, hy, ne⟩ => mCells ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact .inl (accCells ⟨y, hy, ne⟩)
      · rw [List.mem_singleton.mp hy] at ne
        rw [ec]
        exact .inr (bcells.2 (aNe ne))
    · obtain ⟨⟨⟨⟨_, R0⟩, ra⟩, rb⟩, rc⟩ := hp
      show eval w r.1 = prodE ((done ++ [x]).map fun p => 1 + eval w p.1 * (eval w p.2 + 1))
      rw [h, R0, rc, rb, ra, List.map_append, prodE, prodE, List.foldl_append]
      simp
  obtain ⟨within, Q₂⟩ := r
  dsimp only at hr hwithin withinOne withinCells
  subst hr
  have carryZero : carried = 0 → bits.getD width (.constant 0) = .constant 0 := fun c0 => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bitsLen, c0]; omega), Option.getD_none]
  have carryWord : carried = 1 → ∃ i, bits.getD width (.constant 0) = Val.ofWord i := fun c1 => by
    have lt : width < ids.length := by rw [hidsLen, c1]; omega
    refine ⟨ids[width], ?_⟩
    rw [List.getD_eq_getElem?_getD, hbitsE, List.getElem?_map, List.getElem?_eq_getElem lt]
    rfl
  have carryB : ValBound (bits.getD width (.constant 0)) q₂ := by
    rw [List.getD_eq_getElem?_getD]
    cases e : bits[width]? with
    | none => exact constant_bound 0 q₂
    | some b => exact valBound_grow (hbits b (List.mem_of_getElem? e)) kq₂.size
  have grow : q.values.size ≤ q₂.values.size := (kq₁.trans kq₂).size
  have hlP₂ := valBound_grow hlP grow
  have hhP₂ := valBound_grow hhP grow
  have muxFact : ∀ m t', (mux (bits.getD width (.constant 0)) hP lP).run q₂ = some (m, t') →
      (carried = 1 → m.cells.isSome) ∧ (carried = 0 → m = lP) := by
    intro m t' h
    refine ⟨fun c1 => ?_, fun c0 => ?_⟩
    · obtain ⟨i, ei⟩ := carryWord c1
      exact mux_cells hq₂.size h (by rw [ei]; rfl) (hPnew c1) lPold (nq.trans grow)
    · rw [carryZero c0, mux_zero_run] at h
      exact (Prod.mk.inj (Option.some.inj h)).1.symm
  refine Honestly.liftSeq ((Honestly.ofCheckedReplay (mux_checked hq₂ carryB hhP₂ hlP₂)
    (mux_replay hq₂ carryB hhP₂ hlP₂)).withRun muxFact) fun m q₃ hq₃ kq₃ ⟨⟨hm, _⟩, mFact⟩ => ?_
  have mOne : OneOrCells m := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carriedLe with c0 | c1
    · rw [mFact.2 c0]
      exact lPone
    · exact .inr (mFact.1 c1)
  have hwithin₃ := valBound_grow hwithin kq₃.size
  refine Honestly.liftSeq ((Honestly.ofCheckedReplay (mul_checked hq₃ hm hwithin₃)
    (mul_replay hq₃ _ _ hm hwithin₃)).withRun fun _ _ h => oneOrCells_mul hq₃.size h mOne withinOne)
    fun lhs q₄ hq₄ kq₄ ⟨⟨hlhs, _⟩, lhsOne, lhsCells⟩ => ?_
  have hpow₄ : ValBound block.power q₄ := valBound_grow hpow (kq₁.trans (kq₂.trans (kq₃.trans kq₄))).size
  refine Honestly.liftSeq (assertEq_honestly hq₄ hlhs hpow₄ ?ok ?eq) fun _ q₅ hq₅ kq₅ _ => ?_
  case ok =>
    by_cases lc : lhs.cells.isSome
    · exact .inr (.inl lc)
    by_cases pc : block.power.cells.isSome
    · exact .inr (.inr pc)
    have c0 : carried = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carriedLe with c0 | c1
      · exact c0
      · exact absurd (lhsCells (.inl (mFact.1 c1))) lc
    have w0 : width = 0 := by
      by_contra ne
      have pos : 0 < ((bits.take width).zip steps).length := by
        rw [List.length_zip, takeLen, stepsLen]
        omega
      refine lc (lhsCells (.inr (withinCells ⟨_, List.getElem_mem pos, ?_⟩)))
      rw [List.getElem_zip]
      exact stepsHead _ (by
        rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [stepsLen]; omega)])
    have lP1 : lP = .constant 1 := by
      rcases lPone with e | e
      · exact e
      · exact absurd (lhsCells (.inl (by rw [mFact.2 c0]; exact e))) lc
    left
    rw [lhsOne.resolve_right lc, fixedOne c0 w0 lP1 (by simpa using pc)]
  case eq =>
    intro w hw ⟨⟨⟨⟨hpre, rbits⟩, rwithin⟩, rmux⟩, rmul⟩
    obtain ⟨lPv, hPv, stepsRead, powerRead⟩ :=
      values w ((kq₁.trans (kq₂.trans (kq₃.trans kq₄))).agrees hw) hpre
    have windowRead : (bits.take width).map (eval w) =
        natBits (position % 2 ^ width) (bits.take width).length := by
      rw [List.map_take, rbits, takeLen, Nat.zero_add, Nat.sub_zero, natBits_take]
    have withinV : eval w within = gpow (position % 2 ^ width * 2 ^ v) :=
      rwithin.trans (windowWeight_value windowRead (by rw [takeLen]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
        (by rw [takeLen]; exact stepsRead))
    have mV : eval w m = gpow ((A + position / 2 ^ width) <<< (v + width)) := by
      rw [rmux]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carriedLe with c0 | c1
      · have small : position < 2 ^ width := by rw [c0, Nat.add_zero] at posFits; exact posFits
        rw [carryZero c0, eval_constant, zero_mul, zero_add, lPv, Nat.div_eq_of_lt small, Nat.add_zero]
      · have lt : width < bits.length := by rw [bitsLen, c1]; omega
        refine mux_value ?_ (by rw [c1] at posFits; exact posFits) (hPv c1) lPv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
        have e := congrArg (·[width]?) rbits
        simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, natBits,
          List.getElem?_range (show width < 0 + (width + carried - 0) by omega)] at e
        exact Option.some.inj e
    rw [rmul, mV, withinV, powerRead]
    simp only [gpow, ← pow_add]
  exact Honestly.pure hq₅ ⟨rfl, ⟨fun x hx => valBound_grow (hbits x (List.mem_of_mem_take hx))
    (kq₂.trans (kq₃.trans (kq₄.trans kq₅))).size, valBound_grow carryB (kq₃.trans (kq₄.trans kq₅)).size⟩,
    _, _, rfl, takeLen⟩ fun _ _ _ => trivial

end VerifierCircuit.Proof
