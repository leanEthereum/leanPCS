module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.BusOffsetsPower
public import VerifierCircuit.Proof.BusOffsetsStack
import VerifierCircuit.Proof.SizesUBaseReplay
import LeanPcs.Field

/-! # The stack log and the lanes of a total

`exponentBits` reads as the bits of the exponent of its power (`exponentBits_checked`). `logSize` reads its one-hot
as the stack log of the total `T` and its bits as the bits of `T - 1` (`logSize_checked`). `lanes` reads its one-hot
as the level-0 lanes of `T` (`lanes_checked`), because the lanes of each total of the range lie between the least and
the largest value of the Spec (`lanes_between`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow prodE committedLanes)
open LeanVM.Parameters.Whir (minLogStack maxLogStack initialFold)

private theorem Checked.value {α : Type} {s : Builder} {v : Val} {f : E → Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (h : Checked s (f (v.assigned (s.values[·]!))) B P) :
    Checked s (v.value >>= f) B P :=
  ⟨fun he => h.check (by simpa [Val.value, StateT.run_bind] using he)⟩

private theorem Checked.option {α β : Type} {s : Builder} {o : Option α} {f : α → Build β}
    {B : β → Builder → Prop} {P : (Word → UInt64) → β → Prop} (h : ∀ x, o = some x → Checked s (f x) B P) :
    Checked s (liftM o >>= f) B P := by
  constructor
  intro a t he
  rw [StateT.run_bind] at he
  obtain ⟨⟨x, u⟩, hx, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ : o = some x ∧ u = s := by cases o <;> cases hx; exact ⟨rfl, rfl⟩
  exact (h x rfl).check he

private theorem Checked.lift {α : Type} {s : Builder} (hs : Allocated s) {o : Option α} {B : α → Builder → Prop}
    (hb : ∀ x, o = some x → B x s) : Checked s (liftM o) B (fun _ x => o = some x) := by
  rw [← bind_pure (liftM o : Build α)]
  exact Checked.option fun x hx => Checked.pure hs (hb x hx) fun _ _ => hx

private theorem gen_ne_zero : gen ≠ 0 := fun h =>
  LeanVM.Parameters.g_ne_zero (LeanVM.Parameters.ofK_injective (h.trans LeanVM.Parameters.ofK_zero.symm))

/-- `x^T / x` as a power of `x` below its order. -/
theorem gpow_mul_inv (T : Nat) : gpow T * gen⁻¹ = gpow (if T = 0 then 2 ^ 64 - 2 else T - 1) := by
  split
  · rename_i zero
    subst zero
    rw [gpow, pow_zero, one_mul]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [gpow, ← pow_succ, show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 from rfl, show gen = ofK g from rfl,
      ← LeanVM.Parameters.ofK_pow, LeanVM.Parameters.g_pow_card_sub_one, LeanVM.Parameters.ofK_one]
  · rw [gpow, gpow, show T = T - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel, mul_assoc,
      mul_inv_cancel₀ gen_ne_zero, mul_one]

theorem gpow_inj {a b : Nat} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) (h : gpow a = gpow b) : a = b := by
  apply LeanVM.Parameters.gpow_injOn ha hb
  apply LeanVM.Parameters.ofK_injective
  change ofK g ^ _ = ofK g ^ _ at h
  rwa [← LeanVM.Parameters.ofK_pow, ← LeanVM.Parameters.ofK_pow] at h

private theorem log2Ceil_mono {a b : Nat} (h : a ≤ b) : log2Ceil a ≤ log2Ceil b :=
  (log2Ceil_le _ _).mpr (h.trans ((log2Ceil_le _ _).mp (Nat.le_refl _)))

private theorem max_log2Ceil_le {floor k : Nat} (t : Nat) (hk : floor ≤ k) :
    max floor (log2Ceil t) ≤ k ↔ t ≤ 2 ^ k := by
  rw [max_le_iff, log2Ceil_le]
  exact and_iff_right hk

/-- The hints are bits. -/
theorem hints_checked {s : Builder} (hs : Allocated s) (value start stop : Nat) :
    Checked s (Universal.hints value start stop)
      (fun bits t => ListBound bits t ∧ bits.length = start + (stop - start))
      (fun w bits => ∀ b ∈ bits, eval w b = 0 ∨ eval w b = 1) := by
  unfold Universal.hints
  refine Checked.guard fun _ => ?_
  refine Checked.seq (booleans_checked hs _) fun bits t ht st ⟨ids, hids, hlen, hb⟩ => ?_
  refine Checked.pure ht ⟨fun v hv => ?_, ?_⟩ fun w base ⟨ids', hbits', bit⟩ b hb => ?_
  · rcases List.mem_append.mp hv with hv | hv
    · obtain rfl := List.eq_of_mem_replicate hv
      exact constant_bound 0 t
    · subst hids
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound ht (hb i hi)
  · simp [hids, hlen]
  · rcases List.mem_append.mp hb with hb | hb
    · obtain rfl := List.eq_of_mem_replicate hb
      simp
    · rw [hbits'] at hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rw [ofWord_eval w base.zero]
      rcases bit i hi with h | h <;> rw [h] <;> simp [LeanVM.Parameters.ofK_zero, LeanVM.Parameters.ofK_one]

private theorem powerOf_fold (xs : List (Val × Nat)) {s : Builder} (hs : Allocated s) (acc : Val)
    (ha : ValBound acc s) (hx : ∀ p ∈ xs, ValBound p.1 s) :
    Checked s (xs.foldlM (fun power (bit, k) => do
      power.mul (← (Val.constant 1).add (← bit.mul (.constant (gpow (2 ^ k) + 1))))) acc) ValBound
      (fun w p => eval w p = (xs.map fun (b, k) => 1 + eval w b * (gpow (2 ^ k) + 1)).foldl (· * ·) (eval w acc)) := by
  induction xs generalizing s acc with
  | nil => exact Checked.pure hs ha fun _ _ => rfl
  | cons x xs ih =>
    obtain ⟨b, k⟩ := x
    rw [List.foldlM_cons]
    simp only [bind_assoc]
    refine Checked.seq (mul_checked hs (hx _ List.mem_cons_self) (constant_bound _ s)) fun m t ht st hm => ?_
    refine Checked.seq (add_checked ht (constant_bound 1 t) hm) fun a u hu tu hau => ?_
    refine Checked.seq (mul_checked hu (valBound_grow ha (st.trans tu)) hau) fun p v hv uv hp => ?_
    refine (ih hv p hp fun q hq => valBound_grow (hx q (List.mem_cons_of_mem _ hq)) (st.trans (tu.trans uv))).imp
      (fun _ _ _ _ h => h) fun w r _ e e₃ e₂ e₁ => ?_
    rw [e, e₃, e₂, e₁, List.map_cons, List.foldl_cons, eval_constant, eval_constant]

/-- `powerOf` reads as the product `Π (1 + b_k (x^(2^k) + 1))`. -/
theorem powerOf_checked {s : Builder} (hs : Allocated s) {bits : List Val} (hb : ListBound bits s) :
    Checked s (Universal.powerOf bits) ValBound
      (fun w p => eval w p = prodE (((bits.map (eval w)).zipIdx).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1))) := by
  unfold Universal.powerOf
  refine (powerOf_fold _ hs _ (constant_bound 1 s) fun p hp => hb _ (List.fst_mem_of_mem_zipIdx hp)).imp
    (fun _ _ _ _ h => h) fun w p _ e => ?_
  rw [e, prodE, eval_constant, List.zipIdx_map, List.map_map]
  rfl

/-- The selector point of `N` is its bits. -/
theorem selectorPoint_natBits (N n : Nat) : LeanVM.Protocol.Verifier.selectorPoint N n = natBits N n := by
  unfold LeanVM.Protocol.Verifier.selectorPoint natBits
  apply List.map_congr_left
  intro k _
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (N >>> k) with h | h <;> rw [h] <;> rfl

/-- The bits read as the bits of the exponent `N` of the power, where `N` is below the order of `x`. A constant power
gives the constant bits of `exponent`, and else the hints are bound by `powerOf`. -/
theorem exponentBits_checked {s : Builder} (hs : Allocated s) {power : Val} (hp : ValBound power s)
    (exponent start stop : Nat) (ordered : start ≤ stop) (small : stop ≤ 63) :
    Checked s (Universal.exponentBits power exponent start stop)
      (fun bits t => ListBound bits t ∧ bits.length = stop)
      (fun w bits => ∀ N, N < 2 ^ 64 - 1 → eval w power = gpow N →
        N < 2 ^ stop ∧ bits.map (eval w) = natBits N stop) := by
  have room : 2 ^ stop < 2 ^ 64 - 1 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) small) (by decide)
  unfold Universal.exponentBits
  refine Checked.value ?_
  split
  · rename_i constant
    refine Checked.value (Checked.guard fun ⟨fits, value⟩ => Checked.pure hs ⟨?_, by simp⟩ fun w _ N bound read => ?_)
    · intro v hv
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
      exact constant_bound _ s
    · rw [constant, eval_constant] at read
      obtain rfl := gpow_inj (by omega) bound (value.symm.trans read)
      exact ⟨fits, by simp [natBits, Function.comp_def]⟩
  · refine Checked.seq (hints_checked hs exponent start stop) fun bits t ht st ⟨hb, hlen⟩ => ?_
    refine Checked.seq (powerOf_checked ht hb) fun p u hu tu hpu => ?_
    refine Checked.seq (Checked.assertEq hu hpu (valBound_grow hp (st.trans tu))) fun _ v hv uv _ => ?_
    refine Checked.pure hv ⟨listBound_grow hb (tu.trans uv), by omega⟩ fun w _ same product boolean N bound read => ?_
    have length : (bits.map (eval w)).length = stop := by simp [hlen]; omega
    obtain ⟨point, -, fits⟩ := bits_of_power 0 N (bits.map (eval w)) (by simpa using boolean)
      (by omega) bound (by rw [← product, same, read])
    rw [length, Nat.zero_add] at fits
    rw [length, Nat.shiftRight_zero, selectorPoint_natBits] at point
    exact ⟨fits, point⟩

/-- The running products of `1 + b_k` from the top index down, each pushed to the front. -/
private theorem products_checked (bits : List Val) (ks : List Nat) {s : Builder} (hs : Allocated s)
    (hb : ListBound bits s) (init : List Val × Val) (hi : ListBound init.1 s) (hp : ValBound init.2 s) :
    Checked s (ks.foldlM (fun (below, product) k => do
        let product ← product.mul (← (Val.constant 1).add (← liftM bits[k]?))
        return (product :: below, product)) init)
      (fun r t => ListBound r.1 t ∧ ValBound r.2 t ∧ r.1.length = init.1.length + ks.length)
      (fun w r => (r.1.map (eval w), eval w r.2) = ks.foldl (fun (l, a) k =>
        (a * (1 + (bits.map (eval w)).getD k 0) :: l, a * (1 + (bits.map (eval w)).getD k 0)))
        (init.1.map (eval w), eval w init.2)) := by
  induction ks generalizing s init with
  | nil => exact Checked.pure hs ⟨hi, hp, by simp⟩ fun _ _ => rfl
  | cons k ks ih =>
    obtain ⟨below, product⟩ := init
    rw [List.foldlM_cons]
    simp only [bind_assoc]
    refine Checked.option fun x hx => ?_
    have hxb : ValBound x s := hb x (List.mem_of_getElem? hx)
    refine Checked.seq (add_checked hs (constant_bound 1 s) hxb) fun a t ht st ha => ?_
    refine Checked.seq (mul_checked ht (valBound_grow hp st) ha) fun p u hu tu hpu => ?_
    simp only [pure_bind]
    refine (ih hu (listBound_grow hb (st.trans tu)) (p :: below, p) (fun v hv => ?_) hpu).imp
      (fun r q _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, by simp only [List.length_cons] at h₃ ⊢; omega⟩) fun w r _ e e₂ e₁ => ?_
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hpu
      · exact valBound_grow (hi v hv) (st.trans tu)
    · rw [e, List.foldl_cons]
      simp [e₂, e₁, List.getD_eq_getElem?_getD, List.getElem?_map, hx]

private theorem products_value (Q B : Nat → E) (low n : Nat)
    (step : ∀ k, low ≤ k → k < low + n → Q (k + 1) * (1 + B k) = Q k) (top : Q (low + n) = 1) :
    (List.range' low n).reverse.foldl (fun (l, a) k => (a * (1 + B k) :: l, a * (1 + B k)))
      (([] : List E), (1 : E)) = ((List.range' low n).map Q, Q low) := by
  induction n generalizing low with
  | zero => simp [← top]
  | succ n ih =>
    rw [List.range'_succ, List.reverse_cons, List.foldl_append,
      ih (low + 1) (fun k h₁ h₂ => step k (by omega) (by omega)) (by rw [← top]; congr 1; omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, step low (Nat.le_refl _) (by omega)]

private theorem zip_range' (Q : Nat → E) (low m : Nat) :
    (((List.range' low (m + 1)).map Q).zip ((List.range' (low + 1) m).map Q)).map (fun p => p.1 + p.2) =
      (List.range' low m).map fun k => Q k + Q (k + 1) := by
  induction m generalizing low with
  | zero => simp
  | succ m ih =>
    have step := ih (low + 1)
    simp only [List.range'_succ, List.map_cons, List.zip_cons_cons] at step ⊢
    rw [step]

private theorem steps_indicator (low m v : Nat) (lowV : low ≤ v) :
    (if v ≤ low then (1 : E) else 0) ::
      (List.range' low m).map (fun k => (if v ≤ k then (1 : E) else 0) + if v ≤ k + 1 then 1 else 0) =
      indicator (m + 1) (v - low) := by
  rw [indicator, List.range_succ_eq_map, List.map_cons, List.map_map, List.range'_eq_map_range, List.map_map]
  congr 1
  · split_ifs <;> first | omega | rfl
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    split_ifs <;> first | omega | simp [LeanPcs.Field.add_self_E]

/-- The one-hot reads as `max floor (log2Ceil T)` and the bits as the bits of `T - 1`, for each total `T` from
`total.low` on whose power is `total.power`. The width of the bits bounds `T`. -/
theorem logSize_checked {s : Builder} (hs : Allocated s) {total : Universal.Total} (hp : ValBound total.power s)
    (floor : Nat) (small : max floor (log2Ceil total.high) ≤ 63) :
    Checked s (Universal.logSize total floor)
      (fun (o, bits) t => OneHotBound o t ∧ ListBound bits t ∧ o.low = max floor (log2Ceil total.low) ∧
        bits.length = max floor (log2Ceil total.high))
      (fun w (o, bits) => ∀ T, total.low ≤ T → T < 2 ^ 64 → eval w total.power = gpow T →
        T ≤ 2 ^ bits.length ∧ OneHotReads w o (max floor (log2Ceil T)) ∧
          bits.map (eval w) = natBits (T - 1) bits.length) := by
  have lowT : ∀ {T}, total.low ≤ T → max floor (log2Ceil total.low) ≤ max floor (log2Ceil T) := fun h =>
    max_le_max_left _ (log2Ceil_mono h)
  have floorLow : floor ≤ max floor (log2Ceil total.low) := le_max_left _ _
  have floorHigh : floor ≤ max floor (log2Ceil total.high) := le_max_left _ _
  unfold Universal.logSize
  dsimp only
  generalize max floor (log2Ceil total.low) = low at lowT floorLow ⊢
  generalize max floor (log2Ceil total.high) = high at small floorHigh ⊢
  refine Checked.seq (mul_checked hs hp (constant_bound _ s)) fun power t ht st hpower => ?_
  refine Checked.seq (exponentBits_checked ht hpower _ 0 high (Nat.zero_le _) small) fun bits u hu tu ⟨hb, hlen⟩ => ?_
  refine Checked.seq (products_checked bits _ hu hb ([], Val.constant 1) (by simp [ListBound]) (constant_bound 1 u))
    fun ⟨below, product⟩ v hv uv ⟨hbelow, _, hblen⟩ => ?_
  refine Checked.option fun first hfirst => ?_
  have hbelow' : ListBound (below ++ [Val.constant 1]) v := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hbelow x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact constant_bound 1 v
  refine Checked.seq (Checked.mapM (fun x : Val × Val => x.1.add x.2) ValBound
    (fun w p y => eval w y = eval w p.1 + eval w p.2) (fun _ _ _ h g => valBound_grow h g) _ hv
    fun x hx q hq vq => add_checked hq (valBound_grow (hbelow' _ (List.of_mem_zip hx).1) vq)
      (valBound_grow (hbelow' _ (List.mem_of_mem_tail (List.of_mem_zip hx).2)) vq))
    fun entries x hx vx ⟨helen, hent⟩ => ?_
  refine Checked.pure hx ⟨fun y hy => ?_, listBound_grow hb (uv.trans vx), rfl, hlen⟩
    fun w _ readEntries readFold readBits readPower T fromLow bound read => ?_
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact valBound_grow (hbelow' _ (List.mem_of_mem_head? hfirst)) vx
    · exact hent y hy
  rw [hlen]
  have room : 2 ^ high ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) small
  have positive : 1 ≤ T := by
    by_contra zero
    have := (readBits (2 ^ 64 - 2) (by decide)
      (by rw [readPower, read, eval_constant, gpow_mul_inv, ite_eq_left (by omega)])).1
    omega
  obtain ⟨fits, bitsRead⟩ := readBits (T - 1) (by omega)
    (by rw [readPower, read, eval_constant, gpow_mul_inv, ite_eq_right (by omega)])
  simp only at readFold hblen hfirst helen readEntries ⊢
  have atMost : ∀ k, floor ≤ k → (max floor (log2Ceil T) ≤ k ↔ T - 1 < 2 ^ k) := fun k hk => by
    rw [max_log2Ceil_le T hk]
    omega
  have lowV : low ≤ max floor (log2Ceil T) := lowT fromLow
  have vHigh : max floor (log2Ceil T) ≤ high := (atMost high floorHigh).mpr fits
  let Q : Nat → E := fun k => if max floor (log2Ceil T) ≤ k then 1 else 0
  have step : ∀ k, low ≤ k → k < low + (high - low) → Q (k + 1) * (1 + (bits.map (eval w)).getD k 0) = Q k := by
    intro k h₁ h₂
    have bit : (bits.map (eval w)).getD k 0 = if (T - 1).testBit k then 1 else 0 := by
      rw [bitsRead, natBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    have below₁ := atMost k (by omega)
    have below₂ := atMost (k + 1) (by omega)
    have double := Nat.pow_succ 2 k
    simp only [Q, bit]
    by_cases set : (T - 1).testBit k
    · have := Nat.ge_two_pow_of_testBit set
      simp [set, LeanPcs.Field.add_self_E, show ¬max floor (log2Ceil T) ≤ k by omega]
    · have same : max floor (log2Ceil T) ≤ k + 1 ↔ max floor (log2Ceil T) ≤ k := by
        refine ⟨fun h => Decidable.byContradiction fun h' => set ?_, fun h => by omega⟩
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
      simp [set, same]
  simp only [List.map_nil, eval_constant] at readFold
  rw [products_value Q _ low (high - low) step (by simp only [Q]; rw [ite_eq_left (by omega)]),
    Prod.mk.injEq] at readFold
  have column : (below ++ [Val.constant 1]).map (eval w) = (List.range' low (high - low + 1)).map Q := by
    rw [List.map_append, readFold.1, List.range'_1_concat, List.map_append]
    simp [Q, show low + (high - low) = high by omega, max_le_iff.mp vHigh]
  have firstRead : eval w first = Q low := by
    have := congrArg (Option.map (eval w)) hfirst
    rw [← List.head?_map, column, List.range'_succ, List.map_cons, List.head?_cons] at this
    simpa using this.symm
  have tail : (below ++ [Val.constant 1]).tail.map (eval w) = (List.range' (low + 1) (high - low)).map Q := by
    rw [List.map_tail, column, List.range'_succ, List.map_cons, List.tail_cons]
  have entriesRead : entries.map (eval w) = (List.range' low (high - low)).map fun k => Q k + Q (k + 1) := by
    rw [map_of_forall₂ (f := fun p : Val × Val => eval w p.1 + eval w p.2) readEntries, ← zip_range' Q low (high - low),
      ← column, ← tail, List.zip_map, List.map_map]
    rfl
  have length : (first :: entries).length = high - low + 1 := by
    simp only [List.length_cons, helen, List.length_zip, List.length_tail, List.length_append, hblen]
    simp
  refine ⟨by omega, ⟨lowV, ?_, ?_⟩, bitsRead⟩ <;> dsimp only
  · rw [length]
    omega
  rw [length, List.map_cons, firstRead, entriesRead]
  exact steps_indicator low (high - low) _ lowV

/-- The lanes of a total `T` between `low` and `high` lie between the least and the largest value that `lanes` lists.
The lanes grow with the total at one stack log, which steps at `2^k + 1`. The steps stop at `2^31`, thus `high` is at
most `2^32`. -/
theorem lanes_between (low high T : Nat) (lowT : low ≤ T) (highT : T ≤ high) (cap : high ≤ 2 ^ maxLogStack) :
    let lanes := fun t => committedLanes t (max minLogStack (log2Ceil t))
    let steps := ((List.range' minLogStack (maxLogStack - minLogStack)).map (2 ^ ·)).filter
      fun step => low ≤ step ∧ step < high
    (∃ x ∈ steps.map (lanes <| · + 1) ++ [lanes low], x ≤ lanes T) ∧
      ∃ x ∈ steps.map lanes ++ [lanes high], lanes T ≤ x := by
  intro lanes steps
  have floor : ∀ t, 16 ≤ max minLogStack (log2Ceil t) := fun _ => le_max_left _ _
  have atMost : ∀ t k, 16 ≤ k → (max minLogStack (log2Ceil t) ≤ k ↔ t ≤ 2 ^ k) := fun t _ hk =>
    max_log2Ceil_le t hk
  have mono : ∀ {a b}, a ≤ b → max minLogStack (log2Ceil a) ≤ max minLogStack (log2Ceil b) := fun h =>
    max_le_max_left _ (log2Ceil_mono h)
  have same : ∀ {a b}, a ≤ b → max minLogStack (log2Ceil a) = max minLogStack (log2Ceil b) → lanes a ≤ lanes b := by
    intro a b hab e
    simp only [lanes, committedLanes, e]
    exact Nat.div_le_div_right (by omega)
  have step : ∀ k, 16 ≤ k → low ≤ 2 ^ k → 2 ^ k < high → 2 ^ k ∈ steps := by
    intro k h₁ h₂ h₃
    have : k < maxLogStack := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_lt_of_le h₃ cap)
    simp only [steps, List.mem_filter, List.mem_map, decide_eq_true_eq]
    refine ⟨⟨k, ?_, rfl⟩, h₂, h₃⟩
    rw [List.mem_range'_1]
    simp only [minLogStack, maxLogStack] at this ⊢
    omega
  constructor
  · by_cases e : max minLogStack (log2Ceil low) = max minLogStack (log2Ceil T)
    · exact ⟨lanes low, by simp, same lowT e⟩
    have lt := lt_of_le_of_ne (mono lowT) e
    have k16 : 16 ≤ max minLogStack (log2Ceil T) - 1 := by have := floor low; omega
    have above : 2 ^ (max minLogStack (log2Ceil T) - 1) < T :=
      Nat.lt_of_not_le fun h => by have := (atMost T _ k16).mpr h; omega
    have lowBelow := (atMost low _ k16).mp (by omega)
    have start : max minLogStack (log2Ceil (2 ^ (max minLogStack (log2Ceil T) - 1) + 1)) =
        max minLogStack (log2Ceil T) := by
      refine le_antisymm (mono (by omega)) ?_
      have := (atMost (2 ^ (max minLogStack (log2Ceil T) - 1) + 1) _ k16).not.mpr (by omega)
      omega
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (step _ k16 lowBelow (by omega))),
      same (by omega) start⟩
  · by_cases e : max minLogStack (log2Ceil T) = max minLogStack (log2Ceil high)
    · exact ⟨lanes high, by simp, same highT e⟩
    have lt := lt_of_le_of_ne (mono highT) e
    have k16 := floor T
    have below := (atMost T _ k16).mp (Nat.le_refl _)
    have highAbove : 2 ^ max minLogStack (log2Ceil T) < high :=
      Nat.lt_of_not_le fun h => by have := (atMost high _ k16).mpr h; omega
    have stop : max minLogStack (log2Ceil T) = max minLogStack (log2Ceil (2 ^ max minLogStack (log2Ceil T))) :=
      le_antisymm (mono below) ((atMost _ _ k16).mpr (Nat.le_refl _))
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (step _ k16 (by omega) highAbove)), same below stop⟩

private theorem indicator_window (n k a m : Nat) (ak : a ≤ k) (fits : a + m ≤ n) :
    ((indicator n k).drop a).take m = indicator m (k - a) := by
  apply List.ext_getElem (by simp [indicator]; omega)
  intro i _ _
  simp only [indicator, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  split_ifs <;> first | omega | rfl

/-- The one-hot reads as the level-0 lanes of `T` where the stack one-hot reads as the stack log of `T` and the bits
as the bits of `T - 1`. Digit `j` of the lanes is bit `stackLog - 6 + j` of `T - 1`, and the window of their equality
table between the least and the largest lanes is the one-hot. -/
theorem lanes_checked {s : Builder} (hs : Allocated s) {stack : OneHot} {bits : List Val} (total : Universal.Total)
    (hstack : OneHotBound stack s) (hbits : ListBound bits s) (cap : total.high ≤ 2 ^ maxLogStack) :
    Checked s (Universal.lanes stack bits total) OneHotBound
      (fun w o => ∀ T, total.low ≤ T → T ≤ total.high → OneHotReads w stack (max minLogStack (log2Ceil T)) →
        bits.map (eval w) = natBits (T - 1) bits.length →
        OneHotReads w o (committedLanes T (max minLogStack (log2Ceil T)))) := by
  unfold Universal.lanes
  dsimp only
  refine Checked.option fun least hleast => Checked.option fun most hmost => ?_
  have between : ∀ T, total.low ≤ T → T ≤ total.high → least ≤ committedLanes T (max minLogStack (log2Ceil T)) ∧
      committedLanes T (max minLogStack (log2Ceil T)) ≤ most := by
    intro T lowT highT
    obtain ⟨⟨x, hx, hxT⟩, y, hy, hyT⟩ := lanes_between total.low total.high T lowT highT cap
    exact ⟨((List.min?_eq_some_iff.mp hleast).2 x hx).trans hxT, hyT.trans ((List.max?_eq_some_iff.mp hmost).2 y hy)⟩
  split
  · rename_i same
    subst same
    refine ((oneHot_checked hs least least _).impBound fun w o t ⟨low, _⟩ _ ⟨k, hk, read⟩ T lowT highT _ _ => ?_).imp
      (fun _ _ _ _ h => h.2) fun _ _ _ h => h
    obtain ⟨h₁, h₂⟩ := between T lowT highT
    have length : o.entries.length = 1 := by simpa [indicator] using congrArg List.length read
    refine ⟨low ▸ h₁, by omega, ?_⟩
    rw [read, length, low, Nat.sub_self, show k = 0 by omega, show committedLanes T _ - least = 0 by omega]
  refine Checked.seq (Checked.mapM _ ValBound
    (fun w j d => ∀ v, OneHotReads w stack v → ∃ y, bits[v - initialFold + j]? = some y ∧ eval w d = eval w y)
    (fun _ _ _ h g => valBound_grow h g) _ hs fun j _ t ht st => ?_) fun digits t ht st ⟨_, hdigits⟩ => ?_
  · refine Checked.seq (Checked.mapM _ ValBound (fun _ stackLog y => bits[stackLog - initialFold + j]? = some y)
      (fun _ _ _ h g => valBound_grow h g) _ ht fun _ _ q hq tq => Checked.lift hq fun y hy =>
        valBound_grow (hbits y (List.mem_of_getElem? hy)) (st.trans tq)) fun bit q hq tq ⟨_, hbit⟩ => ?_
    refine (oneHot_select_reads hq (hstack.grow (st.trans tq)) hbit).imp (fun _ _ _ _ h => h)
      fun w d _ selected found v reads => ?_
    have hi : v - stack.low < (List.range' stack.low (stack.high + 1 - stack.low)).length := by
      have := reads.1
      have := reads.high
      rw [List.length_range']
      omega
    have hb : v - stack.low < bit.length := found.length_eq ▸ hi
    refine ⟨bit[v - stack.low], ?_, by
      rw [selected v reads, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]⟩
    have := found.get hi hb
    simpa [List.getElem_range', show stack.low + (v - stack.low) = v by have := reads.1; omega] using this
  refine Checked.seq (Checked.ofReplay (eqKernel_replay ht digits hdigits) fun w base => eqKernel_reads w base digits)
    fun entries u hu tu hentries => ?_
  refine Checked.guard fun ⟨one, fits⟩ => Checked.pure hu
    (fun x hx => hentries x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    fun w _ entriesRead digitsRead T lowT highT stackRead bitsRead => ?_
  obtain ⟨h₁, h₂⟩ := between T lowT highT
  have v16 : 16 ≤ max minLogStack (log2Ceil T) := le_max_left _ _
  have positive : 1 ≤ T := by
    refine Nat.pos_of_ne_zero fun zero => ?_
    subst zero
    have : committedLanes 0 (max minLogStack (log2Ceil 0)) = 0 :=
      Nat.div_eq_of_lt (by have := Nat.two_pow_pos (max minLogStack (log2Ceil 0) - initialFold); omega)
    omega
  have below : T - 1 < 2 ^ max minLogStack (log2Ceil T) := by
    have := (log2Ceil_le T _).mp (le_max_right minLogStack (log2Ceil T))
    omega
  have digitsBits : digits.map (eval w) =
      ((List.range initialFold).map fun j => (T - 1).testBit (max minLogStack (log2Ceil T) - initialFold + j)).map
        fun b => if b then 1 else 0 := by
    rw [List.map_map]
    refine map_of_forall₂ (digitsRead.imp fun j d h => ?_)
    obtain ⟨y, hy, e⟩ := h _ stackRead
    have inside := (List.getElem?_eq_some_iff.mp hy).1
    have := congrArg (·[max minLogStack (log2Ceil T) - initialFold + j]?) bitsRead
    simp only [List.getElem?_map, hy, natBits, List.getElem?_range inside, Option.map_some, Option.some.injEq] at this
    rw [e, this]
    rfl
  rw [digitsBits, eqKernel_bits, bitsNat_testBit, List.length_map, List.length_range,
    Nat.mod_eq_of_lt (by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        Nat.add_sub_cancel' (by simp only [initialFold]; omega)]
      exact below)] at entriesRead
  have shift := committedLanes_shift T (max minLogStack (log2Ceil T)) (by omega)
  have length : entries.length = 2 ^ initialFold := by simpa [indicator] using congrArg List.length entriesRead
  have window : ((entries.drop (least - 1)).take (most + 1 - least)).length = most + 1 - least := by
    simp only [List.length_take, List.length_drop, length]
    omega
  refine ⟨h₁, by dsimp only; omega, ?_⟩
  dsimp only
  rw [window, List.map_take, List.map_drop, entriesRead, indicator_window _ _ _ _ (by omega) (by omega)]
  congr 1
  omega

end VerifierCircuit.Proof
