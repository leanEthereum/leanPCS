module

public import VerifierCircuit.Proof.SizesULogReplay
public import VerifierCircuit.Proof.WhirRunsMerkle
import LeanPcs.Field
import LeanVM.Parameters.Generator

/-! # The recording of the stack log and the lanes at any hints

`hints`, `exponentBits`, `logSize` and `lanes` record from an allocated builder for any hints (`hints_records`,
`exponentBits_records`, `logSize_records`, `lanes_records`). Their guards depend only on the sizes and on which values
are constants. A power that is a constant has the power of its exponent as offset.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow committedLanes)
open LeanVM.Parameters.Whir (minLogStack maxLogStack initialFold)

section
variable {α β : Type} {s : Builder} {P : α → Builder → Prop}

private theorem records_guard {p : Prop} [Decidable p] (hp : p) {f : Build α} (h : Records s f P) :
    Records s (do guard p; f) P := by
  simpa [_root_.guard, hp] using h

private theorem records_option {o : Option β} {x : β} {f : β → Build α} (hx : o = some x) (h : Records s (f x) P) :
    Records s (liftM o >>= f) P := by
  subst hx
  exact h

private theorem records_present {o : Option β} {f : β → Build α} (present : o.isSome)
    (h : ∀ x, o = some x → Records s (f x) P) : Records s (liftM o >>= f) P := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
  exact records_option hx (h x hx)

private theorem records_lift (hs : Allocated s) {o : Option α} {x : α} (hx : o = some x) (hb : P x s) :
    Records s (liftM o) P := by
  rw [← bind_pure (liftM o : Build α)]
  exact records_option hx (Records.pure hs hb)

private theorem records_value {v : Val} {f : E → Build α} (h : Records s (f (v.assigned (s.values[·]!))) P) :
    Records s (v.value >>= f) P :=
  h

private theorem records_mapM (f : β → Build α) (B : α → Builder → Prop)
    (grow : ∀ {y : α} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t) (xs : List β)
    (hs : Allocated s) (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Records t (f x) B) :
    Records s (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, B y t) := by
  induction xs generalizing s with
  | nil => exact Records.pure hs ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs le_rfl).bind fun y t ht st hy => ?_
    refine (ih ht fun x' hx' u hu tu => step x' (by simp [hx']) u hu (st.trans tu)).bind
      fun ys u hu tu ⟨len, hys⟩ => Records.pure hu ⟨by simp [len], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy tu
    · exact hys z hz

end

theorem gen_inv_ne_zero : gen⁻¹ ≠ 0 :=
  inv_ne_zero fun h => LeanVM.Parameters.g_ne_zero (LeanVM.Parameters.ofK_injective (h.trans
                                                                                      LeanVM.Parameters.ofK_zero.symm))

/-- A product with a constant other than 0 has no cells only where the factor has none. -/
theorem mul_constant_cells (a : Val) {c : E} (nonzero : c ≠ 0) :
    BuildReturns (a.mul (.constant c)) (fun v => v.cells = none → a.cells = none ∧ v.offset = a.offset * c) := by
  obtain ⟨_ | x, k⟩ := a
  · exact .pure fun _ => ⟨rfl, rfl⟩
  · simp only [Val.mul, Val.constant, Val.scale, nonzero, ite_false]
    by_cases one : c = 1
    · simp only [one, ite_true]
      exact .pure fun e => absurd e (by simp)
    · simp only [one, ite_false]
      exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure fun e => absurd e (by simp)

/-- The hints of the bits of `value` from `start` to `stop` record at any hints. -/
theorem hints_records {s : Builder} (hs : Allocated s) (value start stop : Nat) (fits : value < 2 ^ stop)
    (aligned : value % 2 ^ start = 0) :
    Records s (Universal.hints value start stop)
      (fun bits t => ListBound bits t ∧ bits.length = start + (stop - start)) := by
  unfold Universal.hints
  refine records_guard ⟨fits, aligned⟩ ((booleans_records hs _).bind
    fun vs b hb _ ⟨ids, eq, len, lt⟩ => Records.pure hb ⟨fun v hv => ?_, by simp [eq, len]⟩)
  subst eq
  rcases List.mem_append.mp hv with hv | hv
  · obtain rfl := List.eq_of_mem_replicate hv
    exact constant_bound 0 b
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact ofWord_bound hb (lt i hi)

/-- `exponentBits` records at any hints where a constant `power` is `x^N`. -/
theorem exponentBits_records {s : Builder} (hs : Allocated s) {power : Val} (hp : ValBound power s)
    (N start stop : Nat) (constant : power.cells = none → power.offset = gpow N) (fits : N < 2 ^ stop)
    (aligned : N % 2 ^ start = 0) (ordered : start ≤ stop) :
    Records s (Universal.exponentBits power N start stop) (fun bits t => ListBound bits t ∧ bits.length = stop) := by
  unfold Universal.exponentBits
  refine records_value ?_
  split
  · rename_i same
    have cells : power.cells = none := congrArg Val.cells same
    have read : power.assigned (s.values[·]!) = gpow N := by simp [Val.assigned, cells, constant cells]
    refine records_value (records_guard ⟨fits, read⟩ (Records.pure hs ⟨fun v hv => ?_, by simp⟩))
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
    exact constant_bound _ s
  · rename_i other
    have cells : power.cells.isSome := by
      rcases power with ⟨_ | x, k⟩
      · exact absurd (by simp [Val.constant, Val.assigned]) other
      · rfl
    refine (hints_records hs N start stop fits aligned).bind fun bits t ht st ⟨hb, len⟩ => ?_
    refine (powerOf_replay ht hb).records.bind fun p u hu tu hpu => ?_
    refine (assertEq_records hu hpu (valBound_grow hp (st.trans tu)) (.inr (.inr cells))).bind
      fun _ v hv uv _ => Records.pure hv ⟨listBound_grow hb (tu.trans uv), by omega⟩

private theorem products_records (bits : List Val) (ks : List Nat) {s : Builder} (hs : Allocated s)
    (hb : ListBound bits s) (inside : ∀ k ∈ ks, k < bits.length) (init : List Val × Val) (hi : ListBound init.1 s)
    (hp : ValBound init.2 s) :
    Records s (ks.foldlM (fun (below, product) k => do
        let product ← product.mul (← (Val.constant 1).add (← liftM bits[k]?))
        return (product :: below, product)) init)
      (fun r t => ListBound r.1 t ∧ ValBound r.2 t ∧ r.1.length = init.1.length + ks.length) := by
  induction ks generalizing s init with
  | nil => exact Records.pure hs ⟨hi, hp, by simp⟩
  | cons k ks ih =>
    obtain ⟨below, product⟩ := init
    rw [List.foldlM_cons]
    simp only [bind_assoc]
    have hk := inside k List.mem_cons_self
    refine records_option (List.getElem?_eq_getElem hk) ?_
    refine (add_replay hs _ _ (constant_bound 1 s) (hb _ (List.getElem_mem hk))).records.bind
      fun a t ht st ha => ?_
    refine (mul_replay ht _ _ (valBound_grow hp st) ha).records.bind fun p u hu tu hpu => ?_
    simp only [pure_bind]
    refine (ih hu (listBound_grow hb (st.trans tu)) (fun k' hk' => inside k' (.tail _ hk')) (p :: below, p)
      (fun v hv => ?_) hpu).imp fun r q _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, by simp only [List.length_cons] at h₃ ⊢; omega⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hpu
    · exact valBound_grow (hi v hv) (st.trans tu)

/-- `logSize` records at any hints where a constant `x^total` is `x^T`. The bits have room for `T`. -/
theorem logSize_records {s : Builder} (hs : Allocated s) {total : Universal.Total} (hp : ValBound total.power s)
    (floor T : Nat) (constant : total.power.cells = none → total.power.offset = gpow T) (value : total.value = T)
    (lowT : total.low ≤ T) (positive : 1 ≤ T) (fits : T ≤ 2 ^ max floor (log2Ceil total.high)) :
    Records s (Universal.logSize total floor) (fun (o, bits) t => OneHotBound o t ∧ ListBound bits t ∧
      o.low = max floor (log2Ceil total.low) ∧ o.value = max floor (log2Ceil T) ∧ o.high = bits.length ∧
      bits.length = max floor (log2Ceil total.high) ∧ o.entries ≠ []) := by
  have lowHigh : max floor (log2Ceil total.low) ≤ max floor (log2Ceil total.high) := by
    have lowLog : log2Ceil total.low ≤ log2Ceil T :=
      (log2Ceil_le _ _).mpr (lowT.trans ((log2Ceil_le _ _).mp (le_refl _)))
    exact max_le (le_max_left _ _) (lowLog.trans ((log2Ceil_le T _).mpr fits))
  unfold Universal.logSize
  dsimp only
  rw [value]
  generalize max floor (log2Ceil total.low) = low at lowHigh ⊢
  generalize max floor (log2Ceil total.high) = high at lowHigh fits ⊢
  refine ((mul_replay hs _ _ hp (constant_bound _ s)).withResult
    (mul_constant_cells total.power gen_inv_ne_zero)).records.bind fun power t ht st ⟨hpower, pc⟩ => ?_
  refine (exponentBits_records ht hpower (T - 1) 0 high (fun c => ?_) (by omega) (Nat.mod_one _)
    (Nat.zero_le _)).bind fun bits u hu tu ⟨hb, hlen⟩ => ?_
  · obtain ⟨tc, off⟩ := pc c
    rw [off, constant tc, gpow_mul_inv, ite_eq_right (by omega)]
  refine (products_records bits _ hu hb (fun k hk => by simp at hk; omega) ([], Val.constant 1)
    (by simp [ListBound]) (constant_bound 1 u)).bind fun ⟨below, product⟩ v hv uv ⟨hbelow, _, hblen⟩ => ?_
  obtain ⟨first, hfirst⟩ : ∃ first, (below ++ [Val.constant 1]).head? = some first :=
    ⟨_, List.head?_eq_some_head (by simp)⟩
  dsimp only
  refine records_option hfirst ?_
  have hbelow' : ListBound (below ++ [Val.constant 1]) v := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hbelow x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact constant_bound 1 v
  refine (records_mapM (fun x : Val × Val => x.1.add x.2) ValBound (fun h g => valBound_grow h g) _ hv
    fun x hx q hq vq => (add_replay hq _ _
      (valBound_grow (hbelow' _ (List.of_mem_zip hx).1) vq)
      (valBound_grow (hbelow' _ (List.mem_of_mem_tail (List.of_mem_zip hx).2)) vq)).records).bind
    fun entries x hx vx ⟨helen, hent⟩ =>
      Records.pure hx ⟨fun y hy => ?_, listBound_grow hb (uv.trans vx), rfl, rfl, ?_, hlen, by simp⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact valBound_grow (hbelow' _ (List.mem_of_mem_head? hfirst)) vx
    · exact hent y hy
  · simp only [OneHot.high, List.length_cons, helen, List.length_zip, List.length_tail, List.length_append, hblen,
      hlen]
    simp
    omega

/-- `lanes` records at any hints from a stack one-hot of at least `minLogStack` and the bits of `logSize`. -/
theorem lanes_records {s : Builder} (hs : Allocated s) {stack : OneHot} {bits : List Val}
    (total : Universal.Total) (hstack : OneHotBound stack s) (hbits : ListBound bits s) (T : Nat)
    (value : total.value = T) (lowT : total.low ≤ T) (highT : T ≤ total.high) (positive : 1 ≤ total.low)
    (cap : total.high ≤ 2 ^ maxLogStack) (width : stack.high ≤ bits.length) (floor : minLogStack ≤ stack.low)
    (filled : stack.entries ≠ []) :
    Records s (Universal.lanes stack bits total) (fun o t => OneHotBound o t ∧ o.entries ≠ []) := by
  have entries : 0 < stack.entries.length := List.length_pos_iff.mpr filled
  unfold Universal.lanes
  dsimp only
  refine records_present (List.isSome_min?_of_ne_nil (by simp)) fun least hleast => ?_
  refine records_present (List.isSome_max?_of_ne_nil (by simp)) fun most hmost => ?_
  obtain ⟨⟨x, hx, hxT⟩, y, hy, hyT⟩ := lanes_between total.low total.high T lowT highT cap
  have h₁ : least ≤ committedLanes T (max minLogStack (log2Ceil T)) :=
    ((List.min?_eq_some_iff.mp hleast).2 x hx).trans hxT
  have h₂ : committedLanes T (max minLogStack (log2Ceil T)) ≤ most :=
    hyT.trans ((List.max?_eq_some_iff.mp hmost).2 y hy)
  split
  · rename_i same
    subst same
    rw [value, show committedLanes T _ = least by omega, OneHot.new_point]
    exact Records.pure hs ⟨fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound 1 s, by simp⟩
  have one : 1 ≤ least := by
    have mem := (List.min?_eq_some_iff.mp hleast).1
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨x, _, rfl⟩ | rfl
    · exact lanes_pos _ (by omega)
    · exact lanes_pos _ positive
  have top : most ≤ 2 ^ initialFold := by
    have mem := (List.max?_eq_some_iff.mp hmost).1
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨x, _, rfl⟩ | rfl
    · exact lanes_le _
    · exact lanes_le _
  refine (records_mapM _ ValBound (fun h g => valBound_grow h g) _ hs fun j hj t ht st => ?_).bind
    fun digits t ht st ⟨hlen, hdigits⟩ => ?_
  · refine (records_mapM _ ValBound (fun h g => valBound_grow h g) _ ht fun stackLog hl q hq tq =>
      records_lift hq (List.getElem?_eq_getElem ?_) (valBound_grow (hbits _ (List.getElem_mem _)) (st.trans tq))).bind
      fun bit q hq tq ⟨blen, hbit⟩ =>
        (oneHot_select_replay hq stack bit (hstack.grow (st.trans tq)) hbit ?_ ?_).records
    · rw [List.mem_range'_1] at hl
      rw [List.mem_range] at hj
      simp only [initialFold, minLogStack] at hj floor ⊢
      omega
    · rw [blen, List.length_range']
      unfold OneHot.high
      omega
    · intro e
      rw [e, List.length_nil, List.length_range'] at blen
      unfold OneHot.high at blen
      omega
  refine ((eqKernel_replay ht digits hdigits).records.withRun fun _ _ run => eqKernel_length digits run).bind
    fun entries u hu tu ⟨hent, elen⟩ => ?_
  refine records_guard ⟨one, by rw [elen, hlen, List.length_range]; exact top⟩
    (Records.pure hu ⟨fun x hx => hent x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), ?_⟩)
  apply List.ne_nil_of_length_pos
  simp only [List.length_take, List.length_drop, elen, hlen, List.length_range]
  rw [show (2 : Nat) ^ initialFold = 64 from rfl] at top ⊢
  have := h₁.trans h₂
  omega

end VerifierCircuit.Proof
