module

public import VerifierCircuit.Proof.SizesULog
public import VerifierCircuit.Proof.SizesUBaseReplay
public import VerifierCircuit.Proof.Switch
import LeanPcs.Field

/-! # The honest recording of the stack log and the lanes

At the hints of a class, `hints`, `exponentBits`, `logSize` and `lanes` record a run that leaves an honest builder
(`hints_replay`, `exponentBits_replay`, `logSize_replay`, `lanes_replay`). The guards at recording time hold at these
hints. Each assignment that agrees with the end builder reads the outputs as the extract lemmas of `SizesULog` say.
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

/-- The hints of the bits of `value` from `start` to `stop` read as these bits. -/
theorem hints_replay {s : Builder} (hs : Allocated s) (h : Honest s) (value start stop : Nat)
    (fits : value < 2 ^ stop) (aligned : value % 2 ^ start = 0) :
    ∃ bits t, (Universal.hints value start stop).run s = some (bits, t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ ListBound bits t ∧
      ∀ w, Agrees w t → bits.map (eval w) = natBits value (start + (stop - start)) := by
  let bs := (List.range' start (stop - start)).map value.testBit
  obtain ⟨ids, b, run, info, law⟩ := booleans_spec hs bs
  have named : ∀ w, Agrees w b → List.Forall₂ (fun c i => w i = if c then 1 else 0) bs ids :=
    fun w hw => info.imp fun _ _ hi => hi.2 w hw
  have reads : ∀ w, Agrees w b → (ids.map Val.ofWord).map (eval w) = bs.map fun c => if c then 1 else 0 := by
    intro w hw
    rw [List.map_map]
    refine map_of_forall₂ ((named w hw).imp fun c i e => ?_)
    rw [Function.comp_apply, ofWord_eval w (base_reads law.allocated hw).1, e]
    cases c
    · exact LeanVM.Parameters.ofK_zero
    · exact LeanVM.Parameters.ofK_one
  have wb : Honest b := by
    intro w hw
    have prev := h w (law.agrees hw)
    have raw := law.forward w hw prev.1
    refine ⟨raw, (law.copies w (base_reads law.allocated hw) raw).mpr ⟨prev.2, fun i hi => ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    have e := (named w hw).get (by rw [(named w hw).length_eq]; exact hj) hj
    simp only [List.get_eq_getElem] at e
    rw [e]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  refine ⟨List.replicate start (.constant 0) ++ ids.map Val.ofWord, b, ?_, law.allocated, wb, law.size,
    fun _ => law.agrees, fun v hv => ?_, fun w hw => ?_⟩
  · simp [Universal.hints, guard, fits, aligned, run, bs]
  · rcases List.mem_append.mp hv with hv | hv
    · obtain rfl := List.eq_of_mem_replicate hv
      exact constant_bound 0 b
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
      exact ofWord_bound law.allocated (info.get (by rw [info.length_eq]; exact hj) hj).1
  · rw [List.map_append, reads w hw, natBits, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp) fun k h₁ _ => ?_
      have below : value.testBit k = false := by
        rw [List.length_map, List.length_replicate] at h₁
        have := Nat.testBit_mod_two_pow value start k
        rw [aligned, Nat.zero_testBit] at this
        simpa [h₁] using this.symm
      simp [below]
    · simp [List.range'_eq_map_range, Function.comp_def]

/-- `powerOf` records gates only. -/
theorem powerOf_replay {s : Builder} (hs : Allocated s) {bits : List Val} (hb : ListBound bits s) :
    Replay s (Universal.powerOf bits) ValBound := by
  unfold Universal.powerOf
  refine Replay.listFold _ _ hs (constant_bound 1 s) fun x hx b hb' sb power hpower => ?_
  obtain ⟨bit, k⟩ := x
  have hbit : ValBound bit b := valBound_grow (hb _ (List.fst_mem_of_mem_zipIdx hx)) sb
  dsimp only
  refine (mul_replay hb' bit _ hbit (constant_bound _ b)).bind fun m c hc bc hm => ?_
  refine (add_replay hc _ m (constant_bound 1 c) hm).bind fun a d hd cd ha => ?_
  exact mul_replay hd power a (hpower.lift (bc.trans cd)) ha

/-- At the hints of a class with `power = x^N`, `exponentBits` records the bits of `N`. -/
theorem exponentBits_replay {s : Builder} (hs : Allocated s) (h : Honest s) {power : Val} (hp : ValBound power s)
    (N start stop : Nat) (read : ∀ w, Agrees w s → eval w power = gpow N) (fits : N < 2 ^ stop)
    (aligned : N % 2 ^ start = 0) (ordered : start ≤ stop) (small : stop ≤ 63) :
    ∃ bits t, (Universal.exponentBits power N start stop).run s = some (bits, t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ ListBound bits t ∧ bits.length = stop ∧
      ∀ w, Agrees w t → bits.map (eval w) = natBits N stop := by
  have room : 2 ^ stop < 2 ^ 64 - 1 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) small) (by decide)
  have runs : HonestBuild s (Universal.exponentBits power N start stop)
      (fun bits t => ListBound bits t ∧ bits.length = stop) := by
    unfold Universal.exponentBits
    refine HonestBuild.value ?_
    split
    · refine HonestBuild.value (HonestBuild.guard ⟨fits, read _ (fun _ _ => rfl)⟩
        (HonestBuild.pure hs h ⟨fun v hv => ?_, by simp⟩))
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
      exact constant_bound _ s
    · obtain ⟨bits, t, run, ht, wt, st, ag, hb, bitsRead⟩ := hints_replay hs h N start stop fits aligned
      refine HonestBuild.bind (B := fun bits t => ListBound bits t ∧ ∀ w, Agrees w t →
        bits.map (eval w) = natBits N (start + (stop - start))) ⟨bits, t, run, ht, wt, st, ag, hb, bitsRead⟩
        fun bits t ht wt st ag ⟨hb, bitsRead⟩ => ?_
      refine (HonestBuild.reads (HonestBuild.ofReplay wt (powerOf_replay ht hb)) (powerOf_checked ht hb)).bind
        fun p u hu wu tu au ⟨hpu, product⟩ => ?_
      refine (HonestBuild.assertEq hu wu hpu (valBound_grow hp (st.trans tu)) fun w hw => ?_).bind
        fun _ v hv wv uv _ _ => HonestBuild.pure hv wv ⟨listBound_grow hb (tu.trans uv), ?_⟩
      · have whole := power_of_bits 0 stop N (Nat.mod_one _) (by simpa using fits)
        rw [Nat.shiftRight_zero, selectorPoint_natBits] at whole
        rw [product w hw, bitsRead w (au w hw), read w (ag w (au w hw)), show start + (stop - start) = stop by omega]
        exact whole
      · have := congrArg List.length (bitsRead _ (fun _ _ => rfl))
        simp only [List.length_map, natBits, List.length_range] at this
        omega
  obtain ⟨bits, t, run, ht, wt, st, ag, hb, length⟩ := runs
  refine ⟨bits, t, run, ht, wt, st, ag, hb, length, fun w hw => ?_⟩
  exact ((((exponentBits_checked hs hp N start stop ordered small).check run).2.2.2 w (baseWords_of_agrees ht hw)
    (wt w hw)).2 N (by omega) (read w (ag w hw))).2

private theorem products_honest (bits : List Val) (ks : List Nat) {s : Builder} (hs : Allocated s) (h : Honest s)
    (hb : ListBound bits s) (inside : ∀ k ∈ ks, k < bits.length) (init : List Val × Val) (hi : ListBound init.1 s)
    (hp : ValBound init.2 s) :
    HonestBuild s (ks.foldlM (fun (below, product) k => do
        let product ← product.mul (← (Val.constant 1).add (← liftM bits[k]?))
        return (product :: below, product)) init)
      (fun r t => ListBound r.1 t ∧ ValBound r.2 t ∧ r.1.length = init.1.length + ks.length) := by
  induction ks generalizing s init with
  | nil => exact HonestBuild.pure hs h ⟨hi, hp, by simp⟩
  | cons k ks ih =>
    obtain ⟨below, product⟩ := init
    rw [List.foldlM_cons]
    simp only [bind_assoc]
    have hk := inside k List.mem_cons_self
    refine HonestBuild.option (List.getElem?_eq_getElem hk) ?_
    refine (HonestBuild.ofReplay h (add_replay hs _ _ (constant_bound 1 s) (hb _ (List.getElem_mem hk)))).bind
      fun a t ht wt st _ ha => ?_
    refine (HonestBuild.ofReplay wt (mul_replay ht _ _ (valBound_grow hp st) ha)).bind fun p u hu wu tu _ hpu => ?_
    simp only [pure_bind]
    refine (ih hu wu (listBound_grow hb (st.trans tu)) (fun k' hk' => inside k' (.tail _ hk')) (p :: below, p)
      (fun v hv => ?_) hpu).imp fun r q ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, by simp only [List.length_cons] at h₃ ⊢; omega⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hpu
    · exact valBound_grow (hi v hv) (st.trans tu)

/-- At the hints of a class with the total `T`, `logSize` records the one-hot of the stack log of `T` and the bits of
`T - 1`. The bits have room for `T`. -/
theorem logSize_replay {s : Builder} (hs : Allocated s) (h : Honest s) {total : Universal.Total}
    (hp : ValBound total.power s) (floor T : Nat) (read : ∀ w, Agrees w s → eval w total.power = gpow T)
    (value : total.value = T) (lowT : total.low ≤ T) (positive : 1 ≤ T)
    (fits : T ≤ 2 ^ max floor (log2Ceil total.high)) (small : max floor (log2Ceil total.high) ≤ 63) :
    ∃ o bits t, (Universal.logSize total floor).run s = some ((o, bits), t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ OneHotBound o t ∧ ListBound bits t ∧
      o.low = max floor (log2Ceil total.low) ∧ o.high = bits.length ∧ bits.length = max floor (log2Ceil total.high) ∧
      ∀ w, Agrees w t → OneHotReads w o (max floor (log2Ceil T)) ∧ bits.map (eval w) = natBits (T - 1) bits.length := by
  have room : 2 ^ max floor (log2Ceil total.high) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) small
  have lowHigh : max floor (log2Ceil total.low) ≤ max floor (log2Ceil total.high) := by
    have lowLog : log2Ceil total.low ≤ log2Ceil T :=
      (log2Ceil_le _ _).mpr (lowT.trans ((log2Ceil_le _ _).mp (le_refl _)))
    exact max_le (le_max_left _ _) (lowLog.trans ((log2Ceil_le T _).mpr fits))
  have runs : HonestBuild s (Universal.logSize total floor) (fun (o, bits) t => OneHotBound o t ∧ ListBound bits t ∧
      o.low = max floor (log2Ceil total.low) ∧ o.high = bits.length ∧
      bits.length = max floor (log2Ceil total.high)) := by
    unfold Universal.logSize
    dsimp only
    generalize max floor (log2Ceil total.low) = low at lowHigh ⊢
    generalize max floor (log2Ceil total.high) = high at lowHigh fits small room ⊢
    refine (HonestBuild.reads (HonestBuild.ofReplay h (mul_replay hs _ _ hp (constant_bound _ s)))
      (mul_checked hs hp (constant_bound _ s))).bind fun power t ht wt st ag ⟨hpower, powerRead⟩ => ?_
    obtain ⟨bits, u, run, hu, wu, tu, au, hb, hlen, _⟩ := exponentBits_replay ht wt hpower (total.value - 1) 0 high
      (fun w hw => by
        rw [powerRead w hw, read w (ag w hw), eval_constant, gpow_mul_inv, ite_eq_right (by omega), value])
      (by omega) (Nat.mod_one _) (Nat.zero_le _) small
    refine HonestBuild.bind (B := fun bits u => ListBound bits u ∧ bits.length = high)
      ⟨bits, u, run, hu, wu, tu, au, hb, hlen⟩
      fun bits u hu wu tu _ ⟨hb, hlen⟩ => ?_
    refine (products_honest bits _ hu wu hb (fun k hk => by simp at hk; omega) ([], Val.constant 1)
      (by simp [ListBound])
      (constant_bound 1 u)).bind fun ⟨below, product⟩ v hv wv uv _ ⟨hbelow, _, hblen⟩ => ?_
    obtain ⟨first, hfirst⟩ : ∃ first, (below ++ [Val.constant 1]).head? = some first :=
      ⟨_, List.head?_eq_some_head (by simp)⟩
    dsimp only
    refine HonestBuild.option hfirst ?_
    have hbelow' : ListBound (below ++ [Val.constant 1]) v := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hbelow x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact constant_bound 1 v
    refine (HonestBuild.mapM (fun x : Val × Val => x.1.add x.2) ValBound (fun h g => valBound_grow h g) _ hv wv
      fun x hx q hq wq vq => HonestBuild.ofReplay wq (add_replay hq _ _
        (valBound_grow (hbelow' _ (List.of_mem_zip hx).1) vq)
        (valBound_grow (hbelow' _ (List.mem_of_mem_tail (List.of_mem_zip hx).2)) vq))).bind
      fun entries x hx wx vx _ ⟨helen, hent⟩ =>
        HonestBuild.pure hx wx ⟨fun y hy => ?_, listBound_grow hb (uv.trans vx), rfl, ?_, hlen⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact valBound_grow (hbelow' _ (List.mem_of_mem_head? hfirst)) vx
      · exact hent y hy
    · simp only [OneHot.high, List.length_cons, helen, List.length_zip, List.length_tail, List.length_append, hblen,
        hlen]
      simp
      omega
  obtain ⟨⟨o, bits⟩, t, run, ht, wt, st, ag, ho, hb, hlow, hhigh, hlen⟩ := runs
  refine ⟨o, bits, t, run, ht, wt, st, ag, ho, hb, hlow, hhigh, hlen, fun w hw => ?_⟩
  have reading := (((logSize_checked hs hp floor small).check run).2.2.2 w (baseWords_of_agrees ht hw)
    (wt w hw)).2 T lowT
    (by omega) (read w (ag w hw))
  exact reading.2

theorem lanes_pos {t : Nat} (stackLog : Nat) (ht : 1 ≤ t) : 1 ≤ committedLanes t stackLog := by
  unfold committedLanes
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)

theorem lanes_le (t : Nat) : committedLanes t (max minLogStack (log2Ceil t)) ≤ 2 ^ initialFold := by
  have stack : 16 ≤ max minLogStack (log2Ceil t) := le_max_left _ _
  have below : t ≤ 2 ^ max minLogStack (log2Ceil t) := (log2Ceil_le _ _).mp (le_max_right _ _)
  have full : 2 ^ max minLogStack (log2Ceil t) = 64 * 2 ^ (max minLogStack (log2Ceil t) - initialFold) := by
    rw [show (64 : Nat) = 2 ^ initialFold from rfl, ← pow_add]
    congr 1
    simp only [initialFold]
    omega
  unfold committedLanes
  generalize 2 ^ (max minLogStack (log2Ceil t) - initialFold) = c at full ⊢
  have positive : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · have := Nat.two_pow_pos (max minLogStack (log2Ceil t))
      omega
    · exact h
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul positive, show (2 : Nat) ^ initialFold = 64 from rfl]
  omega

/-- At the hints of a class with the total `T`, `lanes` records the one-hot of the level-0 lanes of `T`. Its guard
holds because the lanes of each total of the range lie between `1` and `64`. -/
theorem lanes_replay {s : Builder} (hs : Allocated s) (h : Honest s) {stack : OneHot} {bits : List Val}
    (total : Universal.Total) (hstack : OneHotBound stack s) (hbits : ListBound bits s) (T : Nat)
    (value : total.value = T) (lowT : total.low ≤ T) (highT : T ≤ total.high) (positive : 1 ≤ total.low)
    (cap : total.high ≤ 2 ^ maxLogStack) (width : stack.high ≤ bits.length)
    (stackRead : ∀ w, Agrees w s → OneHotReads w stack (max minLogStack (log2Ceil T)))
    (bitsRead : ∀ w, Agrees w s → bits.map (eval w) = natBits (T - 1) bits.length) :
    ∃ o t, (Universal.lanes stack bits total).run s = some (o, t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ OneHotBound o t ∧
      ∀ w, Agrees w t → OneHotReads w o (committedLanes T (max minLogStack (log2Ceil T))) := by
  have reads := stackRead _ (fun _ _ => rfl)
  have v16 : 16 ≤ max minLogStack (log2Ceil T) := le_max_left _ _
  have vHigh := reads.high
  have filled := reads.2.1
  have runs : HonestBuild s (Universal.lanes stack bits total) OneHotBound := by
    unfold Universal.lanes
    dsimp only
    refine HonestBuild.present (List.isSome_min?_of_ne_nil (by simp)) fun least hleast => ?_
    refine HonestBuild.present (List.isSome_max?_of_ne_nil (by simp)) fun most hmost => ?_
    obtain ⟨⟨x, hx, hxT⟩, y, hy, hyT⟩ := lanes_between total.low total.high T lowT highT cap
    have h₁ : least ≤ committedLanes T (max minLogStack (log2Ceil T)) :=
      ((List.min?_eq_some_iff.mp hleast).2 x hx).trans hxT
    have h₂ : committedLanes T (max minLogStack (log2Ceil T)) ≤ most :=
      hyT.trans ((List.max?_eq_some_iff.mp hmost).2 y hy)
    split
    · rename_i same
      subst same
      rw [value, show committedLanes T _ = least by omega, OneHot.new_point]
      exact HonestBuild.pure hs h fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact constant_bound 1 s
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
    refine (HonestBuild.mapM _ ValBound (fun h g => valBound_grow h g) _ hs h fun j hj t ht wt st => ?_).bind
      fun digits t ht wt st _ ⟨hlen, hdigits⟩ => ?_
    · refine (HonestBuild.mapM _ ValBound (fun h g => valBound_grow h g) _ ht wt fun stackLog hl q hq wq tq =>
        HonestBuild.lift hq wq (List.getElem?_eq_getElem ?_)
          (valBound_grow (hbits _ (List.getElem_mem _)) (st.trans tq))).bind
        fun bit q hq wq tq _ ⟨blen, hbit⟩ =>
          HonestBuild.ofReplay wq (oneHot_select_replay hq stack bit (hstack.grow (st.trans tq))
          hbit ?_ ?_)
      · rw [List.mem_range'_1] at hl
        rw [List.mem_range] at hj
        simp only [initialFold] at hj ⊢
        omega
      · rw [blen, List.length_range']
        unfold OneHot.high
        omega
      · intro e
        rw [e, List.length_nil, List.length_range'] at blen
        have := reads.1
        omega
    refine (HonestBuild.withRun (HonestBuild.ofReplay wt (eqKernel_replay ht digits hdigits))).bind
      fun entries u hu wu tu _ ⟨hent, run⟩ => ?_
    have elen := eqKernel_length digits run
    refine HonestBuild.guard ⟨one, by rw [elen, hlen, List.length_range]; exact top⟩
      (HonestBuild.pure hu wu fun x hx => ?_)
    exact hent x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  obtain ⟨o, t, run, ht, wt, st, ag, ho⟩ := runs
  refine ⟨o, t, run, ht, wt, st, ag, ho, fun w hw => ?_⟩
  exact (((lanes_checked hs total hstack hbits cap).check run).2.2.2 w (baseWords_of_agrees ht hw)
    (wt w hw)).2 T lowT highT
    (stackRead w (ag w hw)) (bitsRead w (ag w hw))

end VerifierCircuit.Proof
