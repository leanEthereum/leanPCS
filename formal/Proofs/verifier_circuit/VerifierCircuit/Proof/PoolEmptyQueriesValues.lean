module

public import VerifierCircuit.Proof.PoolEmptyBase
public import VerifierCircuit.Proof.SwitchPorts
public import VerifierCircuit.Proof.RingSwitchUWindow
public import VerifierCircuit.Proof.WhirQueriesUWindows
import VerifierCircuit.Proof.SwitchOneHot
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas
import LeanPcs.Field

/-! # Steps of the query slots at the recorded values

`allocatedKept` is the builder invariant that a step keeps the values and the allocation of the cells before it, so
each run of a transcript step from an allocated builder ends at an allocated builder (`KeptRun.ofAllocated`). The
bits of a word in a successful run read as bits at the recorded values (`bits_kept`). The prefix packs, `select` and
`mux` read as in their `Checked` lemmas at each assignment that agrees with the end values (`prefixPacks_value`,
`select_kept`, `mux_value`), so also at the recorded values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A replay ends allocated at each successful run. -/
theorem Replay.allocated {α : Type} {s t : Builder} {f : Build α} {P : α → Builder → Prop} {a : α}
    (h : Replay s f P) (run : f.run s = some (a, t)) : Allocated t := by
  obtain ⟨_, _, e, ht, -⟩ := h
  rw [run] at e
  cases e
  exact ht

/-- The values of the cells before a step stay, and an allocated builder stays allocated. -/
@[instance_reducible] def allocatedKept : BuilderInvariant where
  rel s t := Keeps s t ∧ (Allocated s → Allocated t)
  refl s := ⟨Keeps.refl s, id⟩
  trans f g := ⟨f.1.trans g.1, g.2 ∘ f.2⟩
  free run := ⟨valuesKept.free run, fun hs => (free_replay hs _).allocated run⟩
  constant run := ⟨valuesKept.constant run, fun hs => (constant_replay hs _).allocated run⟩
  join := by
    rintro s t x y ⟨⟩
    exact ⟨⟨le_rfl, fun _ _ => rfl⟩, fun hs => ⟨by simpa using hs.size, hs.base, hs.zero, hs.one, hs.pin⟩⟩
  gate _ prior _ _ := ⟨⟨prior.1.size, prior.1.values⟩, fun hs => let h := prior.2 hs; ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

instance : PermutationInvariant allocatedKept where
  permutation _ _ _ := ⟨⟨le_rfl, fun _ _ => rfl⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

-- `KeptRun` stays folded, so that a term of it is not applied to its implicit arguments.
attribute [local irreducible] KeptRun

namespace KeptRun

variable {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}

/-- A step that keeps the allocation keeps the values and ends allocated. -/
theorem ofAllocated (h : @KeepsPorts allocatedKept _ f) (hs : Allocated s) : KeptRun s f fun _ t => Allocated t := by
  unfold KeptRun
  exact fun run => let ⟨keeps, allocated⟩ := @KeepsPorts.eq allocatedKept _ f h _ _ _ run; ⟨keeps, allocated hs⟩

/-- A replay keeps the values and ends allocated. -/
theorem ofReplayAllocated (h : Replay s f P) : KeptRun s f fun a t => Allocated t ∧ P a t :=
  KeptRun.ofReplay (P := fun a t => Allocated t ∧ P a t) (h.imp fun _ _ ht _ p => ⟨ht, p⟩)

/-- A lifted step keeps the transcript. -/
theorem lift {u : Transcript} (h : KeptRun s f P) :
    KeptRun s ((liftM f : Walk α).run u) fun r t => r.2 = u ∧ P r.1 t := by
  change KeptRun s (f >>= fun a => Pure.pure (a, u)) _
  exact KeptRun.bind (Q := fun (r : α × Transcript) t => r.2 = u ∧ P r.1 t) h fun _ _ _ p => KeptRun.pure ⟨rfl, p⟩

end KeptRun

/-- The recorded values of `s` stay in `t`. -/
theorem Keeps.hints {s t : Builder} (h : Keeps s t) : Agrees (hints t) s := h.agrees fun _ _ => rfl

private theorem bits_word {s t : Builder} {i : Word} {n : Nat} {xs : List Val} (run : (bits i n).run s = some (xs, t)) :
    i < s.values.size := by
  by_contra h
  have none : (Word.value i).run s = none := by simp [Word.value, h]
  simp [bits, StateT.run_bind, none] at run

/-- The bits of a word in a successful run read as bits at the recorded values. -/
theorem bits_kept {s : Builder} (hs : Allocated s) (i : Word) :
    KeptRun s (bits i 0) fun r t => Allocated t ∧ ∃ ids : List Word, r = ids.map Val.ofWord ∧ ids.length = 64 ∧
      ∀ j ∈ ids, j < t.values.size ∧ IsBit ⟨hints t j⟩ := by
  unfold KeptRun
  intro r t run
  obtain ⟨ids, u, run', len, bounds, values, checks⟩ := bits_replay hs i (bits_word run) 0 (by decide)
  rw [run] at run'
  cases run'
  refine ⟨⟨checks.size, checks.values⟩, checks.allocated, ids, rfl, len, fun j hj => ⟨bounds j hj, ?_⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
  have e := List.getElem_of_eq (values (hints t) fun _ _ => rfl) (i := k) (by simpa using hk)
  simp only [List.getElem_map, bitValues, List.getElem_range, bitWord] at e
  rw [e]
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The bits of a list of words in a successful run read as bits at the recorded values. -/
theorem bitsMap_kept : ∀ (xs : List Word) {s : Builder}, Allocated s →
    KeptRun s (xs.mapM (bits · 0)) fun ys t => Allocated t ∧ ∃ ids : List Word, ys.flatten = ids.map Val.ofWord ∧
      ids.length = 64 * xs.length ∧ ∀ j ∈ ids, j < t.values.size ∧ IsBit ⟨hints t j⟩
  | [], _, hs => KeptRun.pure ⟨hs, [], rfl, rfl, by simp⟩
  | x :: xs, _, hs => by
    rw [List.mapM_cons]
    refine (bits_kept hs x).bind fun l t _ ⟨ht, ids, hl, len, hb⟩ => ?_
    refine (bitsMap_kept xs ht).bind fun ys u tu ⟨hu, ids', hys, len', hb'⟩ => KeptRun.pure
      ⟨hu, ids ++ ids', by simp [hl, hys], by simp only [List.length_append, len, len', List.length_cons]; omega,
        fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨lt, bit⟩ := hb j hj
      exact ⟨lt.trans_le tu.size, by rwa [hints, tu.values j lt]⟩
    · exact hb' j hj

/-- `mapM` with a fact of each output that depends on its input, where each step starts from an extension. -/
theorem Replay.mapM_extends {α β : Type} {f : α → Build β} {P : α → β → Builder → Prop}
    (lift : ∀ {x y t u}, P x y t → Extends t u → P x y u) :
    ∀ (xs : List α) {s : Builder}, Allocated s → (∀ x ∈ xs, ∀ t, Allocated t → Extends s t → Replay t (f x) (P x)) →
      Replay s (xs.mapM f) fun ys t => List.Forall₂ (fun x y => P x y t) xs ys
  | [], _, hs, _ => Replay.pure hs .nil
  | x :: xs, s, hs, step => by
    rw [List.mapM_cons]
    refine (step x List.mem_cons_self s hs ⟨le_rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => id⟩).bind
      fun y t ht st hy => ?_
    refine (Replay.mapM_extends (P := P) lift xs ht fun x' hx' u hu tu =>
      step x' (List.mem_cons_of_mem _ hx') u hu (st.trans tu)).bind fun ys u hu tu hys =>
        Replay.pure hu (.cons (lift hy tu) hys)

/-- A loop whose body yields and moves an invariant over the elements done. -/
private theorem replay_loop {α β : Type} (xs : List α) (init : β) (body : α → β → Build (ForInStep β))
    (P : List α → β → Builder → Prop) {s : Builder} (hs : Allocated s) (h0 : P [] init s)
    (step : ∀ done x rest b t, xs = done ++ x :: rest → Allocated t → P done b t →
      Replay t (body x b) fun r u => ∃ b', r = .yield b' ∧ P (done ++ [x]) b' u) :
    Replay s (forIn xs init body) (P xs) := by
  suffices h : ∀ rest done b t, xs = done ++ rest → Allocated t → P done b t → Replay t (forIn rest b body) (P xs) from
    h xs [] init s rfl hs h0
  intro rest
  induction rest with
  | nil =>
    intro done b t e ht h
    rw [List.append_nil] at e
    subst e
    exact Replay.pure ht h
  | cons x rest ih =>
    intro done b t e ht h
    rw [List.forIn_cons]
    refine (step done x rest b t e ht h).bind fun r u hu _ ⟨b', hr, hb'⟩ => ?_
    subst hr
    exact ih (done ++ [x]) b' u (by simp [e]) hu hb'

/-- The prefix packs read as `P_t` of each integer whose bits the inputs read. -/
theorem prefixPacks_value {s : Builder} (hs : Allocated s) {bs : List Val} (hb : ListBound bs s) :
    Replay s (prefixPacks bs) fun p t => ListBound p.toList t ∧ ∀ w, Agrees w t → ∀ N,
      bs.map (eval w) = (List.range bs.length).map (fun j => if N.testBit j then 1 else 0) →
      p.toList.map (eval w) = (List.range (bs.length + 1)).map (prefixPack N) := by
  unfold prefixPacks
  refine (replay_loop bs.zipIdx #[Val.constant 0] _
    (fun pre p b => ListBound p.toList b ∧ ListBound bs b ∧ p.size = pre.length + 1 ∧ ∀ w, Agrees w b → ∀ N,
      bs.map (eval w) = (List.range bs.length).map (fun j => if N.testBit j then 1 else 0) →
      p.toList.map (eval w) = (List.range (pre.length + 1)).map (prefixPack N))
    hs ⟨fun v hv => by simp at hv; exact hv ▸ constant_bound 0 s, hb, rfl, fun w _ N _ => by simp [prefixPack]⟩
    ?_).imp fun p t _ _ h => ⟨h.1, fun w hw N bits => by simpa using h.2.2.2 w hw N bits⟩
  intro pre x rest p q hxs hq ⟨hp, hbq, size, before⟩
  have at_x : bs.zipIdx[pre.length]? = some x := by rw [hxs]; simp
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at at_x
  obtain ⟨bit, hbit, rfl⟩ := at_x
  have lt : pre.length < bs.length := by
    have := congrArg List.length hxs
    simp only [List.length_zipIdx, List.length_append, List.length_cons] at this
    omega
  simp only [Nat.zero_add]
  refine (mul_value hq bit _ (hbq bit (List.mem_of_getElem? hbit)) (constant_bound _ q)).bind fun m t ht qt hm => ?_
  refine (add_value ht _ m ((getElem!_bound hp _).lift qt) hm.1).bind fun n u hu tu hn =>
    Replay.pure hu ⟨_, rfl, ?_, (hbq.lift qt).lift tu, by simp [size], fun w hw N bits => ?_⟩
  · intro v hv
    rw [Array.toList_push] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ((hp v hv).lift qt).lift tu
    · exact List.mem_singleton.mp hv ▸ hn.1
  · have bitRead : eval w bit = if N.testBit pre.length then 1 else 0 := by
      obtain ⟨_, hbe⟩ := List.getElem?_eq_some_iff.mp hbit
      have e := List.getElem_of_eq bits (i := pre.length) (by simp; omega)
      rw [← hbe]
      simpa using e
    have wq := qt.agrees (tu.agrees hw)
    rw [Array.toList_push, List.map_append, before w wq N bits, List.length_append, List.length_singleton,
      List.range_succ (n := pre.length + 1), List.map_append, List.map_singleton, List.map_singleton, hn.2 w hw,
      hm.2 w (tu.agrees hw), bitRead, eval_constant, getElem!_eval (before w wq N bits) (Nat.lt_succ_self _)]
    rfl

/-- A fold whose step keeps a bound and moves a value by `step` at each assignment that agrees with its end values. -/
private theorem fold_value {α β : Type} (f : β → α → Build β) (B : β → Builder → Prop)
    (value : (Word → UInt64) → β → E) (step : (Word → UInt64) → E → α → E) (xs : List α) {s : Builder} (b₀ : β)
    (hs : Allocated s) (h₀ : B b₀ s)
    (each : ∀ x ∈ xs, ∀ b t, Allocated t → s.values.size ≤ t.values.size → B b t →
      Replay t (f b x) fun b' u => B b' u ∧ ∀ w, Agrees w u → value w b' = step w (value w b) x) :
    Replay s (xs.foldlM f b₀) fun b t => B b t ∧ ∀ w, Agrees w t → value w b = xs.foldl (step w) (value w b₀) := by
  induction xs generalizing s b₀ with
  | nil => exact Replay.pure hs ⟨h₀, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine (each x List.mem_cons_self b₀ s hs le_rfl h₀).bind fun b t ht st ⟨hb, hv⟩ => ?_
    refine (ih b ht hb fun y hy b' u hu tu hb' => each y (List.mem_cons_of_mem _ hy) b' u hu (st.size.trans tu) hb').imp
      fun c u _ tu ⟨hc, hw⟩ => ⟨hc, fun w hw' => by rw [hw w hw', hv w (tu.agrees hw'), List.foldl_cons]⟩

private theorem addTo_value {s : Builder} (hs : Allocated s) (d : List (Val × Val)) (entry value : Val)
    (hd : ∀ p ∈ d, ValBound p.1 s ∧ ValBound p.2 s) (he : ValBound entry s) (hv : ValBound value s) :
    Replay s (OneHot.addTo d entry value) fun d' t => (∀ p ∈ d', ValBound p.1 t ∧ ValBound p.2 t) ∧
      ∀ w, Agrees w t → pairSum w d' = pairSum w d + eval w entry * eval w value := by
  induction d with
  | nil =>
    refine Replay.pure hs ⟨fun p hp => ?_, fun w _ => by simp [pairSum]⟩
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hv, he⟩
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    have head := hd _ List.mem_cons_self
    rw [OneHot.addTo]
    split
    · rename_i same
      subst same
      refine (add_value hs sum entry head.2 he).bind fun x t ht st hx => Replay.pure ht ⟨fun q hq => ?_, fun w hw => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨head.1.lift st, hx.1⟩
        · exact ⟨(hd q (.tail _ hq)).1.lift st, (hd q (.tail _ hq)).2.lift st⟩
      · simp only [pairSum, List.map_cons, List.sum_cons, hx.2 w hw]
        ring
    · refine (ih fun q hq => hd q (.tail _ hq)).bind fun r t ht st hr => Replay.pure ht ⟨fun q hq => ?_, fun w hw => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨head.1.lift st, head.2.lift st⟩
        · exact hr.1 q hq
      · simp only [pairSum, List.map_cons, List.sum_cons] at hr ⊢
        rw [hr.2 w hw]
        ring

/-- `select` reads as the sum of each entry times its value, where the entries sum to one. -/
theorem select_kept {s : Builder} (hs : Allocated s) (o : OneHot) (values : List Val) (ho : OneHotBound o s)
    (hv : ListBound values s) (len : values.length = o.entries.length) (nonempty : values ≠ []) :
    Replay s (o.select values) fun v t => ValBound v t ∧
      ∀ w, Agrees w t → (o.entries.map (eval w)).sum = 1 → eval w v = weighted w o.entries values := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  unfold OneHot.select
  simp only [len, guard_true, pure_bind]
  split
  · rename_i same
    exact Replay.pure hs ⟨hv first List.mem_cons_self, fun w _ one =>
      (weighted_same w o.entries rest first len same one).symm⟩
  refine (fold_value _ (fun d t => ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t) pairSum
    (fun w c (p : Val × Val) => c + eval w p.1 * eval w p.2) _ [] hs (fun _ h => nomatch h)
    fun p hp d t ht st hd => ?_).bind fun d t ht _ ⟨hd, sums⟩ => ?_
  · obtain ⟨he, hx⟩ := List.of_mem_zip hp
    exact addTo_value ht d p.1 p.2 hd (valBound_grow (ho _ he) st) (valBound_grow (hv _ hx) st)
  refine (fold_value _ ValBound (fun w a => eval w a) (fun w c (p : Val × Val) => c + eval w p.2 * eval w p.1)
    _ (Val.constant 0) ht (constant_bound 0 t) fun p hp a u hu tu ha => ?_).imp
    fun v u _ tu ⟨hb, fold⟩ => ⟨hb, fun w hw _ => ?_⟩
  · have bound := hd p (List.mem_of_mem_filter hp)
    refine (mul_value hu p.2 p.1 (valBound_grow bound.2 tu) (valBound_grow bound.1 tu)).bind fun m c hc uc hm => ?_
    exact (add_value hc a m (ha.lift uc) hm.1).imp fun _ _ _ e h => ⟨h.1, fun w hw => by
      rw [h.2 w hw, hm.2 w (e.agrees hw)]⟩
  · rw [fold w hw, foldl_add, eval_constant, zero_add]
    change pairSum w (d.filter _) = _
    rw [pairSum_filter, sums w (tu.agrees hw), foldl_add]
    simp [pairSum, weighted]

/-- `mux` reads as `sel (on + off) + off`. -/
theorem mux_value {s : Builder} (hs : Allocated s) {sel on off : Val} (hsel : ValBound sel s) (hon : ValBound on s)
    (hoff : ValBound off s) :
    Replay s (mux sel on off) fun v t => ValBound v t ∧
      ∀ w, Agrees w t → eval w v = eval w sel * (eval w on + eval w off) + eval w off := by
  unfold mux
  split
  · rename_i one
    subst one
    exact Replay.pure hs ⟨hon, fun w _ => by rw [eval_constant, one_mul, add_assoc, LeanPcs.Field.add_self_E,
      add_zero]⟩
  split
  · rename_i _ zero
    subst zero
    exact Replay.pure hs ⟨hoff, fun w _ => by rw [eval_constant, zero_mul, zero_add]⟩
  refine (add_value hs on off hon hoff).bind fun a t ht st ha => ?_
  refine (mul_value ht sel a (hsel.lift st) ha.1).bind fun m u hu tu hm => ?_
  exact (add_value hu m off hm.1 ((hoff.lift st).lift tu)).imp fun _ _ _ e h => ⟨h.1, fun w hw => by
    rw [h.2 w hw, hm.2 w (e.agrees hw), ha.2 w (tu.agrees (e.agrees hw))]⟩

end VerifierCircuit.Proof
