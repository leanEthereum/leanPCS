module

public import VerifierCircuit.Proof.WhirRunsMerkle
public import VerifierCircuit.Proof.SizesURowCountRuns
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.ComposePinsUSizesFresh
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.SizesUAnnouncedPlaceSim

/-! # Records of a one-hot for any hints

From an allocated builder with any hints, `OneHot.new` at a value in its interval records its run
(`oneHot_new_records`). The entries of an equality table of bits past the first have offset zero
(`eqKernel_offsets`), so the zero checks of the entries past the interval record copies.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem Records.guard {α : Type} {s : Builder} {p : Prop} [Decidable p] (hp : p) {f : Build α}
    {P : α → Builder → Prop} (h : Records s f P) : Records s (do _root_.guard p; f) P := by
  simpa [_root_.guard, hp] using h

private theorem pairs_offsets {r : Val} (hr : r.offset = 0) : ∀ {low : List Val} {s u : Builder}
    {ps : List (Val × Val)},
    ((low.mapM fun (v : Val) => do let hi ← v.mul r; pure ((← v.add hi), hi)) : Build _).run s = some (ps, u) →
    ps.map (·.1.offset) = low.map (·.offset) ∧ ps.map (·.2.offset) = List.replicate low.length 0
  | [], s, u, ps, run => by
    simp only [List.mapM_nil] at run
    cases run
    simp
  | v :: low, s, u, ps, run => by
    rw [List.mapM_cons] at run
    obtain ⟨p, u₁, first, run⟩ := run_bind_some run
    obtain ⟨rest', u₃, tail', run⟩ := run_bind_some run
    cases run
    obtain ⟨hi, u₄, product, first⟩ := run_bind_some first
    obtain ⟨sum, u₅, added, first⟩ := run_bind_some first
    cases first
    obtain ⟨heads, tails⟩ := pairs_offsets hr tail'
    have zero := (mul_offset_zero v r (.inr hr)).run product
    simp only [List.map_cons, heads, tails, List.length_cons, List.replicate_succ, (add_offset v hi).run added, zero,
      add_zero, and_self]

/-- The entries of an equality table of points with offset zero have offset zero past the first. -/
theorem eqKernel_offsets {point : List Val} (hp : ∀ r ∈ point, r.offset = 0) {s t : Builder} {out : List Val}
    (run : (eqKernel point).run s = some (out, t)) : ∀ v ∈ out.drop 1, v.offset = 0 := by
  suffices shape : ∀ (point low : List Val) (s t : Builder) (out : List Val), (∀ r ∈ point, r.offset = 0) →
      (∃ c n, low.map (·.offset) = c :: List.replicate n 0) →
      (point.foldlM (fun (low : List Val) (r : Val) => (do
        let pairs ← low.mapM fun (v : Val) => do
          let hi ← v.mul r
          return (← v.add hi, hi)
        return pairs.map Prod.fst ++ pairs.map Prod.snd : Build (List Val))) low).run s = some (out, t) →
      ∃ c n, out.map (·.offset) = c :: List.replicate n 0 by
    obtain ⟨c, n, e⟩ := shape point _ s t out hp ⟨1, 0, rfl⟩ run
    intro v hv
    have := List.mem_map_of_mem (f := (·.offset)) hv
    rw [List.map_drop, e, List.drop_one, List.tail_cons] at this
    exact List.eq_of_mem_replicate this
  intro point
  induction point with
  | nil =>
    intro low s t out _ h run
    cases run
    exact h
  | cons r point ih =>
    intro low s t out hp ⟨c, n, e⟩ run
    rw [List.foldlM_cons] at run
    obtain ⟨next, u, step, run⟩ := run_bind_some run
    obtain ⟨ps, u₁, pairs, step⟩ := run_bind_some step
    cases step
    refine ih _ _ _ _ (fun x hx => hp x (.tail _ hx)) ?_ run
    obtain ⟨heads, tails⟩ := pairs_offsets (hp r List.mem_cons_self) pairs
    refine ⟨c, n + low.length, ?_⟩
    rw [List.map_append, List.map_map, List.map_map]
    change ps.map (·.1.offset) ++ ps.map (·.2.offset) = _
    rw [heads, tails, e, List.cons_append, List.replicate_add]


private theorem pair_fresh {u : Builder} (hu : Allocated u) {v : Val} {y : Ext} (hv : ValBound v u)
    (cells : v.cells.isSome) (hy : Bounded y u) :
    Replay u (do let hi ← v.mul (.fromLimbs y); return ((← v.add hi), hi))
      fun p t => ValBound p.1 t ∧ ValBound p.2 t ∧ NewCells u.values.size p.1 ∧ NewCells u.values.size p.2 ∧
        p.1.cells ≠ p.2.cells := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp cells
  refine (mul_newCells hu hv hy).bind fun hi t ht ut ⟨hhi, form⟩ => ?_
  obtain ⟨X, hX, nX⟩ : NewCells u.values.size hi := by
    rcases form with ⟨rfl, -⟩ | ⟨rfl, -⟩ | fresh
    · simp [Val.constant] at hx
    · simp [Val.constant] at hx
    · exact fresh
  refine (add_apart ht (hv.lift ut) hhi hx hX (cells_ne (hv.first hx) nX) le_rfl).bind
    fun sum c hc tc ⟨hsum, ⟨Z, hZ, nZ⟩⟩ => Replay.pure hc ⟨hsum, hhi.lift tc, ⟨Z, hZ, ut.size.trans nZ⟩,
      ⟨X, hX, nX⟩, ?_⟩
  rw [hZ, hX]
  intro e
  cases e
  exact Nat.lt_irrefl _ ((hhi.first hX).trans_le nZ)

/-- The entries of an equality table of a nonempty point of words have cells. -/
theorem eqKernel_cells {s : Builder} (hs : Allocated s) {ids : List Word} (hi : ∀ i ∈ ids, i < s.values.size)
    (nonempty : ids ≠ []) : Replay s (eqKernel (ids.map Val.ofWord)) fun out t =>
      ListBound out t ∧ ∀ v ∈ out, v.cells.isSome := by
  let P : List Val → Builder → Prop := fun L t => ListBound L t ∧ (L = [.constant 1] ∨ ∀ v ∈ L, v.cells.isSome)
  have step : ∀ (L : List Val) (r : Val) (y : Ext), r = .fromLimbs y → ∀ b, Allocated b → Bounded y b → P L b →
      Replay b (do
        let pairs ← L.mapM fun (v : Val) => do
          let hi ← v.mul r
          return (← v.add hi, hi)
        return pairs.map Prod.fst ++ pairs.map Prod.snd : Build (List Val))
        fun L' t => ListBound L' t ∧ ∀ v ∈ L', v.cells.isSome := by
    intro L r y hr b hb hy ⟨hL, form⟩
    subst hr
    refine (Replay.mapM _ (fun (p : Val × Val) t => ValBound p.1 t ∧ ValBound p.2 t ∧ p.1.cells.isSome ∧
        p.2.cells.isSome) (fun ⟨h₁, h₂, c₁, c₂⟩ g => ⟨valBound_grow h₁ g, valBound_grow h₂ g, c₁, c₂⟩) L hb
      fun v hv t ht bt => ?_).bind fun ps t ht _ ⟨_, hps⟩ => Replay.pure ht ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hvt := valBound_grow (hL v hv) bt
      have vForm : v.cells.isSome ∨ v = .constant 1 := by
        rcases form with rfl | all
        · exact .inr (List.mem_singleton.mp hv)
        · exact .inl (all v hv)
      refine (mul_newCells ht hvt (fun i hi' => (hy i hi').trans_le bt)).bind
        fun hi u hu tu ⟨hhi, hiForm⟩ => ?_
      have hiSome : hi.cells.isSome := by
        rcases hiForm with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨X, hX, -⟩
        · rcases vForm with c | e
          · simp [Val.constant] at c
          · simp [Val.constant] at e
        · rfl
        · simp [hX]
      have apart : ∀ x, v.cells = some x → hi.cells ≠ some x := by
        intro x hx e
        rcases hiForm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨X, hX, nX⟩
        · simp [Val.constant] at hx
        · simp [Val.constant] at hx
        · rw [hX] at e
          cases e
          exact absurd ((hvt x hx) x[0] (by simp)) (Nat.not_lt_of_le nX)
      refine (add_isSome_replay hu (hvt.lift tu) hhi (.inr hiSome) apart).bind
        fun sum c hc uc ⟨hsum, sumSome⟩ => Replay.pure hc ⟨hsum, hhi.lift uc, sumSome, hiSome⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hps p hp).1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hps p hp).2.1
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hps p hp).2.2.1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hps p hp).2.2.2
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  unfold eqKernel
  rw [List.map_cons, List.foldlM_cons]
  have first : Bounded #v[i, 0, 0] s := by
    have := ofWord_bound hs (hi i List.mem_cons_self)
    exact this _ rfl
  refine (step [.constant 1] _ _ rfl s hs first ⟨fun v hv => by
    rw [List.mem_singleton.mp hv]; exact constant_bound 1 s, .inl rfl⟩).bind fun L b hb sb ⟨hL, cells⟩ => ?_
  refine Replay.listFold (rest.map Val.ofWord) L (P := fun L t => ListBound L t ∧ ∀ v ∈ L, v.cells.isSome) hb
    ⟨hL, cells⟩ fun x hx c hc bc L' ⟨hL', cells'⟩ => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have bound : Bounded #v[j, 0, 0] c := by
    have := ofWord_bound hc ((hi j (List.mem_cons_of_mem _ hj)).trans_le (sb.size.trans bc))
    exact this _ rfl
  exact step L' _ _ rfl c hc bound ⟨hL', .inr cells'⟩

private theorem newCells_isSome {n : Nat} {v : Val} (h : NewCells n v) : v.cells.isSome := by
  obtain ⟨Z, hZ, -⟩ := h
  simp [hZ]

private theorem pairs_fresh {y : Ext} : ∀ {low : List Val} {u : Builder}, Allocated u → Bounded y u →
    ListBound low u → (∀ v ∈ low, v.cells.isSome) →
    Replay u (low.mapM fun (v : Val) => do let hi ← v.mul (.fromLimbs y); return ((← v.add hi), hi))
      fun ps t => (∀ p ∈ ps, ValBound p.1 t ∧ ValBound p.2 t ∧ NewCells u.values.size p.1 ∧
        NewCells u.values.size p.2) ∧ ((ps.map Prod.fst ++ ps.map Prod.snd).map Val.cells).Nodup
  | [], u, hu, _, _, _ => Replay.pure hu ⟨by simp, by simp⟩
  | v :: low, u, hu, hy, hl, hc => by
    rw [List.mapM_cons]
    refine (pair_fresh hu (hl v (by simp)) (hc v (by simp)) hy).bind fun p t ht ut ⟨h1, h2, n1, n2, ne⟩ => ?_
    refine (pairs_fresh ht (hy.lift ut) (fun x hx => (hl x (.tail _ hx)).lift ut)
      (fun x hx => hc x (.tail _ hx))).bind fun ps c hc' tc ⟨each, nd⟩ => Replay.pure hc' ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨h1.lift tc, h2.lift tc, n1, n2⟩
      · obtain ⟨a, b, ⟨X, hX, nX⟩, ⟨Y, hY, nY⟩⟩ := each q hq
        exact ⟨a, b, ⟨X, hX, ut.size.trans nX⟩, ⟨Y, hY, ut.size.trans nY⟩⟩
    · have older (z : Val) (bz : ValBound z t) (cz : z.cells.isSome) :
          z.cells ∉ (ps.map Prod.fst ++ ps.map Prod.snd).map Val.cells := by
        intro m
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp cz
        obtain ⟨w, hw, e⟩ := List.mem_map.mp m
        have fresh : NewCells t.values.size w := by
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
            exact (each q hq).2.2.1
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
            exact (each q hq).2.2.2
        obtain ⟨Z, hZ, nZ⟩ := fresh
        rw [hZ, hx] at e
        cases e
        exact Nat.lt_irrefl _ ((bz.first hx).trans_le nZ)
      have perm : List.Perm (((p :: ps).map Prod.fst ++ (p :: ps).map Prod.snd).map Val.cells)
          (p.1.cells :: p.2.cells :: (ps.map Prod.fst ++ ps.map Prod.snd).map Val.cells) := by
        simp only [List.map_cons, List.cons_append, List.map_append]
        exact List.Perm.cons _ List.perm_middle
      refine perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨older _ h2 (newCells_isSome n2), nd⟩⟩)
      intro m
      rcases List.mem_cons.mp m with e | m
      · exact ne e
      · exact older _ h1 (newCells_isSome n1) (by simpa using m)

/-- The entries of an equality table of two or more words have different cells. -/
theorem eqKernel_nodup {s : Builder} (hs : Allocated s) {ids : List Word} (hi : ∀ i ∈ ids, i < s.values.size)
    (two : 2 ≤ ids.length) : Replay s (eqKernel (ids.map Val.ofWord)) fun out t =>
      ListBound out t ∧ (∀ v ∈ out, v.cells.isSome) ∧ (out.map Val.cells).Nodup := by
  obtain ⟨i, j, rest, rfl⟩ : ∃ i j rest, ids = i :: j :: rest := by
    match ids, two with
    | i :: j :: rest, _ => exact ⟨i, j, rest, rfl⟩
  have word (k : Word) (hk : k ∈ i :: j :: rest) (t : Builder) (st : s.values.size ≤ t.values.size)
      (ht : Allocated t) : Bounded #v[k, 0, 0] t :=
    ofWord_bound ht ((hi k hk).trans_le st) _ rfl
  have fresh (L : List Val) (k : Word) (hk : k ∈ i :: j :: rest) (t : Builder) (ht : Allocated t)
      (st : s.values.size ≤ t.values.size) (hL : ListBound L t) (cells : ∀ v ∈ L, v.cells.isSome) :
      Replay t (do
        let pairs ← L.mapM fun (v : Val) => do
          let hi ← v.mul (Val.ofWord k)
          return (← v.add hi, hi)
        return pairs.map Prod.fst ++ pairs.map Prod.snd : Build (List Val))
        fun L' u => ListBound L' u ∧ (∀ v ∈ L', v.cells.isSome) ∧ (L'.map Val.cells).Nodup := by
    refine (pairs_fresh ht (word k hk t st ht) hL cells).bind fun ps u hu _ ⟨each, nd⟩ => Replay.pure hu ⟨?_, ?_, nd⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact (each q hq).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact (each q hq).2.1
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact newCells_isSome (each q hq).2.2.1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact newCells_isSome (each q hq).2.2.2
  have first := eqKernel_cells hs (ids := [i]) (fun k hk => hi k (by rw [List.mem_singleton.mp hk]; simp)) (by simp)
  unfold eqKernel at first ⊢
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure] at first ⊢
  refine first.bind fun L t ht st ⟨hL, cells⟩ => (fresh L j (by simp) t ht st.size hL cells).bind
    fun L' u hu tu ⟨hL', cells', nd'⟩ => ?_
  refine Replay.listFold (rest.map Val.ofWord) L' (P := fun L t => ListBound L t ∧ (∀ v ∈ L, v.cells.isSome) ∧
    (L.map Val.cells).Nodup) hu ⟨hL', cells', nd'⟩ fun x hx c hc uc L'' ⟨hL'', cells'', _⟩ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact fresh L'' k (by simp [hk]) c hc (st.size.trans (tu.size.trans uc)) hL'' cells''

/-- At a value in its interval, `OneHot.new` records its run from an allocated builder with any hints. -/
theorem oneHot_new_records {s : Builder} (hs : Allocated s) {low high value : Nat} (lowV : low ≤ value)
    (valueHigh : value ≤ high) :
    Records s (OneHot.new low high value) (fun o t => o.low = low ∧ o.value = value ∧
      o.entries.length = high - low + 1 ∧ OneHotBound o t ∧ Pins.Front.OneHot.Separate t o) := by
  have fill : high - low + 1 ≤ 2 ^ log2Ceil (high - low + 1) := (log2Ceil_le _ _).mp (Nat.le_refl _)
  unfold OneHot.new
  refine Records.guard ⟨by omega, lowV, valueHigh⟩ (Records.guard (by omega) ?_)
  refine (booleans_records hs _).bind fun bits b hb sb ⟨ids, e, idsLength, idsBound⟩ => ?_
  subst e
  have bound : ListBound (ids.map Val.ofWord) b := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact ofWord_bound hb (idsBound i hi)
  refine ((eqKernel_replay hb _ bound).records.withRun fun entries u run => run).bind
    fun entries u hu bu ⟨he, run⟩ => ?_
  have length := eqKernel_size _ run
  have offsets := eqKernel_offsets (fun r hr => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    rfl) run
  simp only [List.length_map, idsLength, List.length_range] at length
  refine (Records.loop _ PUnit.unit _ (fun _ _ q => u.values.size ≤ q.values.size) hu (Nat.le_refl _)
    fun pre x rest _ q split hq uq _ => ?_).bind fun _ v hv uv grow => ?_
  · have mem : x ∈ entries.drop (high - low + 1) := by rw [split]; simp
    have zero := offsets x (List.drop_subset_drop_left entries (by omega) mem)
    exact (assertEq_records hq (valBound_grow (he x (List.mem_of_mem_drop mem)) uq) (constant_bound 0 q)
      (.inl (by rw [zero]; rfl))).bind fun _ c hc qc _ => Records.pure hc ⟨_, rfl, uq.trans qc⟩
  · have taken : (entries.take (high - low + 1)).length = high - low + 1 := by
      simp only [List.length_take, length]
      omega
    have bound : OneHotBound ⟨low, value, entries.take (high - low + 1)⟩ v :=
      fun x hx => valBound_grow (he x (List.mem_of_mem_take hx)) grow
    refine Records.pure hv ⟨rfl, rfl, taken, bound, ?_⟩
    have celled (cells : ∀ x ∈ entries, x.cells.isSome) :
        ∀ e ∈ entries.take (high - low + 1), ∃ x, e.cells = some x ∧ Pins.Front.Bound v x := by
      intro e he'
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (cells e (List.mem_of_mem_take he'))
      refine ⟨x, hx, fun i => ?_⟩
      rw [hv.size]
      exact bound e he' x hx _ (by simp)
    match h : ids.length, idsLength with
    | 0, idsLength =>
      left
      rw [taken]
      simp only [List.length_map, List.length_range] at idsLength
      rw [← idsLength] at fill
      simpa using fill
    | 1, idsLength =>
      obtain ⟨out, _, run', -, -, -, cells⟩ := eqKernel_cells hb idsBound (List.ne_nil_of_length_pos (by omega))
      obtain rfl : entries = out := (Prod.mk.inj (Option.some.inj (run.symm.trans run'))).1
      simp only [List.length_map, List.length_range] at idsLength
      rw [← idsLength] at fill
      by_cases one : high - low + 1 = 1
      · exact .inl (taken.trans one)
      · exact .inr ⟨celled cells, .inl (by rw [taken]; simp at fill; omega)⟩
    | n + 2, _ =>
      obtain ⟨out, _, run', -, -, -, cells, nd⟩ := eqKernel_nodup hb idsBound (by omega)
      obtain rfl : entries = out := (Prod.mk.inj (Option.some.inj (run.symm.trans run'))).1
      refine .inr ⟨celled cells, .inr ?_⟩
      rw [List.map_take]
      exact nd.sublist (List.take_sublist _ _)

end VerifierCircuit.Proof
