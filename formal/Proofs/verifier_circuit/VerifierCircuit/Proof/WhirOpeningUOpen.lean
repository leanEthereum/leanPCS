module

public import VerifierCircuit.Proof.WhirOpeningUOpenEntries
public import VerifierCircuit.Proof.LeafClaimsHonest

open LeanPCS

/-! # The honest Merkle opening of a WHIR level

The entries of the stock opening (`entries_active`, `entries_inactive`) have the hypotheses of the honest opening, and
the honest witness satisfies the opening (`LeafClaims.opening_honest`). The opening folds only leaves of `leafWords`
words, so the fold of a list of another length is free (`foldOrZero`). An entry that does not repeat has a larger index
than each entry before it, so the free claims of the opening are the dead claims of the entries that repeat
(`openForward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPcs.Protocol.Compile (mem_distinctPositions)

/-- A one-hot that reads `v` at the hints of `s` reads `v` at each assignment that agrees with `s`. -/
private theorem oneHotReads_agrees {s : Builder} {w : Word → UInt64} {o : OneHot} {v : ℕ} (hb : OneHotBound o s)
    (hw : Agrees w s) (h : OneHotReads (hints s) o v) : OneHotReads w o v :=
  ⟨h.1, h.2.1, by rw [← h.2.2]; exact List.map_congr_left fun x hx => eval_agrees (hb x hx) hw⟩

/-- The fold for each word list. A list of another length than `leafWords` folds to zero. -/
private def foldOrZero (leafWords : ℕ) (fold : List Word → Build Val) (ws : List Word) : Build Val :=
  if ws.length = leafWords then fold ws else pure (Val.constant 0)

private def valueOrZero (leafWords : ℕ) (F : (Word → UInt64) → List UInt64 → E) (w : Word → UInt64)
    (xs : List UInt64) : E :=
  if xs.length = leafWords then F w xs else 0

/-- The honest fold of `opening_honest` from the replay of the fold of lists of `leafWords` words. -/
private theorem foldOrZero_honest {s : Builder} {leafWords : ℕ} {fold : List Word → Build Val}
    {F : (Word → UInt64) → List UInt64 → E} {pre : (Word → UInt64) → Prop}
    (hfold : ∀ ws q, Allocated q → q.constants[(0 : UInt64)]? = some 0 → s.values.size ≤ q.values.size →
      (∀ i ∈ ws, i < q.values.size) → ws.length = leafWords →
      Replay q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w b → eval w v = F w (ws.map w))) :
    ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) →
      Honestly q (foldOrZero leafWords fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
        (fun w v => eval w v = valueOrZero leafWords F w (ws.map w)) pre := by
  intro ws q hq sq zq hws
  unfold foldOrZero
  split
  · rename_i hlen
    refine (Honestly.ofReplay (hfold ws q hq zq sq hws hlen) fun v b w _ h hw _ => ?_).imp (fun _ _ h => h)
      (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) fun _ _ _ _ h => h
    rw [h.2.2 w hw]
    simp only [valueOrZero, List.length_map, hlen, ↓reduceIte]
  · rename_i hlen
    refine Honestly.pure hq ⟨(fun _ h => nomatch h), zq⟩ fun w _ _ => ?_
    simp [valueOrZero, hlen, eval, Val.constant]

theorem ofBits_inj {q n : ℕ} (hq : q < 2 ^ 64) (hn : n < 2 ^ 64) (h : K.ofBits q = K.ofBits n) : q = n := by
  have := congrArg (fun a : K => a.lane.toNat) h
  simp only [K.ofBits, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hn] at this
  exact this

/-- The first entry of an index does not repeat. -/
theorem first_entry {xs : List LeafClaims.EntryValue} (first : ∀ x ∈ xs.head?, x.repeat = false)
    (chain : xs.IsChain fun x y => y.repeat = true → y.index = x.index) {q : ℕ} {x : LeafClaims.EntryValue}
    (hx : xs.find? (fun x => x.index = q) = some x) : x.repeat = false := by
  obtain ⟨hq, pre, post, rfl, hpre⟩ := List.find?_eq_some_iff_append.mp hx
  simp only [decide_eq_true_eq] at hq
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre, y, rfl⟩
  · exact first x rfl
  cases h : x.repeat
  · rfl
  have link := (List.isChain_append.mp chain).2.2 y (by simp) x rfl h
  have := hpre y (by simp)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
  exact absurd (link.symm.trans hq) this

/-- The leaf of the first entry of index `q`, which does not repeat, is the serializer's leaf of `q`. -/
private theorem firstLeaf_eq {w : Word → UInt64} {o : Universal.Merkle.OpeningCells} {q : ℕ}
    {x : LeafClaims.EntryValue}
    (hx : (o.entries.map (LeafClaims.EntryValue.ofCells w)).find? (fun x => x.index = q) = some x)
    (hr : x.repeat = false) :
    ∃ c ∈ o.entries, LeafClaims.EntryValue.ofCells w c = x ∧ eval w c.2.2 = 0 ∧ firstLeaf w o q = x.leaf := by
  rw [List.find?_map] at hx
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hq, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hc
  have zero : eval w c.2.2 = 0 := by simpa [LeafClaims.EntryValue.ofCells] using hr
  have index : (w c.1).toNat = q := by simpa [LeafClaims.EntryValue.ofCells] using hq
  refine ⟨c, List.mem_of_find?_eq_some hc, rfl, zero, ?_⟩
  have found : o.entries.find? (fun x => (w x.1).toNat = q ∧ eval w x.2.2 = 0) = some c := by
    refine List.find?_eq_some_iff_append.mpr ⟨by simp [index, zero], pre, post, hsplit, fun a ha => ?_⟩
    have other : (w a.1).toNat ≠ q := by simpa [LeafClaims.EntryValue.ofCells] using hpre a ha
    simp [other]
  simp only [firstLeaf, found, LeafClaims.EntryValue.ofCells]

/-- The values of the entries of an opening, in the order of the entries. -/
def entryValues (es : List Universal.Merkle.Entry) : List LeafClaims.EntryValue :=
  es.map fun e => ⟨e.path.leafIndex, e.path.leaf, e.repeat⟩

/-- Each slot has an entry, whose index is the value of the slot. -/
theorem HonestEntries.slot {xs : List ℕ} {f : ℕ → Spec.Verifier.Compile.Opening}
    {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es) {k : ℕ} (hk : k < xs.length) :
    ∃ e ∈ es, e.slot = k ∧ e.path.leafIndex = xs[k] := by
  obtain ⟨e, hes, hek⟩ := List.mem_map.mp (he.slots.mem_iff.mpr (List.mem_range.mpr hk))
  have := he.index e hes
  rw [hek, List.getElem?_eq_getElem hk, Option.some.injEq] at this
  exact ⟨e, hes, hek, this.symm⟩

/-- The index of each entry is the value of a slot. -/
theorem HonestEntries.mem {xs : List ℕ} {f : ℕ → Spec.Verifier.Compile.Opening}
    {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es) {e : Universal.Merkle.Entry} (hes : e ∈ es) :
    e.path.leafIndex ∈ xs :=
  List.mem_of_getElem? (he.index e hes)

/-- The serializer's leaf of each value of a slot is the leaf of the path of the value. -/
private theorem firstLeaf_honest {w : Word → UInt64} {o : Universal.Merkle.OpeningCells} {xs : List ℕ}
    {f : ℕ → Spec.Verifier.Compile.Opening} {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es)
    (cells : o.entries.map (LeafClaims.EntryValue.ofCells w) = entryValues es)
    (first : ∀ x ∈ (entryValues es).head?, x.repeat = false)
    (chain : (entryValues es).IsChain fun x y => y.repeat = true → y.index = x.index) {q : ℕ} (hq : q ∈ xs) :
    firstLeaf w o q = (f q).leaf := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨e, hes, -, he'⟩ := he.slot hk
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (xs := entryValues es) (p := fun x => decide (x.index = xs[k]))).mpr
      ⟨⟨e.path.leafIndex, e.path.leaf, e.repeat⟩, List.mem_map_of_mem hes, by simp [he']⟩)
  obtain ⟨-, -, -, -, leaf⟩ := firstLeaf_eq (o := o) (cells ▸ hx) (first_entry first chain hx)
  rw [leaf]
  obtain ⟨e', he'', rfl⟩ := List.mem_map.mp (show x ∈ entryValues es from List.mem_of_find?_eq_some hx)
  have index : e'.path.leafIndex = xs[k] := by simpa using List.find?_some hx
  dsimp only
  rw [he.paths e' he'', index]

/-- The values that an honest opening returns are the folds of the leaves of the paths of the slots. -/
private theorem values_honest {w : Word → UInt64} {values : List Val} {xs : List ℕ}
    {f : ℕ → Spec.Verifier.Compile.Opening} {es : List Universal.Merkle.Entry} (he : HonestEntries xs f es)
    (len : values.length = xs.length) (G : List K → E)
    (slot : ∀ e ∈ es, (values.map (eval w))[e.slot]? = some (G e.path.leaf)) :
    values.map (eval w) = xs.map fun q => G (f q).leaf := by
  refine List.ext_getElem (by simp [len]) fun k h₁ h₂ => ?_
  obtain ⟨e, hes, hek, index⟩ := he.slot (by simpa using h₂)
  have := slot e hes
  rw [hek, List.getElem?_eq_getElem h₁, Option.some.injEq] at this
  rw [this, List.getElem_map, ← index, ← he.paths e hes]

/-- The free claims of an active honest opening are dead. The entries that do not repeat give the claims of the leaves
once each, so a live free claim at a leaf would give the claim twice. -/
private theorem frees_dead {w : Word → UInt64} {pool after : Universal.Merkle.Pool} {part : HashPool.Pool K K}
    {ys : List LeafClaims.EntryValue} {L : K} {t : HashPool.Tree} (adds : LeafClaims.Adds w pool after part)
    (trees : part.trees = [t])
    (gives : after.gives.toList.map (valPair w) =
      pool.gives.toList.map (valPair w) ++ ys.map fun x => LeafClaims.recordOf (x.claim L))
    (ordered : ys.Pairwise fun x y => y.repeat = false → x.index < y.index) (small : ∀ x ∈ ys, x.index < 2 ^ 64)
    (leaves : ∀ x ∈ ys, x.repeat = false → x.claim L ∈ t.leaves .field) :
    ∀ c ∈ part.frees, c.level = HashPool.Encoding.field.dead := by
  have perm : (ys.map (·.claim L)).Perm (part.frees ++ t.leaves .field) := by
    have h := adds.gives
    rw [gives] at h
    have h' := ((List.perm_append_left_iff _).mp h).map fun r => HashPool.hintClaim (HashPool.hintOf r)
    simp only [List.map_map, Function.comp_def, LeafClaims.hintClaim_recordOf, List.map_id'] at h'
    simpa [HashPool.Pool.gives, adds.nodes, trees] using h'
  intro c hc
  by_contra dead
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_append_left _ hc))
  have live : y.repeat = false := by
    cases h : y.repeat
    · rfl
    · simp [LeafClaims.EntryValue.claim, h, HashPool.Encoding.field] at dead
  have nonzero : L ≠ 0 := by
    simpa [LeafClaims.EntryValue.claim, live, HashPool.Encoding.field] using dead
  have same : ∀ x ∈ ys, x.claim L = y.claim L → x.repeat = false ∧ x.index = y.index := by
    intro x hx e
    have hx' : x.repeat = false := by
      cases h : x.repeat
      · rfl
      · have := congrArg HashPool.Claim.level e
        simp [LeafClaims.EntryValue.claim, h, live] at this
        exact absurd this.symm nonzero
    refine ⟨hx', ofBits_inj (small x hx) (small y hy) ?_⟩
    simpa [LeafClaims.EntryValue.claim] using congrArg HashPool.Claim.index e
  have one : (ys.filter fun x => x.claim L == y.claim L).length ≤ 1 := by
    have pw := ordered.filter fun x => x.claim L == y.claim L
    have mem : ∀ x ∈ ys.filter (fun x => x.claim L == y.claim L), x.repeat = false ∧ x.index = y.index :=
      fun x hx => by
        obtain ⟨hx, e⟩ := List.mem_filter.mp hx
        exact same x hx (by simpa using e)
    generalize ys.filter (fun x => x.claim L == y.claim L) = l at pw mem
    match l, pw, mem with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: _, pw, mem =>
      have := (List.pairwise_cons.mp pw).1 b (by simp) (mem b (by simp)).1
      have := (mem a (by simp)).2
      have := (mem b (by simp)).2
      omega
  have count := perm.count_eq (y.claim L)
  rw [List.count_append] at count
  have hfree := List.count_pos_iff.mpr hc
  have hleaf := List.count_pos_iff.mpr (leaves y hy live)
  have : (ys.map (·.claim L)).count (y.claim L) ≤ 1 := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    exact one
  omega

/-- The honest Merkle opening of a level from the stock opening that the stock reader accepts (`OpenForward`). -/
theorem openForward : OpenForward where
  active := by
    intro s t pool tree queries rowWords leafWords fold F honest row node rest openings hs zero reads hq hroot hactive
      hheight hrow kactive kheight deep positive fits number few _ heightv rowv on heightAt rowAt nonempty below
      values stock hfold
    have hdeep : honest.height ≤ 64 := by have := heightAt.2.1; omega
    have hrowle : row ≤ leafWords := (OneHotReads.high rowAt).trans fits
    have head : honest.positions[0]! ∈ honest.positions := by
      obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil nonempty
      rw [hp]
      simp
    set xs := honest.positions ++
      List.replicate (queries.length - honest.positions.length) honest.positions[0]! with hxs
    have members : ∀ q, q ∈ xs ↔ q ∈ honest.positions := by
      intro q
      simp only [xs, List.mem_append, List.mem_replicate]
      constructor
      · rintro (h | ⟨-, rfl⟩)
        · exact h
        · exact head
      · exact Or.inl
    have small : ∀ q ∈ xs, q < 2 ^ 64 := fun q hq =>
      (below q ((members q).mp hq)).trans_le (Nat.pow_le_pow_right (by decide) hdeep)
    have lanes : queries.map (fun v => (eval (hints s) v).c0.lane.toNat) = xs := by
      have h := congrArg (List.map fun e : E => e.c0.lane.toNat) values
      rw [List.map_map, List.map_map] at h
      rw [show (fun v => (eval (hints s) v).c0.lane.toNat) = (fun e : E => e.c0.lane.toNat) ∘ eval (hints s) from rfl,
        h]
      exact (List.map_congr_left fun q hq => by simp only [Function.comp_apply]; exact eOfNat_toNat (small q hq)).trans
        (List.map_id _)
    have qlen : queries.length = xs.length := by rw [← lanes, List.length_map]
    have hne : queries ≠ [] := by
      have : honest.positions.length ≤ xs.length := by simp [xs]
      have := List.length_pos_of_ne_nil nonempty
      exact List.ne_nil_of_length_pos (by omega)
    have leafLength : ∀ q ∈ honest.positions, (honest.leafAt q).length = leafWords := by
      intro q hq'
      obtain ⟨words, hw, eq⟩ := stock.shape q hq'
      rw [eq, List.length_append, List.length_replicate, hw]
      omega
    obtain ⟨es, nodes, entriesRun, he, hnodes⟩ := entries_active (s := s) pool tree queries row leafWords honest node
      xs reads number (number ▸ few) heightv hdeep lanes members below stock
    have pathLeaf : ∀ e ∈ es, ∃ words : List K, words.length = row ∧
        e.path.leaf = List.replicate (leafWords - row) 0 ++ words := by
      intro e hes
      rw [he.paths e hes]
      exact stock.shape _ ((members _).mp (he.mem hes))
    have leafLen : ∀ e ∈ es, e.path.leaf.length = leafWords := by
      intro e hes
      rw [he.paths e hes]
      exact leafLength _ ((members _).mp (he.mem hes))
    have esLen : es.length = queries.length := by simpa [qlen] using he.slots.length_eq
    have pre_of : ∀ w, Agrees w s → True ∧ eval w tree.active = (if true then 1 else 0) ∧
        OneHotReads w tree.height honest.height ∧ OneHotReads w rowWords row ∧
        ∀ e ∈ es, ∀ q ∈ queries[e.slot]?, eval w q = eOfNat e.path.leafIndex := by
      intro w hw
      refine ⟨trivial, by rw [eval_agrees hactive hw, on]; rfl, oneHotReads_agrees hheight hw heightAt,
        oneHotReads_agrees hrow hw rowAt, fun e hes q hq' => ?_⟩
      rw [eval_agrees (hq q (List.mem_of_getElem? hq')) hw]
      have h := congrArg (·[e.slot]?) values
      simp only [List.getElem?_map, Option.mem_def.mp hq', he.index e hes, Option.map_some, Option.some.injEq] at h
      exact h
    obtain ⟨a, b, run, hb, kb, ⟨app, lb, len, zb⟩, hh⟩ :=
      (LeafClaims.opening_honest hs zero { pool with nodes := pool.nodes ++ nodes.toArray } tree queries es rowWords
        leafWords (foldOrZero leafWords fold) (valueOrZero leafWords F) true honest.height row (fun _ => True) hq hroot
        hactive hheight hrow kactive kheight hne few
        ⟨by have := heightAt.1; have := heightAt.2.1; omega, by unfold OneHot.high; omega⟩ ⟨positive, fits⟩
        (by rw [qlen]; exact he.slots) he.first (he.repeats.imp fun _ _ h hr => by rw [h hr]; exact ⟨rfl, rfl⟩)
        (fun e hes => small _ (he.mem hes)) pathLeaf (foldOrZero_honest hfold)).imp (pre' := fun _ => True)
        (fun w hw _ => pre_of w hw) (fun _ _ _ _ h => h) fun _ _ _ _ h => h
    have run' : (Universal.Merkle.opening { pool with nodes := pool.nodes ++ nodes.toArray } tree queries es rowWords
        leafWords fold).run s = some (a, b) := by
      rw [opening_fold_congr leafLen (fold' := foldOrZero leafWords fold) fun ws h => by
        simp only [foldOrZero, h, ↓reduceIte]]
      exact run
    have orun : ((Universal.Merkle.open pool tree queries rowWords leafWords fold).run t).run s =
        some ((a, { t with cursor := { t.cursor with proof := rest } }), b) :=
      open_run (by rw [rowv]; exact entriesRun) run'
    refine ⟨a, b, orun, hb, kb.size, kb.values, fun w hw hsw => (hh w hw hsw trivial).1, zb, ?_, lb, len,
      ⟨nodes, app.nodes, hnodes⟩, fun w hw hsw => ?_⟩
    · have e : ({ pool with nodes := a.2.nodes } : Universal.Merkle.Pool) =
          { pool with nodes := pool.nodes ++ nodes.toArray } := by rw [app.nodes]
      rw [e, ← esLen]
      exact app
    obtain ⟨-, reads', slotv⟩ := hh w hw hsw trivial
    have hws := kb.agrees hw
    obtain ⟨cells, hpush, hcells⟩ := reads'.cells
    obtain ⟨o, ho, part, adds, -, opens⟩ := reads'.opens (oneHotReads_agrees hheight hws heightAt)
      (oneHotReads_agrees hrow hws rowAt)
    obtain ⟨trees, heightAt', rowAt', number', deep', -, firsts, shape, -⟩ := opens rfl
    have ho' : o = ⟨tree, rowWords, queries, cells⟩ := by
      rw [hpush] at ho
      simpa using ho.symm
    subst ho'
    have positions : positionsAt w ⟨tree, rowWords, queries, cells⟩ = xs := by
      rw [positionsAt, ← lanes]
      exact List.map_congr_left fun v hv => by rw [eval_agrees (hq v hv) hws]
    have leafAt : ∀ q ∈ honest.positions, firstLeaf w ⟨tree, rowWords, queries, cells⟩ q = honest.leafAt q :=
      fun q hq' => firstLeaf_honest he hcells reads'.first reads'.repeats ((members q).mpr hq')
    have vals := values_honest (w := w) he (len.trans qlen) (fun l => valueOrZero leafWords F w (l.map K.lane))
      fun e hes => slotv e hes
    refine ⟨_, part, ho, ⟨adds.nodes, adds.gives, adds.takes⟩, trees,
      frees_dead adds trees reads'.gives (List.pairwise_map.mpr he.ordered)
      (fun x hx => ?_) (fun x hx live => ?_), ⟨by rw [eval_agrees hactive hws, on], heightAt', rowAt', number', deep',
      firsts, shape⟩, leafAt, ?_⟩
    · obtain ⟨e, hes, rfl⟩ := List.mem_map.mp hx
      exact small _ (he.mem hes)
    · obtain ⟨e, hes, rfl⟩ := List.mem_map.mp hx
      have hm := he.mem hes
      have hleaf : e.path.leaf = honest.leafAt e.path.leafIndex := congrArg (·.leaf) (he.paths e hes)
      have live' : e.repeat = false := live
      refine List.mem_map.mpr ⟨e.path.leafIndex, mem_distinctPositions.mpr (by
        show _ ∈ positionsAt w _
        rw [positions]
        exact hm), ?_⟩
      simp only [LeafClaims.EntryValue.claim, openingTree, leafAt _ ((members _).mp hm), hleaf]
      simp [live', HashPool.Encoding.field]
    · rw [vals, positions]
      refine List.map_congr_left fun q hq' => ?_
      have hp := (members q).mp hq'
      rw [leafAt q hp]
      simp only [valueOrZero, List.length_map, leafLength q hp, ↓reduceIte]
  inactive := by
    rintro s t pool tree queries rowWords leafWords fold F hs zero reads hq hne hroot hactive hheight hrow kactive
      kheight deep lenpos positive fits few - - ⟨height, heightAt⟩ ⟨row, rowAt⟩ off zeros hfold
    have hrowle : row ≤ leafWords := (OneHotReads.high rowAt).trans fits
    obtain ⟨es, entriesRun, he⟩ := entries_inactive (s := s) pool tree queries rowWords.value leafWords reads
    have pathLeaf : ∀ e ∈ es, ∃ words : List K, words.length = row ∧
        e.path.leaf = List.replicate (leafWords - row) 0 ++ words := by
      intro e hes
      refine ⟨List.replicate row 0, List.length_replicate, ?_⟩
      rw [he.paths e hes]
      show List.replicate leafWords 0 = _
      rw [List.replicate_append_replicate, Nat.sub_add_cancel hrowle]
    have leafLen : ∀ e ∈ es, e.path.leaf.length = leafWords := by
      intro e hes
      rw [he.paths e hes]
      exact List.length_replicate
    have esLen : es.length = queries.length := by simpa using he.slots.length_eq
    have pre_of : ∀ w, Agrees w s → True ∧ eval w tree.active = (if false then 1 else 0) ∧
        OneHotReads w tree.height height ∧ OneHotReads w rowWords row ∧
        ∀ e ∈ es, ∀ q ∈ queries[e.slot]?, eval w q = eOfNat e.path.leafIndex := by
      intro w hw
      refine ⟨trivial, by rw [eval_agrees hactive hw, off]; rfl, oneHotReads_agrees hheight hw heightAt,
        oneHotReads_agrees hrow hw rowAt, fun e hes q hq' => ?_⟩
      have hmem := List.mem_of_getElem? hq'
      rw [eval_agrees (hq q hmem) hw, zeros q hmem]
      have h := he.index e hes
      simp only [List.getElem?_map, Option.mem_def.mp hq', Option.map_some, Option.some.injEq, zeros q hmem] at h
      rw [← h]
      rfl
    obtain ⟨a, b, run, hb, kb, ⟨app, lb, len, zb⟩, hh⟩ :=
      (LeafClaims.opening_honest hs zero pool tree queries es rowWords leafWords (foldOrZero leafWords fold)
        (valueOrZero leafWords F) false height row (fun _ => True) hq hroot hactive hheight hrow kactive kheight hne
        few ⟨lenpos, by unfold OneHot.high; omega⟩ ⟨positive, fits⟩ (by simpa using he.slots) he.first
        (he.repeats.imp fun _ _ h hr => by rw [h hr]; exact ⟨rfl, rfl⟩)
        (fun e hes => by
          obtain ⟨v, -, h⟩ := List.mem_map.mp (he.mem hes)
          rw [← h]
          exact UInt64.toNat_lt _) pathLeaf (foldOrZero_honest hfold)).imp (pre' := fun _ => True)
        (fun w hw _ => pre_of w hw) (fun _ _ _ _ h => h) fun _ _ _ _ h => h
    have run' : (Universal.Merkle.opening pool tree queries es rowWords leafWords fold).run s = some (a, b) := by
      rw [opening_fold_congr leafLen (fold' := foldOrZero leafWords fold) fun ws h => by
        simp only [foldOrZero, h, ↓reduceIte]]
      exact run
    have orun : ((Universal.Merkle.open pool tree queries rowWords leafWords fold).run t).run s = some ((a, t), b) :=
      open_run entriesRun run'
    refine ⟨a, b, orun, hb, kb.size, kb.values, fun w hw hsw => (hh w hw hsw trivial).1, zb, esLen ▸ app, lb, len,
      app.nodes, fun w hw hsw => ?_⟩
    obtain ⟨-, reads', -⟩ := hh w hw hsw trivial
    refine ⟨⟨[], (entryValues es).map (LeafClaims.EntryValue.claim 0), [(0, tree.root.map w)], []⟩, ⟨rfl, ?_, ?_⟩,
      rfl, ?_⟩
    · rw [reads'.gives]
      simp [HashPool.Pool.gives, Function.comp_def, entryValues]
    · rw [reads'.takes]
      simp [HashPool.Pool.takes, HashPool.Encoding.field]
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      simp [LeafClaims.EntryValue.claim, HashPool.Encoding.field]
