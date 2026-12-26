module

/-!
# Parallel maps, proved equal to the sequential ones

A task's value is its function's: `(Task.spawn f).get = f ()` holds by definition. So a map whose entries are computed
by tasks, then read back, is the map: `parOfFn f = Array.ofFn f`, `parMap f xs = xs.map f`, `parListMap f l = l.map f`.
`parOfFn` cuts its `n` entries into chunks of `2^k` (`chunkLog`), one task each, then reads every entry from its
chunk. A monadic map is the map of the actions, then the actions in order (`mapM_eq_mapM_map`, any monad): `parMapM`
computes the actions by `parMap`, which in `Id` computes the values.
-/

namespace Test.Fast

universe u v w

@[expose] public section

/-- The chunks' size, `2^chunkLog n`: about 256 chunks, at least `2^10` entries each. -/
def chunkLog (n : Nat) : Nat := max 10 (Nat.log2 n - 8)

/-- A task's value is its function's. -/
theorem get_spawn {α : Type u} (f : Unit → α) (p : Task.Priority) : (Task.spawn f p).get = f () := rfl

/-- `acc` with `f i, …, f (hi − 1)` pushed: a loop the compiler specializes to `f`, so that a task reads the arrays `f`
holds without touching their reference counts. -/
@[specialize] def fillFrom {α : Type u} {n : Nat} (f : Fin n → α) (hi : Nat) (hhi : hi ≤ n) (i : Nat)
    (acc : Array α) : Array α :=
  if h : i < hi then fillFrom f hi hhi (i + 1) (acc.push (f ⟨i, by omega⟩)) else acc
termination_by hi - i

theorem size_fillFrom {α : Type u} {n : Nat} (f : Fin n → α) (hi : Nat) (hhi : hi ≤ n) :
    ∀ d i (acc : Array α), hi - i = d → (fillFrom f hi hhi i acc).size = acc.size + (hi - i)
  | 0, i, acc, hd => by rw [fillFrom]; simp only [show ¬i < hi by omega, dite_false]; omega
  | d + 1, i, acc, hd => by
    rw [fillFrom]
    simp only [show i < hi by omega, dite_true]
    rw [size_fillFrom f hi hhi d (i + 1) _ (by omega), Array.size_push]
    omega

theorem getElem_fillFrom {α : Type u} {n : Nat} (f : Fin n → α) (hi : Nat) (hhi : hi ≤ n) :
    ∀ d i (acc : Array α) (hd : hi - i = d) (p : Nat) (hp : p < (fillFrom f hi hhi i acc).size),
      (fillFrom f hi hhi i acc)[p] =
        if h : p < acc.size then acc[p] else
          f ⟨i + (p - acc.size), by rw [size_fillFrom f hi hhi d i acc hd] at hp; omega⟩
  | 0, i, acc, hd, p, hp => by
    have hs : (fillFrom f hi hhi i acc) = acc := by rw [fillFrom]; simp only [show ¬i < hi by omega, dite_false]
    have : p < acc.size := by rw [size_fillFrom f hi hhi 0 i acc hd] at hp; omega
    simp only [hs, this, dite_true]
  | d + 1, i, acc, hd, p, hp => by
    have hs : (fillFrom f hi hhi i acc) = fillFrom f hi hhi (i + 1) (acc.push (f ⟨i, by omega⟩)) := by
      rw [fillFrom]; simp only [show i < hi by omega, dite_true]
    simp only [hs]
    rw [getElem_fillFrom f hi hhi d (i + 1) _ (by omega) p (by rw [← hs]; exact hp)]
    simp only [Array.size_push]
    by_cases h1 : p < acc.size
    · simp [h1, show p < acc.size + 1 by omega, Array.getElem_push_lt]
    · by_cases h2 : p = acc.size
      · subst h2; simp
      · simp only [h1, show ¬p < acc.size + 1 by omega, dite_false]
        congr 2
        omega

/-- Entries `j·2^k … j·2^k + 2^k − 1` of `Array.ofFn f` (fewer at the end). -/
@[specialize] def chunkOf {α : Type u} {n : Nat} (f : Fin n → α) (k j : Nat) : Array α :=
  fillFrom f (min (j * 2 ^ k + 2 ^ k) n) (Nat.min_le_right _ _) (j * 2 ^ k) (Array.emptyWithCapacity (2 ^ k))

theorem chunkOf_eq {α : Type u} {n : Nat} (f : Fin n → α) (k j : Nat) :
    chunkOf f k j =
      Array.ofFn (n := min (2 ^ k) (n - j * 2 ^ k)) fun i ↦ f ⟨j * 2 ^ k + i.val, by have := i.isLt; omega⟩ := by
  apply Array.ext
  · rw [chunkOf, size_fillFrom f _ _ _ _ _ rfl]
    simp only [show (Array.emptyWithCapacity (2 ^ k) : Array α).size = 0 from rfl, Array.size_ofFn]
    generalize j * 2 ^ k = x
    generalize 2 ^ k = y
    omega
  · intro p h1 h2
    simp only [chunkOf]
    rw [getElem_fillFrom f _ _ _ _ _ rfl]
    simp

/-- `Array.ofFn f` as a loop the compiler specializes to `f` (`fillFrom`). -/
@[specialize] def ofFnLoop {α : Type u} {n : Nat} (f : Fin n → α) : Array α :=
  fillFrom f n (Nat.le_refl n) 0 (Array.emptyWithCapacity n)

theorem ofFnLoop_eq {α : Type u} {n : Nat} (f : Fin n → α) : ofFnLoop f = Array.ofFn f := by
  apply Array.ext
  · rw [ofFnLoop, size_fillFrom f _ _ _ _ _ rfl]
    simp
  · intro p h1 h2
    simp only [ofFnLoop]
    rw [getElem_fillFrom f _ _ _ _ _ rfl]
    simp

/-- `Array.ofFn f` by tasks: below `2^12` entries in place, else a task a chunk of `2^chunkLog n`, then every entry
read from its chunk (`f i` where none holds it, which does not happen). -/
@[specialize] def parOfFn {α : Type u} {n : Nat} (f : Fin n → α) : Array α :=
  if n < 2 ^ 12 then ofFnLoop f
  else
    let k := chunkLog n
    let tasks := Array.ofFn (n := n / 2 ^ k + 1) fun j ↦ Task.spawn fun _ ↦ chunkOf f k j.val
    let parts := tasks.map Task.get
    ofFnLoop fun i : Fin n ↦
      if h : i.val >>> k < parts.size then
        if h' : i.val &&& (2 ^ k - 1) < (parts[i.val >>> k]'h).size then
          (parts[i.val >>> k]'h)[i.val &&& (2 ^ k - 1)]'h'
        else f i
      else f i

theorem parOfFn_eq {α : Type u} {n : Nat} (f : Fin n → α) : parOfFn f = Array.ofFn f := by
  unfold parOfFn
  simp only [ofFnLoop_eq]
  split
  · rfl
  · congr 1
    funext i
    split
    · split
      · rename_i h h'
        simp only [Array.getElem_map, Array.getElem_ofFn, get_spawn, chunkOf_eq] at h' ⊢
        congr 1
        apply Fin.ext
        simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.div_add_mod' i.val _
      · rfl
    · rfl

/-- `Array.ofFn g` by tasks, as `parOfFn`, a chunk `j`'s entries computed by `f (env j)`: its environment made in its
own task, so that the objects the entries read are the task's, not shared between tasks (a shared object's reference
count changes atomically). Equal to `Array.ofFn g` when every environment gives `g` (`parOfFnLocal_eq`). -/
@[specialize] def parOfFnLocal {β : Type v} {α : Type u} {n : Nat} (env : Nat → β) (f : β → Fin n → α) : Array α :=
  if n < 2 ^ 12 then ofFnLoop (f (env 0))
  else
    let k := chunkLog n
    let tasks := Array.ofFn (n := n / 2 ^ k + 1) fun j ↦ Task.spawn fun _ ↦ chunkOf (f (env j.val)) k j.val
    let parts := tasks.map Task.get
    ofFnLoop fun i : Fin n ↦
      if h : i.val >>> k < parts.size then
        if h' : i.val &&& (2 ^ k - 1) < (parts[i.val >>> k]'h).size then
          (parts[i.val >>> k]'h)[i.val &&& (2 ^ k - 1)]'h'
        else f (env (i.val >>> k)) i
      else f (env (i.val >>> k)) i

theorem parOfFnLocal_eq {β : Type v} {α : Type u} {n : Nat} (env : Nat → β) (f : β → Fin n → α) (g : Fin n → α)
    (h : ∀ j i, f (env j) i = g i) : parOfFnLocal env f = Array.ofFn g := by
  unfold parOfFnLocal
  simp only [ofFnLoop_eq]
  split
  · congr 1; funext i; exact h 0 i
  · congr 1
    funext i
    split
    · split
      · rename_i h₁ h'
        simp only [Array.getElem_map, Array.getElem_ofFn, get_spawn, chunkOf_eq] at h' ⊢
        rw [h]
        congr 1
        apply Fin.ext
        simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.div_add_mod' i.val _
      · exact h _ i
    · exact h _ i

/-- `xs.map f` by tasks (`parOfFn`). -/
@[specialize] def parMap {α : Type u} {β : Type v} (f : α → β) (xs : Array α) : Array β :=
  parOfFn fun i : Fin xs.size ↦ f xs[i]

theorem map_eq_ofFn {α : Type u} {β : Type v} (f : α → β) (xs : Array α) :
    xs.map f = Array.ofFn fun i : Fin xs.size ↦ f xs[i] := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

theorem parMap_eq {α : Type u} {β : Type v} (f : α → β) (xs : Array α) : parMap f xs = xs.map f := by
  rw [parMap, parOfFn_eq, map_eq_ofFn]

/-- A monadic map is the map of the actions, then the actions in order: in any monad, lawful or not. -/
theorem mapM_eq_mapM_map {m : Type v → Type w} [Monad m] {α : Type u} {β : Type v} (f : α → m β) (xs : Array α) :
    xs.mapM f = (xs.map f).mapM id := by
  have h : ∀ d i (bs : Array β), xs.size - i = d →
      Array.mapM.map f xs i bs = Array.mapM.map id (xs.map f) i bs := by
    intro d
    induction d with
    | zero =>
      intro i bs hd
      conv => lhs; rw [Array.mapM.map]
      conv => rhs; rw [Array.mapM.map]
      have hlt : ¬ i < xs.size := by omega
      simp only [hlt, Array.size_map, dite_false]
    | succ d ih =>
      intro i bs hd
      conv => lhs; rw [Array.mapM.map]
      conv => rhs; rw [Array.mapM.map]
      have hlt : i < xs.size := by omega
      simp only [hlt, Array.size_map, dite_true, Array.getElem_map, id]
      congr 1
      funext b
      exact ih (i + 1) _ (by omega)
  unfold Array.mapM
  rw [Array.size_map]
  exact h _ 0 _ rfl

/-- `xs.mapM f` with the actions computed by tasks (`parMap`): in `Id`, the values. -/
@[specialize] def parMapM {m : Type v → Type w} [Monad m] {α : Type u} {β : Type v} (f : α → m β) (xs : Array α) :
    m (Array β) :=
  (parMap f xs).mapM id

theorem parMapM_eq {m : Type v → Type w} [Monad m] {α : Type u} {β : Type v} (f : α → m β) (xs : Array α) :
    parMapM f xs = xs.mapM f := by
  rw [parMapM, parMap_eq]
  exact (mapM_eq_mapM_map f xs).symm

/-- `Array.zipWith f a b` by tasks (`parOfFn`). -/
@[specialize] def parZipWith {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (a : Array α) (b : Array β) :
    Array γ :=
  parOfFn (n := min a.size b.size) fun i ↦
    f (a[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
      (b[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))

theorem parZipWith_eq {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (a : Array α) (b : Array β) :
    parZipWith f a b = Array.zipWith f a b := by
  rw [parZipWith, parOfFn_eq]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

/-- `l.map f`, a task an entry, every task started before the first is read. -/
def parListMap {α : Type u} {β : Type v} (f : α → β) (l : List α) : List β :=
  (l.map fun x ↦ Task.spawn fun _ ↦ f x).map Task.get

theorem parListMap_eq {α : Type u} {β : Type v} (f : α → β) (l : List α) : parListMap f l = l.map f := by
  simp only [parListMap, List.map_map]
  rfl

/-- `Array.ofFn f`, a task an entry (few entries, each long to compute). -/
def parOfFnEach {α : Type u} {n : Nat} (f : Fin n → α) : Array α :=
  (Array.ofFn fun i ↦ Task.spawn fun _ ↦ f i).map Task.get

theorem parOfFnEach_eq {α : Type u} {n : Nat} (f : Fin n → α) : parOfFnEach f = Array.ofFn f := by
  rw [parOfFnEach, Array.map_ofFn]
  rfl

end

/-- info: 'Test.Fast.parOfFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parOfFn_eq

/-- info: 'Test.Fast.parOfFnLocal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parOfFnLocal_eq

/-- info: 'Test.Fast.parMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parMap_eq

/-- info: 'Test.Fast.parZipWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parZipWith_eq

/-- info: 'Test.Fast.parMapM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parMapM_eq

/-- info: 'Test.Fast.parListMap_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Test.Fast.parListMap_eq

/-- info: 'Test.Fast.parOfFnEach_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.parOfFnEach_eq

end Test.Fast
