-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Membership.Half
public import Membership.F0.Padded.Padded
import Base.Facts

open LeanPCS

@[expose] public section

/-!
# The two padded wirings are equal (proved)

v5c's padded wiring (`half::padded_sigma`) is transcribed twice: `Spec.Membership.paddedSigma` (the Rust's
loop: each padding cell spliced out of its cycle, then fixed) and `PaddedCircuit.paddedSigma` (Spec's `wiring`
of the rows with the padding rows free). **`paddedSigma_eq`** proves them equal for any circuit whose `σ` is the
`wiring` of its rows, whose rows read slots in range, and whose used rows read only used rows; the deployed
circuit is one (`Spec.Membership.membership 22`, `paddedSigma_agree`).

The proof is program reasoning on the loop, not evaluation. The wiring is the cyclic successor in each slot's list of
cells (`ChiWiring.joins_inv`). The loop's invariant (`Inv`) after the cells `[m, k)` are spliced out: `σ` is the
cyclic successor in each slot's list with those cells filtered out, they and the cells joined to no slot are fixed,
and `pred` is `σ`'s inverse. One splice keeps it (`inv_step`, by `cyclic_erase`: erasing a cell from a cyclic list
and sending its predecessor to its successor leaves the cyclic successor of the rest). At the end, each slot's
list with the padding cells filtered out is the padded rows' list of that slot (`cellsOf_padded`), and the padding
cells are fixed on both sides.
-/

namespace Membership.F0.SigmaEq

open Spec.Membership ChiWiring

/-! ## Cyclic lists -/

theorem cyclic_congr {f g : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, f x = g x) (hc : PcsCircuit.Cyclic f l) :
    PcsCircuit.Cyclic g l := by
  intro i hi
  rw [← h _ (Base.getD_mem' hi)]
  exact hc i hi

theorem cyclic_eq {f g : ℕ → ℕ} {l : List ℕ} (hf : PcsCircuit.Cyclic f l) (hg : PcsCircuit.Cyclic g l) {x : ℕ}
    (hx : x ∈ l) : f x = g x := by
  obtain ⟨i, hi, rfl⟩ := PcsCircuit.exists_getD' hx
  rw [hf i hi, hg i hi]

/-- Every cell of a cyclic list has a predecessor in it. -/
theorem cyclic_pred {f : ℕ → ℕ} {l : List ℕ} (h : PcsCircuit.Cyclic f l) {x : ℕ} (hx : x ∈ l) :
    ∃ q ∈ l, f q = x := by
  obtain ⟨i, hi, rfl⟩ := PcsCircuit.exists_getD' hx
  have hL : 0 < l.length := by omega
  refine ⟨l.getD ((i + l.length - 1) % l.length) 0, Base.getD_mem' (Nat.mod_lt _ hL), ?_⟩
  rw [h _ (Nat.mod_lt _ hL), Nat.mod_add_mod, show i + l.length - 1 + 1 = i + l.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem getD_rotate (l : List ℕ) (r i : ℕ) (hi : i < l.length) :
    (l.rotate r).getD i 0 = l.getD ((i + r) % l.length) 0 := by
  rw [PcsCircuit.getD_eq' (by rw [List.length_rotate]; exact hi), List.getElem_rotate,
    PcsCircuit.getD_eq' (Nat.mod_lt _ (by omega))]

theorem cyclic_rotate {f : ℕ → ℕ} {l : List ℕ} (h : PcsCircuit.Cyclic f l) (r : ℕ) :
    PcsCircuit.Cyclic f (l.rotate r) := by
  intro i hi
  rw [List.length_rotate] at hi ⊢
  have hL : 0 < l.length := by omega
  rw [getD_rotate _ _ _ hi, h _ (Nat.mod_lt _ hL), getD_rotate _ _ _ (Nat.mod_lt _ hL), Nat.mod_add_mod,
    Nat.mod_add_mod, show i + r + 1 = i + 1 + r by omega]

/-- **Splicing the head out of a cycle**: its predecessor (the last cell) sent to its successor. -/
theorem cyclic_tail {f : ℕ → ℕ} {k p : ℕ} {t : List ℕ} (hnd : (k :: t).Nodup)
    (h : PcsCircuit.Cyclic f (k :: t)) (hp : p = (k :: t).getD t.length 0) :
    PcsCircuit.Cyclic (fun x => if x = k then k else if x = p then f k else f x) t := by
  intro i hi
  have hkt : k ∉ t := (List.nodup_cons.mp hnd).1
  have ht : t.Nodup := (List.nodup_cons.mp hnd).2
  have hx : t.getD i 0 ∈ t := Base.getD_mem' hi
  have hxk : t.getD i 0 ≠ k := fun e => hkt (e ▸ hx)
  have hlen : (k :: t).length = t.length + 1 := rfl
  have hT : 0 < t.length := by omega
  obtain ⟨T, hTe⟩ : ∃ T, t.length = T + 1 := ⟨t.length - 1, by omega⟩
  have hp' : p = t.getD T 0 := by rw [hp, hTe, List.getD_cons_succ]
  rw [hTe] at hi hlen ⊢
  simp only [hxk, ite_false]
  by_cases hlast : i = T
  · rw [ite_eq_left (by rw [hlast, hp'])]
    have := h 0 (by rw [hlen]; omega)
    rw [List.getD_cons_zero, hlen, Nat.mod_eq_of_lt (by omega), List.getD_cons_succ] at this
    rw [this, hlast, Nat.mod_self]
  · have hxp : t.getD i 0 ≠ p := by
      rw [hp']
      intro e
      exact hlast (PcsCircuit.getD_inj' ht (by rw [hTe]; exact hi) (by rw [hTe]; omega) e)
    rw [ite_eq_right hxp]
    have := h (i + 1) (by rw [hlen]; omega)
    rw [List.getD_cons_succ, hlen, Nat.mod_eq_of_lt (by omega), List.getD_cons_succ] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- **Splicing a cell out of a cycle**: erasing `k` from a cyclic list, its predecessor `p` sent to its successor,
leaves the cyclic successor of the rest. -/
theorem cyclic_erase {f : ℕ → ℕ} {l : List ℕ} (hnd : l.Nodup) (h : PcsCircuit.Cyclic f l) {k p : ℕ}
    (hk : k ∈ l) (hp : p ∈ l) (hpk : f p = k) :
    PcsCircuit.Cyclic (fun x => if x = k then k else if x = p then f k else f x)
      (l.filter fun x => decide (x ≠ k)) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hk
  have hrot : (l1 ++ k :: l2).rotate l1.length = k :: (l2 ++ l1) := by
    rw [List.rotate_append_length_eq]; rfl
  have hnd' : (k :: (l2 ++ l1)).Nodup := by rw [← hrot]; exact List.nodup_rotate.mpr hnd
  have hc : PcsCircuit.Cyclic f (k :: (l2 ++ l1)) := by rw [← hrot]; exact cyclic_rotate h _
  have hlen : (k :: (l2 ++ l1)).length = (l2 ++ l1).length + 1 := rfl
  have hlast : f ((k :: (l2 ++ l1)).getD (l2 ++ l1).length 0) = k := by
    rw [hc _ (by rw [hlen]; omega), hlen, Nat.mod_self, List.getD_cons_zero]
  have hpm : p ∈ k :: (l2 ++ l1) := by rw [← hrot]; exact List.mem_rotate.mpr hp
  have hpe : p = (k :: (l2 ++ l1)).getD (l2 ++ l1).length 0 :=
    PcsCircuit.cyc_inj hnd' hc hpm (Base.getD_mem' (by rw [hlen]; omega)) (by rw [hpk, hlast])
  have h3 := cyclic_rotate (cyclic_tail hnd' hc hpe) l2.length
  rw [List.rotate_append_length_eq] at h3
  have hk12 : k ∉ l2 ++ l1 := (List.nodup_cons.mp hnd').1
  have hk1 : k ∉ l1 := fun e => hk12 (List.mem_append_right _ e)
  have hk2 : k ∉ l2 := fun e => hk12 (List.mem_append_left _ e)
  have hf : (l1 ++ k :: l2).filter (fun x => decide (x ≠ k)) = l1 ++ l2 := by
    rw [List.filter_append, List.filter_cons_of_neg (by simp),
      List.filter_eq_self.mpr (fun a ha => by simp only [decide_eq_true_eq]; exact fun e => hk1 (e ▸ ha)),
      List.filter_eq_self.mpr (fun a ha => by simp only [decide_eq_true_eq]; exact fun e => hk2 (e ▸ ha))]
  rw [hf]; exact h3

/-! ## The loop -/

/-- One iteration of `padded_sigma`'s loop: `cell` spliced out of its cycle and fixed. -/
def step (st : Array ℕ × Array ℕ) (cell : ℕ) : Array ℕ × Array ℕ :=
  ((st.1.set! (st.2.getD cell cell) (st.1.getD cell cell)).set! cell cell,
    (st.2.set! (st.1.getD cell cell) (st.2.getD cell cell)).set! cell cell)

theorem paddedSigma_eq_fold (c : Circuit) : Spec.Membership.paddedSigma c =
    ((List.range' (4 * c.usedRows) (c.sigma.size - 4 * c.usedRows)).foldl step
      (c.sigma, Spec.Membership.predOf c.sigma)).1 := by
  unfold Spec.Membership.paddedSigma
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [Base.forIn_id_yield (g := step)]
  · simp only [Nat.add_sub_cancel, Nat.div_one]; rfl
  · intro a b; rfl

theorem predOf_eq_fold (σ : Array ℕ) : Spec.Membership.predOf σ =
    (List.range σ.size).foldl (fun pr c => pr.set! (σ.getD c 0) c) (Array.replicate σ.size 0) := by
  unfold Spec.Membership.predOf
  simp only [Base.forIn_range_id]
  rw [Base.forIn_id_yield (g := fun pr c => pr.set! (σ.getD c 0) c)]
  · rfl
  · intro a b; rfl

/-- `predOf` inverts an injective map of `[0, N)` into itself. -/
theorem predOf_spec (σ : Array ℕ) (N : ℕ) (hsz : σ.size = N) (hlt : ∀ x < N, σ.getD x 0 < N)
    (hinj : ∀ x < N, ∀ y < N, σ.getD x 0 = σ.getD y 0 → x = y) :
    (Spec.Membership.predOf σ).size = N ∧ ∀ x < N, (Spec.Membership.predOf σ).getD (σ.getD x 0) 0 = x := by
  rw [predOf_eq_fold, hsz]
  have key : ∀ j ≤ N, ((List.range j).foldl (fun pr c => pr.set! (σ.getD c 0) c) (Array.replicate N 0)).size = N ∧
      ∀ x < j, ((List.range j).foldl (fun pr c => pr.set! (σ.getD c 0) c) (Array.replicate N 0)).getD
        (σ.getD x 0) 0 = x := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [Base.size_set!, ih1], fun x hx => ?_⟩
      rw [Base.getD_set!]
      by_cases hxj : x = j
      · subst hxj; rw [ite_eq_left ⟨rfl, by rw [ih1]; exact hlt x (by omega)⟩]
      · rw [ite_eq_right (fun e => hxj (hinj x (by omega) j (by omega) e.1.symm)), ih2 x (by omega)]
  exact ⟨(key N le_rfl).1, (key N le_rfl).2⟩

/-- `cell`'s keeping: below `m` or from `k` on. -/
def keep (m k x : ℕ) : Bool := decide (x < m ∨ k ≤ x)

/-- **The loop's invariant**, after the cells `[m, k)` are spliced out. -/
structure Inv (P : List (ℕ × ℕ)) (S N m k : ℕ) (σ pr : Array ℕ) : Prop where
  sz : σ.size = N
  psz : pr.size = N
  lt : ∀ x < N, σ.getD x 0 < N
  plt : ∀ x < N, pr.getD x 0 < N
  left : ∀ x < N, pr.getD (σ.getD x 0) 0 = x
  right : ∀ x < N, σ.getD (pr.getD x 0) 0 = x
  cyc : ∀ a < S, PcsCircuit.Cyclic (fun x => σ.getD x 0) ((PcsCircuit.cellsOf P a).filter (keep m k))
  fixed : ∀ x < N, (x ∉ P.map Prod.snd ∨ (m ≤ x ∧ x < k)) → σ.getD x 0 = x

theorem mem_snd {P : List (ℕ × ℕ)} {x : ℕ} : x ∈ P.map Prod.snd ↔ ∃ a, (a, x) ∈ P := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨a, y⟩, h, rfl⟩; exact ⟨a, h⟩
  · rintro ⟨a, h⟩; exact ⟨(a, x), h, rfl⟩

theorem getD_default (a : Array ℕ) (i d : ℕ) (h : i < a.size) : a.getD i d = a.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **The invariant at the start**: the wiring and its inverse. -/
theorem inv_init {P : List (ℕ × ℕ)} {S N : ℕ} (m : ℕ) {st : PcsCircuit.Joins} (hJ : PcsCircuit.JoinInv P S N st)
    (hP : PcsCircuit.OneSlot P) (hPN : ∀ q ∈ P, q.1 < S ∧ q.2 < N) :
    Inv P S N m m st.sigma (Spec.Membership.predOf st.sigma) := by
  have hjoin : ∀ x a, (a, x) ∈ P → (a, st.sigma.getD x 0) ∈ P := fun x a ha =>
    PcsCircuit.mem_cellsOf (PcsCircuit.cyc_mem (hJ.cyc a (hPN _ ha).1) (PcsCircuit.mem_cellsOf_of_mem ha))
  have hlt : ∀ x < N, st.sigma.getD x 0 < N := by
    intro x hx
    by_cases hm : x ∈ P.map Prod.snd
    · obtain ⟨a, ha⟩ := mem_snd.mp hm
      exact (hPN _ (hjoin x a ha)).2
    · rw [hJ.fixed x hx hm]; exact hx
  have hinj : ∀ x < N, ∀ y < N, st.sigma.getD x 0 = st.sigma.getD y 0 → x = y := by
    intro x hx y hy e
    by_cases hmx : x ∈ P.map Prod.snd <;> by_cases hmy : y ∈ P.map Prod.snd
    · obtain ⟨a, ha⟩ := mem_snd.mp hmx
      obtain ⟨b, hb⟩ := mem_snd.mp hmy
      have ha' := hjoin x a ha
      have hb' := hjoin y b hb
      rw [e] at ha'
      have hab := PcsCircuit.slot_unique hP ha' hb'
      subst hab
      exact PcsCircuit.cyc_inj (PcsCircuit.cellsOf_nodup hP a) (hJ.cyc a (hPN _ ha).1)
        (PcsCircuit.mem_cellsOf_of_mem ha) (PcsCircuit.mem_cellsOf_of_mem hb) e
    · obtain ⟨a, ha⟩ := mem_snd.mp hmx
      have ha' := hjoin x a ha
      rw [e, hJ.fixed y hy hmy] at ha'
      exact absurd (mem_snd.mpr ⟨a, ha'⟩) hmy
    · obtain ⟨b, hb⟩ := mem_snd.mp hmy
      have hb' := hjoin y b hb
      rw [← e, hJ.fixed x hx hmx] at hb'
      exact absurd (mem_snd.mpr ⟨b, hb'⟩) hmx
    · rw [hJ.fixed x hx hmx, hJ.fixed y hy hmy] at e; exact e
  have hsurj : ∀ y < N, ∃ x < N, st.sigma.getD x 0 = y := by
    intro y hy
    by_cases hm : y ∈ P.map Prod.snd
    · obtain ⟨a, ha⟩ := mem_snd.mp hm
      obtain ⟨q, hq, e⟩ := cyclic_pred (hJ.cyc a (hPN _ ha).1) (PcsCircuit.mem_cellsOf_of_mem ha)
      exact ⟨q, (hPN _ (PcsCircuit.mem_cellsOf hq)).2, e⟩
    · exact ⟨y, hy, hJ.fixed y hy hm⟩
  obtain ⟨hpsz, hleft⟩ := predOf_spec st.sigma N hJ.sigma_size hlt hinj
  refine ⟨hJ.sigma_size, hpsz, hlt, ?_, hleft, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    rw [hleft x hx]; exact hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    rw [hleft x hx]
  · intro a ha
    rw [List.filter_eq_self.mpr (fun x _ => by simp only [keep, decide_eq_true_eq]; omega)]
    exact hJ.cyc a ha
  · intro x hx h
    rcases h with h | h
    · exact hJ.fixed x hx h
    · omega

/-- **The splice of `k` on `σ`**: `k` fixed, its predecessor sent to its successor, the rest unchanged. -/
theorem step_fst_getD {σ pr : Array ℕ} {k : ℕ} (hkσ : k < σ.size) (hkp : k < pr.size)
    (hpN : pr.getD k 0 < σ.size) (x : ℕ) : (step (σ, pr) k).1.getD x 0 =
      if x = k then k else if x = pr.getD k 0 then σ.getD k 0 else σ.getD x 0 := by
  simp only [step]
  rw [getD_default σ k k hkσ, getD_default pr k k hkp, Base.getD_set!, Base.getD_set!, Base.size_set!]
  by_cases h1 : x = k
  · rw [ite_eq_left ⟨h1.symm, hkσ⟩, ite_eq_left h1]
  · rw [ite_eq_right (fun e => h1 e.1.symm), ite_eq_right h1]
    by_cases h2 : x = pr.getD k 0
    · rw [ite_eq_left ⟨h2.symm, hpN⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun e => h2 e.1.symm), ite_eq_right h2]

/-- **The splice of `k` on `σ`'s inverse**: `k` fixed, its successor sent to its predecessor, the rest
unchanged. -/
theorem step_snd_getD {σ pr : Array ℕ} {k : ℕ} (hkσ : k < σ.size) (hkp : k < pr.size)
    (hsN : σ.getD k 0 < pr.size) (x : ℕ) : (step (σ, pr) k).2.getD x 0 =
      if x = k then k else if x = σ.getD k 0 then pr.getD k 0 else pr.getD x 0 := by
  simp only [step]
  rw [getD_default σ k k hkσ, getD_default pr k k hkp, Base.getD_set!, Base.getD_set!, Base.size_set!]
  by_cases h1 : x = k
  · rw [ite_eq_left ⟨h1.symm, hkp⟩, ite_eq_left h1]
  · rw [ite_eq_right (fun e => h1 e.1.symm), ite_eq_right h1]
    by_cases h2 : x = σ.getD k 0
    · rw [ite_eq_left ⟨h2.symm, hsN⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun e => h2 e.1.symm), ite_eq_right h2]

/-- Moving `k` out of the kept cells changes nothing in a list without `k`. -/
theorem filter_keep_succ {l : List ℕ} {m k : ℕ} (h : ∀ x ∈ l, x ≠ k) :
    l.filter (keep m (k + 1)) = l.filter (keep m k) := by
  refine List.filter_congr fun x hx => ?_
  have := h x hx
  rw [Bool.eq_iff_iff]; simp only [keep, decide_eq_true_eq]
  constructor <;> intro h' <;> omega

/-- Moving `k`, at least `m`, out of the kept cells filters `k` out of them. -/
theorem filter_keep_succ_eq (l : List ℕ) {m k : ℕ} (hmk : m ≤ k) :
    l.filter (keep m (k + 1)) = (l.filter (keep m k)).filter (fun x => decide (x ≠ k)) := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff]; simp only [keep, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h' <;> omega

/-- **One splice keeps each slot's list cyclic**: with `σ'` the splice of `k`, `σ'` is the cyclic successor in each
slot's list with `k` filtered out too. In `k`'s own slot by `cyclic_erase`; elsewhere `σ'` is `σ`. -/
theorem inv_step_cyc {P : List (ℕ × ℕ)} {S N m k : ℕ} {σ pr : Array ℕ} (hP : PcsCircuit.OneSlot P)
    (hPN : ∀ q ∈ P, q.1 < S ∧ q.2 < N) (h : Inv P S N m k σ pr) (hmk : m ≤ k) (hk : k < N)
    {σ' : ℕ → ℕ}
    (eσ : ∀ x, σ' x = if x = k then k else if x = pr.getD k 0 then σ.getD k 0 else σ.getD x 0) :
    ∀ a < S, PcsCircuit.Cyclic σ' ((PcsCircuit.cellsOf P a).filter (keep m (k + 1))) := by
  intro a ha
  by_cases hkj : k ∈ P.map Prod.snd
  · obtain ⟨b, hb⟩ := mem_snd.mp hkj
    have hkL : k ∈ (PcsCircuit.cellsOf P b).filter (keep m k) :=
      List.mem_filter.mpr ⟨PcsCircuit.mem_cellsOf_of_mem hb, by simp [keep]⟩
    obtain ⟨q, hqL, hq⟩ := cyclic_pred (h.cyc b (hPN _ hb).1) hkL
    have hqP : (b, q) ∈ P := PcsCircuit.mem_cellsOf (List.mem_filter.mp hqL).1
    have hqe : q = pr.getD k 0 := by rw [← hq, h.left q (hPN _ hqP).2]
    by_cases hab : a = b
    · subst hab
      rw [filter_keep_succ_eq _ hmk]
      exact cyclic_congr (fun x _ => (eσ x).symm) (cyclic_erase ((PcsCircuit.cellsOf_nodup hP a).filter _)
        (h.cyc a ha) hkL (hqe ▸ hqL) (by rw [← hqe]; exact hq))
    · have hnot : ∀ x, (a, x) ∈ P → x ≠ k ∧ x ≠ pr.getD k 0 := by
        intro x hx
        refine ⟨fun e => hab (PcsCircuit.slot_unique hP hx (e ▸ hb)), fun e => hab ?_⟩
        rw [← hqe] at e
        exact PcsCircuit.slot_unique hP hx (e ▸ hqP)
      rw [filter_keep_succ fun x hx => (hnot x (PcsCircuit.mem_cellsOf hx)).1]
      refine cyclic_congr (fun x hx => ?_) (h.cyc a ha)
      obtain ⟨n1, n2⟩ := hnot x (PcsCircuit.mem_cellsOf (List.mem_filter.mp hx).1)
      rw [eσ, ite_eq_right n1, ite_eq_right n2]
  · have hσk : σ.getD k 0 = k := h.fixed k hk (Or.inl hkj)
    have hpk' : pr.getD k 0 = k := by have := h.left k hk; rwa [hσk] at this
    have hnot : ∀ x, (a, x) ∈ P → x ≠ k := fun x hx e => hkj (mem_snd.mpr ⟨a, e ▸ hx⟩)
    rw [filter_keep_succ fun x hx => hnot x (PcsCircuit.mem_cellsOf hx)]
    refine cyclic_congr (fun x hx => ?_) (h.cyc a ha)
    have n1 := hnot x (PcsCircuit.mem_cellsOf (List.mem_filter.mp hx).1)
    rw [eσ, ite_eq_right n1, hpk', ite_eq_right n1]

/-- **One splice keeps the invariant**: sizes and ranges by `step_fst_getD` and `step_snd_getD`, the inverse
both ways, the slots' lists by `inv_step_cyc`, the fixed cells. -/
theorem inv_step {P : List (ℕ × ℕ)} {S N m k : ℕ} {σ pr : Array ℕ} (hP : PcsCircuit.OneSlot P)
    (hPN : ∀ q ∈ P, q.1 < S ∧ q.2 < N) (h : Inv P S N m k σ pr) (hmk : m ≤ k) (hk : k < N) :
    Inv P S N m (k + 1) (step (σ, pr) k).1 (step (σ, pr) k).2 := by
  have hpN : pr.getD k 0 < N := h.plt k hk
  have hsN : σ.getD k 0 < N := h.lt k hk
  have hpk : σ.getD (pr.getD k 0) 0 = k := h.right k hk
  have hsk : pr.getD (σ.getD k 0) 0 = k := h.left k hk
  have eσ := step_fst_getD (σ := σ) (pr := pr) (by rw [h.sz]; exact hk) (by rw [h.psz]; exact hk)
    (by rw [h.sz]; exact hpN)
  have ep := step_snd_getD (σ := σ) (pr := pr) (by rw [h.sz]; exact hk) (by rw [h.psz]; exact hk)
    (by rw [h.psz]; exact hsN)
  -- `s = k` exactly when `p = k`
  have hsp : σ.getD k 0 = k ↔ pr.getD k 0 = k := by
    constructor
    · intro e; have := hsk; rw [e] at this; exact this
    · intro e; have := hpk; rw [e] at this; exact this
  have hσinj : ∀ x < N, ∀ y < N, σ.getD x 0 = σ.getD y 0 → x = y := by
    intro x hx y hy e; rw [← h.left x hx, ← h.left y hy, e]
  have hpinj : ∀ x < N, ∀ y < N, pr.getD x 0 = pr.getD y 0 → x = y := by
    intro x hx y hy e; rw [← h.right x hx, ← h.right y hy, e]
  refine ⟨by simp only [step, Base.size_set!, h.sz], by simp only [step, Base.size_set!, h.psz],
    ?_, ?_, ?_, ?_, inv_step_cyc hP hPN h hmk hk eσ, ?_⟩
  · intro x hx
    rw [eσ]
    split_ifs
    exacts [hk, hsN, h.lt x hx]
  · intro x hx
    rw [ep]
    split_ifs
    exacts [hk, hpN, h.plt x hx]
  · intro x hx
    by_cases hxk : x = k
    · rw [eσ, ite_eq_left hxk, ep, ite_eq_left rfl, hxk]
    by_cases hxp : x = pr.getD k 0
    · have hsk' : σ.getD k 0 ≠ k := fun e => hxk (hxp.trans (hsp.mp e))
      rw [eσ, ite_eq_right hxk, ite_eq_left hxp, ep, ite_eq_right hsk', ite_eq_left rfl, hxp]
    · have h1 : σ.getD x 0 ≠ k := fun e => hxp (by rw [← h.left x hx, e])
      have h2 : σ.getD x 0 ≠ σ.getD k 0 := fun e => hxk (hσinj x hx k hk e)
      rw [eσ, ite_eq_right hxk, ite_eq_right hxp, ep, ite_eq_right h1, ite_eq_right h2, h.left x hx]
  · intro y hy
    by_cases hyk : y = k
    · rw [ep, ite_eq_left hyk, eσ, ite_eq_left rfl, hyk]
    by_cases hys : y = σ.getD k 0
    · have hpk' : pr.getD k 0 ≠ k := fun e => hyk (hys.trans (hsp.mpr e))
      rw [ep, ite_eq_right hyk, ite_eq_left hys, eσ, ite_eq_right hpk', ite_eq_left rfl, hys]
    · have h1 : pr.getD y 0 ≠ k := fun e => hys (by rw [← h.right y hy, e])
      have h2 : pr.getD y 0 ≠ pr.getD k 0 := fun e => hyk (hpinj y hy k hk e)
      rw [ep, ite_eq_right hyk, ite_eq_right hys, eσ, ite_eq_right h1, ite_eq_right h2, h.right y hy]
  · intro x hx hc
    by_cases hxk : x = k
    · rw [eσ, ite_eq_left hxk, hxk]
    have hfx := h.fixed x hx (hc.imp_right fun hc => ⟨hc.1, by omega⟩)
    have hxp : x ≠ pr.getD k 0 := by
      intro e
      have := hpk; rw [← e, hfx] at this; exact hxk this
    rw [eσ, ite_eq_right hxk, ite_eq_right hxp, hfx]

/-- **The invariant through the loop.** -/
theorem inv_fold {P : List (ℕ × ℕ)} {S N m : ℕ} (hP : PcsCircuit.OneSlot P)
    (hPN : ∀ q ∈ P, q.1 < S ∧ q.2 < N) :
    ∀ j k (st : Array ℕ × Array ℕ), k + j = N → m ≤ k → Inv P S N m k st.1 st.2 →
      Inv P S N m N ((List.range' k j).foldl step st).1 ((List.range' k j).foldl step st).2 := by
  intro j
  induction j with
  | zero => intro k st hk _ h; rw [Nat.add_zero] at hk; subst hk; exact h
  | succ j ih =>
    intro k st hk hmk h
    rw [List.range'_succ, List.foldl_cons]
    exact ih (k + 1) _ (by omega) (by omega) (inv_step hP hPN h hmk (by omega))

/-! ## The padded rows -/

section Circuit

variable (c : Circuit)

/-- **The rows with every row from `usedRows` on free** (its cells padding cells): a circuit's padded rows. -/
def paddedRows (c : Circuit) : Array Row :=
  Array.ofFn (n := c.rows.size) fun r => if r.val < c.usedRows then c.rows.getD r.val idle else PaddedCircuit.freeRow

/-- **The padded wiring**: the Statement's `wiring` of the padded rows. -/
def paddedWiring (c : Circuit) : Array ℕ := wiring c.logRows (paddedRows c)

theorem paddedRows_size : (paddedRows c).size = c.rows.size := by
  unfold paddedRows; rw [Array.size_ofFn]

theorem paddedRows_getD (r : ℕ) (hr : r < c.rows.size) :
    (paddedRows c).getD r idle = if r < c.usedRows then c.rows.getD r idle else PaddedCircuit.freeRow := by
  unfold paddedRows
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr, Option.getD_some,
    Array.getElem?_eq_getElem hr]
  rfl

theorem getElem_getD (a : Array ℕ) (i : ℕ) (h : i < a.size) : a[i] = a.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- The rows' slot bound, cell by cell. -/
theorem cell_slots_of_rows {rows : Array Row}
    (hs : ∀ r < rows.size, ∀ a, (kSlot (rows.getD r idle).x = some a ∨ kSlot (rows.getD r idle).y = some a ∨
      kSlot (rows.getD r idle).c = some a) → a < rows.size + 3) :
    ∀ x < 4 * rows.size, ∀ a, slotOfCell rows x = some a → a < rows.size + 3 := by
  intro x hx a h
  unfold slotOfCell at h
  have hr : x / 4 < rows.size := by omega
  by_cases h0 : x % 4 = 0
  · rw [ite_eq_left h0] at h; exact hs _ hr a (Or.inl h)
  rw [ite_eq_right h0] at h
  by_cases h1 : x % 4 = 1
  · rw [ite_eq_left h1] at h; exact hs _ hr a (Or.inr (Or.inl h))
  rw [ite_eq_right h1] at h
  by_cases h2 : x % 4 = 2
  · rw [ite_eq_left h2] at h; exact hs _ hr a (Or.inr (Or.inr h))
  rw [ite_eq_right h2] at h
  cases h; omega

/-- A used cell's slot in the padded rows is its slot. -/
theorem pslot_lt (hu : c.usedRows ≤ c.rows.size) {x : ℕ} (hx : x < 4 * c.usedRows) :
    slotOfCell (paddedRows c) x = slotOfCell c.rows x := by
  have hr : x / 4 < c.rows.size := by omega
  have hr' : x / 4 < c.usedRows := by omega
  unfold slotOfCell
  rw [paddedRows_getD c _ hr, ite_eq_left hr']

/-- A padding cell's slot: its row's for a `V` cell, none otherwise. -/
theorem pslot_ge {x : ℕ} (h1 : 4 * c.usedRows ≤ x) (h2 : x < 4 * c.rows.size) :
    slotOfCell (paddedRows c) x = if x % 4 = 3 then some (3 + x / 4) else none := by
  have hr : x / 4 < c.rows.size := by omega
  have hr' : ¬ x / 4 < c.usedRows := by omega
  unfold slotOfCell
  rw [paddedRows_getD c _ hr, ite_eq_right hr']
  simp only [PaddedCircuit.freeRow, kSlot]
  by_cases h0 : x % 4 = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega)]
  rw [ite_eq_right h0]
  by_cases h1 : x % 4 = 1
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  rw [ite_eq_right h1]
  by_cases h2 : x % 4 = 2
  · rw [ite_eq_left h2, ite_eq_right (by omega)]
  rw [ite_eq_right h2, ite_eq_left (by omega)]

/-- The padded rows read slots in range. -/
theorem prows_slots (hs : ∀ r < c.rows.size, ∀ a, (kSlot (c.rows.getD r idle).x = some a ∨
      kSlot (c.rows.getD r idle).y = some a ∨ kSlot (c.rows.getD r idle).c = some a) → a < c.rows.size + 3) :
    ∀ r < (paddedRows c).size, ∀ a, (kSlot ((paddedRows c).getD r idle).x = some a ∨
      kSlot ((paddedRows c).getD r idle).y = some a ∨
      kSlot ((paddedRows c).getD r idle).c = some a) → a < (paddedRows c).size + 3 := by
  intro r hr a ha
  rw [paddedRows_size] at hr ⊢
  rw [paddedRows_getD c r hr] at ha
  by_cases hru : r < c.usedRows
  · rw [ite_eq_left hru] at ha; exact hs r hr a ha
  · rw [ite_eq_right hru] at ha
    simp [PaddedCircuit.freeRow, kSlot] at ha

/-- The joins of the used cells are the padded rows'. -/
theorem joins_filter :
    (joins (paddedRows c) c.rows.size).filter (fun q => decide (q.2 < 4 * c.usedRows)) =
      (joins c.rows c.rows.size).filter (fun q => decide (q.2 < 4 * c.usedRows)) := by
  unfold joins readJoins
  rw [List.filter_append, List.filter_append, List.filter_flatMap, List.filter_flatMap]
  congr 1
  refine List.flatMap_congr fun r hr => ?_
  rw [List.mem_range] at hr
  by_cases hru : r < c.usedRows
  · rw [paddedRows_getD c r hr, ite_eq_left hru]
  · have hnil : ∀ row : Row, (rowJoins row r).filter (fun q => decide (q.2 < 4 * c.usedRows)) = [] := by
      intro row
      refine List.filter_eq_nil_iff.mpr fun q hq => ?_
      obtain ⟨a, x⟩ := q
      simp only [decide_eq_true_eq]
      rcases mem_rowJoins.mp hq with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    rw [hnil, hnil]

/-- **A used slot's cells in the padded rows**: its cells with the padding cells filtered out. -/
theorem cellsOf_padded {a : ℕ} (ha : a < c.usedRows + 3) :
    PcsCircuit.cellsOf (joins (paddedRows c) c.rows.size) a =
      (PcsCircuit.cellsOf (joins c.rows c.rows.size) a).filter (keep (4 * c.usedRows) (4 * c.rows.size)) := by
  unfold PcsCircuit.cellsOf
  have hA : (joins (paddedRows c) c.rows.size).filter (fun q => q.1 == a) =
      ((joins (paddedRows c) c.rows.size).filter (fun q => decide (q.2 < 4 * c.usedRows))).filter
        (fun q => q.1 == a) := by
    rw [List.filter_filter]
    refine List.filter_congr fun q hq => ?_
    obtain ⟨b, x⟩ := q
    obtain ⟨hxN, hxs⟩ := (mem_joins_iff _ _ _ _).mp hq
    by_cases hb : b = a
    · subst hb
      have hxm : x < 4 * c.usedRows := by
        by_contra hxm
        rw [pslot_ge c (by omega) hxN] at hxs
        by_cases h3 : x % 4 = 3
        · rw [ite_eq_left h3] at hxs
          have := Option.some.inj hxs
          omega
        · rw [ite_eq_right h3] at hxs; cases hxs
      simp [hxm]
    · simp [hb]
  rw [hA, joins_filter c, List.filter_filter, List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun q hq => ?_
  obtain ⟨b, x⟩ := q
  obtain ⟨hxN, -⟩ := (mem_joins_iff _ _ _ _).mp hq
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, keep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h' <;> omega

/-- **A padding cell is fixed by the padded wiring**: in the padded rows a padding cell's slot is
its own row's `V`-cell slot or none (`pslot_ge`), and that slot's cycle holds no used cell, since the
used rows read only used rows. -/
theorem paddedJoins_getD_ge (hu : c.usedRows ≤ c.rows.size)
    (hs : ∀ r < c.rows.size, ∀ a, (kSlot (c.rows.getD r idle).x = some a ∨
      kSlot (c.rows.getD r idle).y = some a ∨ kSlot (c.rows.getD r idle).c = some a) → a < c.rows.size + 3)
    (hread : ∀ x < 4 * c.usedRows, ∀ a, slotOfCell c.rows x = some a → a < c.usedRows + 3) {x : ℕ}
    (hxm : 4 * c.usedRows ≤ x) (hx : x < 4 * c.rows.size) :
    ((joins (paddedRows c) c.rows.size).foldl (fun st p => PcsCircuit.join st p.1 p.2)
      (joins₀ c.rows.size)).sigma.getD x 0 = x := by
  have hPRsc := cell_slots_of_rows (prows_slots c hs)
  rw [paddedRows_size] at hPRsc
  have hJP := joins_inv (paddedRows c) c.rows.size hPRsc
  have hps := pslot_ge c (by omega) hx
  by_cases h3 : x % 4 = 3
  · rw [ite_eq_left h3] at hps
    have hmem := mem_cells (paddedRows c) c.rows.size hx hps
    have hy := PcsCircuit.cyc_mem (hJP.cyc _ (by omega)) hmem
    obtain ⟨hyN, hys⟩ := (mem_joins_iff _ _ _ _).mp (PcsCircuit.mem_cellsOf hy)
    by_cases hym : ((joins (paddedRows c) c.rows.size).foldl
        (fun st p => PcsCircuit.join st p.1 p.2) (joins₀ c.rows.size)).sigma.getD x 0 < 4 * c.usedRows
    · rw [pslot_lt c hu hym] at hys
      have := hread _ hym _ hys
      omega
    · rw [pslot_ge c (by omega) hyN] at hys
      by_cases h3' : ((joins (paddedRows c) c.rows.size).foldl
          (fun st p => PcsCircuit.join st p.1 p.2) (joins₀ c.rows.size)).sigma.getD x 0 % 4 = 3
      · rw [ite_eq_left h3'] at hys
        have := Option.some.inj hys
        omega
      · rw [ite_eq_right h3'] at hys; cases hys
  · rw [ite_eq_right h3] at hps
    exact hJP.fixed x hx (fun hm => by
      obtain ⟨a, ha⟩ := mem_snd.mp hm
      rw [((mem_joins_iff _ _ _ _).mp ha).2] at hps; cases hps)

/-- **The two padded wirings are equal**, for a circuit whose `σ` is the Statement's wiring of its `2^logRows` rows,
whose rows read slots in range and whose used rows read only used rows. -/
theorem paddedSigma_eq (hσ : c.sigma = wiring c.logRows c.rows) (hn : c.rows.size = 2 ^ c.logRows)
    (hu : c.usedRows ≤ c.rows.size)
    (hs : ∀ r < c.rows.size, ∀ a, (kSlot (c.rows.getD r idle).x = some a ∨
      kSlot (c.rows.getD r idle).y = some a ∨ kSlot (c.rows.getD r idle).c = some a) → a < c.rows.size + 3)
    (hread : ∀ x < 4 * c.usedRows, ∀ a, slotOfCell c.rows x = some a → a < c.usedRows + 3) :
    Spec.Membership.paddedSigma c = paddedWiring c := by
  have hsc := cell_slots_of_rows hs
  have hPRs := prows_slots c hs
  have hPRsc := cell_slots_of_rows hPRs
  rw [paddedRows_size] at hPRsc
  have hJ := joins_inv c.rows c.rows.size hsc
  have hJP := joins_inv (paddedRows c) c.rows.size hPRsc
  have hσ' : c.sigma = ((joins c.rows c.rows.size).foldl (fun st p => PcsCircuit.join st p.1 p.2)
      (joins₀ c.rows.size)).sigma := by
    rw [hσ, wiring_eq_joins _ _ hn hs]
  have hK : paddedWiring c = ((joins (paddedRows c) c.rows.size).foldl
      (fun st p => PcsCircuit.join st p.1 p.2) (joins₀ c.rows.size)).sigma := by
    unfold paddedWiring
    rw [wiring_eq_joins _ _ ((paddedRows_size c).trans hn) hPRs, paddedRows_size]
  have hsz : c.sigma.size = 4 * c.rows.size := by rw [hσ']; exact hJ.sigma_size
  have hPN := joins_bounds c.rows c.rows.size hsc
  have hI0 : Inv (joins c.rows c.rows.size) (c.rows.size + 3) (4 * c.rows.size) (4 * c.usedRows)
      (4 * c.usedRows) c.sigma (Spec.Membership.predOf c.sigma) := by
    rw [hσ']; exact inv_init _ hJ (joins_oneSlot _ _) hPN
  have hI := inv_fold (joins_oneSlot c.rows c.rows.size) hPN (4 * c.rows.size - 4 * c.usedRows)
    (4 * c.usedRows) (c.sigma, Spec.Membership.predOf c.sigma) (by omega) le_rfl hI0
  rw [paddedSigma_eq_fold, hsz, hK]
  have hpt : ∀ x < 4 * c.rows.size,
      ((List.range' (4 * c.usedRows) (4 * c.rows.size - 4 * c.usedRows)).foldl step
        (c.sigma, Spec.Membership.predOf c.sigma)).1.getD x 0 =
      ((joins (paddedRows c) c.rows.size).foldl (fun st p => PcsCircuit.join st p.1 p.2)
        (joins₀ c.rows.size)).sigma.getD x 0 := by
    intro x hx
    by_cases hxm : x < 4 * c.usedRows
    · have hsl := pslot_lt c hu hxm
      rcases hso : slotOfCell c.rows x with _ | a
      · have h1 : x ∉ (joins c.rows c.rows.size).map Prod.snd := fun hm => by
          obtain ⟨a, ha⟩ := mem_snd.mp hm
          rw [((mem_joins_iff _ _ _ _).mp ha).2] at hso; cases hso
        have h2 : x ∉ (joins (paddedRows c) c.rows.size).map Prod.snd := fun hm => by
          obtain ⟨a, ha⟩ := mem_snd.mp hm
          rw [((mem_joins_iff _ _ _ _).mp ha).2, hso] at hsl; cases hsl
        rw [hI.fixed x hx (Or.inl h1), hJP.fixed x hx h2]
      · have haU := hread x hxm a hso
        have haS := hsc x hx a hso
        have hmem : x ∈ (PcsCircuit.cellsOf (joins c.rows c.rows.size) a).filter
            (keep (4 * c.usedRows) (4 * c.rows.size)) :=
          List.mem_filter.mpr ⟨mem_cells c.rows c.rows.size hx hso, by simp only [keep, decide_eq_true_eq]; omega⟩
        have hc := hJP.cyc a haS
        rw [cellsOf_padded c haU] at hc
        exact cyclic_eq (hI.cyc a haS) hc hmem
    · rw [hI.fixed x hx (Or.inr ⟨by omega, hx⟩), paddedJoins_getD_ge c hu hs hread (by omega) hx]
  apply Array.ext
  · rw [hI.sz, hJP.sigma_size]
  · intro i h1 h2
    rw [getElem_getD _ _ h1, getElem_getD _ _ h2]
    rw [hI.sz] at h1
    exact hpt i h1

end Circuit

/-! ## The deployed circuit -/

section Deployed

open ChiClosed

attribute [local irreducible] Spec.Membership.membershipBuilder ChiCircuit.membershipBuild membershipT

theorem size5 : (Spec.Membership.membership 22).rows.size = 2 ^ 22 := by
  rw [rows_eq_v5c]
  unfold circuitV5c
  simp only [Array.size_ofFn]
  exact rows_size

/-- **Row `r` of the deployed circuit** is v5c's (`v5cRow`: the anchors `(0, 0, s_k)`, `membershipT`'s rows from
`8` on). -/
theorem rows5_getD {r : ℕ} (hr : r < 2 ^ 22) :
    (Spec.Membership.membership 22).rows.getD r idle = PaddedCircuit.v5cRow r := by
  have hr' : r < (membershipT 22).rows.size := by rw [rows_size]; exact hr
  rw [rows_eq_v5c]
  unfold circuitV5c PaddedCircuit.v5cRow
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr', Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?, rows_getD r hr]
  rfl

theorem usedRows5 : (Spec.Membership.membership 22).usedRows = PaddedCircuit.usedR := by
  rw [usedRows_v5c, PaddedCircuit.usedRows_eq]

theorem logRows5 : (Spec.Membership.membership 22).logRows = 22 := logRows_v5c 22

/-- **Every row of v5c's circuit reads rows below `S + 315` only.** -/
theorem v5cRow_reads (r : ℕ) :
    RowBelow (qr.2.rows.size + 315) (PaddedCircuit.v5cRow r).x ∧
      RowBelow (qr.2.rows.size + 315) (PaddedCircuit.v5cRow r).y ∧
      RowBelow (qr.2.rows.size + 315) (PaddedCircuit.v5cRow r).c := by
  have hb := closedRow_reads r
  unfold PaddedCircuit.v5cRow
  by_cases h : r < 8
  · rw [ite_eq_left h]
    exact ⟨rowBelow_const (Or.inl rfl), rowBelow_const (Or.inl rfl), hb.2.2⟩
  · rw [ite_eq_right h]; exact hb

theorem key_below {N a : ℕ} (hN : qr.2.rows.size + 315 ≤ N) {s : Src} (hs : RowBelow (qr.2.rows.size + 315) s)
    (h : kSlot s = some a) : a < N + 3 := by
  cases s with
  | zero | wire _ => cases h; omega
  | one => cases h; omega
  | three => cases h; omega
  | free => cases h
  | row r' => cases h; have := hs r' rfl; omega

/-- The cells' slots in v5c's rows are below `N + 3` when every row reads below `S + 315 ≤ N`. -/
theorem slot_lt_of_below {N : ℕ} (hN : qr.2.rows.size + 315 ≤ N) (hNr : N ≤ 2 ^ 22) {x a : ℕ} (hx : x < 4 * N)
    (h : slotOfCell (Spec.Membership.membership 22).rows x = some a) : a < N + 3 := by
  have hr : x / 4 < 2 ^ 22 := by omega
  have hb := v5cRow_reads (x / 4)
  unfold slotOfCell at h
  rw [rows5_getD hr] at h
  by_cases h0 : x % 4 = 0
  · rw [ite_eq_left h0] at h; exact key_below hN hb.1 h
  rw [ite_eq_right h0] at h
  by_cases h1 : x % 4 = 1
  · rw [ite_eq_left h1] at h; exact key_below hN hb.2.1 h
  rw [ite_eq_right h1] at h
  by_cases h2 : x % 4 = 2
  · rw [ite_eq_left h2] at h; exact key_below hN hb.2.2 h
  rw [ite_eq_right h2] at h
  cases h; omega

attribute [local irreducible] Spec.Membership.membership in
theorem paddedRows_membership5 : paddedRows (Spec.Membership.membership 22) = PaddedCircuit.PR := by
  refine Array.ext (by rw [paddedRows_size, size5, PaddedCircuit.prows_size]) fun i h1 h2 => ?_
  have hi : i < 2 ^ 22 := by rwa [paddedRows_size, size5] at h1
  have e1 := paddedRows_getD (Spec.Membership.membership 22) i (by rw [size5]; exact hi)
  have e2 := PaddedCircuit.prows_getD i hi
  have g1 : (paddedRows (Spec.Membership.membership 22))[i] =
      (paddedRows (Spec.Membership.membership 22)).getD i idle := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
  have g2 : PaddedCircuit.PR[i] = PaddedCircuit.PR.getD i idle := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
  rw [g1, g2, e1, e2, usedRows5, rows5_getD hi]
  unfold PaddedCircuit.pRow
  rfl

/-- **The two padded wirings of the deployed circuit are equal**, for v5c's circuit. -/
theorem paddedSigma_agree :
    Spec.Membership.paddedSigma (Spec.Membership.membership 22) = PaddedCircuit.paddedSigma := by
  have hU := PaddedCircuit.usedR_le
  have hN : qr.2.rows.size + 315 ≤ 2 ^ 22 := size_lt_random.trans (Nat.sub_le _ _)
  have h :=
      paddedSigma_eq (Spec.Membership.membership 22) (by rw [logRows5]; exact sigma_eq_wiring 22)
      (by rw [size5, logRows5])
    (by rw [usedRows5, size5]; exact hU.trans (Nat.sub_le _ _))
    (fun r hr a ha => by
      rw [size5] at hr ⊢
      rw [rows5_getD hr] at ha
      have hb := v5cRow_reads r
      rcases ha with h | h | h
      · exact key_below (N := 2 ^ 22) hN hb.1 h
      · exact key_below (N := 2 ^ 22) hN hb.2.1 h
      · exact key_below (N := 2 ^ 22) hN hb.2.2 h)
    (fun x hx a ha => by
      rw [usedRows5] at hx ⊢
      exact slot_lt_of_below (N := PaddedCircuit.usedR) (le_of_eq PaddedCircuit.usedR_eq.symm)
          (hU.trans (Nat.sub_le _ _)) hx ha)
  rw [h]
  unfold paddedWiring PaddedCircuit.paddedSigma
  rw [paddedRows_membership5, logRows5]

end Deployed

end Membership.F0.SigmaEq

end
