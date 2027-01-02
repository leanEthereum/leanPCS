module

public import VerifierCircuit.Proof.FinishWhirUResidual
public import VerifierCircuit.Proof.FinishWhirUPortsLast
import Batteries.Control.Lemmas

/-! # The residual branch of a level gives new entries

The read scalars of a residual block are new cells, and a selection at a selector that is not a constant 0 or 1 gives
new gate outputs. So the residual branch of a level gives new entries with pairwise different first limbs, which have
cells where its last selector and its block masks are not the constant 0 (`residualBranch_new`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- The first limbs of the values with cells. -/
def firstLimbs (xs : List Val) : List Word := xs.filterMap fun x => x.cells.map (·[0])

/-- Each value is the constant 0 or has cells whose first limb is in `[lo, hi)`, and the first limbs are pairwise
different. -/
def NewEntries (lo hi : Nat) (xs : List Val) : Prop :=
  (∀ x ∈ xs, x = .constant 0 ∨ ∃ X, x.cells = some X ∧ lo ≤ X[0] ∧ X[0] < hi) ∧ (firstLimbs xs).Nodup

private theorem NewEntries.append {lo mid hi : Nat} {xs ys : List Val} (a : NewEntries lo mid xs)
    (b : NewEntries mid hi ys)
    (l : lo ≤ mid) (r : mid ≤ hi) : NewEntries lo hi (xs ++ ys) := by
  refine ⟨fun x m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact (a.1 x m).imp_right fun ⟨X, e, p, q⟩ => ⟨X, e, p, q.trans_le r⟩
    · exact (b.1 x m).imp_right fun ⟨X, e, p, q⟩ => ⟨X, e, l.trans p, q⟩
  · unfold firstLimbs
    rw [List.filterMap_append, List.nodup_append]
    refine ⟨a.2, b.2, fun i mi j mj e => ?_⟩
    obtain ⟨x, mx, ex⟩ := List.mem_filterMap.mp mi
    obtain ⟨y, my, ey⟩ := List.mem_filterMap.mp mj
    obtain ⟨X, hX, -, lt⟩ := (a.1 x mx).resolve_left fun h => by simp [h, Val.constant] at ex
    obtain ⟨Y, hY, le, -⟩ := (b.1 y my).resolve_left fun h => by simp [h, Val.constant] at ey
    simp only [hX, hY, Option.map_some, Option.some.injEq] at ex ey
    subst ex ey
    rw [e] at lt
    exact absurd (lt.trans_le le) (Nat.lt_irrefl _)

private theorem NewEntries.mono {lo hi lo' hi' : Nat} {xs : List Val} (h : NewEntries lo hi xs) (l : lo' ≤ lo)
    (r : hi ≤ hi') : NewEntries lo' hi' xs :=
  ⟨fun x m => (h.1 x m).imp_right fun ⟨X, e, p, q⟩ => ⟨X, e, l.trans p, q.trans_le r⟩, h.2⟩

private theorem nextScalar_new {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.nextScalar.run t).run s = some ((v, u), b)) :
    RecordingGrowth s b ∧ ∃ X, v.cells = some X ∧ s.values.size ≤ X[0] ∧ X[0] < b.values.size := by
  have g : RecordingGrowth s b := (scalar_ports t).eq run
  unfold Transcript.nextScalar at run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨⟨w, t₁⟩, s₁⟩, hw, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨_, t₂⟩, s₂⟩, ho, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨C, rfl, lo, hi⟩ := next_new hw
  exact ⟨g, C, rfl, lo, (hi _ (by simp)).trans_le ((observe_ports _ t₁).eq ho).size⟩

private theorem NewEntries.nil (lo hi : Nat) : NewEntries lo hi [] := ⟨by simp, by simp [firstLimbs]⟩

/-- `mapM` of steps that each grow the recording and give `n` new entries in their own interval gives new entries. Where
each element has `Q`, each entry has cells. -/
private theorem mapM_newEntries {α β : Type} (vals : β → List Val) (n : Nat) (Q : α → Prop) {f : α → Walk β}
    (step : ∀ a {t u s b y}, ((f a).run t).run s = some ((y, u), b) → RecordingGrowth s b ∧
      (vals y).length = n ∧ NewEntries s.values.size b.values.size (vals y) ∧ (Q a → ∀ v ∈ vals y, v.cells.isSome)) :
    ∀ (xs : List α) {t u s b ys}, ((xs.mapM f).run t).run s = some ((ys, u), b) → RecordingGrowth s b ∧
      (ys.flatMap vals).length = n * xs.length ∧ NewEntries s.values.size b.values.size (ys.flatMap vals) ∧
      ((∀ a ∈ xs, Q a) → ∀ v ∈ ys.flatMap vals, v.cells.isSome)
  | [], t, u, s, b, ys, hrun => by
    simp only [List.mapM_nil, StateT.run_pure] at hrun
    cases hrun
    exact ⟨growthInvariant.refl _, by simp, NewEntries.nil _ _, by simp⟩
  | a :: xs, t, u, s, b, ys, hrun => by
    simp only [List.mapM_cons, StateT.run_bind] at hrun
    obtain ⟨⟨⟨y, t₁⟩, s₁⟩, h₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨⟨zs, t₂⟩, s₂⟩, h₂, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    obtain ⟨g₁, l₁, e₁, c₁⟩ := step a h₁
    obtain ⟨g₂, l₂, e₂, c₂⟩ := mapM_newEntries vals n Q step xs h₂
    refine ⟨growthInvariant.trans g₁ g₂, ?_, ?_, fun all v m => ?_⟩
    · simp only [List.flatMap_cons, List.length_append, l₁, l₂, List.length_cons, Nat.mul_succ]; omega
    · rw [List.flatMap_cons]; exact e₁.append e₂ g₁.size g₂.size
    · rw [List.flatMap_cons] at m
      rcases List.mem_append.mp m with m | m
      · exact c₁ (all a List.mem_cons_self) v m
      · exact c₂ (fun a' m' => all a' (List.mem_cons_of_mem _ m')) v m

/-- A selection between a value and the constant 0 at a selector that is not a constant 0 or 1 is the constant 0 where
the value is, and else has the cells of a new gate output. -/
private theorem mux_new {sel a v : Val} {s b : Builder} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (ha : a = .constant 0 ∨ a.cells.isSome) (run : (mux sel a (.constant 0)).run s = some (v, b)) :
    RecordingGrowth s b ∧ NewEntries s.values.size b.values.size [v] ∧ (a.cells.isSome → v.cells.isSome) := by
  have g : RecordingGrowth s b := (mux_ports sel a _).eq run
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨r, s₁⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp run
  rcases ha with rfl | ha
  · simp only [Val.add, Val.constant, add_zero] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨cs, k⟩ := sel
    have hm : m = .constant 0 ∧ s₂ = s := by
      cases cs <;> simp [Val.mul, Val.scale, Val.constant] at h₂ <;> exact ⟨h₂.1.symm, h₂.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Val.add, Val.constant, add_zero] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    exact ⟨g, ⟨by simp [Val.constant], by simp [firstLimbs]⟩, by simp [Val.constant]⟩
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp ha
    have hr : r.cells = some A := by
      rcases add_cases h₁ with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, y, -, -, e, -⟩
      · exact e.trans hA
      · rw [hA] at e; cases e
      · rw [hA] at e; cases e
      · cases e
    obtain ⟨M, hM, lo, hi⟩ : ∃ M, m.cells = some M ∧ s.values.size ≤ M[0] ∧ M[0] < s₂.values.size := by
      rcases mul_cases h₂ with ⟨-, ⟨hs, hk | hk⟩ | ⟨hn, -⟩⟩ | ⟨hn, -⟩ | ⟨hs, hk, -⟩ | ⟨P, e, lo, hi, -⟩
      · rw [hr] at hk; cases hk
      · exact absurd (by obtain ⟨c, k⟩ := sel; simp only at hs hk; subst hs hk; rfl) zero
      · rw [hr] at hn; cases hn
      · rw [hr] at hn; cases hn
      · exact absurd (by obtain ⟨c, k⟩ := sel; simp only at hs hk; subst hs hk; rfl) one
      · have := ((KeepsPorts.add _ _).eq h₁).size
        exact ⟨P, e, this.trans lo, hi _ (by simp)⟩
    have hv : v.cells = some M := by
      rcases add_cases h₃ with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, y, -, -, e, -⟩
      · exact e.trans hM
      · rw [hM] at e; cases e
      · rw [hM] at e; cases e
      · cases e
    have size : s₂.values.size ≤ b.values.size := ((KeepsPorts.add _ _).eq h₃).size
    exact ⟨g, ⟨by simp [hv, lo, hi.trans_le size], by simp [firstLimbs, hv]⟩, fun _ => by simp [hv]⟩

private theorem muxZeros {sel : Val} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) :
    ∀ (on : List Val) {s b : Builder} {vs : List Val}, (∀ x ∈ on, x = .constant 0 ∨ x.cells.isSome) →
      ((on.zip (List.replicate on.length (Val.constant 0))).mapM fun (p : Val × Val) => Mux.mux p.1 sel p.2).run s =
        some (vs, b) →
      RecordingGrowth s b ∧ vs.length = on.length ∧ NewEntries s.values.size b.values.size vs ∧
        ((∀ x ∈ on, x.cells.isSome) → ∀ v ∈ vs, v.cells.isSome)
  | [], s, b, vs, _, hrun => by
    simp only [List.length_nil, List.replicate_zero, List.zip_nil_right, List.mapM_nil, StateT.run_pure] at hrun
    cases hrun
    exact ⟨growthInvariant.refl _, rfl, NewEntries.nil _ _, by simp⟩
  | x :: on, s, b, vs, hon, hrun => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.mapM_cons, StateT.run_bind] at hrun
    obtain ⟨⟨y, s₁⟩, h₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨ys, s₂⟩, h₂, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    obtain ⟨g₁, e₁, c₁⟩ := mux_new one zero (hon x List.mem_cons_self) h₁
    obtain ⟨g₂, l₂, e₂, c₂⟩ := muxZeros one zero on (fun z m => hon z (List.mem_cons_of_mem _ m)) h₂
    refine ⟨growthInvariant.trans g₁ g₂, by simp [l₂], e₁.append e₂ g₁.size g₂.size, fun all v m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact c₁ (all x List.mem_cons_self)
    · exact c₂ (fun z m => all z (List.mem_cons_of_mem _ m)) v m

/-- The selection of a list and zeros at a selector that is not a constant 0 or 1 gives new entries, which have cells
where the list has. -/
private theorem Mux.list_new {sel : Val} {on vs : List Val} {n : Nat} {s b : Builder} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (hon : ∀ x ∈ on, x = .constant 0 ∨ x.cells.isSome)
    (run : (Mux.mux on sel (List.replicate n (Val.constant 0))).run s = some (vs, b)) :
    RecordingGrowth s b ∧ vs.length = on.length ∧ NewEntries s.values.size b.values.size vs ∧
      ((∀ x ∈ on, x.cells.isSome) → ∀ v ∈ vs, v.cells.isSome) := by
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨_, s₁⟩, g, run⟩ := Option.bind_eq_some_iff.mp run
  by_cases len : on.length = n
  · simp only [List.length_replicate, len, guard, ↓reduceIte, StateT.run_pure] at g
    cases g
    subst len
    exact muxZeros one zero on hon run
  · simp [guard, len, StateT.run_failure, Option.failure_eq_none] at g

/-- `n` read scalars are new entries with cells. -/
private theorem nextScalars_new (n : Nat) {s b : Builder} {t u : Transcript} {vs : List Val}
    (run : ((Transcript.nextScalars n).run t).run s = some ((vs, u), b)) :
    RecordingGrowth s b ∧ vs.length = n ∧ NewEntries s.values.size b.values.size vs ∧ ∀ v ∈ vs, v.cells.isSome := by
  obtain ⟨g, l, e, c⟩ := mapM_newEntries (fun v => [v]) 1 (fun _ => True) (fun _ {_ _ _ _ _} h => by
    obtain ⟨g, X, hX, lo, hi⟩ := nextScalar_new h
    exact ⟨g, rfl, ⟨by simp [hX, lo, hi], by simp [firstLimbs, hX]⟩, fun _ v m => by simp_all⟩) (List.range n) run
  simp only [List.flatMap_singleton', List.length_range, one_mul] at l e c
  exact ⟨g, l, e, c fun _ _ => trivial⟩

/-- A residual block gives four new entries, which have cells where its selector is not the constant 0. -/
private theorem block_new {sel : Val} {s b : Builder} {t u : Transcript} {xs : List Val}
    (run : ((Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)).run t).run s =
      some ((xs, u), b)) :
    RecordingGrowth s b ∧ xs.length = 4 ∧ NewEntries s.values.size b.values.size xs ∧
      (sel ≠ .constant 0 → ∀ x ∈ xs, x.cells.isSome) := by
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one] at run
    obtain ⟨g, l, e, c⟩ := nextScalars_new 4 run
    exact ⟨g, l, e, fun _ => c⟩
  by_cases zero : sel = .constant 0
  · subst zero
    simp only [switched_zero, StateT.run_pure] at run
    cases run
    exact ⟨growthInvariant.refl _, rfl, ⟨by simp, by simp [firstLimbs, Val.constant]⟩, fun h => absurd rfl h⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, -⟩ := switched_run one zero run
  obtain ⟨tr', u', hstep, -⟩ := readIf_step hr
  obtain ⟨g₁, l₁, -, c₁⟩ := nextScalars_new 4 hstep
  have g₂ : RecordingGrowth c d := (Mux.sponge_ports _ _ _).eq hs
  obtain ⟨g₃, l₃, e₃, c₃⟩ := Mux.list_new one zero (fun x m => .inr (c₁ x m)) ho
  exact ⟨growthInvariant.trans g₁ (growthInvariant.trans g₂ g₃), l₃.trans l₁,
    e₃.mono (g₁.size.trans g₂.size) le_rfl, fun _ => c₃ c₁⟩

/-- The residual branch of a level gives `4 * blocks.length` new entries, which have cells where its selector and each
block selector are not the constant 0. -/
theorem residualBranch_new {sel : Val} {blocks : List Val} {s b : Builder} {t u : Transcript}
    {p : List Val × Val}
    (run : ((Transcript.switched sel (List.replicate (4 * blocks.length) (Val.constant 0), Val.constant 0) do
        let residual ← blocks.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
        Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
        return (residual.flatten, ← Transcript.sample)).run t).run s = some ((p, u), b)) :
    RecordingGrowth s b ∧ p.1.length = 4 * blocks.length ∧ NewEntries s.values.size b.values.size p.1 ∧
      (sel ≠ .constant 0 → (∀ x ∈ blocks, x ≠ .constant 0) → ∀ x ∈ p.1, x.cells.isSome) := by
  have body : ∀ {t u : Transcript} {s b : Builder} {p : List Val × Val}, ((do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
      return (residual.flatten, ← Transcript.sample) : Walk (List Val × Val)).run t).run s = some ((p, u), b) →
      RecordingGrowth s b ∧ p.1.length = 4 * blocks.length ∧ NewEntries s.values.size b.values.size p.1 ∧
        ((∀ x ∈ blocks, x ≠ .constant 0) → ∀ x ∈ p.1, x.cells.isSome) := by
    intro t u s b p hrun
    simp only [StateT.run_bind] at hrun
    obtain ⟨⟨⟨rs, t₁⟩, s₁⟩, h₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨⟨_, t₂⟩, s₂⟩, h₂, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨⟨x, t₃⟩, s₃⟩, h₃, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    obtain ⟨g₁, l₁, e₁, c₁⟩ := mapM_newEntries id 4 (· ≠ .constant 0)
      (fun _ {_ _ _ _ _} h => let ⟨g, l, e, c⟩ := block_new h; ⟨g, l, e, c⟩) blocks h₁
    have g₂ : RecordingGrowth s₁ s₂ := (grindCheckIf_ports _ _ t₁).eq h₂
    have g₃ : RecordingGrowth s₂ s₃ := (sample_ports t₂).eq h₃
    simp only [List.flatMap_id] at l₁ e₁ c₁
    exact ⟨growthInvariant.trans g₁ (growthInvariant.trans g₂ g₃), by simp [l₁, Nat.mul_comm],
      e₁.mono le_rfl (g₂.size.trans g₃.size), c₁⟩
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one] at run
    obtain ⟨g, l, e, c⟩ := body run
    exact ⟨g, l, e, fun _ => c⟩
  by_cases zero : sel = .constant 0
  · subst zero
    simp only [switched_zero, StateT.run_pure] at run
    cases run
    exact ⟨growthInvariant.refl _, by simp, ⟨by simp, by simp [firstLimbs, Val.constant]⟩, fun h => absurd rfl h⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, -⟩ := switched_run one zero run
  obtain ⟨tr', u', hstep, -⟩ := readIf_step hr
  obtain ⟨g₁, l₁, e₁, c₁⟩ := body hstep
  have g₂ : RecordingGrowth c d := (Mux.sponge_ports _ _ _).eq hs
  simp only [Mux.mux, StateT.run_bind] at ho
  obtain ⟨⟨xs, d₁⟩, h₁, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨x, d₂⟩, h₂, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have zeros : ∀ x ∈ y.1, x = .constant 0 ∨ x.cells.isSome := fun x m =>
    (e₁.1 x m).imp_right fun ⟨X, hX, _⟩ => by simp [hX]
  obtain ⟨g₃, l₃, e₃, c₃⟩ := Mux.list_new one zero zeros h₁
  have g₄ := (mux_ports _ _ _).eq h₂
  exact ⟨growthInvariant.trans g₁ (growthInvariant.trans g₂ (growthInvariant.trans g₃ g₄)), l₃.trans l₁,
    e₃.mono (g₁.size.trans g₂.size) g₄.size, fun _ all => c₃ (c₁ all)⟩


theorem NewEntries.firstLimbs {lo hi : Nat} {xs : List Val} (h : NewEntries lo hi xs) :
    ∀ i ∈ firstLimbs xs, lo ≤ i ∧ i < hi := by
  intro i m
  obtain ⟨x, mx, e⟩ := List.mem_filterMap.mp m
  rcases h.1 x mx with rfl | ⟨X, hX, lo', hi'⟩
  · simp [Val.constant] at e
  · rw [hX] at e
    cases e
    exact ⟨lo', hi'⟩

end VerifierCircuit.Proof
