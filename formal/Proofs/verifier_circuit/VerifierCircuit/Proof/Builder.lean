module

public import VerifierCircuit.Proof.Renumber
public import Spec.VerifierCircuit.Builder
import Std.Data.TreeMap.Lemmas
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The emitted constraints before copy classes and unused wires are compacted. -/
def Raw (w : Word → UInt64) (b : Builder) : Prop :=
  Constraints b.circuit w ∧ ∀ (v : UInt64) (i : Word), b.constants[v]? = some i → w i = v

/-- The change in the raw constraints at a successful recorder step. -/
def Emits {α : Type} (w : Word → UInt64) (f : Build α) (P : α → Prop) : Prop :=
  ∀ {s x t}, f.run s = some (x,t) → (Raw w t ↔ Raw w s ∧ P x)

theorem free_emits (w : Word → UInt64) (v : UInt64) : Emits w (Word.free v) (fun _ => True) := by
  intro s x t h
  change some _ = some _ at h
  cases h
  simp [Raw]

theorem const_emits (w : Word → UInt64) (v : UInt64) : Emits w (Word.constant v) (fun i => w i = v) := by
  intro s x t h
  cases he : s.constants[v]? with
  | some j =>
    have hf : (Word.constant v).run s = some (j,s) := by
      simp [Word.constant, he]
    rw [hf] at h
    cases h
    exact ⟨fun a => ⟨a, a.2 _ _ he⟩, And.left⟩
  | none =>
    let t' : Builder := { s with
      values := s.values.push v
      parent := s.parent.push s.values.size
      constants := s.constants.insert v s.values.size }
    have hf : (Word.constant v).run s = some (s.values.size,t') := by
      simp [Word.constant, Word.free, he, t']
    rw [hf] at h
    obtain ⟨hx,ht⟩ := Prod.mk.inj (Option.some.inj h)
    subst x t
    constructor
    · rintro ⟨hc,hp⟩
      refine ⟨⟨hc, fun k i hi => hp k i ?_⟩, hp v _ ?_⟩
      · have hk : v ≠ k := by rintro rfl; simp_all
        simpa [t', Std.TreeMap.getElem?_insert, hk] using hi
      · simp [t']
    · rintro ⟨⟨hc,hp⟩,hv⟩
      refine ⟨hc, fun k i hi => ?_⟩
      by_cases hk : v = k
      · subst k
        simp [t'] at hi
        exact hi ▸ hv
      · apply hp k i
        simpa [t', Std.TreeMap.getElem?_insert, hk] using hi

theorem emits_list {α β : Type} (w : Word → UInt64) (f : α → Build β) (p : α → β → Prop)
    (hf : ∀ x, Emits w (f x) (p x)) (xs : List α) :
    Emits w (xs.mapM f) (List.Forall₂ p xs) := by
  induction xs with
  | nil =>
    intro s x t h
    simp only [List.mapM_nil] at h
    change some _ = some _ at h
    cases h
    simp
  | cons a xs ih =>
    intro s x t h
    simp only [List.mapM_cons] at h
    change (do let (y,r) ← (f a).run s; let (ys,q) ← (xs.mapM f).run r; pure (y :: ys,q)) = some _ at h
    cases h₁ : (f a).run s with
    | none => simp [h₁] at h
    | some yr =>
      obtain ⟨y,r⟩ := yr
      cases h₂ : (xs.mapM f).run r with
      | none => simp [h₁,h₂] at h
      | some yq =>
        obtain ⟨ys,q⟩ := yq
        simp [h₁,h₂] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih h₂, hf a h₁, List.forall₂_cons]
        exact and_assoc

theorem emits_vector {α β : Type} {n : Nat} (w : Word → UInt64) (f : α → Build β)
    (p : α → β → Prop) (hf : ∀ x, Emits w (f x) (p x)) (xs : Vector α n) :
    Emits w (xs.mapM f) (fun ys => List.Forall₂ p xs.toList ys.toList) := by
  intro s x t h
  have he : (xs.toList.mapM f).run s = some (x.toList,t) := by
    have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
      rw [Vector.toArray_mapM, Array.toList_mapM]
      rfl
    rw [← eq]
    simp only [StateT.run_map, h]
    rfl
  exact emits_list w f p hf xs.toList he

theorem constants_emits {n : Nat} (w : Word → UInt64) (xs : Vector UInt64 n) :
    Emits w (xs.mapM Word.constant) (fun ys => ys.map w = xs) := by
  intro s ys t h
  have hr := emits_vector w Word.constant (fun a i => a = w i)
    (fun a _ _ _ q => (const_emits w a q).trans (and_congr_right fun _ => eq_comm)) xs h
  rw [hr]
  apply and_congr_right
  intro _
  change List.Forall₂ (fun a i => a = w i) xs.toList ys.toList ↔ _
  rw [← List.forall₂_map_right_iff (R := Eq) (f := w), List.forall₂_eq_eq_eq, ← Vector.toList_map,
    Vector.toList_inj]
  exact eq_comm

theorem frees_emits {n : Nat} (w : Word → UInt64) (xs : Vector UInt64 n) :
    Emits w (xs.mapM Word.free) (fun _ => True) := by
  intro s ys t h
  have hr := emits_vector w Word.free (fun _ _ => True) (free_emits w) xs h
  simpa [List.forall₂_iff_get] using hr

private theorem perm_push (s : Builder) (p : Permutation) (w : Word → UInt64) :
    Raw w { s with circuit.permutations := s.circuit.permutations.push p } ↔ Raw w s ∧ p.Holds w := by
  constructor
  · rintro ⟨⟨g,ps,ss⟩,hp⟩
    exact ⟨⟨⟨g,fun i h => ps i (Array.mem_push.mpr (.inl h)),ss⟩,hp⟩,
      ps p (Array.mem_push.mpr (.inr rfl))⟩
  · rintro ⟨⟨⟨g,ps,ss⟩,hp⟩,he⟩
    refine ⟨⟨g,fun i h => ?_,ss⟩,hp⟩
    rcases Array.mem_push.mp h with h | rfl
    · exact ps i h
    · exact he

/-- Both paths of the actual recorder, with arbitrary assignments to free wires. -/
theorem keccak_f_emits (input : Lanes) (w : Word → UInt64) :
    Emits w (keccak_f input) (fun ys => ys.map w = keccakF1600 (input.map w)) := by
  intro s ys t h
  let hints : Word → UInt64 := fun i => s.values[i]!
  let out := keccakF1600 (input.map hints)
  by_cases hc : input.toList.all (fun i => s.constants[s.values[i]!]? == some i) = true
  · have hr : (out.mapM Word.constant).run s = some (ys,t) := by
      simpa only [keccak_f, StateT.run_bind, StateT.run_get, pure_bind, ite_eq_left hc] using h
    have eq (hs : Raw w s) : input.map w = input.map hints := by
      ext i hi
      simp only [Vector.getElem_map]
      exact hs.2 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hc _ (by simp)))
    rw [constants_emits w out hr]
    exact and_congr_right fun hs => by rw [eq hs]
  · have hr : ((out.mapM Word.free) >>= fun ws => do
        modify fun (b : Builder) => { b with circuit.permutations := b.circuit.permutations.push ⟨input,ws⟩ }
        pure ws : Build Lanes).run s = some (ys,t) := by
      simpa only [keccak_f, StateT.run_bind, StateT.run_get, pure_bind, ite_eq_right hc] using h
    cases he : (out.mapM Word.free).run s with
    | none => simp [he] at hr
    | some v =>
      obtain ⟨v,b⟩ := v
      simp [he] at hr
      obtain ⟨rfl,rfl⟩ := hr
      rw [perm_push, frees_emits w out he, and_true]
      rfl

/-- A run of a guard keeps the builder and holds its condition. -/
theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x, t)) : p ∧ t = s := by
  by_cases h : p
  · simp [h] at run; exact ⟨h, run.symm⟩
  · simp [h, StateT.run_failure, Option.failure_eq_none] at run

/-- A fact about the result of a successful builder operation at any initial state. -/
structure BuildReturns {α : Type} (f : Build α) (P : α → Prop) : Prop where
  run : ∀ {s b : Builder} {x}, f.run s=some (x,b) → P x

theorem BuildReturns.pure {α : Type} {x : α} {P : α → Prop} (h : P x) : BuildReturns (pure x) P :=
  ⟨fun raw => by cases raw; exact h⟩

theorem BuildReturns.bind {α β : Type} {f : Build α} {g : α → Build β} {P : α → Prop} {Q : β → Prop}
    (h : BuildReturns f P) (k : ∀ x, P x → BuildReturns (g x) Q) : BuildReturns (f >>= g) Q := by
  constructor
  intro s d y raw
  obtain ⟨⟨x,b⟩,left,right⟩ := Option.bind_eq_some_iff.mp raw
  exact (k x (h.run left)).run right

theorem BuildReturns.any {α : Type} (f : Build α) : BuildReturns f fun _ => True := ⟨fun _ => trivial⟩

theorem BuildReturns.skip {α β : Type} (f : Build α) {g : α → Build β} {Q : β → Prop}
    (k : ∀ x, BuildReturns (g x) Q) : BuildReturns (f >>= g) Q :=
  (show BuildReturns f (fun _ => True) from ⟨fun _ => trivial⟩).bind (fun x _ => k x)

/-- `mapM` of a vector of three runs `f` on each entry in turn. -/
theorem mapM_three {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (a b c : α) :
    #v[a, b, c].mapM f = do return #v[← f a, ← f b, ← f c] := by
  apply Vector.map_toArray_inj.mp
  simp

/-- `shuffleHints` gives one hint for each row. -/
theorem shuffleHints_length (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64) :
    (shuffleHints rows dest read).length = rows.length := by
  have h : ∀ (l : List ((Val × Val) × Nat)) (a : Array (E × E)),
      (l.foldl (fun b x => b.setIfInBounds x.2 (x.1.1.assigned read, x.1.2.assigned read)) a).size =
        a.size := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x l ih => intro a; simp only [List.foldl_cons, ih, Array.size_setIfInBounds]
  unfold shuffleHints
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  exact (Array.length_toList).trans ((h _ _).trans (Array.size_replicate ..))

end VerifierCircuit.Proof
