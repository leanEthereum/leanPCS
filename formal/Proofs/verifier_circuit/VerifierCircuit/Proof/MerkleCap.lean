module

public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.MerkleHash
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit

private theorem shuffleHints_length (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64) :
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

theorem free_checked {s : Builder} (hs : Allocated s) (v : E) :
    Checked s (Val.free v) ValBound (fun _ _ => True) :=
  Checked.ofReplay ((val_free_replay hs v).imp fun _ _ _ _ h => h.1)
    (fun w _ => (Emits.reads (frees_emits w (words v))).map _ (fun _ _ => trivial))

private theorem record_checked {s : Builder} (hs : Allocated s) (p : E × E) :
    Checked s (freeRecord p) PackedBound (fun _ _ => True) := by
  unfold freeRecord
  refine Checked.seq (free_checked hs p.1) fun a t ht st ha => ?_
  refine Checked.seq (free_checked ht p.2) fun b u hu tu hb => ?_
  exact Checked.pure hu ⟨valBound_grow ha tu, hb⟩ (fun _ _ _ _ => trivial)

private theorem ext_checked {s : Builder} (hs : Allocated s) (x : Val × Val) (hx : PackedBound x s) :
    Checked s (do pure (← x.1.limbs, ← x.2.limbs)) (fun _ _ => True)
      (fun w r => readPair w r = valPair w x) := by
  refine Checked.seq (limbs_checked hs hx.1) fun a t ht st _ => ?_
  refine Checked.seq (limbs_checked ht (valBound_grow hx.2 st)) fun b u hu tu _ => ?_
  exact Checked.pure hu trivial fun w _ e₂ e₁ => by simp [readPair, e₁, e₂]; rfl

private theorem push_checked {s : Builder} (hs : Allocated s) (a b : List Record) :
    Checked s (modify fun (q : Builder) => {q with circuit.shuffles := q.circuit.shuffles.push ⟨a,b⟩})
      (fun _ _ => True) (fun w _ => (a.map (readPair w)).Perm (b.map (readPair w))) := by
  constructor
  intro x t he
  have raw := fun w => emit_shuffle w a b he
  change some _ = some _ at he
  cases he
  exact ⟨⟨hs.size, hs.base, hs.zero, hs.one, hs.pin⟩, Nat.le_refl _, trivial,
    fun w _ hw => ⟨⟨((raw w).mp hw.1).1, hw.2⟩, ((raw w).mp hw.1).2⟩⟩

private theorem perm_of_forall₂ {w : Word → UInt64} {xs : List (Val × Val)} {ys : List Record}
    (h : List.Forall₂ (fun x y => readPair w y = valPair w x) xs ys) :
    ys.map (readPair w) = xs.map (valPair w) := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hxy, ih]

private theorem recordShuffle_checked {s : Builder} (hs : Allocated s) (src dst : List (Val × Val))
    (hsrc : ∀ r ∈ src, PackedBound r s) (hdst : ∀ r ∈ dst, PackedBound r s) :
    Checked s (recordShuffle src dst) (fun _ _ => True)
      (fun w _ => (src.map (valPair w)).Perm (dst.map (valPair w))) := by
  unfold recordShuffle
  refine Checked.seq (Checked.mapM _ (fun _ _ => True) _ (fun _ _ _ _ _ => trivial) src hs
    fun x hx t ht st => ext_checked ht x ⟨valBound_grow (hsrc x hx).1 st,
      valBound_grow (hsrc x hx).2 st⟩) fun a t ht st _ => ?_
  refine Checked.seq (Checked.mapM _ (fun _ _ => True) _ (fun _ _ _ _ _ => trivial) dst ht
    fun x hx u hu tu => ext_checked hu x ⟨valBound_grow (hdst x hx).1 (st.trans tu),
      valBound_grow (hdst x hx).2 (st.trans tu)⟩) fun b u hu tu _ => ?_
  exact (push_checked hu a b).imp (fun _ _ _ _ h => h) fun w _ _ hp eb ea => by
    rwa [perm_of_forall₂ ea, perm_of_forall₂ eb] at hp

private theorem assign_checked {s : Builder} (hs : Allocated s) (rows : List (Val × Val))
    (values : List (E × E)) (hr : ∀ r ∈ rows, PackedBound r s) :
    Checked s (assignShuffle rows values)
      (fun dst t => dst.length = values.length ∧ ∀ r ∈ dst, PackedBound r t)
      (fun w dst => (rows.map (valPair w)).Perm (dst.map (valPair w))) := by
  unfold assignShuffle
  refine Checked.seq (Checked.mapM freeRecord PackedBound (fun _ _ _ => True)
    (fun _ _ _ h st => h.grow st) _ hs fun p _ t ht _ => record_checked ht p)
    fun d u hu su ⟨hl,hd⟩ => ?_
  refine Checked.seq (recordShuffle_checked hu rows d
    (fun r hr' => (hr r hr').grow su) hd) fun _ v hv uv _ => ?_
  exact Checked.pure hv ⟨hl, fun r h => (hd r h).grow uv⟩ fun _ _ hp _ => hp

/-- The shuffle records free destination rows and constrains them to permute the source rows. -/
theorem shuffle_checked {s : Builder} (hs : Allocated s) (rows : List (Val × Val)) (dest : List Nat)
    (hr : ∀ r ∈ rows, PackedBound r s) :
    Checked s (shuffle rows dest) (fun dst t => dst.length = rows.length ∧ ∀ r ∈ dst, PackedBound r t)
      (fun w dst => (rows.map (valPair w)).Perm (dst.map (valPair w))) := by
  constructor
  intro dst t he
  unfold shuffle at he
  rw [StateT.run_bind, StateT.run_get] at he
  simp only [pure_bind] at he
  obtain ⟨h₁,h₂,⟨hl,hb⟩,h₄⟩ := (assign_checked hs rows _ hr).check he
  exact ⟨h₁,h₂,⟨by rw [hl, shuffleHints_length],hb⟩,h₄⟩

theorem zipIdx_split {α : Type} {l : List α} {pre rest : List (α × Nat)} {a : α} {i : Nat}
    (h : l.zipIdx = pre ++ (a, i) :: rest) : pre.length = i ∧ l[i]? = some a := by
  have e := congrArg (·[pre.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_zipIdx] at e
  cases hk : l[pre.length]? with
  | none => simp [hk] at e
  | some b =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    simp at e
    exact ⟨e, e ▸ hk⟩

end VerifierCircuit.Proof
