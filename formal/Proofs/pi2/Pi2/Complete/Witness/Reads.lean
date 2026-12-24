module

public import Pi2.Complete.Witness.Piop
public import Pi2.Complete.Iface
public import Pi2.Sound.Chan
public import Pi2.Circuit.Facts
import Base.Evm.Words

/-!
# π2's honest witness: the public reads

The plan's reads (`Spec.Pi2.Plan.reads`) on a layout whose ports are named or zero and that encodes no claim are the
claim hashes' ports' limbs, big-endian (`portLimbs_eq`, `publicCounts_zero`; `Pi2.Complete.reads_honest`); the
scalars the verifier reads off three hashes are the public input's four words and each hash's five
(`scalarsOf_hashes`).
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Pi2.Sound

/-! ## Finding a port -/

theorem find?_eq_getD {α : Type} [Inhabited α] (p : α → Bool) :
    ∀ (l : List α), (∃ x ∈ l, p x = true) → l.find? p = some (l.getD ((l.findIdx? p).getD 0) default)
  | [], h => by simp at h
  | a :: t, h => by
    rw [List.find?_cons, List.findIdx?_cons]
    cases ha : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht : ∃ x ∈ t, p x = true := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ha] at hpx; cases hpx
        · exact ⟨x, hx, hpx⟩
      rw [find?_eq_getD p t ht]
      cases hf : t.findIdx? p with
      | none =>
        rw [List.findIdx?_eq_none_iff] at hf
        obtain ⟨x, hx, hpx⟩ := ht
        rw [hf x hx] at hpx
        cases hpx
      | some j => simp
    · simp

/-- **A named port is found** by `Plan.portLimbs`' `find?`. -/
theorem find?_port {L : Layout.Circuit} {src : Layout.Source} (hlt : portOf L src < L.ports.length)
    (hs : (L.ports.getD (portOf L src) default).source = src) :
    L.ports.find? (·.source == src) = some (L.ports.getD (portOf L src) default) :=
  find?_eq_getD _ _ ⟨L.ports.getD (portOf L src) default,
    by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt, by rw [hs]; exact beq_self_eq_true _⟩

/-- **A named port's limbs on a witness are its limbs** (`portLimb`). -/
theorem portLimbs_eq (p : Plan) (w : Array K) {src : Layout.Source} (hlt : portOf p.layout src < p.layout.ports.length)
    (hs : (p.layout.ports.getD (portOf p.layout src) default).source = src) :
    p.portLimbs w src = (List.range src.limbs).map (portLimb p.layout (fun k ↦ w.getD k 0) (portOf p.layout src)) := by
  unfold Plan.portLimbs
  rw [find?_port hlt hs]
  rfl

theorem foldl_max_zero : ∀ (l : List (Nat × Nat)), (∀ x ∈ l, x = (0, 0)) →
    l.foldl (fun (r, e) (r', e') ↦ (max r r', max e e')) (0, 0) = (0, 0)
  | [], _ => rfl
  | x :: t, h => by
    rw [List.foldl_cons, h x List.mem_cons_self]
    exact foldl_max_zero t fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- **A layout with no root or element port and no encoded claim counts none.** -/
theorem publicCounts_zero {L : Layout.Circuit} (hc : L.calls = [])
    (hp : ∀ J < L.ports.length, ∀ i, (L.ports.getD J default).source ≠ .root i ∧
      (L.ports.getD J default).source ≠ .element i) : L.publicCounts = (0, 0) := by
  unfold Layout.Circuit.publicCounts
  rw [hc]
  simp only [List.flatten_nil, List.map_nil, List.append_nil]
  refine foldl_max_zero _ fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨J, hJ, rfl⟩ := List.getElem_of_mem hx
  have h := hp J hJ
  rw [List.getD_eq_getElem _ _ hJ] at h
  split
  · rename_i i e; exact absurd e (h i).1
  · rename_i i e; exact absurd e (h i).2
  · rfl

/-! ## The reads and their scalars -/

/-- Eight bytes at `8l` by `drop` and `take` are that slice. -/
theorem take_drop_eight (X : Bytes) (l : Nat) : (X.drop (8 * l)).take 8 = slice X (8 * l) (8 * l + 8) := by
  unfold slice; congr 1; omega

/-- **The bytes of a limb read off a hash** are the hash's bytes. -/
theorem be_limb {X : Bytes} (h : X.length = 8) : Spec.beBytes 8 (K.ofBits (beNat X)).lane.toNat = X := by
  rw [Base.Evm.lane_ofBits h, Base.Evm.beBytes_beNat h]

theorem slice_three {h0 h1 h2 : Bytes} (l0 : h0.length = 40) (l1 : h1.length = 40) (l2 : h2.length = 40) :
    slice (h0 ++ h1 ++ h2) 0 (0 + 40) = h0 ∧ slice (h0 ++ h1 ++ h2) 40 (40 + 40) = h1 ∧
      slice (h0 ++ h1 ++ h2) 80 (80 + 40) = h2 := by
  unfold slice
  refine ⟨?_, ?_, ?_⟩
  · simp [List.append_assoc, l0]
  · rw [List.append_assoc, show 40 = h0.length from l0.symm, List.drop_left, l0]
    simp [l1]
  · rw [show 80 = (h0 ++ h1).length by simp [l0, l1], List.drop_left]
    simp [l2]

theorem run'_run {α : Type} (x : ChanM Id α) (c : Chan) :
    (StateT.run' x c).run = Option.map Prod.fst (runC x c) := by
  simp [runC, StateT.run'_eq, OptionT.run_map]
  rfl

/-- **The scalars the verifier reads off three claim hashes**: the public input's four words, then each hash's five. -/
theorem scalarsOf_hashes {spec : VerifierSpec} (hr : spec.reads = [.hash, .hash, .hash]) (P : Bytes)
    {h0 h1 h2 : Bytes} (l0 : h0.length = 40) (l1 : h1.length = 40) (l2 : h2.length = 40) :
    scalarsOf spec P (h0 ++ h1 ++ h2) = statementWords P ++ [h0, h1, h2].flatMap hashLimbs := by
  obtain ⟨s0, s1, s2⟩ := slice_three l0 l1 l2
  have hlen : (h0 ++ h1 ++ h2).length = 120 := by simp [l0, l1, l2]
  unfold scalarsOf
  rw [hr]
  rw [run'_run, Option.map_map]
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
  generalize h0 ++ h1 ++ h2 = X at s0 s1 s2 hlen ⊢
  simp only [readPublic, List.foldlM_cons, List.foldlM_nil, runC_bind, runC_take, runC_pure, Chan.init, hlen,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, pure_bind, s0, s1, s2]
  simp only [hashLimbs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

end Pi2.Complete

end

/-- info: 'Pi2.Complete.scalarsOf_hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.scalarsOf_hashes
