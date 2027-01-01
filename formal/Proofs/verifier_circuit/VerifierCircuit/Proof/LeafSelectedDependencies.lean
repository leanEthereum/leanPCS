module

public import VerifierCircuit.Proof.LeafSelectedChecked
public import VerifierCircuit.Proof.FinishHashWires
public import VerifierCircuit.Proof.FinishWhirUHeightsLeaf
public import VerifierCircuit.Proof.FinishWhirUHeightsOpening
public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishPermutation
public import VerifierCircuit.Proof.FinishBooleanWires
public import VerifierCircuit.Proof.ComposePinsQuiet
import Batteries.Control.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof.LeafSelected

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle (Block Plan flag threshold planBlock buildPlan inputAt fixEnd Acc round
  hashSelected prepare hashPrefix leaf)
def SelectedDependencies : Prop :=
  ∀ {s t : Builder} {p : Plan} {o : OneHot} {row : List Word} {d : Digest},
    ForestReady s → PlanBound o p s → row.length = o.high →
    (∀ j ∈ row, j < s.values.size) → (hashSelected p row).run s = some (d,t) →
    (∀ j ∈ row, RawDependency t j) ∧
    ∀ x ∈ o.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, ReadBetween s t (CoveredClass t) i

section
variable [inv : BuilderInvariant]

theorem inputs_ports (p : Plan) (row : List Word) (b : Block) (i : Nat) :
    KeepsPorts ((Vector.finRange 17).mapM (inputAt p row b i)) :=
  keepPorts_vec _ (inputAt_ports p row b i)

theorem digest_ports (a : Val × Val) : KeepsPorts (Spec.VerifierCircuit.Merkle.digest a) :=
  (limbs_ports _).bind fun _ => (limbs_ports _).bind fun _ => KeepsPorts.pure _

variable [PermutationInvariant inv]

theorem round_ports (p : Plan) (row : List Word) (a : Acc) (x : Block × Nat) :
    KeepsPorts (round p row a x) :=
  (inputs_ports _ _ _ _).bind fun v => (fixEnd_ports _ _ _ v).bind fun input =>
  (absorbBlock_ports _ input).bind fun _ => (KeepsPorts.mul _ _).bind fun _ =>
  (KeepsPorts.add _ _).bind fun _ => (KeepsPorts.mul _ _).bind fun _ =>
  (KeepsPorts.add _ _).bind fun _ => KeepsPorts.pure _

theorem rounds_ports (p : Plan) (row : List Word) (a : Acc) (bs : List (Block × Nat)) :
    KeepsPorts (bs.foldlM (round p row) a) := keepPorts_fold (m := Build) bs a (f := round p row) (round_ports p row)

end

attribute [local instance] growthInvariant

open VerifierCircuit.Proof.Pins
theorem laneGate_read {s t : Builder} {m p : Val} {x y : Word}
    (run : (laneGate m x p).run s = some (y,t)) : ReadBetween s t (· = y) x := by
  obtain ⟨a,u,ha,rest⟩ := Pins.Front.build_bind run
  obtain ⟨c,v,hc,rest⟩ := Pins.Front.build_bind rest
  obtain ⟨d,b,hg,done⟩ := Pins.Front.build_bind rest
  cases done
  have g₁ := (show KeepsPorts _ from limbs_ports m).eq ha
  have g₂ := (show KeepsPorts _ from limbs_ports p).eq hc
  obtain ⟨lb, ub, mem⟩ := gate_out hg
  exact ⟨_,mem,.inr (.inl (by simp)),g₁.size.trans (g₂.size.trans lb),ub _ (by simp),.here rfl⟩

private theorem gate_read {s t : Builder} {x y z d : Ext} (run : (gate x y z).run s = some (d, t)) {i : Word}
    (hi : i ∈ x.toList ∨ i ∈ y.toList ∨ i ∈ z.toList) : ReadBetween s t (· = d[0]) i :=
  let ⟨fresh, bound, emitted⟩ := gate_out run
  ⟨_, emitted, hi, fresh, bound _ (by simp), .here rfl⟩

/-- The limbs of a value of cells `x` are `x` with the builder kept, or a gate made in the read reads `x`. -/

private theorem limbs_read {s t : Builder} {v : Val} {x z : Ext} (hv : v.cells = some x)
    (run : v.limbs.run s = some (z, t)) : z = x ∧ t = s ∨ ∀ i ∈ x.toList, ReadBetween s t (· = z[0]) i := by
  obtain ⟨cells, k⟩ := v
  cases hv
  by_cases k0 : k = 0
  · simp only [Val.limbs, k0, ↓reduceIte] at run
    cases run
    exact .inl ⟨rfl, rfl⟩
  simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨K, s₁⟩, consts, g⟩ := Option.bind_eq_some_iff.mp run
  exact .inr fun i hi => (gate_read g (.inl hi)).before ((keepPorts_vec _ KeepsPorts.constant).eq consts).size

theorem toClass {t : Builder} (ht : ForestReady t) {j : Word} (h : RawDependency t j)
    (bound : j < t.values.size) : Reaches t (CoveredClass t) j := by
  induction h with
  | covered cov => exact .here ⟨ht.allocated.size ▸ bound,_,ht.allocated.size ▸ bound,cov,rfl⟩
  | @gate g i hg _ slot ih =>
    refine .gate hg (ih (ht.outputBound _ ?_)) slot
    simp only [rawOutputs,List.mem_append]
    exact .inl (.inl (List.mem_flatMap.mpr ⟨g,Array.mem_toList_iff.mpr hg, by simp⟩))

theorem laneGate_all {s t : Builder} {m p : Val} {x y : Word}
    (run : (laneGate m x p).run s = some (y,t)) {v : Val} {e : Ext} (sel : v=m ∨ v=p)
    (hv : v.cells = some e) (i : Word) (hi : i ∈ e.toList) :
    ReadBetween s t (· = y) i := by
  obtain ⟨a,u,ha,rest⟩ := Front.build_bind run
  obtain ⟨c,v',hc,rest⟩ := Front.build_bind rest
  obtain ⟨d,b,hg,done⟩ := Front.build_bind rest
  cases done
  have g₁ := (show KeepsPorts _ from limbs_ports m).eq ha
  have g₂ := (show KeepsPorts _ from limbs_ports p).eq hc
  have g₃ := (show KeepsPorts _ from KeepsPorts.gate _ _ _).eq hg
  rcases sel with rfl|rfl
  · rcases limbs_read hv ha with ⟨rfl,_⟩|read
    · exact (gate_read hg (.inl hi)).before (g₁.size.trans g₂.size)
    · exact (read i hi).move (growthInvariant.trans g₂ g₃) fun j h =>
        (gate_read hg (.inl (show j ∈ a.toList by rw [h]; simp))).reaches
  · rcases limbs_read hv hc with ⟨rfl,_⟩|read
    · exact (gate_read hg (.inr (.inr hi))).before (g₁.size.trans g₂.size)
    · exact ((read i hi).move g₃ fun j h =>
        (gate_read hg (.inr (.inr (show j ∈ c.toList by rw [h]; simp)))).reaches).before g₁.size

-- For selector l after the low endpoint, choose input position l itself, except for
-- the last selector for which the mask on the previous word is the selector directly.

def atPos (o : OneHot) (l : Nat) := if l = o.high then l-1 else l

theorem input_reader {p : Plan} {row : List Word} {b : Block} {i : Nat} {j : Fin 17} {l : Nat}
    (hlo : p.o.low < l) (hhi : l ≤ p.o.high) (pos : 17*i+j.val = atPos p.o l)
    {s t : Builder} {y : Word} (run : (inputAt p row b i j).run s = some (y,t))
    {e : Ext} (he : (flag p.o l).cells = some e) (u : Word) (hu : u ∈ e.toList) :
    ReadBetween s t (· = y) u := by
  have lo : p.o.low ≤ 17*i+j.val := by unfold atPos at pos; split at pos <;> omega
  have lt : 17*i+j.val < p.o.high := by unfold atPos at pos; split at pos <;> omega
  simp only [inputAt, Nat.not_lt.mpr lo, Nat.not_le.mpr lt, ↓reduceIte] at run
  refine laneGate_all run ?_ he u hu
  by_cases atEnd : l = p.o.high
  · left
    rw [ite_eq_left (show 17*i+j.val+1=p.o.high by simp [atPos,atEnd] at pos; omega), atEnd]
  · right
    simp only [atPos, atEnd, ↓reduceIte] at pos
    rw [ite_eq_right (by omega), pos]

theorem end_reader {p : Plan} {i : Nat} {b : Block} {a v : Vector Word 17} {s t : Builder}
    (run : (fixEnd p b i a).run s = some (v,t)) (j : Fin 17) :
    RecordingGrowth s t ∧ Reaches t (· = v[j]) a[j] := by
  unfold fixEnd at run
  split at run
  · obtain ⟨z,u,step,done⟩ := Front.build_bind run
    cases done
    refine ⟨(show KeepsPorts _ from laneGate_ports _ _ _).eq step, ?_⟩
    by_cases h : j.val = 16
    · have eq : j = ⟨16,by decide⟩ := Fin.ext h
      subst j
      simpa using (laneGate_read step).reaches
    · exact .here (by simp [Fin.getElem_fin, Ne.symm h])
  · cases run
    exact ⟨growthInvariant.refl _,.here rfl⟩

def PlanShape (o : OneHot) (p : Plan) := p.o = o ∧ p.blocks.length = o.high / 17 + 1

theorem plan_shape (o : OneHot) : BuildReturns (buildPlan o) (PlanShape o) := by
  constructor
  intro s t p run
  obtain ⟨m,b,_,tail⟩ := Pins.Front.build_bind run
  obtain ⟨blocks,_,steps,done⟩ := Pins.Front.build_bind tail
  cases done
  exact ⟨rfl, by simpa using mapM_run_length _ _ steps⟩

/-! ## Dependencies of one block -/

private theorem mapM_slot {α β : Type} {f : α → Build β} (ports : ∀ x, KeepsPorts (f x))
    {xs : List α} {ys : List β} {s t : Builder} (run : (xs.mapM f).run s = some (ys,t))
    (k : Nat) (hx : k < xs.length) (hy : k < ys.length) :
    ∃ l r, RecordingGrowth s l ∧ (f xs[k]).run l = some (ys[k],r) ∧ RecordingGrowth r t := by
  induction xs generalizing s ys k with
  | nil => cases hx
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,u,first,g,rest⟩ := grow_bind (ports x) run
    obtain ⟨zs,v,tail,done⟩ := Front.build_bind rest
    cases done
    cases k with
    | zero =>
      have suffix : RecordingGrowth u t :=
        (show KeepsPorts _ from keepPorts_list (m := Build) xs (f := f) ports).eq tail
      exact ⟨s,u,growthInvariant.refl _,first,suffix⟩
    | succ k =>
      obtain ⟨l,r,gl,step,gr⟩ := ih tail k (by simpa using hx) (by simpa using hy)
      exact ⟨l,r,growth g gl,step,gr⟩

private theorem input_slot {p : Plan} {row : List Word} {b : Block} {i : Nat} {s t : Builder}
    {v : Vector Word 17} (run : ((Vector.finRange 17).mapM (inputAt p row b i)).run s = some (v,t))
    (j : Fin 17) :
    ∃ l r, RecordingGrowth s l ∧ (inputAt p row b i j).run l = some (v[j],r) ∧ RecordingGrowth r t := by
  simpa using mapM_slot (inputAt_ports p row b i) (vectorMapM_run _ run) j.val (by simp) (by simp)

/-- A raw dependency is closed under going backwards along the recording's gate paths. -/

private theorem dependency_of_reaches {s t : Builder} {P : Word → Prop} {j : Word}
    (g : RecordingGrowth s t) (r : Reaches s P j) (endpoints : ∀ i, P i → RawDependency t i) :
    RawDependency t j := by
  induction r with
  | here h => exact endpoints _ h
  | gate hg _ slot ih => exact .gate (g.gates _ hg) ih slot

/-- Apply the bound at the *reader's* output. This needs no bound on the selector or raw input. -/

private theorem reader_covered {s t u : Builder} {P : Word → Prop} {j : Word} (ht : ForestReady u)
    (g : RecordingGrowth t u) (r : ReadBetween s t P j) (endpoints : ∀ i, P i → RawDependency u i) :
    ReadBetween s u (CoveredClass u) j := by
  obtain ⟨gate,hg,read,low,high,path⟩ := r
  have dep := dependency_of_reaches g path endpoints
  have bound := high.trans_le g.size
  exact ⟨gate,g.gates _ hg,read,low,bound,toClass ht dep bound⟩

private theorem input_raw {p : Plan} {row : List Word} {b : Block} {i : Nat} {j : Fin 17}
    {s t : Builder} {x : Word} (h : 17*i+j.val < p.o.high)
    (run : (inputAt p row b i j).run s = some (x,t)) :
    Reaches t (· = x) (row.getD (17*i+j.val) 0) := by
  simp only [inputAt, Nat.not_le.mpr h, ↓reduceIte] at run
  split at run
  · cases run; exact .here rfl
  · exact (laneGate_read run).reaches

/-- Dependencies of the actual positions in block i, plus all requested selector readers assigned to it. -/
structure BlockDeps (s t : Builder) (o : OneHot) (row : List Word) (i : Nat) : Prop where
  raw : ∀ j : Fin 17, 17*i+j.val < o.high → RawDependency t (row.getD (17*i+j.val) 0)
  reads : ∀ l, o.low < l → l ≤ o.high → ∀ j : Fin 17, 17*i+j.val = atPos o l →
    ∀ c ∈ (flag o l).cells, ∀ x ∈ c.toList, ReadBetween s t (CoveredClass t) x

theorem BlockDeps.move {s t s' t' : Builder} {o : OneHot} {row : List Word} {i : Nat}
    (h : BlockDeps s t o row i) (ht : ForestReady t) (before : s'.values.size ≤ s.values.size)
    (after : RecordingGrowth t t') : BlockDeps s' t' o row i :=
  ⟨fun j hj => after.dependency (h.raw j hj), fun l lo hi j pos c hc x hx =>
    ((h.reads l lo hi j pos c hc x hx).move after fun _ cov => .here (cov.grow ht after)).before before⟩

theorem block_dependencies {p : Plan} {row : List Word} {b : Block} {i : Nat} {s t u z : Builder}
    {a v : Vector Word 17} {prev : Option Lanes} {out : Lanes} (hs : ForestReady s)
    (old : ∀ l, prev = some l → ∀ j ∈ l.toList, CoveredWord s j)
    (inputs : ((Vector.finRange 17).mapM (inputAt p row b i)).run s = some (a,t))
    (fix : (fixEnd p b i a).run t = some (v,u)) (perm : (Merkle.absorbBlock prev v).run u = some (out,z)) :
    BlockDeps s z p.o row i ∧ ∀ j ∈ out.toList, CoveredWord z j := by
  have st : RecordingGrowth s t := (show KeepsPorts _ from inputs_ports _ _ _ _).eq inputs
  have tu : RecordingGrowth t u := (show KeepsPorts _ from fixEnd_ports _ _ _ _).eq fix
  have uz : RecordingGrowth u z := (show KeepsPorts _ from absorbBlock_ports _ _).eq perm
  have su := growth st tu
  have hu := su.forest hs
  obtain ⟨dep,covered⟩ := absorb_dep hu (fun l h j hj => su.covered (old l h j hj)) perm
  have endpoints (j : Fin 17) : RawDependency z a[j] :=
    dependency_of_reaches uz (end_reader fix j).2 fun _ e => e.symm ▸ dep j
  refine ⟨⟨?_,?_⟩,covered⟩
  · intro j hj
    obtain ⟨l,r,_,run,rt⟩ := input_slot inputs j
    exact dependency_of_reaches (growth rt (growth tu uz)) (input_raw hj run) fun _ e => e.symm ▸ endpoints j
  · intro width lo hi j pos c hc x hx
    obtain ⟨l,r,sl,run,rt⟩ := input_slot inputs j
    have rd := input_reader lo hi pos run hc x hx
    exact (reader_covered (uz.forest hu) (growth rt (growth tu uz)) rd
      (fun _ e => e.symm ▸ endpoints j)).before sl.size

/-- The entire permutation output is covered, including lanes outside the digest. -/
def StateCovered (s : Builder) (a : Acc) := ∀ l, a.1 = some l → ∀ j ∈ l.toList, CoveredWord s j

theorem round_dependencies {p : Plan} {row : List Word} {x : Block × Nat} {a y : Acc} {s t : Builder}
    (hs : ForestReady s) (old : StateCovered s a) (run : (round p row a x).run s = some (y,t)) :
    BlockDeps s t p.o row x.2 ∧ StateCovered t y := by
  unfold round at run
  obtain ⟨v,b,inputs,g₁,r₁⟩ := grow_bind (inputs_ports _ _ _ _) run
  obtain ⟨v',c,fix,g₂,r₂⟩ := grow_bind (fixEnd_ports _ _ _ _) r₁
  obtain ⟨l,d,perm,g₃,r₃⟩ := grow_bind (absorbBlock_ports _ _) r₂
  obtain ⟨deps,cov⟩ := block_dependencies hs old inputs fix perm
  obtain ⟨_,e,_,g₄,r₄⟩ := grow_bind (KeepsPorts.mul _ _) r₃
  obtain ⟨_,f,_,g₅,r₅⟩ := grow_bind (KeepsPorts.add _ _) r₄
  obtain ⟨_,g,_,g₆,r₆⟩ := grow_bind (KeepsPorts.mul _ _) r₅
  obtain ⟨_,_,_,g₇,done⟩ := grow_bind (KeepsPorts.add _ _) r₆
  cases done
  have hd := (growth g₁ (growth g₂ g₃)).forest hs
  have rest := growth g₄ (growth g₅ (growth g₆ g₇))
  refine ⟨deps.move hd le_rfl rest, ?_⟩
  rintro _ ⟨⟩ j hj
  exact rest.covered (cov j hj)

/-- Move past the rest of the recording for the head block, and extend the window
backwards across the head for readers found in the tail. -/
theorem rounds_dependencies {p : Plan} {row : List Word} {a y : Acc} {s t : Builder}
    (xs : List (Block × Nat)) (hs : ForestReady s) (old : StateCovered s a)
    (run : (xs.foldlM (round p row) a).run s = some (y,t)) :
    ∀ x ∈ xs, BlockDeps s t p.o row x.2 := by
  induction xs generalizing a s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,q,step,g,tail⟩ := grow_bind (round_ports _ _ _ _) run
    have rest : RecordingGrowth q t := (show KeepsPorts _ from rounds_ports _ _ _ _).eq tail
    obtain ⟨head,prev⟩ := round_dependencies hs old step
    have hq := g.forest hs
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact head.move hq le_rfl rest
    · exact (ih hq prev tail _ mem).move (rest.forest hq) g.size (growthInvariant.refl _)

theorem hash_blocks {s t : Builder} {p : Plan} {row : List Word} {d : Digest} (hs : ForestReady s)
    (run : (hashSelected p row).run s = some (d,t)) (i : Nat) (hi : i < p.blocks.length) :
    BlockDeps s t p.o row i := by
  unfold hashSelected at run
  obtain ⟨a,u,loop,g,finish⟩ := grow_bind (rounds_ports _ _ _ _) run
  have initial : StateCovered s start := fun _ h => nomatch h
  have mem : (p.blocks[i],i) ∈ p.blocks.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have dep := rounds_dependencies _ hs initial loop _ mem
  exact dep.move (g.forest hs) le_rfl ((show KeepsPorts _ from digest_ports _).eq finish)

private theorem flag_of_mem {o : OneHot} {x : Val} (hx : x ∈ o.entries.drop 1) :
    ∃ l, o.low < l ∧ l ≤ o.high ∧ flag o l = x := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_drop] at hk
  refine ⟨o.low + (1+k), by omega, by unfold OneHot.high; omega, ?_⟩
  rw [flag, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by omega),
    List.getElem_drop]

private theorem lane_position (k : Nat) : 17*(k/17) + k%17 = k := by omega

/-- No hint validity, buildPlan allocation or bound on a raw word is needed for the gate paths. -/
theorem selected_dependencies_of_shape {s t : Builder} {p : Plan} {o : OneHot}
    {row : List Word} {d : Digest} (hs : ForestReady s) (hp : PlanShape o p)
    (len : row.length = o.high) (run : (hashSelected p row).run s = some (d,t)) :
    (∀ j ∈ row, RawDependency t j) ∧
    ∀ x ∈ o.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, ReadBetween s t (CoveredClass t) i := by
  obtain ⟨rfl,count⟩ := hp
  have atWord (k : Nat) (hk : k < p.o.high) : BlockDeps s t p.o row (k/17) :=
    hash_blocks hs run _ (by omega)
  constructor
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
    have h := (atWord k (by omega)).raw ⟨k%17, by omega⟩ (by dsimp; omega)
    simpa only [lane_position, List.getD_eq_getElem _ _ hk] using h
  · intro x hx
    obtain ⟨l,lo,hi,rfl⟩ := flag_of_mem hx
    have pos : atPos p.o l < p.o.high := by unfold atPos; split <;> omega
    exact (atWord _ pos).reads l lo hi ⟨atPos p.o l % 17, by omega⟩ (lane_position _)

theorem selected_dependencies : SelectedDependencies := by
  intro s t p o row d hs hp len _ run
  exact selected_dependencies_of_shape hs ⟨hp.1,hp.2.1⟩ len run

def Schedule (o : OneHot) : Option Plan → Prop
  | none => o.low = o.high
  | some p => PlanShape o p

theorem prepare_shape (o : OneHot) : BuildReturns (prepare o) (Schedule o) := by
  unfold prepare
  split
  · exact BuildReturns.pure ‹o.low = o.high›
  · exact (plan_shape o).bind fun p hp => BuildReturns.pure hp

theorem leaf_reads {s t : Builder} {o : OneHot} {q : Option Plan} {row : List Word} {d : Digest}
    (hs : ForestReady s) (shape : Schedule o q) (len : row.length = o.high)
    (run : (hashPrefix q row).run s = some (d,t)) :
    ∀ x ∈ o.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, ReadBetween s t (CoveredClass t) i := by
  cases q with
  | none =>
    intro x hx
    obtain ⟨l,lo,hi,_⟩ := flag_of_mem hx
    exact False.elim (lo.not_ge (hi.trans (show o.low = o.high from shape).symm.le))
  | some p => exact (selected_dependencies_of_shape hs shape len run).2

/-- Raw words use the ordinary hash dependency theorem at fixed widths. -/
theorem hashPrefix_dependencies {s t : Builder} {o : OneHot} {q : Option Plan}
    (row : List Word) {d : Digest} (hs : ForestReady s) (shape : Schedule o q) (len : row.length = o.high)
    (run : (hashPrefix q row).run s = some (d,t)) : ∀ j ∈ row, RawDependency t j := by
  cases q with
  | none => exact VerifierCircuit.Proof.merkle_hash_dependencies row hs run
  | some p => exact (selected_dependencies_of_shape hs shape len run).1

/-- A one-row call, including preparation. Within an opening the same preparation is shared. -/
def prefixHash (o : OneHot) (row : List Word) : Build Digest := do
  let q ← prepare o
  hashPrefix q row

/-- For one row the dependency interface needs only the length and a successful run. -/
theorem prefixHash_dependencies {s t : Builder} {o : OneHot} {row : List Word} {d : Digest}
    (hs : ForestReady s) (len : row.length = o.high) (run : (prefixHash o row).run s = some (d,t)) :
    (∀ j ∈ row, RawDependency t j) ∧
    ∀ x ∈ o.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList, ReadBetween s t (CoveredClass t) i := by
  obtain ⟨q,b,prep,g,hash⟩ := grow_bind (prepare_ports _) run
  have shape := (prepare_shape _).run prep
  have hb := g.forest hs
  exact ⟨hashPrefix_dependencies row hb shape len hash,
    fun x hx c hc i hi => (leaf_reads hb shape len hash x hx c hc i hi).before g.size⟩

theorem plan_quiet (o : OneHot) : Quietly (buildPlan o) := by
  unfold buildPlan planBlock
  repeat quiet_step

theorem inputAt_quiet (p : Plan) (row : List Word) (b : Block) (i : Nat) (j : Fin 17) :
    Quietly (inputAt p row b i j) := by
  unfold inputAt laneGate
  repeat quiet_step

theorem fixEnd_quiet (p : Plan) (b : Block) (i : Nat) (v : Vector Word 17) :
    Quietly (fixEnd p b i v) := by
  unfold fixEnd laneGate
  repeat quiet_step

theorem absorb_quiet (s : Option Lanes) (v : Vector Word 17) : Quietly (Merkle.absorbBlock s v) := by
  cases s <;> unfold Merkle.absorbBlock Merkle.mix <;> repeat quiet_step

theorem round_quiet (p : Plan) (row : List Word) (a : Acc) (x : Block × Nat) :
    Quietly (round p row a x) := by
  unfold round
  refine Quietly.bind (Quietly.vector _ fun _ => inputAt_quiet _ _ _ _ _) fun _ =>
    Quietly.bind (fixEnd_quiet _ _ _ _) fun _ => Quietly.bind (absorb_quiet _ _) fun _ => ?_
  repeat quiet_step

theorem selected_quiet (p : Plan) (row : List Word) : Quietly (hashSelected p row) :=
  Quietly.bind (Quietly.fold _ _ (fun _ _ => round_quiet _ _ _ _))
    fun _ => by unfold Spec.VerifierCircuit.Merkle.digest; repeat quiet_step

theorem prepare_quiet (o : OneHot) : Quietly (prepare o) := by
  unfold prepare
  split
  · exact Quietly.pure _
  · exact Quietly.bind (plan_quiet _) fun _ => Quietly.pure _

theorem hashPrefix_quiet (q : Option Plan) (row : List Word) : Quietly (hashPrefix q row) := by
  cases q with
  | none => exact Pins.Merkle.hash_quiet _
  | some p => exact selected_quiet p row

end VerifierCircuit.Proof.LeafSelected
