module

public import VerifierCircuit.Proof.FinishShuffle
public import Spec.VerifierCircuit.Shape
import Std.Data.TreeMap.Lemmas
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishCells

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Only the hints of unpinned cells may differ between the two builders. -/
structure SameTopology (s t : Builder) : Prop where
  circuit : s.circuit = t.circuit
  parent : s.parent = t.parent
  constants : s.constants = t.constants
  size : s.values.size = t.values.size
  pinned : ∀ (v : UInt64) (i : Word), s.constants[v]? = some i → i < s.values.size ∧ s.values[i]! = t.values[i]!

theorem SameTopology.initial : SameTopology ({} : Builder) {} :=
  ⟨rfl,rfl,rfl,rfl,fun v i p => ⟨(initial_allocated.pin v i p).1,rfl⟩⟩

theorem SameTopology.symm {s t : Builder} (h : SameTopology s t) : SameTopology t s :=
  ⟨h.circuit.symm,h.parent.symm,h.constants.symm,h.size.symm,fun v i p =>
    let hv := h.pinned v i (h.constants ▸ p)
    ⟨h.size ▸ hv.1,hv.2.symm⟩⟩

theorem SameTopology.finished {s t : Builder} (h : SameTopology s t) :
    s.finishWithWires.circuit = t.finishWithWires.circuit ∧ s.finishWithWires.wires = t.finishWithWires.wires :=
  finish_topology h.circuit h.parent h.constants h.size

/-- A run can be repeated with different hints while fixing the circuit, copies, pins and result relation. -/
structure Mirrors {α β : Type} (f : Build α) (g : Build β) (R : α → β → Prop) : Prop where
  run : ∀ {s t a u}, SameTopology s t → f.run s = some (a,u) →
    ∃ b v, g.run t = some (b,v) ∧ SameTopology u v ∧ R a b

theorem Mirrors.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (r : R a b) :
    Mirrors (pure a) (pure b) R := ⟨fun top he => by cases he; exact ⟨_,_,rfl,top,r⟩⟩

theorem Mirrors.bind {α β γ δ : Type} {f : Build α} {g : Build β} {k : α → Build γ} {l : β → Build δ}
    {R : α → β → Prop} {S : γ → δ → Prop} (fg : Mirrors f g R) (kl : ∀ a b, R a b → Mirrors (k a) (l b) S) :
    Mirrors (f >>= k) (g >>= l) S := by
  constructor; intro s t a u h he
  cases e : f.run s with
  | none => simp [e] at he
  | some z =>
    obtain ⟨x,b⟩ := z
    obtain ⟨y,c,r,hbc,xy⟩ := fg.run h e
    obtain ⟨o,d,rd,ht,oo⟩ := (kl x y xy).run hbc (by simpa [e] using he)
    exact ⟨o,d,by simp [r,rd],ht,oo⟩

private theorem mirror_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : Build α} {g : Build β} (fg : Mirrors f g R) {k : α → γ} {l : β → δ} (h : ∀ x y, R x y → S (k x) (l y)) :
    Mirrors (k <$> f) (l <$> g) S := by
  rw [← bind_pure_comp,← bind_pure_comp]; exact fg.bind (fun x y r => .pure (h x y r))

theorem Mirrors.list {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → Build γ} {g : β → Build δ} (step : ∀ a b, R a b → Mirrors (f a) (g b) S)
    {xs : List α} {ys : List β} (pairs : List.Forall₂ R xs ys) :
    Mirrors (xs.mapM f) (ys.mapM g) (List.Forall₂ S) := by
  induction pairs with
  | nil => exact .pure .nil
  | cons rel tail ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (step _ _ rel).bind (fun _ _ xy => ih.bind (fun _ _ r => .pure (.cons xy r)))

theorem Mirrors.vector {α β γ δ : Type} {n : Nat} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → Build γ} {g : β → Build δ} (step : ∀ a b, R a b → Mirrors (f a) (g b) S)
    {xs : Vector α n} {ys : Vector β n} (pairs : List.Forall₂ R xs.toList ys.toList) :
    Mirrors (xs.mapM f) (ys.mapM g) (fun a b => List.Forall₂ S a.toList b.toList) := by
  have eq {α β : Type} (x : Vector α n) (g : α → Build β) :
      Array.toList <$> (Vector.toArray <$> x.mapM g) = x.toList.mapM g := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  constructor; intro s t x u h run
  obtain ⟨bs,v,out,hu,rel⟩ := (Mirrors.list step pairs).run h (a :=
      x.toList) (by rw [← eq]; simp only [StateT.run_map,run]; rfl)
  rw [← eq] at out
  simp only [StateT.run_map] at out
  cases hr : (ys.mapM g).run t with
  | none => simp [hr] at out
  | some z =>
    obtain ⟨b,z⟩ := z
    simp [hr] at out
    obtain ⟨rfl,rfl⟩ := out
    exact ⟨_,_,rfl,hu,rel⟩

private theorem mirrors_get : Mirrors (get : Build Builder) get SameTopology :=
  ⟨fun top he => by cases he; exact ⟨_,_,rfl,top,top⟩⟩

theorem Mirrors.guard (p : Prop) [Decidable p] : Mirrors (guard (f := Build) p) (guard p) Eq := by
  by_cases h : p
  · simpa [h] using (Mirrors.pure (R := Eq) (rfl : () = ()))
  · constructor; intro s t a u _ run; simp [h,Option.failure_eq_none] at run

private theorem push_old {a : Array UInt64} {i : Nat} (h : i < a.size) (v : UInt64) :
    (a.push v)[i]! = a[i]! := by simp [getElem!_pos,h,Nat.lt_succ_of_lt h,Array.getElem_push_lt]

theorem free_topology (x y : UInt64) : Mirrors (Word.free x) (Word.free y) Eq := by
  constructor; intro s t i u h run
  change some _ = some _ at run
  cases run
  refine ⟨_,_,rfl,⟨h.circuit,by simp [h.parent,h.size],h.constants,by simp [h.size],?_⟩,h.size⟩
  intro k j hp
  have old := h.pinned k j hp
  exact ⟨by simpa using Nat.lt_succ_of_lt old.1,(push_old old.1 _).trans
      (old.2.trans (push_old (h.size ▸ old.1) _).symm)⟩

theorem constant_topology (x : UInt64) : Mirrors (Word.constant x) (Word.constant x) Eq := by
  constructor; intro s t i u h run
  cases ps : s.constants[x]? with
  | some j =>
    have pt : t.constants[x]? = some j := h.constants ▸ ps
    simp [Word.constant,ps] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨_,_,by simp [Word.constant,pt],h,rfl⟩
  | none =>
    have pt : t.constants[x]? = none := h.constants ▸ ps
    simp [Word.constant,ps,Word.free] at run
    obtain ⟨rfl,rfl⟩ := run
    let v : Builder := {t with values := t.values.push x,constants := t.constants.insert x t.values.size,
                               parent := t.parent.push t.values.size}
    refine ⟨t.values.size,v,by simp [v,Word.constant,pt,Word.free],⟨h.circuit,by simp [v,h.parent,h.size],
      by simp [v,h.constants,h.size],by simp [v,h.size],?_⟩,h.size⟩
    intro k j hp
    by_cases eq : x = k
    · subst k; simp at hp; subst j
      change s.values.size < (s.values.push x).size ∧ (s.values.push x)[s.values.size]! = (t.values.push
          x)[s.values.size]!
      exact ⟨by simp,(show (s.values.push x)[s.values.size]! = x by simp).trans
          (show x = (t.values.push x)[s.values.size]! by rw [h.size]; simp)⟩
    · have old := h.pinned k j (by simpa [Std.TreeMap.getElem?_insert,eq] using hp)
      exact ⟨by simpa using Nat.lt_succ_of_lt old.1,(push_old old.1 _).trans
          (old.2.trans (push_old (h.size ▸ old.1) _).symm)⟩

private theorem many_eq {α : Type} {n : Nat} {f : α → Build Word}
    (step : ∀ a b, Mirrors (f a) (f b) Eq) (x y : Vector α n) : Mirrors (x.mapM f) (y.mapM f) Eq := by
  have rel : List.Forall₂ (fun _ _ => True) x.toList y.toList := by
    apply List.forall₂_iff_get.mpr
    exact ⟨by simp,by simp⟩
  have both := Mirrors.vector (fun a b _ => step a b) rel
  exact ⟨fun h run => by
    obtain ⟨a,b,e,s,eq⟩ := both.run h run
    exact ⟨a,b,e,s,Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using eq)⟩⟩

theorem const_vec {n : Nat} (xs : Vector UInt64 n) : Mirrors (xs.mapM Word.constant)
    (xs.mapM Word.constant) Eq := by
  have h := Mirrors.vector (R := Eq) (S := Eq) (f := Word.constant) (g := Word.constant) (fun x y eq =>
      by subst y; exact constant_topology x)
    (xs := xs) (ys := xs) (by rw [List.forall₂_eq_eq_eq])
  exact ⟨fun top run => by
    obtain ⟨a,b,e,s,eq⟩ := h.run top run
    exact ⟨a,b,e,s,Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using eq)⟩⟩

private theorem mirror_edit (update : Circuit → Circuit) :
    Mirrors (modify fun b : Builder => {b with circuit := update b.circuit})
      (modify fun b : Builder => {b with circuit := update b.circuit}) Eq :=
  ⟨fun h he => by cases he; exact ⟨_,_,rfl,{h with circuit := congrArg update h.circuit},rfl⟩⟩

theorem gate_topology (a b c : Ext) : Mirrors (gate a b c) (gate a b c) Eq := by
  unfold gate
  apply mirrors_get.bind
  intro s t _
  let record (d : Ext) : Build Ext := do
    modify fun s : Builder => {s with circuit.gates := s.circuit.gates.push ⟨a,b,c,d⟩}
    pure d
  have emit (d : Ext) : Mirrors (record d) (record d) Eq :=
    (mirror_edit (fun q => {q with gates := q.gates.push ⟨a,b,c,d⟩})).bind (fun _ _ _ => Mirrors.pure (rfl : d=d))
  split
  · apply (free_topology _ _).bind
    rintro i _ rfl
    exact emit #v[i,0,0]
  · apply (many_eq free_topology _ _).bind
    rintro d _ rfl
    exact emit d


theorem Mirrors.bindEq {α β : Type} {f g : Build α} {k l : α → Build β} (fg : Mirrors f g Eq)
    (kl : ∀ x, Mirrors (k x) (l x) Eq) : Mirrors (f >>= k) (g >>= l) Eq :=
  fg.bind (fun a b e => by subst b; exact kl a)

theorem Mirrors.mapEq {α β : Type} (k : α → β) {f g : Build α} (fg : Mirrors f g Eq) :
    Mirrors (k <$> f) (k <$> g) Eq := mirror_map fg (fun _ _ => congrArg k)

theorem Mirrors.mapListEq {α β : Type} {f : α → Build β} (xs : List α) (step : ∀ x, Mirrors (f x) (f x) Eq) :
    Mirrors (xs.mapM f) (xs.mapM f) Eq := by
  induction xs with
  | nil => exact .pure rfl
  | cons x xs ih => rw [List.mapM_cons]; exact Mirrors.bindEq (step x) (fun _ => Mirrors.bindEq ih (fun _ => .pure rfl))

theorem Mirrors.forInEq {α β : Type} (xs : List α) (a : β) {f : α → β → Build (ForInStep β)}
    (h : ∀ x b, Mirrors (f x b) (f x b) Eq) : Mirrors (forIn xs a f) (forIn xs a f) Eq := by
  induction xs generalizing a with
  | nil => exact .pure rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact Mirrors.bindEq (h x a) (fun step => by cases step <;> first | exact .pure rfl | apply ih)

private theorem any_value (a : Val) : Mirrors a.value a.value (fun _ _ => True) :=
  ⟨fun h run => by cases run; exact ⟨_,_,rfl,h,trivial⟩⟩

theorem val_free_topology (x y : E) : Mirrors (Val.free x) (Val.free y) Eq :=
  Mirrors.mapEq _ (many_eq free_topology (words x) (words y))

theorem join_topology (i j : Word) : Mirrors (join i j) (join i j) Eq := by
  constructor; intro s t a b h run
  cases run
  exact ⟨_,_,rfl,{h with parent := by simp [h.parent]},rfl⟩

theorem limbs_topology (a : Val) : Mirrors a.limbs a.limbs Eq := by
  unfold Val.limbs
  split
  · exact const_vec _
  · split
    · exact .pure rfl
    · exact Mirrors.bindEq (const_vec _) (fun _ => gate_topology _ _ _)

theorem add_topology (a b : Val) : Mirrors (a.add b) (a.add b) Eq := by
  unfold Val.add
  repeat first | apply gate_topology | exact .pure rfl | apply Mirrors.mapEq | apply Mirrors.bindEq | intro x | split

private theorem scale_topology (x : Ext) (k l : E) : Mirrors (Val.scale x k l) (Val.scale x k l) Eq := by
  unfold Val.scale
  repeat first | apply gate_topology | apply limbs_topology | exact .pure rfl | apply Mirrors.bindEq | intro x | split

theorem mul_topology (a b : Val) : Mirrors (a.mul b) (a.mul b) Eq := by
  unfold Val.mul
  repeat first | apply scale_topology | apply gate_topology | apply limbs_topology | exact .pure rfl
               | apply Mirrors.bindEq | intro x | split

theorem assertEq_topology (a b : Val) : Mirrors (a.assertEq b) (a.assertEq b) Eq := by
  unfold Val.assertEq
  repeat first | apply Mirrors.guard | apply limbs_topology | exact .pure rfl | apply join_topology
               | apply Mirrors.forInEq |
    apply Mirrors.bindEq | intro x | split

theorem assertNonzero_topology (a : Val) : Mirrors a.assertNonzero a.assertNonzero Eq := by
  apply (any_value a).bind
  intro x y _
  exact Mirrors.bindEq (val_free_topology _ _) (fun _ => Mirrors.bindEq (mul_topology _ _)
      (fun _ => assertEq_topology _ _))

theorem booleans_topology (a b : List Bool) (len : a.length = b.length) :
    Mirrors (booleans a) (booleans b) Eq := by
  let free (b : Bool) := Word.free (if b then 1 else 0)
  have rel : List.Forall₂ (fun _ _ => True) a b := List.forall₂_iff_get.mpr ⟨len,by simp⟩
  have eq := Mirrors.list (f := free) (g := free) (S := Eq) (fun _ _ _ => free_topology _ _) rel
  unfold booleans
  apply eq.bind
  intro x y he
  rw [List.forall₂_eq_eq_eq] at he
  subst y
  repeat first | apply mul_topology | apply add_topology | apply assertEq_topology | exact .pure rfl |
    apply Mirrors.forInEq | apply Mirrors.bindEq | intro x

theorem pack_topology (xs : List Val) (start : Nat) : Mirrors (pack xs start) (pack xs start) Eq := by
  unfold pack
  repeat first | apply Mirrors.guard | apply limbs_topology | apply mul_topology | apply add_topology
               | exact .pure rfl |
    apply Mirrors.mapListEq | apply Mirrors.forInEq | apply Mirrors.bindEq | intro x

theorem bits_topology (i : Word) (start : Nat) : Mirrors (bits i start) (bits i start) Eq := by
  have read : Mirrors (Word.value i) (Word.value i) (fun _ _ => True) := by
    constructor; intro s t x u top run
    cases p : s.values[i]? with
    | none => simp [Word.value,p] at run
    | some v =>
      have bound : i < s.values.size := by by_contra hi; simp [getElem?_neg,hi] at p
      have right : i < t.values.size := top.size ▸ bound
      simp [Word.value,p] at run; obtain ⟨rfl,rfl⟩ := run
      exact ⟨t.values[i],t,by simp [Word.value,right],top,trivial⟩
  apply read.bind
  intro a b _
  apply Mirrors.bindEq (booleans_topology _ _ (by simp))
  intro xs
  exact Mirrors.bindEq (pack_topology _ _) (fun _ => Mirrors.bindEq (assertEq_topology _ _) (fun _ => .pure rfl))

private theorem pin_test {s t : Builder} (h : SameTopology s t) (i : Word)
    (hs : s.constants[hints s i]? == some i) :
    hints s i = hints t i ∧ (t.constants[hints t i]? == some i) := by
  have p := beq_iff_eq.mp hs
  have same : hints s i = hints t i := (h.pinned _ _ p).2
  exact ⟨same,by rw [← h.constants,← same]; exact hs⟩

theorem keccak_topology (input : Lanes) : Mirrors (keccak_f input) (keccak_f input) Eq := by
  unfold keccak_f
  apply mirrors_get.bind
  intro s t h
  let fixed (b : Builder) := input.toList.all (fun i => b.constants[hints b i]? == some i)
  have all {a b : Builder} (hab : SameTopology a b) (ha : fixed a = true) :
      fixed b = true ∧ input.map (hints a) = input.map (hints b) := by
    have read (i : Word) (hi : i ∈ input.toList) := pin_test hab i (List.all_eq_true.mp ha _ hi)
    refine ⟨List.all_eq_true.mpr (fun i hi => (read i hi).2),?_⟩
    apply Vector.toList_inj.mp
    simp only [Vector.toList_map]
    exact List.map_congr_left fun i hi => (read i hi).1
  by_cases pin : fixed s = true
  · obtain ⟨pt,words⟩ := all h pin
    change Mirrors (if fixed s then _ else _) (if fixed t then _ else _) Eq
    rw [ite_eq_left pin,ite_eq_left pt]
    change Mirrors ((LeanVM.Semantics.keccakF1600 (input.map (hints s))).mapM Word.constant)
      ((LeanVM.Semantics.keccakF1600 (input.map (hints t))).mapM Word.constant) Eq
    rw [words]
    exact const_vec _
  · have pt : fixed t ≠ true := fun e => pin (all h.symm e).1
    change Mirrors (if fixed s then _ else _) (if fixed t then _ else _) Eq
    rw [ite_eq_right pin,ite_eq_right pt]
    apply Mirrors.bindEq (many_eq free_topology _ _)
    intro out
    exact Mirrors.bindEq (mirror_edit (fun c => {c with permutations := c.permutations.push ⟨input,out⟩})) (fun _ =>
        .pure rfl)

theorem expose_topology (i : Word) : Mirrors (Word.expose i) (Word.expose i) Eq :=
  mirror_edit (fun c => {c with ports := c.ports.push i})

theorem publicWords_topology (left right : Vector UInt8 32) : Mirrors (publicWords left) (publicWords right) Eq := by
  let ks := Vector.finRange 4
  let lane (bytes : Vector UInt8 32) (k : Fin 4) : Build Word := do
    let word ← Word.free (LeanVM.Protocol.KeccakHash.littleEndianLane ((bytes.toList.drop (8*k.val)).take 8).reverse 0)
    Word.expose word
    let bs ← bits word 0
    let rev := (List.range 64).map fun j => bs[8*(7-j/8)+j%8]!
    pure (← (← pack rev 0).limbs)[0]
  have step (k : Fin 4) : Mirrors (lane left k) (lane right k) Eq := by
    unfold lane
    repeat first | apply free_topology | apply expose_topology | apply bits_topology | apply pack_topology |
      apply limbs_topology | exact .pure rfl | apply Mirrors.bindEq | intro x
  have hx := Mirrors.vector (R := Eq) (S := Eq) (f := lane left) (g := lane right)
    (fun k j e => by subst j; exact step k) (xs := ks) (ys := ks) (by rw [List.forall₂_eq_eq_eq])
  exact ⟨fun top run => by
    obtain ⟨a,b,e,t,r⟩ := hx.run top run
    exact ⟨a,b,e,t,Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using r)⟩⟩

theorem sponge_new_topology (iv : LeanVM.Protocol.Digest256) (input : Digest) :
    Mirrors (Sponge.new iv input) (Sponge.new iv input) Eq :=
  Mirrors.bindEq (const_vec _) (fun _ => Mirrors.bindEq (keccak_topology _) (fun _ => .pure rfl))

/-- The two proof cursors may carry different data. The symbolic sponge and front wires coincide. -/
def SameTranscript (a b : Transcript) := a.sponge = b.sponge ∧ a.front = b.front


private theorem record_shuffle_topology (xs ys : List (Val × Val)) : Mirrors (recordShuffle xs ys)
    (recordShuffle xs ys) Eq := by
  let ext := fun p : Val × Val => do pure (← p.1.limbs,← p.2.limbs)
  have step (p : Val × Val) : Mirrors (ext p) (ext p) Eq :=
    Mirrors.bindEq (limbs_topology _) (fun _ => Mirrors.bindEq (limbs_topology _) (fun _ => .pure rfl))
  apply Mirrors.bindEq (Mirrors.mapListEq xs step)
  intro a
  apply Mirrors.bindEq (Mirrors.mapListEq ys step)
  intro b
  exact mirror_edit (fun c => {c with shuffles := c.shuffles.push ⟨a,b⟩})

theorem shuffle_topology (xs : List (Val × Val)) (d e : List Nat) : Mirrors (shuffle xs d) (shuffle xs e) Eq := by
  apply mirrors_get.bind
  intro s t _
  let l := shuffleHints xs d (hints s)
  let r := shuffleHints xs e (hints t)
  have each (a b : E × E) : Mirrors (freeRecord a) (freeRecord b) Eq :=
    Mirrors.bindEq (val_free_topology _ _) (fun _ => Mirrors.bindEq (val_free_topology _ _) (fun _ => .pure rfl))
  have rel : List.Forall₂ (fun _ _ => True) l r := List.forall₂_iff_get.mpr ⟨(shuffleHints_length ..).trans
    (shuffleHints_length ..).symm,by simp⟩
  apply (Mirrors.list (fun a b _ => each a b) rel).bind
  intro u v eq
  rw [List.forall₂_eq_eq_eq] at eq
  subst v
  exact Mirrors.bindEq (record_shuffle_topology xs u) (fun _ => .pure rfl)

end VerifierCircuit.Proof
