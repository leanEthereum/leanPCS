module

public import VerifierCircuit.Proof.FinishBits
import LeanPcs.Field
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def weight (n : Nat) : K := K.ofBits (2 ^ n)
def scalar (n : Nat) := Val.constant (ofK (weight n))
def low (v : Val) : Build Word := do pure (← v.limbs)[0]

def triple (l : List Word) := Val.fromLimbs #v[l.getD 0 0,l.getD 1 0,l.getD 2 0]
def three (l : List K) := E.ofLimbs (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)

def accumulate (start : Nat) (acc : Val) (group : List Val × Nat) : Build Val := do
  let ws ← group.1.mapM low
  acc.add (← (triple ws).mul (scalar (start + 3*group.2)))

def unpack (acc : Val) : Build Val := do
  let ws ← acc.limbs
  let lo ← (Val.ofWord ws[0]).add (← (Val.ofWord ws[1]).mul (scalar 1))
  lo.add (← (Val.ofWord ws[2]).mul (scalar 2))

private def collapse (x : E) : K := x.c0 + x.c1 * weight 1 + x.c2 * weight 2

theorem pack_form (vs : List Val) (n : Nat) (bound : n + vs.length ≤ 64) :
    pack vs n = ((groupsOfThree vs).zipIdx.foldlM (accumulate n) (.constant 0) >>= unpack) := by
  simp only [pack,guard,ite_eq_left bound,pure_bind]
  congr 1
  have loop := List.forIn_yield_eq_foldlM (m := Build) (l := (groupsOfThree vs).zipIdx)
    (fun pair acc => accumulate n acc pair) (fun _ _ x => x) (Val.constant 0)
  simp only [id_map'] at loop
  rw [← loop]
  congr 1
  funext ⟨group,t⟩ acc
  simp only [accumulate, triple,scalar,weight,← bind_pure_comp,bind_assoc]
  rfl

private theorem low_reads (w : Word → UInt64) (base : Base w) (v : Val) :
    Reads w (low v) (fun i => K.ofLane (w i) = (eval w v).c0) := by
  apply (limbs_reads w base.fields.1 v).bind (fun d => Reads.pure w d[0] (P := (· = d[0])) rfl)
  rintro d _ h rfl
  exact congrArg E.c0 h

private theorem triple_eq (w : Word → UInt64) (base : Base w) (l : List Word) :
    eval w (triple l) = three (l.map (fun i => K.ofLane (w i))) := by
  have z : (⟨w 0⟩ : K) = 0 := by rw [base.1]; rfl
  simp [eval,triple,Val.fromLimbs,readExt,three,← z,List.getD_eq_getElem?_getD]

private theorem accumulate_reads (w : Word → UInt64) (base : Base w) (n : Nat) (acc : Val) (pair : List Val × Nat) :
    Reads w (accumulate n acc pair) (fun v => eval w v = eval w acc +
      three (pair.1.map (fun x => (eval w x).c0)) * ofK (weight (n + 3*pair.2))) := by
  apply (Reads.mapList (fun v => (eval w v).c0) (fun i => K.ofLane (w i)) (low_reads w base) pair.1).bind
    (Q := fun ws v => eval w v = eval w acc + eval w (triple ws) * ofK (weight (n + 3*pair.2)))
  · intro ws
    apply (mul_reads w base.fields.1 base.fields.2 _ _).bind
      (fun out => (Emits.reads (add_emits w base.fields.1 acc out)))
    intro x v he eq
    rw [he] at eq
    simpa [scalar,eval,Val.constant] using eq
  · intro ws v he eq
    simpa only [triple_eq w base,he] using eq

private theorem unpack_reads (w : Word → UInt64) (base : Base w) (acc : Val) :
    Reads w (unpack acc) (fun v => eval w v = ofK (collapse (eval w acc))) := by
  have word (i : Word) : eval w (.ofWord i) = ofK ⟨w i⟩ := by
    simp [eval,Val.ofWord,Val.fromLimbs,readExt,ofK,base.1]; rfl
  have sc (n : Nat) : eval w (scalar n) = ofK (weight n) := by simp [scalar,Val.constant,eval]
  apply (limbs_reads w base.fields.1 acc).bind (Q := fun ws v => eval w v = ofK (collapse (readExt w ws)))
  · intro d
    apply (mul_reads w base.fields.1 base.fields.2 (.ofWord d[1]) (scalar 1)).bind
      (Q := fun a v => eval w v = eval w (.ofWord d[0]) + eval w a + eval w (.ofWord d[2]) * eval w (scalar 2))
    · intro a
      apply (Emits.reads (add_emits w base.fields.1 (.ofWord d[0]) a)).bind
        (Q := fun lo v => eval w v = eval w lo + eval w (.ofWord d[2]) * eval w (scalar 2))
      · intro lo
        apply (mul_reads w base.fields.1 base.fields.2 (.ofWord d[2]) (scalar 2)).bind
          (fun h => (Emits.reads (add_emits w base.fields.1 lo h)))
        intro m v hm hv; rw [hv,hm]
      · intro lo v h hv; rw [hv,h]
    · intro a v h hv
      rw [hv,h,word,word,word,sc,sc,← LeanVM.Parameters.ofK_mul,← LeanVM.Parameters.ofK_mul,
        ← LeanVM.Parameters.ofK_add,← LeanVM.Parameters.ofK_add]
      rfl
  · intro d v h hv; rw [hv,h]

private def term (w : Word → UInt64) (n : Nat) (p : List Val × Nat) :=
  three (p.1.map (fun x => (eval w x).c0)) * ofK (weight (n + 3*p.2))

private theorem fold_reads (w : Word → UInt64) (base : Base w) (n : Nat) (xs : List (List Val × Nat)) (acc : Val) :
    Reads w (xs.foldlM (accumulate n) acc)
      (fun v => eval w v = eval w acc + (xs.map (term w n)).sum) := by
  induction xs generalizing acc with
  | nil => exact Reads.pure w acc (by simp)
  | cons x xs ih =>
    apply (accumulate_reads w base n acc x).bind (fun a => ih a)
    intro a v ha hv
    simpa [ha,term,add_assoc] using hv

/-- The group accumulator before the final three-to-one conversion. -/
private theorem pack_groups_reads (w : Word → UInt64) (base : Base w) (vs : List Val) (n : Nat)
    (bound : n + vs.length ≤ 64) :
    Reads w (pack vs n) (fun v => eval w v = ofK (collapse (((groupsOfThree vs).zipIdx.map (term w n)).sum))) := by
  rw [pack_form vs n bound]
  apply (fold_reads w base n _ (.constant 0)).bind (unpack_reads w base)
  intro a v ha hv
  rw [ha] at hv
  simpa [eval,Val.constant] using hv


private theorem collapse_add (x y : E) : collapse (x+y) = collapse x + collapse y := by
  simp only [collapse,E.c0_add,E.c1_add,E.c2_add]; ring

private theorem collapse_scale (x : E) (k : K) : collapse (x * ofK k) = collapse x * k := by
  simp [collapse,E.mul_def,LeanVM.Parameters.ofK_def]
  ring

private theorem collapse_sum (xs : List E) : collapse xs.sum = (xs.map collapse).sum := by
  induction xs with
  | nil => simp [collapse]
  | cons x xs ih => simp [collapse_add,ih]

private theorem advance : ∀ j < 63, weight j * weight 1 = weight (j+1) := by decide +kernel

private theorem advance2 (j : Nat) (h : j+2 < 64) : weight j * weight 2 = weight (j+2) := by
  have two : weight 2 = weight 1 * weight 1 := (advance 1 (by decide)).symm
  rw [two, ← mul_assoc,advance j (by omega),advance (j+1) (by omega)]

/-- The low limbs packed in order, starting at bit position n. -/
def packedLimbs (w : Word → UInt64) : List Val → Nat → K
  | [], _ => 0
  | v :: vs, n => (eval w v).c0 * K.ofBits (2^n) + packedLimbs w vs (n+1)

private theorem collapse_groups (w : Word → UInt64) (vs : List Val) (start t : Nat)
    (bound : start + 3*t + vs.length ≤ 64) :
    (((groupsOfThree vs).zipIdx t).map (fun p => collapse (term w start p))).sum =
      packedLimbs w vs (start + 3*t) := by
  let n := start + 3*t
  cases vs with
  | nil => simp [groupsOfThree,packedLimbs]
  | cons a xs =>
    cases xs with
    | nil =>
      change collapse (_ * ofK (weight n)) + 0 = (eval w a).c0 * weight n + 0
      rw [collapse_scale]
      simp [collapse,three]
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [List.length_cons,List.length_nil] at bound
        have step := advance n (by dsimp [n]; omega)
        change collapse (_ * ofK (weight n)) + 0 =
          (eval w a).c0 * weight n + ((eval w b).c0 * weight (n+1) + 0)
        rw [collapse_scale,← step]
        simp [collapse,three]
        ring
      | cons c xs =>
        simp only [List.length_cons] at bound
        have ha := advance n (by dsimp [n]; omega)
        have hb := advance2 n (by dsimp [n]; omega)
        have neq : start + 3*(t+1) = n+3 := by dsimp [n]; omega
        have tail := collapse_groups w xs start (t+1) (by rw [neq]; dsimp [n]; omega)
        rw [neq] at tail
        simp only [groupsOfThree,List.zipIdx_cons,List.map_cons,List.sum_cons,tail,packedLimbs]
        change collapse (_ * ofK (weight n)) + packedLimbs w xs (n+3) =
          (eval w a).c0 * weight n + ((eval w b).c0 * weight (n+1) +
            ((eval w c).c0 * weight (n+2) + packedLimbs w xs (n+3)))
        rw [collapse_scale,← ha,← hb]
        simp [collapse,three]
        ring
termination_by vs.length

theorem pack_reads (w : Word → UInt64) (base : Base w) (vs : List Val) (n : Nat) (bound : n + vs.length ≤ 64) :
    Reads w (pack vs n) (fun v => eval w v = ofK (packedLimbs w vs n)) := by
  apply (pack_groups_reads w base vs n bound).imp
  intro v h
  rw [collapse_sum,List.map_map] at h
  simpa [Function.comp_def,collapse_groups w vs n 0 (by simpa using bound)] using h


theorem wbound {s : Builder} (hs : Allocated s) (i : Word) (hi : i < s.values.size) :
    ValBound (.ofWord i) s := by
  rintro _ ⟨⟩ j hm
  have z := Nat.lt_trans Nat.zero_lt_one hs.base
  simp at hm
  rcases hm with rfl | rfl <;> assumption

private theorem low_list {s : Builder} (hs : Allocated s) (vs : List Val) (hb : ∀ a ∈ vs, ValBound a s) :
    Replay s (vs.mapM low) (fun ws t => ∀ i ∈ ws, i < t.values.size) := by
  induction vs generalizing s with
  | nil => exact Replay.pure hs (by simp)
  | cons a vs ih =>
    rw [List.mapM_cons]
    have first : Replay s (low a) (fun i t => i < t.values.size) := by
      apply (limbs_replay hs a (hb _ (by simp))).bind
      intro d t ht _ hd
      exact Replay.pure ht (hd d[0] (by simp))
    apply first.bind
    intro i t ht st hi
    apply (ih ht (fun v hm => (hb _ (List.mem_cons_of_mem _ hm)).lift st)).bind
    intro ws r hr tr hws
    exact Replay.pure hr (by simpa [List.forall_mem_cons] using And.intro (Nat.lt_of_lt_of_le hi tr.size) hws)

private theorem accumulate_replay {s : Builder} (hs : Allocated s) {acc : Val} (ha : ValBound acc s)
    (vs : List Val) (hb : ∀ v ∈ vs, ValBound v s) (n t : Nat) :
    Replay s (accumulate n acc (vs,t)) ValBound := by
  apply (low_list hs vs hb).bind
  intro ws r hr sr hws
  have k (j : Nat) : ws.getD j 0 < r.values.size := by
    by_cases h : j < ws.length
    · simpa [List.getD_eq_getElem?_getD,h] using hws ws[j] (List.getElem_mem h)
    · simpa [List.getD_eq_getElem?_getD,h] using Nat.lt_trans Nat.zero_lt_one hr.base
  have tripleBound : ValBound (triple ws) r := by
    rintro _ ⟨⟩ i h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply k
  apply (mul_replay hr _ (scalar (n+3*t)) tripleBound (by intro _ e; contradiction)).bind
  intro b u hu ru h
  exact add_replay hu acc b ((ha.lift sr).lift ru) h

private theorem unpack_replay {s : Builder} (hs : Allocated s) {acc : Val} (ha : ValBound acc s) :
    Replay s (unpack acc) ValBound := by
  apply (limbs_replay hs acc ha).bind
  intro d t ht _ hd
  have h (i : Fin 3) := wbound ht d[i] (hd _ (by simp))
  apply (mul_replay ht (.ofWord d[1]) (scalar 1) (h 1) (by intro _ e; contradiction)).bind
  intro x u hu tu hx
  apply (add_replay hu _ x ((h 0).lift tu) hx).bind
  intro lo r hr ur hlo
  apply (mul_replay hr (.ofWord d[2]) (scalar 2) (((h 2).lift tu).lift ur) (by intro _ e; contradiction)).bind
  intro y v hv rv hy
  exact add_replay hv _ y (hlo.lift rv) hy

theorem pack_replay {s : Builder} (hs : Allocated s) (vs : List Val) (n : Nat)
    (bound : n + vs.length ≤ 64) (hb : ∀ a ∈ vs, ValBound a s) : Replay s (pack vs n) ValBound := by
  have fold (xs : List (List Val × Nat)) (acc : Val) (u : Builder) (hu : Allocated u)
      (ha : ValBound acc u) (hx : ∀ p ∈ xs, ∀ a ∈ p.1, ValBound a u) :
      Replay u (xs.foldlM (accumulate n) acc) ValBound := by
    induction xs generalizing u acc with
    | nil => exact Replay.pure hu ha
    | cons x xs ih =>
      apply (accumulate_replay hu ha x.1 (hx x (by simp)) n x.2).bind
      intro b r hr ur h
      exact ih b r hr h (fun p hp a hm => (hx _ (List.mem_cons_of_mem _ hp) _ hm).lift ur)
  rw [pack_form _ _ bound]
  have all (p : List Val × Nat) (hp : p ∈ (groupsOfThree vs).zipIdx) (a : Val) (hm : a ∈ p.1) : ValBound a s := by
    apply hb
    rw [← (groupsOfThree_spec vs).1]
    exact List.mem_flatten.mpr ⟨_,List.fst_mem_of_mem_zipIdx hp,hm⟩
  exact (fold _ (.constant 0) s hs (by intro _ he; contradiction) all).bind fun _ _ ht _ h => unpack_replay ht h

end VerifierCircuit.Proof
