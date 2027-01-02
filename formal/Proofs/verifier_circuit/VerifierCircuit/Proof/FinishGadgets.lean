module

public import VerifierCircuit.Proof.FinishAlloc
import LeanPcs.Field
public import VerifierCircuit.Proof.Arithmetic

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def Bounded {n : Nat} (x : Vector Word n) (s : Builder) : Prop := ∀ i ∈ x.toList, i < s.values.size
def ValBound (a : Val) (s : Builder) : Prop := ∀ x, a.cells = some x → Bounded x s
abbrev hints (s : Builder) (i : Word) := s.values[i]!

theorem Bounded.lift {n : Nat} {x : Vector Word n} {s t : Builder} (h : Bounded x s) (g : Extends s t) :
    Bounded x t := fun i hi => Nat.lt_of_lt_of_le (h i hi) g.size

theorem ValBound.lift {a : Val} {s t : Builder} (h : ValBound a s) (g : Extends s t) :
    ValBound a t := fun x hx => (h x hx).lift g

theorem read_agrees {x : Ext} {s : Builder} {w : Word → UInt64} (ha : Agrees w s) (h : Bounded x s) :
    readExt w x = readExt (hints s) x := by
  simp only [readExt]
  rw [ha _ (h _ (by simp)), ha _ (h _ (by simp)), ha _ (h _ (by simp))]

theorem named_read {x : E} {d : Ext} {t : Builder} (h : Named (words x) d t) {w : Word → UInt64}
    (hw : Agrees w t) : readExt w d = x := by
  apply E.ext_c
  all_goals apply congrArg K.ofLane
  · simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[0]) (h.2 w hw)
  · simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[1]) (h.2 w hw)
  · simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[2]) (h.2 w hw)

theorem base_reads {s : Builder} (hs : Allocated s) {w : Word → UInt64} (hw : Agrees w s) :
    w 0 = 0 ∧ w 1 = 1 := ⟨(hw 0 (Nat.lt_trans Nat.zero_lt_one hs.base)).trans hs.zero, (hw 1 hs.base).trans hs.one⟩

theorem base_bounds {s : Builder} (hs : Allocated s) : Bounded oneExt s ∧ Bounded zeroExt s := by
  have h0 := Nat.lt_trans Nat.zero_lt_one hs.base
  have h1 := hs.base
  constructor <;> intro i hi <;> simp [oneExt,zeroExt] at hi <;> rcases hi with rfl | rfl <;> assumption

private theorem read_base (x : Ext) (s : Builder) (hs : Allocated s) (hx : inK x) :
    readExt (hints s) x = ofK ⟨hints s x[0]⟩ := by
  simp [inK] at hx
  simp [readExt, hx, hints, hs.zero, ofK]
  rfl

private def allocateGate (a b c : Ext) (out : E) : Build Ext :=
  if inK a && inK b && inK c then do pure #v[← Word.free out.c0.lane, 0, 0]
  else (words out).mapM Word.free

private theorem allocate_gate (a b c : Ext) {s : Builder} (hs : Allocated s) :
    let out := readExt (hints s) a * readExt (hints s) b + readExt (hints s) c
    Replay s (allocateGate a b c out) (Named (words out)) := by
  dsimp only
  unfold allocateGate
  split
  next h =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [Bool.and_eq_true] using h : (inK a = true ∧ inK b = true) ∧ inK c = true)
    rw [read_base _ _ hs ha, read_base _ _ hs hb, read_base _ _ hs hc,
      ← LeanVM.Parameters.ofK_mul, ← LeanVM.Parameters.ofK_add]
    apply (free_replay hs _).bind
    intro i t ht _ hi
    apply Replay.pure ht
    constructor
    · intro j hm
      have hz := Nat.lt_trans Nat.zero_lt_one ht.base
      simp at hm
      rcases hm with rfl | rfl <;> first | assumption | exact hi.1
    · intro w hw
      simp [hi.2 w hw, (base_reads ht hw).1, words, ofK]
  next => exact frees_replay _ hs

theorem gate_replay {s : Builder} (hs : Allocated s) (a b c : Ext)
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    Replay s (gate a b c) (Named (words (readExt (hints s) a * readExt (hints s) b + readExt (hints s) c))) := by
  obtain ⟨d,u,he,hu,su,hd⟩ := allocate_gate a b c hs
  let t : Builder := {u with circuit.gates := u.circuit.gates.push ⟨a,b,c,d⟩}
  have run : (gate a b c).run s = some (d,t) := by
    simp only [gate,StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hk : (inK a && inK b && inK c) = true
    · simp only [allocateGate, ite_eq_left hk] at he
      change some _ = some _ at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rw [ite_eq_left hk]
      rfl
    · simp only [allocateGate, ite_eq_right hk] at he
      simp [hk] at he ⊢
      simp [he,t]
  refine ⟨d,t,run,{hu with},{su with raw := ?_},hd⟩
  intro w hw hr
  apply (gate_emits w a b c run).mpr
  have h := su.agrees (show Agrees w u from hw)
  exact ⟨hr,by rw [read_agrees h ha,read_agrees h hb,read_agrees h hc]; exact named_read hd hw⟩

theorem limbs_replay {s : Builder} (hs : Allocated s) (v : Val) (hv : ValBound v s) :
    Replay s v.limbs Bounded := by
  obtain ⟨vc,k⟩ := v
  cases vc with
  | none => exact (constants_replay (words k) hs).imp fun _ _ _ _ h => h.1
  | some x =>
    have hx := hv x rfl
    by_cases eq : k = 0
    · simpa [Val.limbs,eq] using Replay.pure hs hx
    · simp only [Val.limbs, ite_eq_right eq]
      apply (constants_replay (words k) hs).bind
      intro d t ht st hd
      exact (gate_replay ht x oneExt d (hx.lift st) (base_bounds ht).1 hd.1).imp fun _ _ _ _ h => h.1


theorem fixed_bound (k : E) (s : Builder) : ValBound (.constant k) s := by
  intro d h; contradiction

theorem cells_bound {d : Ext} {s : Builder} (hd : Bounded d s) (k : E) :
    ValBound ⟨some d,k⟩ s := by rintro _ ⟨⟩; exact hd

theorem val_free_replay {s : Builder} (hs : Allocated s) (v : E) :
    Replay s (Val.free v) (fun x t => ValBound x t ∧ ∀ w, Agrees w t → eval w x = v) := by
  unfold Val.free
  rw [← bind_pure_comp]
  apply (frees_replay (words v) hs).bind
  intro d t ht _ hd
  exact Replay.pure ht ⟨cells_bound hd.1 _,fun w hw => by simpa [eval,Val.fromLimbs] using named_read hd hw⟩

theorem add_replay {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.add b) ValBound := by
  obtain ⟨a,k⟩ := a
  obtain ⟨b,l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs (fixed_bound _ _)
  · exact Replay.pure hs (cells_bound (hb _ rfl) _)
  · exact Replay.pure hs (cells_bound (ha _ rfl) _)
  · rename_i a b
    by_cases eq : a = b
    · subst b; simp [Val.add]; exact Replay.pure hs (fixed_bound _ _)
    · simp only [Val.add, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false]
      rw [← bind_pure_comp, bind_assoc]
      apply (gate_replay hs a oneExt b (ha _ rfl) (base_bounds hs).1 (hb _ rfl)).bind
      intro d t ht _ hd
      exact Replay.pure ht (cells_bound hd.1 _)

theorem scale_replay {s : Builder} (hs : Allocated s) {d : Ext} (hd : Bounded d s) (k l : E) :
    Replay s (Val.scale d k l) ValBound := by
  unfold Val.scale
  split
  · exact Replay.pure hs (fixed_bound _ _)
  split
  · exact Replay.pure hs (cells_bound hd _)
  apply (limbs_replay hs _ (fixed_bound l _)).bind
  intro a t ht st ha
  apply (gate_replay ht d a zeroExt (hd.lift st) ha (base_bounds ht).2).bind
  intro b u hu _ hb
  exact Replay.pure hu (cells_bound hb.1 _)

private theorem from_gate_replay {s : Builder} (hs : Allocated s) {a b c : Ext}
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    Replay s (do return Val.fromLimbs (← gate a b c)) ValBound := by
  apply (gate_replay hs a b c ha hb hc).bind
  intro d t ht _ hd
  exact Replay.pure ht (cells_bound hd.1 _)

theorem mul_replay {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.mul b) ValBound := by
  obtain ⟨a,k⟩ := a
  obtain ⟨b,l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs (fixed_bound _ _)
  · exact scale_replay hs (hb _ rfl) _ _
  · exact scale_replay hs (ha _ rfl) _ _
  · rename_i a b
    have ax := ha a rfl
    have bx := hb b rfl
    simp only [Val.mul]
    split
    · exact from_gate_replay hs ax bx ax
    split
    · exact from_gate_replay hs ax bx bx
    apply (limbs_replay hs _ ha).bind
    intro x t ht st hx
    split
    · exact from_gate_replay ht hx (bx.lift st) hx
    apply (limbs_replay ht _ (hb.lift st)).bind
    intro y u hu tu hy
    exact from_gate_replay hu (hx.lift tu) hy (base_bounds hu).2

end VerifierCircuit.Proof
