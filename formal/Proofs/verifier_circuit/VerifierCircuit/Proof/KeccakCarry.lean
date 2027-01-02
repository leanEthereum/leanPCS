module

public import VerifierCircuit.Proof.KeccakReplay
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.BusTableWeights
public import Spec.VerifierCircuit.Keccak

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def addCarry (s c : Nat) (cs f : Array Val) (a : Array Val) (k : Nat) : Build (Array Val) := do
  let j := (k+s+c)/2
  return a.set! j (← a[j]!.add (← cs[c]!.mul f[2*k+(k ^^^ s ^^^ c)]!))

def carryUpdate (s c : Nat) (cs f a : List E) (k : Nat) : List E :=
  let j := (k+s+c)/2
  a.set j (a.getD j 0 + cs.getD c 0 * f.getD (2*k+(k ^^^ s ^^^ c)) 0)

private theorem carry_cell (w : Word → UInt64) (h : BaseWords w) (s c : Nat) (cs f a : Array Val) (k : Nat) :
    Reads w (addCarry s c cs f a k) (fun out => arrayValues w out =
      carryUpdate s c (arrayValues w cs) (arrayValues w f) (arrayValues w a) k) := by
  let j := (k+s+c)/2
  let i := 2*k+(k ^^^ s ^^^ c)
  apply (mul_reads w h.oneExt h.zeroExt cs[c]! f[i]!).bind (Q := fun x out =>
    arrayValues w out = (arrayValues w a).set j (eval w a[j]! + eval w x))
  · intro x
    apply (Emits.reads (add_emits w h.oneExt a[j]! x)).bind (fun y => Reads.pure w _ (P := (· = a.set! j y)) rfl)
    rintro y _ hy rfl
    simp only [arrayValues,Array.toList_set!,List.map_set,hy]
  · intro x out hx ho
    simpa only [j,i,hx,eval_array_get,carryUpdate] using ho

private def carryRound (shift : Nat) (cs : Array Val) (p : Array Val × Nat) : Build (Array Val) :=
  let s := (shift/2^p.2)%2
  (List.range 2).foldlM (fun a c => (List.range 2).foldlM (addCarry s c cs p.1) a) #[.constant 0,.constant 0]

def carryRoundValues (bit : Nat) (cs f : List E) : List E :=
  (List.range 2).foldl (fun a c => (List.range 2).foldl (carryUpdate bit c cs f) a) [0,0]

private theorem carry_round (w : Word → UInt64) (h : BaseWords w) (shift : Nat) (cs : Array Val) (p : Array Val × Nat) :
    Reads w (carryRound shift cs p) (fun out => arrayValues w out =
    carryRoundValues ((shift/2^p.2)%2) (arrayValues w cs) (arrayValues w p.1)) := by
  let bit := (shift/2^p.2)%2
  have inner (indices : List Nat) (a : Array Val) (c : Nat) :=
    Reads.fold w _ (arrayValues w) _ (carry_cell w h bit c cs p.1) indices a
  have outer (indices : List Nat) (a : Array Val) :=
    Reads.fold w (fun x c => (List.range 2).foldlM (addCarry bit c cs p.1) x) (arrayValues w)
      (fun x c => (List.range 2).foldl (carryUpdate bit c (arrayValues w cs) (arrayValues w p.1)) x) (inner
          (List.range 2)) indices a
  apply (outer (List.range 2) #[.constant 0,.constant 0]).imp
  exact fun a ha =>
      by simpa only [carryRoundValues,arrayValues,Array.toList_push,List.map_cons,List.map_nil,eval_constant] using ha

private theorem groupedCorrelation (factors : List (Array Val)) (shift : Nat) : correlation factors shift = (do
    let cs ← factors.zipIdx.foldlM (carryRound shift) #[.constant 1,.constant 0]
    cs[0]!.add cs[1]!) := by
  let bits := List.range 2
  have inner (s c : Nat) (cs f a : Array Val) := forIn_fold (m := Build) (addCarry s c cs f) bits a
  have outer (s : Nat) (cs f : Array Val) := forIn_fold (m := Build)
    (fun (a : Array Val) c => bits.foldlM (addCarry s c cs f) a) bits #[.constant 0,.constant 0]
  have round := forIn_fold (m := Build) (carryRound shift) factors.zipIdx #[.constant 1,.constant 0]
  simp only [bits,addCarry,bind_assoc,pure_bind] at inner
  simp only [bits] at outer
  simp only [carryRound] at round
  simp only [correlation,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,← List.range_eq_range',inner,outer,round]

def carryValues (fs : List (List E)) (shift : Nat) : E :=
  let cs := fs.zipIdx.foldl (fun a (f,j) => carryRoundValues ((shift/2^j)%2) a f) [1,0]
  cs.getD 0 0 + cs.getD 1 0

theorem correlation_reads (w : Word → UInt64) (h : BaseWords w) (factors : List (Array Val)) (shift : Nat) :
    Reads w (correlation factors shift) (fun y => eval w y = carryValues (factors.map (arrayValues w)) shift) := by
  rw [groupedCorrelation]
  apply (Reads.fold w _ (arrayValues w) (fun x (p : Array Val × Nat) =>
      carryRoundValues ((shift/2^p.2)%2) x (arrayValues w p.1)) (carry_round w h shift) factors.zipIdx
      #[.constant 1,.constant 0]).bind
    (fun cs => Emits.reads (add_emits w h.oneExt cs[0]! cs[1]!))
  intro cs v hc hv
  simp only [carryValues,List.zipIdx_map,List.foldl_map,Prod.map_fst,Prod.map_snd,id_eq,
    eval_array_get,hc] at hv ⊢
  simpa only [arrayValues,List.map_cons,List.map_nil,eval_constant] using hv

theorem arrayBound_get {s : Builder} {a : Array Val} (ha : ListBound a.toList s) (i : Nat) : ValBound a[i]! s := by
  simpa only [Array.getElem!_toList] using listBound_index ha i

private theorem ReplayFor.carryRecord {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (bit c : Nat) (cs f a : Array Val) (k : Nat)
    (hc : ListBound cs.toList s) (hf : ListBound f.toList s) (ha : ListBound a.toList s) :
    ReplayFor I s (addCarry bit c cs f a k) (fun b t => ListBound b.toList t) := by
  let j := (k+bit+c)/2
  let i := 2*k+(k ^^^ bit ^^^ c)
  apply (KeccakSteps.mul hs cs[c]! f[i]! (arrayBound_get hc _) (arrayBound_get hf _)).bind
  intro x b hb sb hx
  apply (KeccakSteps.add hb a[j]! x ((arrayBound_get ha _).lift sb) hx).bind
  intro y d hd bd hy
  apply ReplayFor.pure hd
  intro v hit
  rw [Array.toList_set!] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact valBound_grow (ha _ hit) (sb.size.trans bd.size)
  · exact hy

private theorem initCarry {s : Builder} (u v : E) : ListBound #[Val.constant u,.constant v].toList s := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact fun _ e => by cases e

private theorem ReplayFor.carryRoundBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (shift : Nat) (cs : Array Val) (p : Array Val × Nat)
    (hc : ListBound cs.toList s) (hp : ListBound p.1.toList s) :
    ReplayFor I s (carryRound shift cs p) (fun b t => ListBound b.toList t) := by
  let bit := (shift/2^p.2)%2
  unfold carryRound
  apply ReplayFor.listFold (P := fun (b : Array Val) t => ListBound b.toList t) (List.range 2) _ hs (initCarry 0 0)
  intro c _ b hb sb a ha
  apply ReplayFor.listFold (P := fun (b : Array Val) t => ListBound b.toList t) _ a hb ha
  intro k _ d hd bd a ha
  exact ReplayFor.carryRecord hd bit c cs p.1 a k (listBound_grow hc (sb.trans bd)) (listBound_grow hp (sb.trans bd)) ha

/-- A bounded correlation input gives a bounded value. -/
theorem ReplayFor.correlationBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (fs : List (Array Val)) (shift : Nat)
    (hf : ∀ f ∈ fs, ListBound f.toList s) : ReplayFor I s (correlation fs shift) ValBound := by
  rw [groupedCorrelation]
  apply (ReplayFor.listFold (P := fun b t => ListBound b.toList t) fs.zipIdx _ hs (initCarry 1 0) ?_).bind
  · intro cs b hb _ hc; exact KeccakSteps.add hb cs[0]! cs[1]! (arrayBound_get hc _) (arrayBound_get hc _)
  · intro p hit b hb sb cs hc
    exact ReplayFor.carryRoundBound hb shift cs p hc (listBound_grow (hf _ (List.fst_mem_of_mem_zipIdx hit)) sb)

theorem correlation_replay {s : Builder} (hs : Allocated s) (fs : List (Array Val)) (shift : Nat)
    (hf : ∀ f ∈ fs, ListBound f.toList s) : Replay s (correlation fs shift) ValBound :=
  ReplayFor.correlationBound (I := Allocated) hs fs shift hf

end VerifierCircuit.Proof
