module

public import VerifierCircuit.Proof.KeccakEquality
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.KeccakRowBounds

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def bitVal (p : Val) (i : Nat) : Build Val :=
  if i=1 then pure p else (Val.constant 1).add p

private def bitE (p : E) (i : Nat) : E := if i=1 then p else 1+p

private theorem bit_reads (w : Word → UInt64) (h : BaseWords w) (p : Val) (i : Nat) :
    Reads w (bitVal p i) (fun v => eval w v = bitE (eval w p) i) := by
  unfold bitVal bitE
  split
  · exact Reads.pure w _ rfl
  · simpa only [eval_constant] using Emits.reads (add_emits w h.oneExt (.constant 1) p)

private def factorCells : Val × Val → Build (Array Val)
  | (a,b) => do
    let terms ← (List.range 4).mapM fun i => do (← bitVal a (i/2)).mul (← bitVal b (i%2))
    return terms.toArray

private theorem factor_reads (w : Word → UInt64) (h : BaseWords w) (p : Val × Val) :
    Reads w (factorCells p) (fun a => arrayValues w a = bitFactors (eval w p.1) (eval w p.2)) := by
  rcases p with ⟨a,b⟩
  have each (i : Nat) : Reads w (do (← bitVal a (i/2)).mul (← bitVal b (i%2))) (fun x =>
      eval w x = bitE (eval w a) (i/2) * bitE (eval w b) (i%2)) := by
    apply Reads.calc (v := eval w) (· * bitE (eval w b) (i%2)) (bit_reads w h a (i/2))
    intro x
    apply Reads.calc (v := eval w) (eval w x * ·) (bit_reads w h b (i%2))
    exact fun y => mul_reads w h.oneExt h.zeroExt x y
  apply (Reads.mapList _ (eval w) each (List.range 4)).bind (fun vs =>
    Reads.pure w _ (P := (· = vs.toArray)) rfl)
  rintro vs _ hv rfl
  exact hv

private abbrev Cache := Array (Option Val)
private abbrev CarryState := Cache × Val

private def cached (fs : List (Array Val)) (cache : Cache) (s : Nat) : Build Val :=
  match cache[s]! with
  | some v => pure v
  | none => correlation fs s

private def memoStep (fs : List (Array Val)) (a : CarryState) (term : Val × Nat) : Build CarryState := do
  let val ← cached fs a.1 term.2
  return (a.1.set! term.2 (some val),← a.2.add (← term.1.mul val))

private def ValidCache (w : Word → UInt64) (f : Nat → E) (cache : Cache) := ∀ i v, cache[i]! = some v → eval w v = f i

private theorem cache_set {w : Word → UInt64} {f : Nat → E} {cache : Cache} (hc : ValidCache w f cache)
    (i : Nat) (v : Val) (hv : eval w v = f i) : ValidCache w f (cache.set! i (some v)) := by
  intro j x hx
  by_cases eq : i=j
  · subst j
    by_cases hi : i < cache.size
    · rw [Array.getElem!_set!_self _ _ _ hi] at hx
      cases hx; exact hv
    · rw [getElem!_neg] at hx
      · contradiction
      · simpa using hi
  · rw [Array.getElem!_set!_ne _ _ _ _ eq] at hx
    exact hc j x hx

private theorem memo_cell (w : Word → UInt64) (h : BaseWords w) (fs : List (Array Val)) (a : CarryState)
    (term : Val × Nat) :
    Reads w (memoStep fs a term) (fun b => ∀ f : Nat → E,
      (∀ i, shiftedProducts (fs.map (arrayValues w)) i = f i) → ValidCache w f a.1 →
      ValidCache w f b.1 ∧ eval w b.2 = eval w a.2 + eval w term.1 * f term.2) := by
  let p := fun (y : Val) => ∀ f : Nat → E, (∀ i, shiftedProducts (fs.map (arrayValues w)) i = f i) →
    ValidCache w f a.1 → eval w y = f term.2
  have lookup : Reads w (cached fs a.1 term.2) p := by
    unfold cached
    cases hit : a.1[term.2]! with
    | none => exact (correlation_shifted w h fs term.2).imp (fun y hy f model _ => hy.trans (model _))
    | some y => exact Reads.pure w _ (fun f _ cache => cache _ _ hit)
  apply lookup.bind (Q := fun y b => b.1 = a.1.set! term.2 (some y) ∧
      eval w b.2 = eval w a.2 + eval w term.1 * eval w y)
  · intro y
    apply (mul_reads w h.oneExt h.zeroExt term.1 y).bind (Q := fun v b =>
      b.1 = a.1.set! term.2 (some y) ∧ eval w b.2 = eval w a.2 + eval w v)
    · intro v
      apply (Emits.reads (add_emits w h.oneExt a.2 v)).bind (fun z =>
          Reads.pure w _ (P := (· = (a.1.set! term.2 (some y),z))) rfl)
      rintro z _ hz rfl
      exact ⟨rfl,hz⟩
    · rintro _ _ e ⟨r,k⟩; exact ⟨r,by rw [k,e]⟩
  · rintro y b hy ⟨eq,hb⟩ f model hc
    have hv := hy f model hc
    exact ⟨eq ▸ cache_set hc _ _ hv,by rw [hb,hv]⟩

private def memoValue (terms : List (E × Nat)) (f : Nat → E) :=
  LeanVM.Protocol.Verifier.sumE (terms.map (fun (v,s) => v * f s))

private theorem memo_fold (w : Word → UInt64) (h : BaseWords w) (fs : List (Array Val)) (terms : List (Val × Nat))
    (a : CarryState) : Reads w (terms.foldlM (memoStep fs) a) (fun b => ∀ f : Nat → E,
      (∀ i, shiftedProducts (fs.map (arrayValues w)) i = f i) → ValidCache w f a.1 →
      ValidCache w f b.1 ∧ eval w b.2 = eval w a.2 + memoValue (terms.map (shiftValue w)) f) := by
  induction terms generalizing a with
  | nil => exact Reads.pure w _ (fun _ _ hc => ⟨hc,(add_zero _).symm⟩)
  | cons t ts ih =>
    apply (memo_cell w h fs a t).bind ih
    intro b c hb hc f model ha
    obtain ⟨hcache,x⟩ := hb f model ha
    obtain ⟨last,y⟩ := hc f model hcache
    refine ⟨last,?_⟩
    simp only [memoValue,LeanVM.Protocol.Verifier.sumE,← List.sum_eq_foldl,List.map_cons,List.sum_cons,shiftValue] at y
        ⊢
    rw [y,x,add_assoc]

def shiftedRowAt (terms : List (E × Nat)) (a b : List E) : E :=
  LeanVM.Protocol.Verifier.sumE (terms.map (fun (v,s) => v * shiftedProducts (a.zipWith bitFactors b) s))

private def pointCells (lanes point localPt scale : List Val) : Build Val := do
  let fs ← ((localPt.take 6).zip point).mapM factorCells
  let terms ← shifts lanes scale
  let a ← terms.foldlM (memoStep fs) (Array.replicate 64 none,.constant 0)
  return a.2

private theorem pointCells_eq (lanes point zs localPt scale zEq : List Val) :
    (Weights.transposed lanes point zs).atPoint localPt scale zEq = pointCells lanes point localPt scale := by
  have loop (fs : List (Array Val)) (ts : List (Val × Nat)) :=
    forIn_fold (m := Build) (memoStep fs) ts (Array.replicate 64 none,.constant 0)
  simp only [Weights.atPoint,pointCells,← loop]
  congr 1
  funext fs
  congr 1
  funext ts
  congr 1
  congr 1
  funext p a
  rcases p with ⟨c,s⟩
  rcases a with ⟨cache,t⟩
  unfold memoStep cached
  cases cache[s]! <;> simp only [bind_assoc,pure_bind]

private theorem zip_factors (w : Word → UInt64) (a b : List Val) :
    (a.zip b).map (fun p => bitFactors (eval w p.1) (eval w p.2)) =
      (a.map (eval w)).zipWith bitFactors (b.map (eval w)) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [ih]

theorem transposedPoint_reads (w : Word → UInt64) (h : BaseWords w) (lanes point zs localPt scale zEq : List Val) :
    Reads w ((Weights.transposed lanes point zs).atPoint localPt scale zEq) (fun y => eval w y =
      shiftedRowAt (positionShifts (lanes.map (eval w)) (scale.map (eval w))) ((localPt.take 6).map (eval w))
          (point.map (eval w))) := by
  rw [pointCells_eq]
  have loop (fs : List (Array Val)) (terms : List (Val × Nat)) := memo_fold w h fs terms (Array.replicate 64 none,
      .constant 0)
  apply (Reads.mapList _ (arrayValues w) (factor_reads w h) ((localPt.take 6).zip point)).bind
    (Q := fun fs y => eval w y = memoValue (positionShifts (lanes.map (eval w)) (scale.map (eval w)))
      (shiftedProducts (fs.map (arrayValues w))))
  · intro fs
    apply (shifts_stock w h lanes scale).bind (Q := fun ts y => eval w y =
      memoValue (ts.map (shiftValue w)) (shiftedProducts (fs.map (arrayValues w))))
    · intro ts
      apply (loop fs ts).bind (fun a => Reads.pure w _ (P := (· = a.2)) rfl)
      rintro a _ ha rfl
      have valid : ValidCache w (shiftedProducts (fs.map (arrayValues w))) (Array.replicate 64 none) := by
        intro i y hy; by_cases hi : i < 64
        · simp [getElem!_pos,hi] at hy
        · simp [getElem!_neg,hi] at hy
      simpa only [eval_constant,zero_add] using (ha _ (fun _ => rfl) valid).2
    · exact fun _ _ h e => h ▸ e
  · intro fs y hf hy
    rw [hf,zip_factors] at hy
    exact hy

private theorem ReplayFor.bitBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (p : Val) (i : Nat) (hp : ValBound p s) :
    ReplayFor I s (bitVal p i) ValBound := by
  unfold bitVal
  split
  · exact ReplayFor.pure hs hp
  · exact KeccakSteps.add hs _ p (fun _ e => by cases e) hp

private theorem ReplayFor.factorBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    ReplayFor I s (factorCells (a,b)) (fun arr t => ListBound arr.toList t) := by
  apply (ReplayFor.listMap (List.range 4) hs (P := ValBound) (fun h e => h.lift e) ?_).bind
  · intro vs d hd _ hv; exact ReplayFor.pure hd (by simpa only [List.toList_toArray] using (show ListBound vs d
      from hv))
  · intro i _ c hc sc
    apply (ReplayFor.bitBound hc a (i/2) (valBound_grow ha sc)).bind
    intro x d hd cd hx
    apply (ReplayFor.bitBound hd b (i%2) (valBound_grow hb (sc.trans cd.size))).bind
    intro y e he de hy
    exact KeccakSteps.mul he x y (hx.lift de) hy

private def CacheBound (c : Cache) (s : Builder) := ∀ p ∈ c.toList, ∀ y ∈ p, ValBound y s

private theorem ReplayFor.memoBound {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (fs : List (Array Val)) (a : CarryState) (term : Val × Nat)
    (hf : ∀ f ∈ fs, ListBound f.toList s) (hc : CacheBound a.1 s) (ha : ValBound a.2 s) (hw : ValBound term.1 s) :
    ReplayFor I s (memoStep fs a term) (fun q b => CacheBound q.1 b ∧ ValBound q.2 b) := by
  have lookup : ReplayFor I s (cached fs a.1 term.2) ValBound := by
    unfold cached
    cases hit : a.1[term.2]! with
    | none => exact ReplayFor.correlationBound hs fs _ hf
    | some y =>
      apply ReplayFor.pure hs
      by_cases bounded : term.2 < a.1.size
      · have mem : a.1[term.2] ∈ a.1.toList := by simp
        rw [getElem!_pos a.1 term.2 bounded] at hit
        exact hc _ (hit ▸ mem) y rfl
      · rw [getElem!_neg a.1 term.2 bounded] at hit
        contradiction
  apply lookup.bind
  intro y b hb sb hy
  apply (KeccakSteps.mul hb term.1 y (hw.lift sb) hy).bind
  intro z d hd bd hz
  apply (KeccakSteps.add hd a.2 z (valBound_grow ha (sb.size.trans bd.size)) hz).bind
  intro tot e he de htot
  apply ReplayFor.pure he
  refine ⟨?_,htot⟩
  intro o ho v hv
  rw [Array.toList_set!] at ho
  rcases List.mem_or_eq_of_mem_set ho with old | rfl
  · exact valBound_grow (hc _ old v hv) (sb.size.trans (bd.size.trans de.size))
  · cases hv; exact (hy.lift bd).lift de

private theorem ReplayFor.transposedPoint {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (ls pt zs localPt laneEq zEq : List Val)
    (hw : WeightBound (.transposed ls pt zs) s) (hp : ListBound localPt s) (hl : ListBound laneEq s) :
    ReplayFor I s ((Weights.transposed ls pt zs).atPoint localPt laneEq zEq) ValBound := by
  rw [pointCells_eq]
  unfold pointCells
  apply (ReplayFor.listMap (P := fun (arr : Array Val) b => ListBound arr.toList b) _ hs (fun h e => h.lift e) ?_).bind
  · intro fs b hb sb hf
    apply (ReplayFor.shiftsBound hb ls laneEq (listBound_grow hw.1 sb.size) (hl.lift sb)).bind
    intro ts c hc bc hts
    let P := fun (q : CarryState) (d : Builder) => CacheBound q.1 d ∧ ValBound q.2 d
    have init : P (Array.replicate 64 none,.constant 0) c := by
      refine ⟨?_,fun _ e => by cases e⟩
      intro o ho y hy
      simp at ho
      subst o
      contradiction
    apply (ReplayFor.listFold (P := P) ts _ hc init ?_).bind
    · intro q d hd _ hq; exact ReplayFor.pure hd hq.2
    · intro term hit d hd cd q hq
      exact ReplayFor.memoBound hd fs q term (fun f hit => listBound_grow (hf f hit) (bc.size.trans cd)) hq.1 hq.2
        (valBound_grow (hts term hit) cd)
  · rintro ⟨a,b⟩ hit d hd sd
    exact ReplayFor.factorBound hd a b (valBound_grow (hp _ (List.mem_of_mem_take (List.of_mem_zip hit).1)) sd)
      (valBound_grow (hw.2.1 _ (List.of_mem_zip hit).2) sd)

theorem weightsPoint_partial {s : Builder} (hs : Allocated s) (ws : Weights) (localPt laneEq zEq : List Val)
    (hw : WeightBound ws s) (hp : ListBound localPt s) (hl : ListBound laneEq s) (hz : ListBound zEq s) :
    PartialReplay s (ws.atPoint localPt laneEq zEq) ValBound := by
  cases ws with
  | dense xs =>
    apply (weightsRow_replay hs (.dense xs) laneEq hw hl).partial.bind
    intro row b hb sb hr
    exact dot_partial hb zEq row (hz.lift sb) hr
  | transposed ls pt zs => exact Replay.partial (ReplayFor.transposedPoint hs ls pt zs localPt laneEq zEq hw hp hl)

/-- Evaluating the weights at a bounded point preserves the invariant. -/
theorem ReplayFor.weightsPoint {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (ws : Weights) (localPt laneEq zEq : List Val)
    (hw : WeightBound ws s) (hp : ListBound localPt s) (hl : ListBound laneEq s) (hz : ListBound zEq s)
    (size : zEq.length=64) : ReplayFor I s (ws.atPoint localPt laneEq zEq) ValBound := by
  cases ws with
  | transposed ls pt zs => exact ReplayFor.transposedPoint hs ls pt zs localPt laneEq zEq hw hp hl
  | dense xs =>
    obtain ⟨row,b,re,hb,e,hr⟩ := ReplayFor.weightsRow hs (.dense xs) laneEq hw hl
    have len : row.length=64 := by simpa using buildMapM_length _ (List.range 64) re
    apply (show ReplayFor I s ((Weights.dense xs).row laneEq) (fun ys b => ListBound ys b ∧ ys.length=64) from
        ⟨row,b,re,hb,e,hr,len⟩).bind
    intro ys d hd sd ⟨hy,rows⟩
    exact KeccakSteps.dot hd zEq ys (hz.lift sd) hy (size.trans rows.symm)

theorem weightsPoint_replay {s : Builder} (hs : Allocated s) (ws : Weights) (localPt laneEq zEq : List Val)
    (hw : WeightBound ws s) (hp : ListBound localPt s) (hl : ListBound laneEq s) (hz : ListBound zEq s)
    (size : zEq.length=64) : Replay s (ws.atPoint localPt laneEq zEq) ValBound :=
  ReplayFor.weightsPoint (I := Allocated) hs ws localPt laneEq zEq hw hp hl hz size

end VerifierCircuit.Proof
