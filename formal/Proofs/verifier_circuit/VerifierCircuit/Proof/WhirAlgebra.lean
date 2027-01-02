module

public import VerifierCircuit.Proof.WalkMultilinear
public import VerifierCircuit.Proof.WalkFoldAllocation
public import Spec.VerifierCircuit.Whir
import LeanPcs.Field
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusForms

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def kernelStep (out : List E) (c : E × E) : List E := out.map (· * c.1) ++ out.map (· * c.2)

/-- The products of one factor of each pair, the first pair on the low bit. -/
private def kernel (cs : List (E × E)) : List E := cs.foldl kernelStep [1]

/-- Folds adjacent entries with the weights of one pair. -/
private def halve (c : E × E) : List E → List E
  | x :: y :: rest => (x * c.1 + y * c.2) :: halve c rest
  | _ => []

private theorem kernel_cons (c : E × E) (cs : List (E × E)) :
    kernel (c :: cs) = (kernel cs).flatMap fun e => [e * c.1, e * c.2] := by
  suffices h : ∀ out : List E, cs.foldl kernelStep (out.flatMap fun e => [e * c.1, e * c.2]) =
      (cs.foldl kernelStep out).flatMap fun e => [e * c.1, e * c.2] by
    simpa [kernel, kernelStep] using h [1]
  induction cs with
  | nil => intro; rfl
  | cons d cs ih =>
    intro out
    simp only [List.foldl_cons, ← ih]
    simp [kernelStep, List.map_flatMap, List.flatMap_map, List.flatMap_append, mul_right_comm]

private theorem length_kernel (cs : List (E × E)) : (kernel cs).length = 2 ^ cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [kernel_cons, ih, pow_succ]

private theorem length_halve (c : E × E) : ∀ xs : List E, (halve c xs).length = xs.length / 2
  | x :: y :: rest => by simp [halve, length_halve c rest]; omega
  | [] => rfl
  | [_] => by simp [halve]

private theorem dot_sum (l r : List E) : LeanVM.Protocol.Verifier.dot l r = (List.zipWith (· * ·) l r).sum := by
  rw [LeanVM.Protocol.Verifier.dot, List.sum_eq_foldl]

private theorem dot_flatMap (c : E × E) : ∀ out xs : List E, xs.length = 2 * out.length →
    LeanVM.Protocol.Verifier.dot (out.flatMap fun e => [e * c.1, e * c.2]) xs = LeanVM.Protocol.Verifier.dot out (halve
                                                                                                                   c xs)
  | [], [], _ => rfl
  | e :: out, x :: y :: xs, h => by
    have := dot_flatMap c out xs (by simp at h; omega)
    simp only [dot_sum] at this ⊢
    simp [halve, this]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, [_], h => by simp at h; omega

private theorem dot_kernel (cs : List (E × E)) (xs : List E) (h : xs.length = 2 ^ cs.length) :
    LeanVM.Protocol.Verifier.dot (kernel cs) xs = (cs.foldl (fun xs c => halve c xs) xs).headD 0 := by
  induction cs generalizing xs with
  | nil =>
    match xs, h with
    | [x], _ => simp [kernel, LeanVM.Protocol.Verifier.dot]
  | cons c cs ih =>
    rw [kernel_cons, dot_flatMap c _ xs (by rw [length_kernel, h, List.length_cons, pow_succ, mul_comm]),
        List.foldl_cons]
    exact ih _ (by rw [length_halve, h, List.length_cons, pow_succ, Nat.mul_div_cancel _ two_pos])

private theorem foldPairs_halve (r : E) : ∀ xs, LeanVM.Protocol.Verifier.foldPairs r xs = halve (1 + r, r) xs
  | x :: y :: rest => by simp [LeanVM.Protocol.Verifier.foldPairs, halve, foldPairs_halve r rest]
  | [] => rfl
  | [_] => rfl

private theorem halve_take (c : E × E) : ∀ (xs : List E) (m : Nat), halve c (xs.take (2 * m)) = (halve c xs).take m
  | _, 0 => by simp [halve]
  | [], _ + 1 => by simp [halve]
  | [_], m + 1 => by rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]; rfl
  | x :: y :: rest, m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp [halve, halve_take c rest m]

private theorem foldl_halve_take : ∀ (cs : List (E × E)) (xs : List E),
    cs.foldl (fun xs c => halve c xs) (xs.take (2 ^ cs.length)) = (cs.foldl (fun xs c => halve c xs) xs).take 1
  | [], _ => rfl
  | c :: cs, xs => by
    rw [List.length_cons, Nat.pow_succ', List.foldl_cons, List.foldl_cons, halve_take, foldl_halve_take cs]

private theorem zipWith_take_length (f : E → E → E) : ∀ (a b : List E),
    List.zipWith f a (b.take a.length) = List.zipWith f a b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: a, _ :: b => by simp [zipWith_take_length f a b]

/-- The normalized subspace polynomials at `b` from the given roots, in `E`. -/
private def subspaceE : List K → E → List E
  | [], _ => []
  | r :: rs, b => b * ofK r⁻¹ :: subspaceE rs (b * (b + ofK r))

private theorem subspaceE_take (mu : Nat) (x : K) :
    subspaceE ((LeanVM.Protocol.Verifier.subspaceRoots mu).take mu) (ofK x) =
      ((LeanVM.Protocol.Verifier.subspaceAt mu x).take mu).map ofK := by
  have go : ∀ (rs : List K) (b : K),
      subspaceE rs (ofK b) = (LeanVM.Protocol.Verifier.subspaceAtAux (rs.map fun r => (r, r⁻¹)) b).map ofK := by
    intro rs; induction rs with
    | nil => intro; rfl
    | cons r rs ih =>
      intro b
      have : ofK b * (ofK b + ofK r) = ofK (b * b + r * b) := by rw [ofK_add, ofK_mul, ofK_mul]; ring
      simp [subspaceE, LeanVM.Protocol.Verifier.subspaceAtAux, this, ih, ofK_mul]
  have take : ∀ n (L : List (K × K)) (b : K),
      (LeanVM.Protocol.Verifier.subspaceAtAux L b).take n = LeanVM.Protocol.Verifier.subspaceAtAux (L.take n) b := by
    intro n L; induction L generalizing n with
    | nil => intro; simp [LeanVM.Protocol.Verifier.subspaceAtAux]
    | cons p L ih => intro b; cases n <;> simp [LeanVM.Protocol.Verifier.subspaceAtAux, ih]
  rw [go, LeanVM.Protocol.Verifier.subspaceAt, take, List.map_take]

private def coordinateStep (mu : Nat) (p : E × List E) (ri : K × Nat) : E × List E :=
  (if ri.2 + 1 < mu then p.1 * (p.1 + ofK ri.1) else p.1, p.2 ++ [p.1 * ofK ri.1⁻¹])

private theorem coordinateStep_fold (mu : Nat) : ∀ (rs : List K) (n : Nat) (e : E) (os : List E),
    n + rs.length ≤ mu → ((rs.zipIdx n).foldl (coordinateStep mu) (e, os)).2 = os ++ subspaceE rs e
  | [], _, _, _, _ => by simp [subspaceE]
  | r :: rs, n, e, os, h => by
    simp only [List.length_cons] at h
    simp only [List.zipIdx_cons, List.foldl_cons, coordinateStep]
    by_cases hn : n + 1 < mu
    · simp only [hn, ↓reduceIte]
      rw [coordinateStep_fold mu rs (n + 1) _ _ (by omega)]
      simp [subspaceE]
    · obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [subspaceE]

/-- The value of a loop step that yields. -/
private def yielded {β γ : Type} (value : β → γ) : ForInStep β → Option γ
  | .yield c => some (value c)
  | .done _ => none

private theorem Reads.forIn {α β γ : Type} {w : Word → UInt64} {f : α → β → Build (ForInStep β)}
    (value : β → γ) (step : γ → α → γ)
    (hf : ∀ a b, Reads w (f a b) (fun r => yielded value r = some (step (value b) a)))
    (xs : List α) (b : β) : Reads w (forIn xs b f) (fun c => value c = xs.foldl step (value b)) := by
  induction xs generalizing b with
  | nil => exact Reads.pure w b rfl
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (hf a b).bind (Q := fun r c => ∀ d, r = .yield d → value c = xs.foldl step (value d))
    · intro r
      cases r with
      | done d => exact Reads.pure w d (fun _ h => by cases h)
      | yield d => exact (ih d).imp (fun c hc _ h => by cases h; exact hc)
    · intro r c hr hc
      cases r with
      | done d => cases hr
      | yield d => rw [hc d rfl, List.foldl_cons, ← Option.some.inj hr]

private theorem inner_eq (w : Word → UInt64) : ∀ (p coords : List Val) (W : List K) (acc : E),
    coords.map (eval w) = (W.take p.length).map ofK →
    (p.zip coords).foldl (fun a rx => a * (1 + eval w rx.1 * (1 + eval w rx.2))) acc =
      ((p.map (eval w)).zip W).foldl (fun a rv => a * (1 + rv.1 * ofK (1 + rv.2))) acc
  | [], _, _, _, _ => by simp
  | _ :: _, [], [], _, _ => by simp
  | r :: p, x :: coords, t :: W, acc, h => by
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons]
    rw [inner_eq w p coords W _ h.2, h.1, ofK_add, ofK_one]
  | _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

private theorem induced_eq (w : Word → UInt64) (p : List Val) (what : List (List Val)) (ws : List Val)
    (xs : List Nat) (hw : what.map (List.map (eval w)) =
      xs.map fun x => ((LeanVM.Protocol.Verifier.subspaceAt p.length (K.ofBits x)).take p.length).map ofK)
    (hl : ws.length = xs.length) :
    (what.zip ws).foldl (fun total cw => total +
      (p.zip cw.1).foldl (fun a rx => a * (1 + eval w rx.1 * (1 + eval w rx.2))) (eval w cw.2)) 0 =
      LeanVM.Protocol.Verifier.inducedWeight p.length xs (ws.map (eval w)) (p.map (eval w)) := by
  unfold LeanVM.Protocol.Verifier.inducedWeight
  generalize (0 : E) = acc
  induction xs generalizing what ws acc with
  | nil =>
    obtain rfl : what = [] := by simpa using hw
    simp
  | cons x xs ih =>
    match what, ws, hw, hl with
    | c :: what, wt :: ws, hw, hl =>
      simp only [List.map_cons, List.cons.injEq] at hw
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons]
      rw [inner_eq w p c _ _ hw.1]
      exact ih what ws hw.2 (by simpa using hl) _
    | [], _, hw, _ => simp at hw
    | _ :: _, [], _, hl => simp at hl

theorem Replay.forIn {α β : Type} {xs : List α} {b : β} {f : α → β → Build (ForInStep β)}
    {P : β → Builder → Prop} {s : Builder} (hs : Allocated s) (hb : P b s)
    (step : ∀ a ∈ xs, ∀ c t, Allocated t → s.values.size ≤ t.values.size → P c t →
      Replay t (f a c) (fun r u => P r.value u)) :
    Replay s (forIn xs b f) P := by
  induction xs generalizing s b with
  | nil => exact Replay.pure hs hb
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine (step a List.mem_cons_self b s hs le_rfl hb).bind fun r t ht st hr => ?_
    cases r with
    | done c => exact Replay.pure ht hr
    | yield c => exact ih ht hr fun a ha c u hu tu hc => step a (List.mem_cons_of_mem _ ha) c u hu (st.size.trans tu) hc

private theorem Replay.mapLength {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (lift : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f a) P) :
    Replay s (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, P y t) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (step x (by simp) s hs (Nat.le_refl _)).bind
    intro y t ht st hy
    apply (ih ht (fun a ha u hu tu => step a (by simp [ha]) u hu (st.size.trans tu))).bind
    rintro ys u hu tu ⟨hl, hys⟩
    exact Replay.pure hu ⟨by simp [hl], fun z hz => (List.mem_cons.mp hz).elim (· ▸ lift hy tu) (hys z)⟩

private theorem ListBound.push {xs : Array Val} {v : Val} {s : Builder} (hx : ListBound xs.toList s)
    (hv : ValBound v s) : ListBound (xs.push v).toList s := by
  simp only [Array.toList_push, ListBound, List.mem_append, List.mem_singleton]
  rintro y (hy | rfl)
  exacts [hx y hy, hv]

private theorem pairs_replay (n : Nat) {s : Builder} (hs : Allocated s) (r : Val) (hr : ValBound r s)
    (xs : List Val) (hx : ListBound xs s) (hn : xs.length = 2 * n) :
    Replay s (foldPairs (fun a b => do a.add (← r.mul b)) xs) (fun ys t => ListBound ys t ∧ ys.length = n) := by
  induction n generalizing s xs with
  | zero =>
    obtain rfl : xs = [] := by simpa using hn
    exact Replay.pure hs ⟨by intro x hx; contradiction, rfl⟩
  | succ n ih =>
    match xs with
    | [] => simp at hn
    | [a] => simp at hn; omega
    | a :: b :: xs =>
      apply ((mul_replay hs r b hr (hx b (by simp))).bind
        fun rb t ht st hrb => add_replay ht a rb ((hx a (by simp)).lift st) hrb).bind
      intro v t ht st hv
      apply (ih ht (hr.lift st) xs (fun x h => (hx x (by simp [h])).lift st) (by simp at hn; omega)).bind
      rintro ys u hu tu ⟨hy, hl⟩
      exact Replay.pure hu ⟨fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ hv.lift tu) (hy x), by simp [hl]⟩

private theorem eqEval_replay {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) (len : xs.length = ys.length) : Replay s (eqEval xs ys) ValBound := by
  simp only [eqEval, len, guard_true, pure_bind]
  apply Replay.listFold (xs.zip ys) (Val.constant 1) (P := ValBound) hs (fun _ e => by cases e)
  rintro ⟨x, y⟩ hm b hb sb v hv
  obtain ⟨px, py⟩ := List.of_mem_zip hm
  apply (add_replay hb (.constant 1) x (fun _ e => by cases e) (valBound_grow (hx _ px) sb)).bind
  intro a c hc bc ha
  apply (add_replay hc a y ha (valBound_grow (hy _ py) (sb.trans bc.size))).bind
  intro e d hd cd he
  exact mul_replay hd v e ((hv.lift bc).lift cd) he

theorem dot_eqKernel (pt vals : List E) (h : vals.length = 2 ^ pt.length) :
    LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel pt) vals = LeanVM.Protocol.Verifier.multilinearEval
        vals pt := by
  have hk : LeanVM.Protocol.Verifier.eqKernel pt = kernel (pt.map fun r => (1 + r, r)) := by
    simp [LeanVM.Protocol.Verifier.eqKernel, kernel, kernelStep, List.foldl_map]
  rw [hk, dot_kernel _ _ (by simpa using h)]
  simp [LeanVM.Protocol.Verifier.multilinearEval, List.foldl_map, foldPairs_halve]

/-- `dot_eqKernel` for a row longer than the kernel: both sides read only its first `2^|pt|` entries. -/
theorem dot_eqKernel_le (pt vals : List E) (h : 2 ^ pt.length ≤ vals.length) :
    LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel pt) vals = LeanVM.Protocol.Verifier.multilinearEval
        vals pt := by
  have hl : (LeanVM.Protocol.Verifier.eqKernel pt).length = 2 ^ pt.length := by
    rw [show LeanVM.Protocol.Verifier.eqKernel pt = kernel (pt.map fun r => (1 + r, r)) by
      simp [LeanVM.Protocol.Verifier.eqKernel, kernel, kernelStep, List.foldl_map], length_kernel, List.length_map]
  have hd : LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel pt) vals = LeanVM.Protocol.Verifier.dot
      (LeanVM.Protocol.Verifier.eqKernel pt) (vals.take (2 ^ pt.length)) := by
    simp only [LeanVM.Protocol.Verifier.dot]
    rw [← hl, zipWith_take_length]
  have key := foldl_halve_take (pt.map fun r => (1 + r, r)) vals
  simp only [List.length_map, List.foldl_map] at key
  rw [hd, dot_eqKernel pt _ (by simp [h])]
  simp only [LeanVM.Protocol.Verifier.multilinearEval, foldPairs_halve]
  rw [key]
  generalize List.foldl _ vals pt = l
  cases l <;> rfl

theorem coordinates_reads (w : Word → UInt64) (base : BaseWords w) (mu : Nat) (qs : List Val) :
    Reads w (Whir.coordinates mu qs) (fun out => ∀ xs : List Nat, qs.map (eval w) = xs.map eOfNat →
      out.map (List.map (eval w)) =
        xs.map fun x => ((LeanVM.Protocol.Verifier.subspaceAt mu (K.ofBits x)).take mu).map ofK) := by
  apply (Reads.mapList (fun q => subspaceE ((LeanVM.Protocol.Verifier.subspaceRoots mu).take mu) (eval w q))
    (List.map (eval w)) ?_ qs).imp
  · intro out h xs hq
    rw [h, show (fun q => subspaceE _ (eval w q)) = subspaceE ((LeanVM.Protocol.Verifier.subspaceRoots mu).take mu) ∘
                           eval w
      from rfl, ← List.map_map, hq]
    simp [eOfNat, subspaceE_take]
  · intro q
    dsimp only
    let value := fun (st : Val × Array Val) => (eval w st.1, st.2.toList.map (eval w))
    apply (Reads.forIn value (coordinateStep mu) ?_ _ _).bind
      (fun st => Reads.pure w _ (P := (· = st.2.toList)) rfl)
    · rintro st _ hst rfl
      have := congrArg Prod.snd hst
      rw [coordinateStep_fold mu _ 0 _ _ (by simp)] at this
      simpa [value] using this
    · rintro ⟨r, i⟩ ⟨v, out⟩
      dsimp only
      apply Reads.calc (v := eval w) (fun d => some (if i + 1 < mu then eval w v * (eval w v + ofK r) else eval w v,
          out.toList.map (eval w) ++ [d]))
        (by simpa only [eval_constant] using mul_reads w base.oneExt base.zeroExt v (.constant (ofK r⁻¹)))
      intro d
      by_cases hi : i + 1 < mu
      · simp only [hi, ↓reduceIte]
        apply Reads.calc (v := eval w) (fun a => some (eval w v * a, out.toList.map (eval w) ++ [eval w d]))
          (by simpa only [eval_constant] using Emits.reads (add_emits w base.oneExt v (.constant (ofK r))))
        intro a
        apply Reads.calc (v := eval w) (fun x => some (x, out.toList.map (eval w) ++ [eval w d]))
          (mul_reads w base.oneExt base.zeroExt v a)
        exact fun x => Reads.pure w _ (by simp [yielded, value])
      · simp only [hi, ↓reduceIte]
        exact Reads.pure w _ (by simp [yielded, value])

theorem atPoint_reads (w : Word → UInt64) (base : BaseWords w) (g : Whir.Glued) (point : List Val)
    (mu : Nat) (xs : List Nat)
    (hw : g.what.map (List.map (eval w)) =
      xs.map fun x => ((LeanVM.Protocol.Verifier.subspaceAt mu (K.ofBits x)).take mu).map ofK)
    (hl : g.weights.length = xs.length) (hp : (point.drop g.start).length = mu) :
    Reads w (g.atPoint point) (fun v => eval w v =
      eval w g.lam * LeanVM.Protocol.Verifier.eqEval (g.ood.map (eval w)) ((point.drop g.start).map (eval w)) +
      eval w g.lam * eval w g.lam * LeanVM.Protocol.Verifier.inducedWeight mu xs (g.weights.map (eval w))
        ((point.drop g.start).map (eval w))) := by
  subst hp
  unfold Whir.Glued.atPoint
  dsimp only
  apply (Reads.forIn (eval w) (fun total (cw : List Val × Val) => total + ((point.drop g.start).zip cw.1).foldl
      (fun a rx => a * (1 + eval w rx.1 * (1 + eval w rx.2))) (eval w cw.2)) ?body _ _).bind
    (Q := fun s v => eval w v = eval w g.lam * (LeanVM.Protocol.Verifier.eqEval (g.ood.map (eval w))
      ((point.drop g.start).map (eval w)) + eval w g.lam * eval w s))
  · intro s
    apply (eqEval_reads w base g.ood _).bind
      (Q := fun e v => eval w v = eval w g.lam * (eval w e + eval w g.lam * eval w s))
    · intro e
      apply (mul_reads w base.oneExt base.zeroExt g.lam s).bind
        (Q := fun ls v => eval w v = eval w g.lam * (eval w e + eval w ls))
      · intro ls
        apply (Emits.reads (add_emits w base.oneExt e ls)).bind (fun t => mul_reads w base.oneExt base.zeroExt g.lam t)
        intro t v ht hv
        rw [hv, ht]
      · intro ls v hls hv
        rw [hv, hls]
    · intro e v he hv
      rw [hv, he]
  · intro s v hs hv
    rw [hv, hs, eval_constant, induced_eq w _ _ _ _ hw hl]
    ring
  case body =>
    rintro ⟨coords, weight⟩ induced
    dsimp only
    apply Reads.calc (v := eval w) (fun e => some (eval w induced + e))
      (Reads.forIn (eval w) (fun a (rx : Val × Val) => a * (1 + eval w rx.1 * (1 + eval w rx.2))) ?inner _ _)
    · intro t
      apply Reads.calc (v := eval w) some (Emits.reads (add_emits w base.oneExt induced t))
      exact fun x => Reads.pure w _ rfl
    case inner =>
      rintro ⟨r, x⟩ acc
      dsimp only
      apply Reads.calc (v := eval w) (fun a => some (eval w acc * (1 + eval w r * a)))
        (by simpa only [eval_constant] using Emits.reads (add_emits w base.oneExt (.constant 1) x))
      intro a
      apply Reads.calc (v := eval w) (fun b => some (eval w acc * (1 + b)))
        (mul_reads w base.oneExt base.zeroExt r a)
      intro b
      apply Reads.calc (v := eval w) (fun c => some (eval w acc * c))
        (by simpa only [eval_constant] using Emits.reads (add_emits w base.oneExt (.constant 1) b))
      intro c
      apply Reads.calc (v := eval w) some (mul_reads w base.oneExt base.zeroExt acc c)
      exact fun y => Reads.pure w _ rfl

theorem coordinates_replay {s : Builder} (hs : Allocated s) (mu : Nat) (qs : List Val)
    (hq : ListBound qs s) :
    Replay s (Whir.coordinates mu qs) (fun out t => out.length = qs.length ∧ ∀ o ∈ out, ListBound o t) := by
  apply Replay.mapLength qs hs (fun h e => h.lift e)
  intro q hm t ht st
  dsimp only
  apply (Replay.forIn ht (P := fun (st : Val × Array Val) u => ValBound st.1 u ∧ ListBound st.2.toList u)
    ⟨valBound_grow (hq q hm) st, by simp [ListBound]⟩ ?step).bind
  · rintro ⟨v, out⟩ u hu _ ⟨_, ho⟩
    exact Replay.pure hu ho
  case step =>
    rintro ⟨r, i⟩ _ ⟨v, out⟩ u hu _ ⟨hv, ho⟩
    dsimp only
    apply (mul_replay hu v _ hv (fun _ e => by cases e)).bind
    intro d u₁ hu₁ e₁ hd
    split
    · apply (add_replay hu₁ v _ (hv.lift e₁) (fun _ e => by cases e)).bind
      intro a u₂ hu₂ e₂ ha
      apply (mul_replay hu₂ v a ((hv.lift e₁).lift e₂) ha).bind
      intro x u₃ hu₃ e₃ hx
      exact Replay.pure hu₃ ⟨hx, ((((ho.lift e₁).push hd).lift e₂).lift e₃)⟩
    · exact Replay.pure hu₁ ⟨hv.lift e₁, (ho.lift e₁).push hd⟩

theorem novelEval_replay {s : Builder} (hs : Allocated s) (cs what : List Val) (hc : ListBound cs s)
    (hw : ListBound what s) (hn : cs.length = 2 ^ what.length) :
    Replay s (Whir.novelEval cs what) ValBound := by
  have go : ∀ (what xs : List Val) (s : Builder), Allocated s → ListBound xs s → ListBound what s →
      xs.length = 2 ^ what.length →
      Replay s (what.foldlM (fun xs r => foldPairs (fun a b => do a.add (← r.mul b)) xs) xs)
        (fun ys t => ListBound ys t ∧ ys.length = 1) := by
    intro what
    induction what with
    | nil => intro xs s hs hx _ hn; exact Replay.pure hs ⟨hx, by simpa using hn⟩
    | cons r rs ih =>
      intro xs s hs hx hw hn
      apply (pairs_replay (2 ^ rs.length) hs r (hw r (by simp)) xs hx
        (by simpa [pow_succ, Nat.mul_comm] using hn)).bind
      rintro ys t ht st ⟨hy, hl⟩
      exact ih ys t ht hy (fun x h => (hw x (by simp [h])).lift st) hl
  unfold Whir.novelEval
  apply (go what cs s hs hc hw hn).bind
  rintro ys t ht _ ⟨hy, hl⟩
  cases ys with
  | nil => contradiction
  | cons v vs => exact Replay.pure ht (hy v (by simp))

theorem atPoint_replay {s : Builder} (hs : Allocated s) (g : Whir.Glued) (point : List Val)
    (hl : ValBound g.lam s) (ho : ListBound g.ood s) (hw : ∀ o ∈ g.what, ListBound o s)
    (hg : ListBound g.weights s) (hp : ListBound point s)
    (hn : g.ood.length = (point.drop g.start).length) :
    Replay s (g.atPoint point) ValBound := by
  have hd : ListBound (point.drop g.start) s := fun x h => hp x (List.mem_of_mem_drop h)
  unfold Whir.Glued.atPoint
  dsimp only
  apply (Replay.forIn hs (P := ValBound) (fun _ e => by cases e) ?outer).bind
  · intro induced t ht st hi
    apply (eqEval_replay ht g.ood _ (listBound_grow ho st.size) (listBound_grow hd st.size) hn).bind
    intro e u hu tu he
    apply (mul_replay hu g.lam induced (valBound_grow hl (st.size.trans tu.size)) (hi.lift tu)).bind
    intro li v hv uv hli
    apply (add_replay hv e li (he.lift uv) hli).bind
    intro a x hx vx ha
    exact mul_replay hx g.lam a (valBound_grow hl ((st.size.trans tu.size).trans (uv.size.trans vx.size))) ha
  case outer =>
    rintro ⟨coords, weight⟩ hm induced t ht st hi
    obtain ⟨hcm, hwm⟩ := List.of_mem_zip hm
    dsimp only
    apply (Replay.forIn ht (P := ValBound) (valBound_grow (hg _ hwm) st) ?inner).bind
    · intro v u hu tu hv
      apply (add_replay hu induced v (hi.lift tu) hv).bind
      intro x u' hu' _ hx
      exact Replay.pure hu' hx
    case inner =>
      rintro ⟨r, x⟩ hrx acc u hu tu ha
      obtain ⟨hr, hx⟩ := List.of_mem_zip hrx
      dsimp only
      apply (add_replay hu (.constant 1) x (fun _ e => by cases e)
        (valBound_grow (hw coords hcm x hx) (st.trans tu))).bind
      intro a u₁ hu₁ e₁ ha'
      apply (mul_replay hu₁ r a (valBound_grow (hd r hr) ((st.trans tu).trans e₁.size)) ha').bind
      intro b u₂ hu₂ e₂ hb
      apply (add_replay hu₂ (.constant 1) b (fun _ e => by cases e) hb).bind
      intro c u₃ hu₃ e₃ hc
      apply (mul_replay hu₃ acc c (((ha.lift e₁).lift e₂).lift e₃) hc).bind
      intro y u₄ hu₄ _ hy
      exact Replay.pure hu₄ hy

end VerifierCircuit.Proof
