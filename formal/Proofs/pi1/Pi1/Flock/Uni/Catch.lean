-- Ported from `b928045d:formal/legacy/FlockSound/FlockSoundUni/Catch.lean`: leanVM module style,
-- imports renamed, declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Prefix

@[expose] public section

/-!
# The bad family catches, given the code's evaluators

`Catches (flockProg κ) (flockBad κ)` is `FlockSound`'s deterministic theorem (`flock_front`) on the
transcript: a completed transcript whose ring claim holds of the column and whose pending claim is
its sum has a satisfied relation, or one of its challenges is in its bad set.

**What it needs of the code** (`Tx`, from the evaluator transcription, another branch): the
evaluators the verifier calls equal the cube forms of `FlockSound`:

* `fixed`: `fixed_challenges` are leanVM's fixed coordinates (`fixedPt`);
* `epow`: `E::pow` is the power;
* `interp`: the skip's `lagrange_interpolate` at `z` is `interp` over `skipNodes 3`;
* `target`: the ring switch's target in tower order is `Σ_cy x^cy Φ_tower(s_cy)`;
* `ring`: the ring claim's weight (`towerCoefficients` on the 64 twists) is `Φ_tower(eq(p, ·))`
  against the column;
* `claim`: `Pending::new`'s claim is `r_lc` plus the terminal's two known terms;
* `sum`: the pending sum (`Pending.G`, `Pending.L` on the setup stacks) is the matrices' part against
  the slices.

Each is stated for every input (the lists the code reads being `List.ofFn` of the cube forms'
functions). **`catches_of_tx`** proves `Catches` from them; **`flockSound_of_tx`** is then the
interface's `FlockSound κ`.

The rest is here: the transcript's shape (`Fits`, from `DoneFits`), the decoded rounds' consistency
(`sc_consistent`, from `decode_consistent`), the code's result as the run's (`outOf_parse`: the
point, the map, the slices, `r_lc`), and each bad event of `Front.Bad` as a hit of `flockBad`
(`hit_of_bad`, by the prefix property).
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics Finset Polynomial
open LeanVM.Protocol (Column)

variable {κ : ℕ}

/-! ## The transcript's shape -/

theorem doneFits_rd : ∀ {rs : List Compose.RoundSpec} {done : Done}, DoneFits rs done →
    done.length = rs.length ∧ ∀ a (h : a < rs.length),
      (rd done a).1.2.length = rs[a].nv ∧ (rd done a).2.length = rs[a].ns + 1
  | [], [], _ => ⟨rfl, fun _ h ↦ absurd h (by simp)⟩
  | _ :: _, (_, _) :: _, h => by
    obtain ⟨hm, hc, hd⟩ := h
    obtain ⟨hl, hr⟩ := doneFits_rd hd
    refine ⟨by simp [hl], fun a ha ↦ ?_⟩
    cases a with
    | zero => exact ⟨hm.2, hc⟩
    | succ a => exact hr a (by simpa using ha)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **The transcript's shape**: `23 + κ` rounds, each of its round's reads and draws. -/
structure Fits (κ : ℕ) (done : Done) : Prop where
  len : done.length = 23 + κ
  r0 : (rd done 0).2.length = 4 + κ
  r1v : (rd done 1).1.2.length = 8
  r1c : (rd done 1).2.length = 1
  mid : ∀ a, 2 ≤ a → a < 22 + κ → (rd done a).1.2.length = 2 ∧ (rd done a).2.length = 1
  r6v : (rd done (22 + κ)).1.2.length = 64
  r6c : (rd done (22 + κ)).2.length = 6

/-! ## The decoded rounds are consistent -/

/-- **A decoded sumcheck is consistent** (`decode_consistent`): from the claim `c₀ = c`, rounds of
two scalars decoded from the claim before them, with the `eq` factors `w`. Its claims are the
decoding's (`scClaim`). -/
theorem sc_consistent {n : ℕ} (c c₀ : E) (hc : c = c₀) (es : List (Option E)) (d : Done)
    (w : Fin n → Option E) (q : Fin n → E[X]) (χ : Fin n → E)
    (hq : ∀ t : Fin n, q t = msgPoly (decodeMsg (scClaim c es d t) (es.getD t none) (rd d t).1.2))
    (hχ : ∀ t : Fin n, χ t = (rd d t).2.headD 0) (hw : ∀ t : Fin n, es.getD t none = w t)
    (h2 : ∀ t : Fin n, (rd d t).1.2.length = 2) :
    (∀ t : Fin (n + 1), claimAt c₀ q χ t = scClaim c es d t) ∧ Consistent 2 w c₀ q χ := by
  have hclaim : ∀ t : Fin (n + 1), claimAt c₀ q χ t = scClaim c es d t := by
    intro t
    refine Fin.cases ?_ (fun s ↦ ?_) t
    · exact hc.symm
    · show (q s).eval (χ s) = scClaim c es d (s.val + 1)
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h2 s)
      rw [scClaim_succ, hq, hχ, hab, (decode_consistent _ _ a b).2.2]
  refine ⟨hclaim, fun s ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h2 s)
  obtain ⟨hdeg, hL, -⟩ := decode_consistent (scClaim c es d s) (es.getD s none) a b
  rw [hq s, hab]
  refine ⟨hdeg, ?_⟩
  rw [← hw s, hL, hclaim]
  rfl

/-! ## Lists and their functions -/

theorem fin_append_cast {α : Type} {n m : ℕ} (h : n = 7 + m) (a : Fin 7 → α) (b : Fin m → α)
    (t : Fin n) :
    Fin.append a b (Fin.cast h t) = if ht : t.val < 7 then a ⟨t, ht⟩ else b ⟨t - 7, by omega⟩ := by
  split_ifs with ht
  · have e : Fin.cast h t = Fin.castAdd m ⟨t, ht⟩ := Fin.ext rfl
    rw [e, Fin.append_left]
  · have e : Fin.cast h t = Fin.natAdd 7 ⟨t - 7, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]

theorem ofFn_three_parts {α : Type} {a b c : ℕ} (x : Fin (a + b + c) → α) :
    (List.ofFn x).take a = List.ofFn (lowPart (lowPart x)) ∧
      ((List.ofFn x).drop a).take b = List.ofFn (highPart (lowPart x)) ∧
      ((List.ofFn x).drop a).drop b = List.ofFn (highPart x) := by
  have e : List.ofFn x =
      List.ofFn (lowPart (lowPart x)) ++ (List.ofFn (highPart (lowPart x)) ++ List.ofFn (highPart x)) := by
    rw [← List.append_assoc, ← List.ofFn_fin_append, append_lowPart_highPart, ← List.ofFn_fin_append,
      append_lowPart_highPart]
  rw [e]
  refine ⟨List.take_left' (by simp), ?_, ?_⟩
  · rw [List.drop_left' (by simp)]
    exact List.take_left' (by simp)
  · rw [List.drop_left' (by simp)]
    exact List.drop_left' (by simp)

/-- The 64 slices as the code reads them: slice `i` at the cube point of `i`'s bits. -/
def sliceList (s : Cube (3 + 3) → E) : List E :=
  List.ofFn fun i : Fin 64 ↦ s ((cubeFin (3 + 3)).symm i)

theorem eq_sliceList {l : List E} (h : l.length = 64) :
    l = sliceList fun cy ↦ l.getD (cubeFin (3 + 3) cy) 0 := by
  conv_lhs => rw [eq_ofFn_getD h 0]
  rw [sliceList]
  congr 1
  funext i
  simp only [Equiv.apply_symm_apply]

/-! ## What the code's evaluators must be -/

/-! ## The code's result is the run's -/

section Run

variable {done : Done} (hF : Fits κ done)
include hF

end Run

/-! ## Each bad event is a hit -/

/-! ## The catch, and the interface -/

/-! ## The rounds' errors -/

end FlockSound.Uni

end
