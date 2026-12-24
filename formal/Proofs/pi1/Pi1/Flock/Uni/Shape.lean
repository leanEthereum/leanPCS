-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Decode

@[expose] public section

/-!
# Reads of a known length, and the sumcheck's claims by index

A read fitted to its length (`fitL`, `fitN`: padded or cut, the identity at the right length).

The sumcheck's decoding (`decodeSC`) is a fold over its rounds; `scClaim c es d t` is its running
claim before round `t`, by index (`scClaim_succ`), a function of the rounds before `t` only
(`scClaim_congr`), and `decodeSC_eq` reads the fold as the rounds' challenges and the last claim.

`rd d a` is round `a` of a transcript (`noRound` past its end).
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics

/-! ## Fitting a read to its length -/

/-- A round past the end of a transcript. -/
def noRound : UMsg × List E := ((none, []), [])

/-- **Round `a` of a transcript** (`noRound` past its end). -/
def rd (d : Done) (a : ℕ) : UMsg × List E := d.getD a noRound

/-! ## Transcripts by index -/

/-- Round `b` of the transcript dropped by `a` is round `a + b`. -/
theorem rd_drop (d : Done) (a b : ℕ) : rd (d.drop a) b = rd d (a + b) := by
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `rd` of an append reads the first transcript below its length. -/
theorem rd_append_left {d d' : Done} {a : ℕ} (h : a < d.length) : rd (d ++ d') a = rd d a := by
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- `rd` of an append reads the second transcript from the first's length on. -/
theorem rd_append_right {d d' : Done} {a : ℕ} (h : d.length ≤ a) :
    rd (d ++ d') a = rd d' (a - d.length) := by
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Taking `j` rounds does not change a round below `j`. -/
theorem rd_take {d : Done} {a j : ℕ} (h : a < j) : rd (d.take j) a = rd d a := by
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

/-- `rd` within the length is list indexing. -/
theorem rd_eq_getElem {d : Done} {a : ℕ} (h : a < d.length) : rd d a = d[a] := by
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- `headD` with default `0` is `getD` at index `0`. -/
theorem headD_eq_getD' (l : List E) : l.headD 0 = l.getD 0 0 := List.headD_eq_getD

/-- A list of length `n` is the `List.ofFn` of its entries. -/
theorem eq_ofFn_getD {α : Type} {l : List α} {n : ℕ} (h : l.length = n) (x : α) :
    l = List.ofFn fun i : Fin n ↦ l.getD i x := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-- Mapping a list of length `n` is `List.ofFn` of `g` at its entries. -/
theorem map_eq_ofFn {α β : Type} {l : List α} {n : ℕ} (h : l.length = n) (x : α) (g : α → β) :
    l.map g = List.ofFn fun i : Fin n ↦ g (l.getD i x) := by
  rw [eq_ofFn_getD h x, List.map_ofFn]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  congr 1
  funext i
  simp [Function.comp, i.isLt]

/-- Reversing `List.ofFn f` indexes `f` by `Fin.rev`. -/
theorem reverse_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn fun i ↦ f (Fin.rev i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp at h2
  omega

/-! ## The sumcheck's claims by index -/

/-- **The running claim before round `t`** of the decoded sumcheck from the claim `c`, its rounds'
`eq` factors `es` and its rounds' reads `d`. -/
def scClaim : E → List (Option E) → Done → ℕ → E
  | c, _, _, 0 => c
  | c, es, d, t + 1 =>
    scClaim (polyEval (decodeMsg c (es.headD none) (d.headD noRound).1.2) ((d.headD noRound).2.headD 0))
      es.tail d.tail t

/-- **One round of claims**: the message decoded from the claim before, at the round's challenge. -/
theorem scClaim_succ : ∀ (t : ℕ) (c : E) (es : List (Option E)) (d : Done),
    scClaim c es d (t + 1) =
      polyEval (decodeMsg (scClaim c es d t) (es.getD t none) (rd d t).1.2) ((rd d t).2.headD 0)
  | 0, c, es, d => by
    cases es <;> cases d <;> rfl
  | t + 1, c, es, d => by
    rw [scClaim, scClaim_succ t, scClaim]
    cases es <;> cases d <;> rfl

/-- **The claim before round `t` reads the rounds before `t` only.** -/
theorem scClaim_congr (c : E) (es : List (Option E)) {d d' : Done} :
    ∀ t : ℕ, (∀ v < t, rd d v = rd d' v) → scClaim c es d t = scClaim c es d' t
  | 0, _ => rfl
  | t + 1, h => by
    rw [scClaim_succ, scClaim_succ, scClaim_congr c es t fun v hv ↦ h v (by omega),
      h t (by omega)]

/-- **The decoded sumcheck** (`decodeSC`) of as many rounds as factors: the rounds' challenges and
the last claim. -/
theorem decodeSC_eq : ∀ (c : E) (es : List (Option E)) (d : Done), d.length = es.length →
    decodeSC c es d = (d.map fun r ↦ r.2.headD 0, scClaim c es d es.length)
  | c, [], [], _ => rfl
  | c, e :: es, r :: d, h => by
    have h' : d.length = es.length := by simpa using h
    simp only [decodeSC, decodeSC_eq _ es d h', List.map_cons, List.length_cons, scClaim,
      List.headD_cons, List.tail_cons]
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

end FlockSound.Uni

end
