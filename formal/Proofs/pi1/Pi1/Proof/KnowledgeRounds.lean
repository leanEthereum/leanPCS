module

public import Pi1.Proof.KnowledgeWon
public import Pi2.Chain.Defs
public import Pi1.Proof.Pi1

/-!
# π1's rounds and their states

π1's transcript in rounds of the chain (`roundsOf`) is `C1` with the bytecode's point and value and the draw of
`α, ζ, γ, u, v`, `C2` and the draw of `t, η`, six bus rounds of three values and the draw of `r, λ`, `a` and `ρ`, a
cubic round for each row variable with the cover and `ξ` of each table after its last one, and a quadratic round for
each slot variable.

The state of a round is lost (`Lost`) when the cells that the extractor decodes from `C1` are not a witness of the
circuit or the bytecode's value is false. After the first round it is the front's `Good`, after the second the
tail's true start, and in the tail the tail's `Won`. `post` turns into the next round's `pre`
(**`pre_post`**).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi2.Rounds
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain (Words)
open Spec.VerifierCircuit (Circuit)

/-- The first `n` challenges of a list, padded with zeros. -/
def pad (n : ℕ) (c : List E) : List E := (List.range n).map (c.getD · 0)

theorem length_pad (n : ℕ) (c : List E) : (pad n c).length = n := by simp [pad]

theorem pad_of_length {n : ℕ} {c : List E} (h : c.length = n) : pad n c = c := by
  subst h
  refine List.ext_getElem (length_pad _ _) fun i h1 h2 ↦ ?_
  simp [pad, List.getElem?_eq_getElem h2]

/-- Round `j` of π1 at a layout, in order `C1` and the bytecode's point and value, `C2`, six bus rounds, `a`, the row
rounds with the cover of each table after its last one, the slot rounds. -/
def roundAt (L : Layout) (j : ℕ) : RoundSpec :=
  if j = 0 then ⟨true, L.bytecode.vars + 1, 4⟩ else if j = 1 then ⟨true, 0, 1⟩ else if j < 8 then ⟨false, 3, 1⟩
  else if j = 8 then ⟨false, 2, 0⟩ else if j < 9 + L.rows + L.packs.tables.length then ⟨false, 3, 0⟩
  else ⟨false, 2, 0⟩

/-- **π1's rounds** at a layout. -/
def roundsOf (L : Layout) : List RoundSpec :=
  (List.range (9 + L.rows + L.packs.tables.length + L.slots)).map (roundAt L)

/-- The words of a commitment as a function, zero past them. -/
def wordsOf : Option Words → ℕ → K
  | some w, x => w.2.toList.getD x 0
  | none, _ => 0

/-- The challenges of tail round `k`, two in a bus round and one after. -/
def tailCount (k : ℕ) : ℕ := if k < 6 then 2 else 1

/-- The tail's challenges of the opened tail rounds `q`. -/
def tailChals (q : Op Words) : List E := q.zipIdx.flatMap fun (r, k) ↦ pad (tailCount k) r.2

/-- The tail round of the tail's challenge `i`. -/
def tailRound (i : ℕ) : ℕ := if i < 12 then i / 2 else i - 6

/-- The tail's prover of the messages `ms` of the tail rounds. -/
def proverOf (ms : List (List E)) (l : List E) : List E := ms.getD (tailRound l.length) []

variable (c : Circuit) (s : Setup)

/-- The ports of the statement `st` and the values of round `0`. -/
def portsAt (st : Spec.Bytes) (vals : List E) : List E :=
  Spec.Record.publicWords st ++ pad (s.layout.bytecode.vars + 1) vals

/-- The bytecode's value that round `0` sends is the bytecode term of `F` at its point. -/
def BytecodeTrue (ports : List E) : Prop :=
  ports.getLastD 0 = ∑ i ∈ range (2 ^ s.layout.bytecode.vars),
    eqAt ((ports.drop inputPorts).dropLast) i * ofK (s.fixed.getD (s.layout.bytecode.offset + i) 0)

/-- **The start is lost** when the cells that the extractor decodes from the words `w1` of `C1` are not a witness of the
circuit for the ports, or the bytecode's value is false. -/
def Lost (st : Spec.Bytes) (w1 : Option Words) (vals : List E) : Prop :=
  ¬ c.Satisfied (witnessOf c s.layout (baseWords s (wordsOf w1)) (portsAt s st vals)) (portWords (portsAt s st vals)) ∨
    ¬ BytecodeTrue s (portsAt s st vals)

/-- Round `0`'s opened message, `mm` before round `1`. -/
def firstOf (p : Op Words) (mm : Option Words × List E) : Option Words × List E := (p.headD (mm, [])).1

/-- The first seven challenges. -/
def frontOf (p : Op Words) : List E := pad 5 (p.getD 0 default).2 ++ pad 2 (p.getD 1 default).2

/-- The tail after the opened rounds `p`. -/
def tailAfter (st : Spec.Bytes) (p : Op Words) (mm : Option Words × List E) : Tail :=
  tailAt s (portsAt s st (firstOf p mm).2) (wordsOf (firstOf p mm).1) (fun _ ↦ wordsOf (p.getD 1 default).1.1)
    (frontOf p)

/-- The tail's prover of the opened tail rounds and the current message. -/
def proverAfter (p : Op Words) (mm : Option Words × List E) : List E → List E :=
  proverOf ((p.drop 2).map (·.1.2) ++ [mm.2])

/-- **The state before a round's challenges.** -/
def pre (st : Spec.Bytes) (p : Op Words) (mm : Option Words × List E) : Prop :=
  let first := firstOf p mm
  let ports := portsAt s st first.2
  ¬ Lost c s st first.1 first.2 ∨
    if p.length = 0 then False
    else if p.length = 1 then
      BytecodeTrue s ports ∧ Good s ports (wordsOf first.1) (fun _ ↦ wordsOf mm.1) (pad 5 (p.getD 0 default).2)
    else Tail.Won (tailAfter s st p mm) (tailChals (p.drop 2)) (proverAfter p mm)

/-- **The state after a round's challenges.** -/
def post (st : Spec.Bytes) (p : Op Words) (mm : Option Words × List E) (ch : List E) : Prop :=
  let first := firstOf p mm
  let ports := portsAt s st first.2
  ¬ Lost c s st first.1 first.2 ∨
    if p.length = 0 then
      ∃ W2 : ℕ → K, BytecodeTrue s ports ∧ Good s ports (wordsOf first.1) (fun _ ↦ W2) (pad 5 ch)
    else if p.length = 1 then
      StartTrue s ports (wordsOf first.1) (fun _ ↦ wordsOf mm.1) (pad 5 (p.getD 0 default).2 ++ pad 2 ch)
    else Tail.Won (tailAfter s st p mm) (tailChals (p.drop 2) ++ pad (tailCount (p.length - 2)) ch)
      (proverAfter p mm)


/-! ## `post` turns into the next round's `pre` -/

theorem firstOf_snoc (p : Op Words) (m m' : Option Words × List E) (ch : List E) :
    firstOf (p ++ [(m, ch)]) m' = firstOf p m := by
  cases p <;> rfl

/-- The challenges before tail round `k`. -/
def chalsBefore (k : ℕ) : ℕ := if k ≤ 6 then 2 * k else k + 6

theorem chalsBefore_succ (k : ℕ) : chalsBefore (k + 1) = chalsBefore k + tailCount k := by
  unfold chalsBefore tailCount
  split_ifs <;> omega

theorem tailChals_snoc (q : Op Words) (x : (Option Words × List E) × List E) :
    tailChals (q ++ [x]) = tailChals q ++ pad (tailCount q.length) x.2 := by
  simp [tailChals, List.zipIdx_append]

theorem length_tailChals : ∀ q : Op Words, (tailChals q).length = chalsBefore q.length := by
  intro q
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [tailChals_snoc, List.length_append, ih, length_pad, List.length_append, List.length_singleton,
      chalsBefore_succ]

theorem tailRound_lt {k i : ℕ} (h : i < chalsBefore (k + 1)) : tailRound i < k + 1 := by
  unfold tailRound
  unfold chalsBefore at h
  split_ifs at h ⊢ <;> omega

theorem drop_two_snoc {p : Op Words} (hp : 2 ≤ p.length) (x : (Option Words × List E) × List E) :
    (p ++ [x]).drop 2 = p.drop 2 ++ [x] := List.drop_append_of_le_length hp

variable {c s}

/-- **`post` turns into the next round's `pre`.** -/
theorem pre_post (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log) (st : Spec.Bytes)
    (p : Op Words) (m : Option Words × List E) (ch : List E)
    (m' : Option Words × List E) (h : pre c s st (p ++ [(m, ch)]) m') : post c s st p m ch := by
  unfold pre at h
  unfold post
  rw [firstOf_snoc] at h
  refine h.imp id fun h ↦ ?_
  rcases p with _ | ⟨p0, _ | ⟨p1, q⟩⟩
  · simp only [List.nil_append, List.length_singleton, List.length_nil, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    exact ⟨_, h⟩
  · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    by_contra hs
    refine Tail.not_won_nil _ (proverAfter [p0, (m, ch)] m') (tailOf_valid s _ hfits hp _ _) ?_ h
    simp only [StartTrue] at hs
    by_contra hn
    simp only [not_or, not_not] at hn
    exact hs hn
  · simp only [List.cons_append, List.length_cons, List.length_append,
      show ∀ n : ℕ, n + 1 + 1 ≠ 0 from fun _ ↦ by omega, show ∀ n : ℕ, n + 1 + 1 ≠ 1 from fun _ ↦ by omega,
      ↓reduceIte] at h ⊢
    have ht : tailAfter s st (p0 :: p1 :: (q ++ [(m, ch)])) m' = tailAfter s st (p0 :: p1 :: q) m := rfl
    rw [ht, show (p0 :: p1 :: (q ++ [(m, ch)])).drop 2 = q ++ [(m, ch)] from rfl, tailChals_snoc] at h
    refine (Tail.won_congr _ (tailOf_valid s _ hfits hp _ _) fun i hi ↦ ?_).mp h
    have hlen : (tailChals q ++ pad (tailCount q.length) ch).length = chalsBefore (q.length + 1) := by
      rw [List.length_append, length_tailChals, length_pad, chalsBefore_succ]
    have hr := tailRound_lt (hlen ▸ hi)
    unfold proverAfter proverOf
    rw [List.length_take, Nat.min_eq_left hi.le, show (p0 :: p1 :: (q ++ [(m, ch)])).drop 2 = q ++ [(m, ch)] from rfl,
      show (p0 :: p1 :: q).drop 2 = q from rfl, List.map_append, List.map_singleton,
      List.getD_append _ _ _ _ (by simpa using hr)]

end Pi1.Proof.Knowledge

end
