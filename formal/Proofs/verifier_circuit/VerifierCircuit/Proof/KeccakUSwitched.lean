module

public import VerifierCircuit.Proof.KeccakUPad
public import VerifierCircuit.Proof.KeccakUSponge
public import VerifierCircuit.Proof.WalkAt
public import Spec.VerifierCircuit.Universal.Transcript

/-! # What the Keccak reduction needs from the switched sumcheck

A selector of a round reads as a bit. The stock sumcheck runs the active rounds, and the inactive rounds give the
challenge zero. `activeOf` keeps the coordinates of the active rounds, and `ZerosOf` says that the coordinates of the
inactive rounds are zero. The rounds of the reduction are active, then inactive, then active (`middleBits`), so these
are `removeZeros` and `ZerosAt`.

The proofs of the reduction use the facts of the switched sumcheck through the structures `SwitchedExtract` and
`SwitchedRecords` here and `SwitchedHonest` in `KeccakUFamilies`, which also gives their instances. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)

/-- The entries of `xs` at the places where `bits` is true, in order. -/
def activeOf {α : Type} (bits : List Bool) (xs : List α) : List α :=
  (xs.zip bits).filterMap fun p => if p.2 then some p.1 else none

/-- The entries of `xs` at the places where `bits` is false are zero. -/
def ZerosOf (bits : List Bool) (xs : List E) : Prop := ∀ p ∈ xs.zip bits, p.2 = false → p.1 = 0

/-- The value of a bit as a selector. -/
def bitValue (b : Bool) : E := if b then 1 else 0

/-- `a` active rounds, `d` inactive rounds, `b` active rounds. -/
def middleBits (a d b : Nat) : List Bool := List.replicate a true ++ List.replicate d false ++ List.replicate b true

theorem activeOf_map {α β : Type} (bits : List Bool) (xs : List α) (f : α → β) :
    activeOf bits (xs.map f) = (activeOf bits xs).map f := by
  induction xs generalizing bits with
  | nil => simp [activeOf]
  | cons x xs ih =>
    cases bits with
    | nil => simp [activeOf]
    | cons b bits =>
      have := ih bits
      cases b <;> simp_all [activeOf]

private theorem activeOf_append {α : Type} (bits bits' : List Bool) (xs xs' : List α) (len : xs.length = bits.length) :
    activeOf (bits ++ bits') (xs ++ xs') = activeOf bits xs ++ activeOf bits' xs' := by
  simp [activeOf, List.zip_append len]

private theorem activeOf_replicate {α : Type} (b : Bool) (n : Nat) (xs : List α) (len : xs.length = n) :
    activeOf (List.replicate n b) xs = if b then xs else [] := by
  subst len
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp_all [activeOf, List.replicate_succ]

/-- The active entries of the middle pattern are the entries without the inactive ones. -/
theorem activeOf_middle (a d b : Nat) (xs : List E) (len : xs.length = a + d + b) :
    activeOf (middleBits a d b) xs = removeZeros a d xs := by
  have split : xs = xs.take a ++ (xs.drop a).take d ++ xs.drop (a + d) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have la : (xs.take a).length = a := by simp; omega
  have ld : ((xs.drop a).take d).length = d := by simp; omega
  have lb : (xs.drop (a + d)).length = b := by simp; omega
  conv_lhs => rw [split]
  rw [middleBits, activeOf_append _ _ _ _ (by simp [la, ld]), activeOf_append _ _ _ _ (by simp [la]),
    activeOf_replicate _ _ _ la, activeOf_replicate _ _ _ ld, activeOf_replicate _ _ _ lb]
  simp [removeZeros]

/-- The active entries of a constant list under the middle pattern. -/
theorem activeOf_middle_replicate {α : Type} (a d b : Nat) (x : α) :
    activeOf (middleBits a d b) (List.replicate (a + d + b) x) = List.replicate (a + b) x := by
  rw [middleBits,← List.replicate_append_replicate,← List.replicate_append_replicate,
    activeOf_append _ _ _ _ (by simp),activeOf_append _ _ _ _ (by simp),activeOf_replicate _ _ _ (by simp),
    activeOf_replicate _ _ _ (by simp),activeOf_replicate _ _ _ (by simp)]
  simp [List.replicate_append_replicate]

/-- Zeros at the inactive entries of the middle pattern. -/
theorem ZerosOf.middle {a d b : Nat} {xs : List E} (h : ZerosOf (middleBits a d b) xs) (len : xs.length = a + d + b) :
    ZerosAt a d xs := by
  refine ⟨by omega, List.ext_getElem (by simp; omega) fun i hi _ => ?_⟩
  simp only [List.length_take, List.length_drop] at hi
  have lt : a + i < xs.length := by omega
  have mem : (xs[a + i], false) ∈ xs.zip (middleBits a d b) := by
    rw [List.mem_iff_getElem]
    refine ⟨a + i, by simp [middleBits]; omega, ?_⟩
    simp only [List.getElem_zip, middleBits, List.getElem_append, List.getElem_replicate, List.length_append,
      List.length_replicate]
    split_ifs <;> first | omega | rfl
  simpa using h _ mem rfl

/-- Selector values of the middle pattern. -/
theorem middleBits_values (a d b : Nat) :
    (middleBits a d b).map bitValue = List.replicate a 1 ++ List.replicate d 0 ++ List.replicate b 1 := by
  simp [middleBits, bitValue, List.map_replicate]

theorem middleBits_length (a d b : Nat) : (middleBits a d b).length = a + d + b := by simp [middleBits]; omega

/-- The facts of the extract family of a walk with switched steps that the reduction uses (`CheckedAt` over the
active front words, `switchedExtract`). A present lemma carries over when the walk keeps the
units, two lemmas chain, the bounds and the conditions weaken, and the switched sumcheck runs the stock sumcheck over
its active rounds. -/
structure SwitchedExtract (At : ∀ {α β : Type}, (Word → UInt64) → Builder → Transcript → Walk α →
    VerifierProgram β → (α → β) → (α → Builder → Prop) → Prop → (α → Prop) → Prop) : Prop where
  ofChecked : ∀ {α β : Type} {w s t} {f : Walk α} {p : VerifierProgram β} {v B pre post},
    CheckedAt w s t f p v B pre post → KeepsUnits f → At w s t f p v B pre post
  bind : ∀ {α β γ δ : Type} {w s t} {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ}
    {k : γ → VerifierProgram δ} {v : α → γ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {mid : α → Prop} {post : β → Prop}, At w s t f p v B pre mid →
    (∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      At w b u (g a) (k (v a)) out C (pre ∧ mid a) post) → At w s t (f >>= g) (p >>= k) out C pre post
  imp : ∀ {α β : Type} {w s t} {f : Walk α} {p : VerifierProgram β} {v : α → β} {B C : α → Builder → Prop}
    {pre pre' : Prop} {post post' : α → Prop}, At w s t f p v B pre post → (∀ a b, B a b → C a b) →
    (pre' → pre) → (∀ a, pre' → post a → post' a) → At w s t f p v C pre' post'
  sumcheck : ∀ {w s t} (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) (bits : List Bool),
    BaseWords w → Allocated s → Ready t s → ValBound claim s → (∀ r ∈ rounds, ValBound r.1 s
      ∧ ∀ x ∈ r.2, ValBound x s) →
    bits.length = rounds.length →
    At w s t (switchedSumcheck claim count rounds)
      (LeanVM.Protocol.Verifier.sumcheck (eval w claim) count (activeOf bits (rounds.map fun r => r.2.map (eval w))))
      (fun r => (activeOf bits (r.1.map (eval w)), eval w r.2))
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)
      (rounds.map (fun r => eval w r.1) = bits.map bitValue) (fun r => ZerosOf bits (r.1.map (eval w)))

/-- The records of the switched sumcheck. From a sponge with nothing pending, each round records with either cursor and
keeps the sponge in that state. -/
structure SwitchedRecords : Prop where
  sumcheck : ∀ {s t} (claim : Val) (count : Nat) (rounds : List (Val × Option Val)), Allocated s → Ready t s →
    t.sponge.pending = [] → ValBound claim s →
    (∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) →
    RecordingStage s t (switchedSumcheck claim count rounds)
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)

/-- The rounds of selectors with the coordinates of a point are bounded where the selectors and the point are. -/
theorem zipRounds_bound {b : Builder} {sels point : List Val} (hs : ∀ x ∈ sels, ValBound x b)
    (hp : ∀ x ∈ point, ValBound x b) : ∀ r ∈ sels.zip (point.map some), ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b := by
  intro r mem
  obtain ⟨h1, h2⟩ := List.of_mem_zip mem
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h2
  refine ⟨hs _ h1, fun x hx => ?_⟩
  rw [← e] at hx
  cases hx
  exact hp y hy

end VerifierCircuit.Proof
