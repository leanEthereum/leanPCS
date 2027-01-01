module

public import VerifierCircuit.Proof.ComposeSerialize
public import VerifierCircuit.Proof.WalkRunU
public import Spec.VerifierCircuit.Universal.Serialize

/-! # The serializer of a circuit with switched steps

`rawTokensU` gives the tokens of `Universal.Encoding.tokens` at raw words. They are the bytes of the active front
words (`activeWords`, as `FrontRunU` reads them), then the back tokens. `serializeU_raw` and `serializeU_honest` are
`serialize_raw` and `serialize_honest` with the units. The back tokens enter only through `BackReads`, which the paths
of the openings satisfy (`backReads`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The back tokens of `e` as `Universal.Encoding.tokens` reads them with `read`. -/
def backTokens (e : Universal.Encoding) (read : Spec.VerifierCircuit.Word → Option UInt64) :
    Option (List (List Token)) :=
  e.openings.toList.mapM fun o => do openingTokens (← o.pathsAt read)

/-- The back tokens read only the words of the openings. A new form of the back part proves this structure again. -/
structure BackReads (e : Universal.Encoding) : Prop where
  congr {f g : Spec.VerifierCircuit.Word → Option UInt64} : (∀ o ∈ e.openings, OpeningWords o (fun i => f i = g i)) →
    backTokens e f = backTokens e g

theorem mapM_congr {α β : Type} {f g : α → Option β} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.mapM_cons, h a (by simp), ih (fun x hx => h x (.tail _ hx))]

/-- The paths of the openings read only their words. -/
theorem backReads (e : Universal.Encoding) : BackReads e :=
  ⟨fun eq => mapM_congr _ fun o ho => by rw [pathsAt_congr o (eq o (Array.mem_toList_iff.mp ho))]⟩

/-- The words that the serializer reads, which are the words of the present encoding and the cells of the selector
of each unit. -/
def EncodingWordsU (e : Universal.Encoding) (P : Spec.VerifierCircuit.Word → Prop) : Prop :=
  EncodingWords e.toEncoding P ∧ ∀ x ∈ e.units, ∀ c ∈ x.2.2.cells, ∀ i ∈ c.toList, P i

/-- `EncodingWordsU` of `P` gives it for each `Q` that `P` implies. -/
theorem EncodingWordsU.imp {e : Universal.Encoding} {P Q : Spec.VerifierCircuit.Word → Prop} (h : EncodingWordsU e P)
    (f : ∀ i, P i → Q i) : EncodingWordsU e Q :=
  ⟨h.1.imp f, fun x hx c hc i hi => f _ (h.2 x hx c hc i hi)⟩

/-- The tokens of `e` at raw words. The bytes of the active front words come first, then the back tokens. -/
def rawTokensU (e : Universal.Encoding) (w : Spec.VerifierCircuit.Word → UInt64) : Option (List Token) := do
  let back ← backTokens e (some ∘ w)
  return ⟨.front, frontBytes w (activeWords w e.units.toList 0 e.front.toList)⟩ :: back.flatten

theorem mapM_reads {α β : Type} {f : α → Option β} {g : α → β} (xs : List α)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) :=
  (mapM_congr xs h).trans List.mapM_pure

private theorem ext_reads {read : Spec.VerifierCircuit.Word → Option UInt64} {w : Spec.VerifierCircuit.Word → UInt64}
    (c : Ext)
    (h : ∀ i ∈ c.toList, read i = some (w i)) : c.mapM read = some (c.map w) := by
  have lift : Array.toList <$> (Vector.toArray <$> c.mapM read) = c.toList.mapM read := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  rw [mapM_reads _ h] at lift
  cases hc : c.mapM read with
  | none => simp [hc] at lift
  | some y =>
    simp only [hc] at lift
    exact congrArg some (Vector.toList_inj.mp (by rw [Vector.toList_map]; exact Option.some.inj lift))

/-- A value reads as `eval` where its cells read as `w`. -/
theorem encodingValue_reads (e : Universal.Encoding) (cells : Array UInt64) (w : Spec.VerifierCircuit.Word → UInt64)
    (v : Val)
    (h : ∀ c ∈ v.cells, ∀ i ∈ c.toList, e.read cells i = some (w i)) : e.value cells v = some (eval w v) := by
  obtain ⟨_ | c, offset⟩ := v
  · simp [Universal.Encoding.value, eval]
  · simp [Universal.Encoding.value, eval, ext_reads c (h c rfl), readExt]

end VerifierCircuit.Proof
