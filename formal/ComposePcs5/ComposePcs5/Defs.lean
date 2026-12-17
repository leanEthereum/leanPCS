-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/ComposePcs/ComposePcs/Chain2.lean` of this repository (the wire, the proof, the chain) to v5z
-- (`docs/membership/V5Z.md` §2, `V5zCore.transcript5`, `formal/Statement5/PcsQuotient5/Reduction.lean`'s
-- `reduceWith5`): two commitments, `W` then `T`, one challenge after each, six values, then three challenges.
import ComposePcs.Pinned4
import Kc5.Rounds

/-!
# v5z's chain: the wire, the proof, the chain (shared definitions, WP-M)

The v5z proof carries **two commitments**, each a Merkle root and its out-of-domain answer: the witness table `W`
(`2^26` words, the `h, a` layout), then the quotient table `T` (`2^28`, the kernel layout); then six values
`X, C, Y, V, next_u, next_v`. The chain (`chainWith5`, the Statement's `reduceWith5` over Keccak-256) hashes

* the label (`labelOf5`, 134 bytes): the tag `membership-v5z` (14 bytes), the index commitment (its root, then its
  out-of-domain answer as 24 bytes), the statement's 64 bytes; `st₀`;
* `st₀ ‖ commitment W` (128 bytes): `st₁`, giving `α`;
* `st₁ ‖ commitment T` (128 bytes): `st₂`, giving `s`;
* `st₂ ‖ X ‖ C ‖ Y ‖ V ‖ next_u ‖ next_v` (224 bytes): `st₃`, giving `c₀`; `st₄ = H(st₃)`, `c₂₃`;
  `st₅ = H(st₄)`, `r`.

**The rounds** are `formal/Kc5`'s (`Kc5.State₁ … State₆`, on `Kc5.Params K`, an index `I`, the fixed `Y³`): `α`
(one challenge, `E1`), `s` (one, `D2 ≤ E1`), `(c₀, c₂₃, r)` (three, `3 |E|²`).
-/

set_option linter.unusedSectionVars false

namespace ComposePcs5

open Compose ComposePcs QuotientRpm

/-- The transcript's tag, the label's first fourteen bytes: `b"membership-v5z"` in ASCII
(`PcsQuotient5.protocolName5`). -/
def tag5 : List UInt8 :=
  [0x6d, 0x65, 0x6d, 0x62, 0x65, 0x72, 0x73, 0x68, 0x69, 0x70, 0x2d, 0x76, 0x35, 0x7a]

theorem length_tag5 : tag5.length = 14 := rfl

variable {K E : Type} [Field K] [DecidableEq K] [Field E] [Algebra K E]

/-- **What the chain and the rounds read besides the proof**: how the statement's 64 bytes are read as the eleven
pinned values (`decode`), how a field element is held as limbs (`limbs`), the fixed `Y³` of the copy identity and
the index (`σ_u, σ_v`: the setup's, public). -/
structure Wire5 (P : V5zCore.Kc5.Params K) (E : Type) [Field E] [Algebra K E] where
  decode : Vector UInt8 64 → V5zCore.Kc5.Params.Stmt K
  limbs : E ≃ Limbs
  Y3 : E
  I : Kc5.Index P

variable {P : V5zCore.Kc5.Params K} (W : Wire5 P E)

namespace Wire5

/-- A field element as the chain hashes it. -/
def word (x : E) : List UInt8 := scalarWord (W.limbs x)

/-- **A challenge**: the low 192 bits of the new state, as a field element. -/
def chal (st : Bytes32) : E := W.limbs.symm (stateLimbs st)

/-- The six values as the chain hashes them, in the order sent: `X, C, Y, V`, then `next_u`, `next_v`. -/
def valueWords (v : (Fin 4 → E) × E × E) : List UInt8 :=
  W.word (v.1 0) ++ W.word (v.1 1) ++ W.word (v.1 2) ++ W.word (v.1 3) ++ W.word v.2.1 ++ W.word v.2.2

/-- The chain's input after the six values. -/
def afterValues (st : Bytes32) (v : (Fin 4 → E) × E × E) : List UInt8 := st.toList ++ W.valueWords v

theorem word_injective : Function.Injective W.word := fun _ _ h =>
  W.limbs.injective (scalarWord_injective h)

@[simp] theorem length_word (x : E) : (W.word x).length = 32 := by simp [Wire5.word]

theorem valueWords_injective : Function.Injective W.valueWords := by
  intro a b h
  simp only [Wire5.valueWords] at h
  obtain ⟨h, h5⟩ := List.append_inj h (by simp)
  obtain ⟨h, h4⟩ := List.append_inj h (by simp)
  obtain ⟨h, h3⟩ := List.append_inj h (by simp)
  obtain ⟨h, h2⟩ := List.append_inj h (by simp)
  obtain ⟨h0, h1⟩ := List.append_inj h (by simp)
  refine Prod.ext (funext fun i => ?_) (Prod.ext (W.word_injective h4) (W.word_injective h5))
  fin_cases i
  · exact W.word_injective h0
  · exact W.word_injective h1
  · exact W.word_injective h2
  · exact W.word_injective h3

@[simp] theorem length_valueWords (v : (Fin 4 → E) × E × E) : (W.valueWords v).length = 192 := by
  simp [Wire5.valueWords]

@[simp] theorem length_afterValues (st : Bytes32) (v : (Fin 4 → E) × E × E) :
    (W.afterValues st v).length = 224 := by
  simp [Wire5.afterValues]

theorem take_afterValues (st : Bytes32) (v : (Fin 4 → E) × E × E) :
    (W.afterValues st v).take 32 = st.toList := by
  simp [Wire5.afterValues]

theorem afterValues_injective {st st' : Bytes32} {v v' : (Fin 4 → E) × E × E}
    (h : W.afterValues st v = W.afterValues st' v') : st = st' ∧ v = v' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp h1, W.valueWords_injective h2⟩

end Wire5

/-! ## The proof, the chain -/

/-- **A v5z reduction proof with two real commitments**: the statement's 64 bytes, the two commitments (each a root
and its out-of-domain answer: `W`'s, `T`'s), the six values (`X, C, Y, V`; `next_u`, `next_v`), and the index
commitment (`ir`, `io`: the setup's, not the prover's; the experiments that compute it set it). -/
structure RootProof5 (E : Type) where
  stmt : Vector UInt8 64
  rW : Bytes32
  oW : E
  rT : Bytes32
  oT : E
  v : (Fin 4 → E) × E × E
  ir : Bytes32
  io : E

/-- The label's data. -/
def RootProof5.pre (π : RootProof5 E) : Pre E := (π.ir, π.io, π.stmt)

/-- `W`'s commitment. -/
def RootProof5.comW (π : RootProof5 E) : Com E := (π.rW, π.oW)

/-- `T`'s commitment. -/
def RootProof5.comT (π : RootProof5 E) : Com E := (π.rT, π.oT)

/-- **The chain's five challenges**: `α` (after `W`), `s` (after `T`), `c₀`, `c₂₃`, `r` (after the values). -/
structure Chals5 (E : Type) where
  α : E
  s : E
  c0 : E
  c23 : E
  r : E

/-- **The label** (`label5`, `Reduction.lean`): the tag, the index root, its out-of-domain answer as 24 bytes, the
statement's 64 bytes. -/
def labelOf5 (pre : Pre E) : List UInt8 :=
  tag5 ++ pre.1.toList ++ (W.word pre.2.1).drop 8 ++ pre.2.2.toList

/-- A commitment as the chain hashes it: the root's half-words, then the out-of-domain answer's word. -/
def commitWords5 (c : Com E) : List UInt8 := halfWords c.1 ++ W.word c.2

/-- The chain's input after a commitment: the state, then the commitment's words. -/
def afterC5 (st : Bytes32) (c : Com E) : List UInt8 := st.toList ++ commitWords5 W c

/-- **The chain** of `reduceWith5` over a hash `H` in any monad: the label; `W`'s commitment after the seed (`α`);
`T`'s commitment (`s`); the six values (`c₀`); two more states (`c₂₃`, `r`). -/
def chainWith5 {m : Type → Type} [Monad m] (H : List UInt8 → m Bytes32) (π : RootProof5 E) :
    m (Chals5 E) := do
  let st₀ ← H (labelOf5 W π.pre)
  let st₁ ← H (afterC5 W st₀ π.comW)
  let st₂ ← H (afterC5 W st₁ π.comT)
  let st₃ ← H (W.afterValues st₂ π.v)
  let st₄ ← H st₃.toList
  let st₅ ← H st₄.toList
  pure ⟨W.chal st₁, W.chal st₂, W.chal st₃, W.chal st₄, W.chal st₅⟩

/-! ## The inputs' lengths and injectivity -/

section Bytes

@[simp] theorem length_labelOf5 (pre : Pre E) : (labelOf5 W pre).length = 134 := by
  simp [labelOf5, length_tag5, Wire5.word, scalarWord]

@[simp] theorem length_commitWords5 (c : Com E) : (commitWords5 W c).length = 96 := by
  simp [commitWords5]

@[simp] theorem length_afterC5 (st : Bytes32) (c : Com E) : (afterC5 W st c).length = 128 := by
  simp [afterC5]

theorem word5_eq_drop (x : E) : W.word x = List.replicate 8 0 ++ (W.word x).drop 8 := by
  simp [Wire5.word, scalarWord]

theorem labelOf5_injective {pre pre' : Pre E} (h : labelOf5 W pre = labelOf5 W pre') : pre = pre' := by
  obtain ⟨ir, io, sb⟩ := pre
  obtain ⟨ir', io', sb'⟩ := pre'
  simp only [labelOf5, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h3⟩ := List.append_inj h (by simp)
  have e : W.word io = W.word io' := by rw [word5_eq_drop W io, word5_eq_drop W io', h2]
  rw [Vector.toList_inj.mp h1, W.word_injective e, Vector.toList_inj.mp h3]

theorem commitWords5_injective {c c' : Com E} (h : commitWords5 W c = commitWords5 W c') : c = c' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact Prod.ext (halfWords_injective h1) (W.word_injective h2)

theorem afterC5_injective {st st' : Bytes32} {c c' : Com E} (h : afterC5 W st c = afterC5 W st' c') :
    st = st' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp h1, commitWords5_injective W h2⟩

theorem take_afterC5 (st : Bytes32) (c : Com E) : (afterC5 W st c).take 32 = st.toList := by
  simp [afterC5]

theorem rootPart_afterC5 (st : Bytes32) (c : Com E) :
    ((afterC5 W st c).drop 32).take 64 = halfWords c.1 := by
  simp [afterC5, commitWords5]

end Bytes

end ComposePcs5
