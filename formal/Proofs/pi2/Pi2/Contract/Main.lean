module

public import Pi2.Contract.Entry
public import Security.Contracts

/-!
# The contract is the verifier

From the facts a replay establishes of a deployed graph (`Facts`, decided by evaluation in the kernel), and the two
facts about the deployment that only the Keccak-f[1600] and `GF(2^64)` arithmetic of the circuit give (the instance's
verifier view and seed, `Deployed`), the contract returns, on every calldata, what the verifier returns
(`contract_eq_verifyFrame`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-! ## The claims the replay packs -/

/-- A claim on a commitment the stream carries, at its root's position, with its answer's node. -/
def claimOfR (rootPos ood : Nat) (c : List Nat × Nat) : Evm.Claim :=
  ⟨.calldata (base + rootPos), .calldata (base + rootPos + 32), .node ood, c.1.map .node, .node c.2⟩

/-- **The claims the contract packs**, from the replay: `W`, the setup (its words constants), `Q`, `W`'s second. -/
def claimsOfR (R : ReducedR) (setup : Nat × Nat × Nat) : List Evm.Claim :=
  [claimOfR R.head.witnessRoot R.head.witnessOod R.witness,
    ⟨.const setup.1, .const setup.2.1, .const setup.2.2, R.setup.1.map .node, .node R.setup.2⟩,
    claimOfR R.head.quotientRoot R.head.quotientOod R.quotient] ++
    (R.witness2.map (claimOfR R.head.witnessRoot R.head.witnessOod)).toList

/-- **What a replay establishes of a deployed graph**, decided in the kernel. -/
structure Facts (fold : Fold) (L : List Node) (spec : VerifierSpec) (R : ReducedR) (rsF : RS)
    (setup : Nat × Nat × Nat) : Prop where
  replayable : Replayable fold.graph L
  replay : verifyR (Index.of L) spec = some (R, rsF)
  values : spec.fold = .values
  reads : ∀ r ∈ spec.reads, r = .hash
  logRow : 1 ≤ spec.logRow
  inputLen : fold.graph.inputLen = base + rsF.cursor
  keyLen : fold.graph.keyLen = 32
  msgLen : fold.graph.msgLen = 32
  seedLen : fold.graph.seedLen = base
  zero : fold.graph.zero = []
  nonzero : fold.graph.nonzero = rsF.nonzero
  nonzeroWord : ∀ i ∈ rsF.nonzero, isWord L i = true
  given : fold.graph.given = (base, R.head.hashes.length)
  hashes : R.head.hashes = (List.range R.head.hashes.length).map (40 * ·)
  claims : fold.graph.claims = claimsOfR R setup
  setupBytes : wordBytes (setup.1 % wordModulus) ++
    wordBytes ((setup.2.1 % wordModulus >>> 192 <<< 192) ||| setup.2.2 % wordModulus) =
      LeanPcs.digestBytes (referenceInstance fold).setup.root ++ elementBytes (referenceInstance fold).setup.oodValue
  calls : (referenceInstance fold).pi1Calls = []

/-- **The deployment's facts the kernel does not evaluate**: the instance's verifier view (`VerifierSpec.of` of the
circuit, by `GF(2^64)` arithmetic) is `spec`, and the graph's seed prefix is the transcript's name and the instance's
IV (Keccak-256 of the circuit's encoding). Evaluated by `lake exe pi2-contract-check`. -/
def Deployed (fold : Fold) (spec : VerifierSpec) : Prop :=
  (referenceInstance fold).spec = spec ∧ fold.graph.seedPrefix = spec.fold.name ++ (referenceInstance fold).iv

/-! ## The contract, unfolded -/

theorem mapM_id {α β : Type} (f : α → Id β) (l : List α) : Id.run (l.mapM f) = l.map (fun a ↦ Id.run (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact congrArg (List.cons _) ih

/-- **A graph's run**: the entry, the values required nonzero, the statement of the given hashes and of the claims
it packs. -/
theorem run_eq (g : Graph) (hz : g.zero = []) (d : Bytes) : Evm.run g d =
    if entryOk g d = true ∧ (g.nonzero.all fun i ↦ W g d i != 0) = true then
      some (Frame.h40 Frame.statementTag (bytesAt d g.given.1 (40 * g.given.2) ++
        (g.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals g d) c)).flatten))
    else none := by
  unfold Evm.run runWith
  by_cases he : entryOk g d = true
  · simp only [he, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_nil, true_and,
      Bool.not_true, Bool.false_or, Id.run_bind]
    have hv : (evalWith keccakPerm g d).run = vals g d := rfl
    rw [hv]
    by_cases hw : (g.nonzero.all fun i ↦ W g d i != 0) = true
    · have hw' : (g.nonzero.all fun i ↦ wordAt (vals g d) i != 0) = true := hw
      simp only [hw', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw]
      show some (Id.run (Frame.h40With keccakPerm _ (_ ++ (Id.run (g.claims.mapM fun c ↦
        Frame.claimHashWith keccakPerm (claimBytes d (vals g d) c))).flatten))) = _
      rw [mapM_id]
      rfl
    · have hw' : (g.nonzero.all fun i ↦ wordAt (vals g d) i != 0) = false := by
        simpa [W] using hw
      simp only [hw', Bool.not_false, ↓reduceIte, hw]
      rfl
  · simp only [he, Bool.false_eq_true, false_and, ↓reduceIte, Bool.not_false]
    rfl

/-! ## The verifier, unfolded -/

/-- **The verifier's run** on calldata: its claim's checks, the reduction then `finish` on the stream from the seed,
the statement of the claim hashes the stream carries and of the claims it encodes. -/
theorem verifyFrame_eq (fold : Fold) {spec : VerifierSpec} (hspec : (referenceInstance fold).spec = spec)
    (d : Bytes) : verifyFrame fold d = match publicInputOf (d.take base) with
      | none => none
      | some pi => (runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
          (Chan.init (keccak256 (spec.fold.name ++ (referenceInstance fold).iv ++ d.take base)) (d.drop base))).map
          fun p ↦ Frame.statementOfHashes (p.1.hashes ++ ((referenceInstance fold).claims p.1).map Frame.claimHash) := by
  unfold verifyFrame Spec.Pi2.verifyFrameWith Instance.verifyFrameWith Instance.verifyWith
  rw [hspec]
  rcases publicInputOf (d.take base) with _ | pi
  · rfl
  · show (match (runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
        (Chan.init (keccak256 (spec.fold.name ++ (referenceInstance fold).iv ++ d.take base)) (d.drop base))).map
          (·.1) with
        | none => none
        | some reduced => some (Id.run (Frame.statementOfHashesWith keccakPerm (reduced.hashes ++
            Id.run (((referenceInstance fold).claims reduced).mapM (Frame.claimHashWith keccakPerm)))))) = _
    dsimp only
    generalize runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
        (Chan.init (keccak256 (spec.fold.name ++ (referenceInstance fold).iv ++ d.take base)) (d.drop base)) = o
    rcases o with _ | ⟨r, c⟩
    · rfl
    · simp only [Option.map_some]
      rw [mapM_id]
      rfl

/-! ## The leaves -/

namespace Ctx

variable (C : Ctx)

/-- The eight bytes at an offset of the calldata: an 8-byte word node, its element. -/
theorem word8_at {i o : Nat} (h : C.L[i]? = some (.calldata o 8)) (ho : o + 8 ≤ C.d.length) :
    C.Is i (ofK (Pi2.beK ((C.d.drop o).take 8))) := by
  refine ⟨?_, by simp [isWord, h]⟩
  have hl : ((C.d.drop o).take 8).length = 8 := by simp; omega
  rw [Ctx.V, Base.Evm.V, W_calldata C.hg C.d h, bytesAt_eq ho, toE_calldata8 hl]
  rfl

/-- **The public input's words** are the message's calldata nodes. -/
theorem statementR_is : Holds (statementR C.ix) fun st ↦ C.IsL st (statementWords ((C.d.take base).drop 34)) := by
  refine holds_mapM _ fun k hk i hi ↦ ?_
  have hk4 : k < 4 := List.mem_range.mp hk
  have hl := look_spec C.hix hi
  have e : slice ((C.d.take base).drop 34) (8 * k) (8 * k + 8) = (C.d.drop (2 + keyBytes + 8 * k)).take 8 := by
    simp only [slice, Nat.add_sub_cancel_left, List.drop_take, List.take_take, List.drop_drop]
    rw [show min 8 (base - 34 - 8 * k) = 8 by simp [base, claimBytesLen, keyBytes, msgBytes]; omega,
      show 2 + keyBytes + 8 * k = 34 + 8 * k from rfl]
  rw [e]
  exact C.word8_at hl (by have := C.hd; simp [base, claimBytesLen, keyBytes, msgBytes] at this ⊢; omega)

/-- **The seed**: the seed node's state is Keccak-256 of the name, the IV and the resolved claim. -/
theorem W_seed {i : Nat} (h : C.L[i]? = some .seed) {pre : Bytes} (hpre : C.g.seedPrefix = pre)
    (hlen : C.g.seedLen = base) :
    wordBytes (C.W i) = keccak256 (pre ++ C.d.take base) := by
  have hw : C.W i = beNat ((rateBytes (Id.run (keccakStateWith keccakPerm
      (C.g.seedPrefix ++ bytesAt C.d 0 C.g.seedLen)))).take 32) := by
    rw [Ctx.W, Base.Evm.W, wordAt, vals_seed C.hg C.d h]
    rfl
  rw [hw, wordBytes_beNat (by simp), hpre, hlen, bytesAt_eq (by simpa using C.hd), List.drop_zero]
  show _ = LeanVM.Protocol.KeccakHash.digestBytes (Id.run (LeanVM.Protocol.KeccakHash.keccak256With keccakPerm _))
  rw [digestBytes_keccak256]

end Ctx

end Pi2.Contract

end
