module

public import Pi2.Contract.Entry
public import Pi2.Contract.Block
public import LeanPCS.Security.Contracts
public import LeanPCS.Spec.Inner.Release
import Base.Facts

/-!
# The contract is the verifier

From the facts a replay establishes of a deployed graph (`Facts`, decided by evaluation in the kernel), and the two
facts about the deployment that only the Keccak-f[1600] and `GF(2^64)` arithmetic of the circuit give (the instance's
verifier view and seed, `Deployed`), the contract returns, on every calldata, what the verifier returns
(`contract_eq_verifyFrame`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm Spec.Field

/-! ## The claims the replay packs -/

/-- A claim on a commitment the stream carries, at its root's position. -/
def claimOfR (rootPos : Nat) (c : List Nat × Nat) : Evm.Claim :=
  ⟨.calldata (base + rootPos), .calldata (base + rootPos + 32), c.1.map .node, .node c.2⟩

/-- **The claims the contract packs**, from the replay: `W`, the setup (its root's two words constants), `Q`. -/
def claimsOfR (R : ReducedR) (setup : Nat × Nat) : List Evm.Claim :=
  [claimOfR R.head.witnessRoot R.witness, ⟨.const setup.1, .const setup.2, R.setup.1.map .node, .node R.setup.2⟩,
    claimOfR R.head.quotientRoot R.quotient]

/-- A root's two words in a contract: its first 32 bytes, then its last 8 bytes followed by zeros (`root_words`). -/
def rootWords (root : Spec.LeanPcs.Commitment) : Nat × Nat :=
  let bytes := Spec.LeanPcs.digestBytes root.root
  (beNat (bytes.take 32), beNat (bytes.drop 32 ++ List.replicate 24 0))

/-- **What a replay establishes of a deployed graph**, decided in the kernel. -/
structure Facts (root : Spec.LeanPcs.Commitment) (g : Graph) (L : List Node) (spec : VerifierSpec) (R : ReducedR)
    (rsF : RS) (setup : Nat × Nat) : Prop where
  replayable : Replayable g L
  replay : verifyR (Index.of L) spec = some (R, rsF)
  reads : ∀ r ∈ spec.reads, r = .hash
  logRow : 2 ≤ spec.logRow
  inputLen : g.inputLen = base + rsF.cursor
  keyLen : g.keyLen = 32
  msgLen : g.msgLen = 32
  seedLen : g.seedLen = base
  zero : g.zero = []
  nonzero : g.nonzero = rsF.nonzero
  nonzeroWord : ∀ i ∈ rsF.nonzero, isWord L i = true
  given : g.given = (base, 3)
  hashes : R.head.hashes = [0, 40, 80]
  claims : g.claims = claimsOfR R setup
  setupBytes : wordBytes (setup.1 % wordModulus) ++ (wordBytes (setup.2 % wordModulus)).take 8 =
    Spec.LeanPcs.digestBytes root.root

/-- **The facts, as one evaluation**: the replay's run and every fact of `Facts` but the nodes' list. -/
def factsCheck (root : Spec.LeanPcs.Commitment) (g : Graph) (L : List Node) (spec : VerifierSpec)
    (setup : Nat × Nat) : Bool :=
  match verifyR (Index.of L) spec with
  | none => false
  | some (R, rsF) =>
    checkNodesAt (Index.of L) L g.kernels && spec.reads.all (· == .hash) &&
      decide (2 ≤ spec.logRow) && decide (g.inputLen = base + rsF.cursor) &&
      decide (g.keyLen = 32) && decide (g.msgLen = 32) && decide (g.seedLen = base) &&
      decide (g.zero = []) && decide (g.nonzero = rsF.nonzero) &&
          rsF.nonzero.all (isWordAt (Index.of L)) &&
      decide (g.given = (base, 3)) && decide (R.head.hashes = [0, 40, 80]) &&
      decide (g.claims = claimsOfR R setup) &&
      decide (wordBytes (setup.1 % wordModulus) ++ (wordBytes (setup.2 % wordModulus)).take 8 =
          Spec.LeanPcs.digestBytes root.root)

/-- A passing `factsCheck` gives the graph's `Facts`. -/
theorem facts_of_check {root : Spec.LeanPcs.Commitment} {g : Graph} {L : List Node} {spec : VerifierSpec}
    {setup : Nat × Nat} (hL : g.nodes.toList = L) (h : factsCheck root g L spec setup = true) :
    ∃ R rsF, Facts root g L spec R rsF setup := by
  unfold factsCheck at h
  rcases hv : verifyR (Index.of L) spec with _ | ⟨R, rsF⟩ <;> rw [hv] at h
  · cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hnodes, reads, logRow, inputLen, keyLen, msgLen, seedLen, zero, nonzero, hword, given, hashes, claims,
    setupBytes⟩ := h
  exact ⟨R, rsF, Replayable.of_check hL (checkNodes_of_at hnodes), hv, reads, logRow, inputLen, keyLen, msgLen,
    seedLen, zero, nonzero, fun i hi ↦ isWord_of_at (Index.of_sound L) (hword i hi), given, hashes, claims,
    setupBytes⟩

/-- **The deployment's facts the kernel does not evaluate**: the instance's verifier view (`VerifierSpec.of` of the
circuit, by `GF(2^64)` arithmetic) is `spec`, and the graph's seed prefix is the transcript's name and the instance's
IV. Evaluated by `lake exe pi2-release-check` (`formal/tools`).
-/
def Deployed (inst : Instance) (g : Graph) (spec : VerifierSpec) : Prop :=
  inst.spec = spec ∧ g.seedPrefix = spec.fold.name ++ inst.iv

/-! ## The contract, unfolded -/

/-- **A graph's run**: the entry, the values required nonzero, the statement of the given hashes and of the claims
it packs. -/
theorem run_eq (g : Graph) (hz : g.zero = []) (d : Bytes) : Evm.run g d =
    if entryOk g d = true ∧ (g.nonzero.all fun i ↦ W g d i != 0) = true then
      some (Frame.h40 Frame.statementTag (bytesAt d g.given.1 (40 * g.given.2) ++
        (g.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals g d) c)).flatten ++
        [(g.given.2 + g.claims.length).toUInt8]))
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
        Frame.claimHashWith keccakPerm (claimBytes d (vals g d) c))).flatten ++ _))) = _
      rw [Base.idMapM_list]
      rfl
    · have hw' : (g.nonzero.all fun i ↦ wordAt (vals g d) i != 0) = false := by
        simpa [W] using hw
      simp only [hw', Bool.not_false, ↓reduceIte, hw]
      rfl
  · simp only [he, Bool.false_eq_true, false_and, ↓reduceIte, Bool.not_false]
    rfl

/-! ## The verifier, unfolded -/

/-- The verifier's seed on calldata `d`: the chain's state of the name, the IV and the resolved claim. -/
def seedOn (inst : Instance) (spec : VerifierSpec) (d : Bytes) : Bytes :=
  Id.run (Spec.Chain.chainStateWith keccakPerm (spec.fold.name ++ (inst).iv ++ d.take base))

/-- **The verifier's run** on calldata: its claim's checks, the reduction then `finish` on the stream from the seed,
the statement of the claim hashes the stream carries and of the claims it encodes. -/
theorem verifyFrame_eq (inst : Instance) {spec : VerifierSpec} (hspec : inst.spec = spec)
    (d : Bytes) : inst.verifyFrame d = match publicInputOf (d.take base) with
      | none => none
      | some pi => (runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
          (Chan.init (seedOn inst spec d) (d.drop base))).map
          fun p ↦
              Frame.statementOfHashes (p.1.hashes ++ ((inst).claims p.1).map Frame.claimHash) := by
  unfold Instance.verifyFrame Instance.verifyFrameWith Instance.verifyWith
  rw [hspec]
  rcases publicInputOf (d.take base) with _ | pi
  · rfl
  · show (match (runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
        (Chan.init (seedOn inst spec d) (d.drop base))).map
          (·.1) with
        | none => none
        | some reduced => some (Id.run (Frame.statementOfHashesWith keccakPerm (reduced.hashes ++
            Id.run (((inst).claims reduced).mapM (Frame.claimHashWith keccakPerm)))))) = _
    dsimp only
    generalize runS (do let r ← reduceAnyWith keccakPerm spec (statementWords pi); finish; Pure.pure r)
        (Chan.init (seedOn inst spec d) (d.drop base)) = o
    rcases o with _ | ⟨r, c⟩
    · rfl
    · simp only [Option.map_some]
      rw [Base.idMapM_list]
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

/-- **The seed**: the seed node's state is the chain's state of the name, the IV and the resolved claim. -/
theorem St_seed {i : Nat} (h : C.L[i]? = some .shakeSeed) {pre : Bytes} (hpre : C.g.seedPrefix = pre)
    (hlen : C.g.seedLen = base) :
    C.St i = Id.run (Spec.Chain.chainStateWith keccakPerm (pre ++ C.d.take base)) := by
  rw [Ctx.St, Base.Evm.St, vals_shakeSeed C.hg C.d h, hpre, hlen, bytesAt_eq (by simpa using C.hd), List.drop_zero]
  rfl

/-! ## The claims' bytes -/

theorem drop_wordBytes {i : Nat} {e : E} (h : C.Is i e) :
    (wordBytes (wordValue C.d (vals C.g C.d) (.node i))).drop 8 = elementBytes e := by
  show (wordBytes (Base.Evm.W C.g C.d i)).drop 8 = _
  have h1 : Base.Evm.V C.g C.d i = e := h.1
  rw [ofE_V C.hg C.d h.2, wordBytes_ofE, List.drop_left' (by simp), h1]

theorem points_bytes {is : List Nat} {es : List E} (h : C.IsL is es) :
    (is.map Word.node).flatMap (fun x ↦ (wordBytes (wordValue C.d (vals C.g C.d) x)).drop 8) =
      es.flatMap elementBytes := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.map_cons, List.flatMap_cons] at ih ⊢
    rw [C.drop_wordBytes hx, ih]

/-- **A packed claim** is the verifier's encoding, given its root's words: with any element's node, they pack the
root and the element (the root's tail word's top 8 bytes `OR` the first element's word). -/
theorem claimBytes_eq (c : Evm.Claim) {pts : List Nat} {v : Nat} (hp : c.point = pts.map .node)
    (hv : c.value = .node v) {root : Bytes} {cl : Spec.Pi2.Claim}
    (hroot : ∀ i e, C.Is i e → wordBytes (wordValue C.d (vals C.g C.d) c.rootHead) ++
      wordBytes ((wordValue C.d (vals C.g C.d) c.rootTail >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.node i)) = root ++ elementBytes e)
    (hcl : C.ClaimIs (pts, v) cl) : claimBytes C.d (vals C.g C.d) c = claimBytesOf root cl := by
  obtain ⟨hpts, hval⟩ := hcl
  simp only at hpts hval
  have hall : C.IsL (pts ++ [v]) (cl.1 ++ [cl.2]) := List.rel_append hpts (List.Forall₂.cons hval List.Forall₂.nil)
  have hel : c.point ++ [c.value] = (pts ++ [v]).map Word.node := by rw [hp, hv, List.map_append]; rfl
  have hlen : c.point.length = cl.1.length := by rw [hp, List.length_map, hpts.length_eq]
  obtain ⟨i, is', his⟩ : ∃ i is', pts ++ [v] = i :: is' := by cases pts <;> simp
  rw [his] at hall hel
  obtain ⟨e, es', hes, hx, hrest⟩ : ∃ e es', cl.1 ++ [cl.2] = e :: es' ∧ C.Is i e ∧ C.IsL is' es' := by
    cases h : cl.1 ++ [cl.2] with
    | nil => simp at h
    | cons e es' =>
      rw [h] at hall
      cases hall with
      | cons hx hr => exact ⟨e, es', rfl, hx, hr⟩
  have hroot' : ∀ tl, wordBytes (wordValue C.d (vals C.g C.d) c.rootHead) ++
      (wordBytes ((wordValue C.d (vals C.g C.d) c.rootTail >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.node i)) ++ tl) = root ++ (elementBytes e ++ tl) := fun tl ↦ by
    rw [← List.append_assoc, hroot i e hx, List.append_assoc]
  have hcl' : cl.1.flatMap elementBytes ++ elementBytes cl.2 = elementBytes e ++ es'.flatMap elementBytes := by
    rw [show cl.1.flatMap elementBytes ++ elementBytes cl.2 = (cl.1 ++ [cl.2]).flatMap elementBytes by simp, hes,
      List.flatMap_cons]
  unfold claimBytes claimBytesOf
  rw [hel, hlen]
  simp only [List.map_cons, List.headD_cons, List.tail_cons, List.append_assoc]
  rw [C.points_bytes hrest, hroot', hcl']

/-- A root the stream carries, as the contract packs it into a claim's two root words: the root's 40 bytes, the
tail's top 8 bytes `OR` the node of the claim's first coordinate. -/
theorem root_words {p o : Nat} {root : Bytes} {x : E} (hr : C.At p root) (ho : C.Is o x) :
    wordBytes (wordValue C.d (vals C.g C.d) (.calldata (base + p))) ++
      wordBytes ((wordValue C.d (vals C.g C.d) (.calldata (base + p + 32)) >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.node o)) = root ++ elementBytes x := by
  obtain ⟨rfl, hb⟩ := hr
  have l1 : (bytesAt C.d (base + p) 32).length = 32 := length_bytesAt _ _ _
  have l2 : (bytesAt C.d (base + p + 32) 32).length = 32 := length_bytesAt _ _ _
  show wordBytes (beNat (bytesAt C.d (base + p) 32)) ++
    wordBytes ((beNat (bytesAt C.d (base + p + 32) 32) >>> 192 <<< 192) ||| Base.Evm.W C.g C.d o) = _
  have h1 : Base.Evm.V C.g C.d o = x := ho.1
  rw [wordBytes_beNat l1, ofE_V C.hg C.d ho.2, wordBytes_tail l2, h1, ← List.append_assoc]
  congr 1
  have t8 : (bytesAt C.d (base + p + 32) 32).take 8 = (C.d.drop (base + p + 32)).take 8 := by
    unfold bytesAt
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    rfl
  rw [t8, bytesAt_eq (by omega), show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop]

/-- **The claims the contract packs** are the verifier's, when it encodes no inner claim. -/
theorem claims_eq {inst : Instance} (hcalls : inst.innerCalls = []) {setup : Nat × Nat}
    (hsetup : wordBytes (setup.1 % wordModulus) ++ (wordBytes (setup.2 % wordModulus)).take 8 =
      Spec.LeanPcs.digestBytes inst.setup.root)
    {R : ReducedR} {r : Reduced} (h : C.RedRel R r) :
    (claimsOfR R setup).map (claimBytes C.d (vals C.g C.d)) = inst.claims r := by
  obtain ⟨-, hwr, hqr, hw, hq, hs⟩ := h
  have cw := C.claimBytes_eq (claimOfR R.head.witnessRoot R.witness) rfl rfl
    (fun _ _ ho ↦ C.root_words hwr ho) (cl := r.witness) hw
  have cq := C.claimBytes_eq (claimOfR R.head.quotientRoot R.quotient) rfl rfl
    (fun _ _ ho ↦ C.root_words hqr ho) (cl := r.quotient) hq
  have hw : ∀ w, wordValue C.d (vals C.g C.d) (.const w) = w % wordModulus := fun _ ↦ rfl
  have hroot : ∀ i e, C.Is i e → wordBytes (wordValue C.d (vals C.g C.d) (.const setup.1)) ++
      wordBytes ((wordValue C.d (vals C.g C.d) (.const setup.2) >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.node i)) = Spec.LeanPcs.digestBytes inst.setup.root ++ elementBytes e := by
    intro i e he
    have hl : (wordBytes (setup.2 % wordModulus)).length = 32 := by simp [wordBytes]
    have hb : beNat (wordBytes (setup.2 % wordModulus)) = setup.2 % wordModulus := by
      rw [wordBytes, beNat_beBytes, show (256 : Nat) ^ 32 = wordModulus from rfl, Nat.mod_mod]
    show wordBytes (setup.1 % wordModulus) ++
      wordBytes (((setup.2 % wordModulus) >>> 192 <<< 192) ||| Base.Evm.W C.g C.d i) = _
    have h1 : Base.Evm.V C.g C.d i = e := he.1
    rw [ofE_V C.hg C.d he.2, h1, ← hb, wordBytes_tail hl, ← List.append_assoc, hsetup]
  have cs := C.claimBytes_eq ⟨.const setup.1, .const setup.2, R.setup.1.map .node, .node R.setup.2⟩
    (pts := R.setup.1) (v := R.setup.2) rfl rfl hroot (cl := r.setup) hs
  unfold Instance.claims claimsOfR
  rw [hcalls]
  simp only [List.map_nil, List.nil_append, List.map_cons]
  rw [cw, cq, cs]

/-- The stream carries three claim hashes. -/
theorem hashes_length {hs : List Bytes} (h : List.Forall₂ C.At [0, 40, 80] hs) : hs.length = 3 :=
  h.length_eq.symm

/-- **The claim hashes the stream carries** are its bytes after the resolved claim. -/
theorem hashes_eq {hs : List Bytes} (h : List.Forall₂ C.At [0, 40, 80] hs) :
    hs.flatten = bytesAt C.d base (40 * 3) := by
  rcases h with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, h3⟩⟩⟩
  rcases h3
  obtain ⟨rfl, -⟩ := h0
  obtain ⟨rfl, -⟩ := h1
  obtain ⟨rfl, hb⟩ := h2
  rw [bytesAt_eq (by omega)]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show 40 * 3 = 40 + (40 + 40) from rfl, List.take_add, List.take_add, List.drop_drop, List.drop_drop]
  simp only [Nat.add_zero]

end Ctx

/-! ## The replay's and the verifier's runs -/

theorem verifyR_parts {ix : Index} {spec : VerifierSpec} {R : ReducedR} {rsF : RS}
    (h : verifyR ix spec = some (R, rsF)) :
    ∃ seed st rs1, look ix .shakeSeed = some seed ∧ statementR ix = some st ∧
      reduceR ix spec st ⟨0, 0, seed, [], false⟩ = some (R, rs1) ∧ rsF.cursor = rs1.cursor ∧
        rsF.nonzero = rs1.nonzero := by
  unfold verifyR at h
  rcases hs : look ix .shakeSeed with _ | seed
  · simp [hs] at h
  rcases hst : statementR ix with _ | st
  · simp [hs, hst] at h
  simp only [hs, hst, Option.bind_eq_bind, Option.bind_some] at h
  rw [StateT.run, rec_bind] at h
  rcases hr : reduceR ix spec st ⟨0, 0, seed, [], false⟩ with _ | ⟨R', rs1⟩ <;> rw [hr] at h
  · cases h
  have e : (finishR >>= fun _ ↦ Pure.pure R' : RecM ReducedR) rs1 = some (R', { rs1 with finished := true }) := rfl
  simp only at h
  rw [e] at h
  cases h
  exact ⟨seed, st, rs1, rfl, rfl, hr, rfl, rfl⟩

theorem runS_finish (c : Chan) : runS (Spec.Pi2.finish (m := Id)) c = if c.cursor = c.data.length then some ((), c)
    else none := by
  unfold runS Spec.Pi2.finish
  by_cases h : c.cursor = c.data.length
  · show (if c.cursor = c.data.length then _ else _ : ChanM Id Unit) c = _
    simp only [h, ↓reduceIte]
    rfl
  · show (if c.cursor = c.data.length then _ else _ : ChanM Id Unit) c = _
    simp only [h, ↓reduceIte]
    show (StateT.run (failure : ChanM Id Unit) c).run = none
    rw [StateT.run_failure, OptionT.run_failure]
    rfl

theorem runS_reduce_finish {β : Type} (s : ChanM Id β) (c : Chan) :
    runS (do let r ← s; Spec.Pi2.finish; Pure.pure r) c = match runS s c with
      | none => none
      | some (r, c') => if c'.cursor = c'.data.length then some (r, c') else none := by
  rw [runS_bind]
  rcases runS s c with _ | ⟨r, c'⟩
  · rfl
  · simp only
    rw [runS_bind, runS_finish]
    by_cases h : c'.cursor = c'.data.length <;> simp [h, runS_pure]

theorem publicInputOf_some {claim pi : Bytes} (h : publicInputOf claim = some pi) : pi = claim.drop 34 := by
  unfold publicInputOf at h
  split at h
  · split_ifs at h
    cases h
    rfl
  · cases h

theorem W_ne_zero {g : Graph} {L : List Node} (hg : Replayable g L) (d : Bytes) {i : Nat} (hi : isWord L i = true) :
    W g d i ≠ 0 ↔ V g d i ≠ 0 := by
  rw [ofE_V hg d hi, Ne, ofE_zero_iff]

/-! ## The contract is the verifier -/

/-- **The contract is the verifier**, on every calldata, given what the replay establishes of its graph and the
deployment's facts. -/
theorem contract_eq_verifyFrame {inst : Instance} {root : Spec.LeanPcs.Commitment} {g : Graph} {L : List Node}
    {spec : VerifierSpec} {R : ReducedR} {rsF : RS} {setup : Nat × Nat} (hF : Facts root g L spec R rsF setup)
    (hD : Deployed inst g spec)
    (hcalls : inst.innerCalls = []) (hroot : inst.setup = root) (d : Bytes) :
    Evm.run g d = inst.verifyFrame d := by
  obtain ⟨seed, st, rs1, hseed, hst, hred, hcur, hnz⟩ := verifyR_parts hF.replay
  have hseedNode := look_spec (Index.of_sound L) hseed
  have hentry : entryOk g d =
      (d.length == base + rsF.cursor && (publicInputOf (d.take base)).isSome) := by
    rw [publicInputOf_take]
    unfold entryOk
    rw [hF.inputLen, hF.keyLen, hF.msgLen]
    rcases h : d.length == base + rsF.cursor
    · simp
    · have hl : base ≤ d.length := by simp at h; omega
      simp [hl]
  rw [run_eq _ hF.zero, verifyFrame_eq inst hD.1, hentry]
  rcases hpi : publicInputOf (d.take base) with _ | pi
  · simp
  have hbase : base ≤ d.length := by
    have := publicInputOf_take d
    rw [hpi] at this
    simp only [Option.isSome_some] at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this.symm).1).1
  have hpi_eq : pi = (d.take base).drop 34 := publicInputOf_some hpi
  subst hpi_eq
  let C : Ctx := ⟨g, L, Index.of L, d, hF.replayable, Index.of_sound L, hbase⟩
  have hst' : C.IsL st (statementWords ((d.take base).drop 34)) := C.statementR_is st hst
  have hR0 : C.Rel ⟨0, 0, seed, [], false⟩
      (Chan.init (seedOn inst spec d) (d.drop base)) :=
    ⟨rfl, rfl, rfl, (C.St_seed hseedNode hD.2 hF.seedLen).symm, Nat.zero_le _, by simp⟩
  obtain ⟨ok, bad⟩ := (Ctx.Sim.reduce C spec hF.reads hF.logRow hst').2 _ _ _ _ hR0 hred
  dsimp only
  rw [runS_reduce_finish]
  simp only [Option.isSome_some, Bool.and_true]
  by_cases hg : C.Good rs1
  · obtain ⟨r, c', hrun, hrel, hR'⟩ := ok hg
    rw [hrun]
    obtain ⟨hd', hc', -, -, -⟩ := hR'
    have hlen' : c'.data.length = d.length - base := by rw [hd']; exact List.length_drop
    by_cases hl : d.length = base + rsF.cursor
    · have hfin : c'.cursor = c'.data.length := by rw [hc', hlen', ← hcur]; omega
      have hnz' : (g.nonzero.all fun i ↦ W g d i != 0) = true := by
        rw [hF.nonzero, List.all_eq_true]
        intro i hi
        have := hg.2 i (by rw [← hnz]; exact hi)
        simpa using (W_ne_zero hF.replayable d (hF.nonzeroWord i hi)).mpr this
      simp only [hl, beq_self_eq_true, hnz', and_self, ↓reduceIte, hfin, Option.map_some]
      congr 1
      show _ = Frame.h40 Frame.statementTag
          (Frame.statementInput (r.hashes ++ ((inst).claims r).map Frame.claimHash))
      have hh : r.hashes.flatten = bytesAt d base (40 * 3) := C.hashes_eq (by rw [← hF.hashes]; exact hrel.1)
      have h3 : r.hashes.length = 3 := C.hashes_length (by rw [← hF.hashes]; exact hrel.1)
      have hc : ((inst).claims r).map Frame.claimHash =
          g.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals g d) c) := by
        rw [← C.claims_eq hcalls (hroot ▸ hF.setupBytes) hrel, hF.claims, List.map_map]
        rfl
      rw [Frame.statementInput, hF.given, List.flatten_append, hh, hc, List.length_append, h3, List.length_map]
    · have hfin : ¬ c'.cursor = c'.data.length := by rw [hc', hlen', ← hcur]; omega
      simp [hl, hfin]
  · rw [bad hg]
    simp only [Option.map_none]
    split_ifs with hcond
    · obtain ⟨hl, hnz'⟩ := hcond
      simp only [beq_iff_eq] at hl
      exfalso
      apply hg
      refine ⟨by show rs1.cursor ≤ (d.drop base).length; rw [List.length_drop, ← hcur]; omega, fun i hi ↦ ?_⟩
      have hi' : i ∈ g.nonzero := by rw [hF.nonzero, hnz]; exact hi
      have := List.all_eq_true.mp hnz' i hi'
      exact (W_ne_zero hF.replayable d (hF.nonzeroWord i (by rw [hnz]; exact hi))).mp (by simpa using this)
    · rfl

/-! ## Each class's contracts are its verifiers -/

/-- **Each fold's released contract is its verifier** at every instance with the view `view` and the contract's seed,
no inner claim and the root of σ of the release `rel`. -/
def IsVerifier (rel : Spec.Inner.Release.Class) (view : Fold → VerifierSpec) : Prop :=
  ∀ fold {inst : Instance}, Deployed inst (rel.contract fold) (view fold) → inst.innerCalls = [] →
    inst.setup = rel.sigma fold → ∀ d, Evm.run (rel.contract fold) d = inst.verifyFrame d

/-- **A release is its verifier** if in each fold its contract's graph has the nodes `nodes fold` and passes
`factsCheck` at the root of σ and the words of that root. -/
theorem isVerifier_of_check {rel : Spec.Inner.Release.Class} {view : Fold → VerifierSpec} {nodes : Fold → List Node}
    (hnodes : ∀ fold, (rel.contract fold).nodes.toList = nodes fold)
    (hcheck : ∀ fold, factsCheck (rel.sigma fold) (rel.contract fold) (nodes fold) (view fold)
      (rootWords (rel.sigma fold)) = true) :
    IsVerifier rel view := by
  intro fold inst hD hcalls hroot d
  obtain ⟨R, rsF, hF⟩ := facts_of_check (hnodes fold) (hcheck fold)
  exact contract_eq_verifyFrame hF hD hcalls hroot d

end Pi2.Contract

end
