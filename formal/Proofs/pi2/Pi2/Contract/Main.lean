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
  given : fold.graph.given = (base, 3)
  hashes : R.head.hashes = [0, 40, 80]
  claims : fold.graph.claims = claimsOfR R setup
  setupBytes : wordBytes (setup.1 % wordModulus) ++
    wordBytes (((setup.2.1 % wordModulus) >>> 192 <<< 192) ||| (setup.2.2 % wordModulus)) =
      LeanPcs.digestBytes (referenceInstance fold).setup.root ++ elementBytes (referenceInstance fold).setup.oodValue
  calls : (referenceInstance fold).pi1Calls = []

/-- **The facts, as one evaluation**: the replay's run and every fact of `Facts` but the nodes' list. -/
def factsCheck (fold : Fold) (L : List Node) (spec : VerifierSpec) (setup : Nat × Nat × Nat) : Bool :=
  match verifyR (Index.of L) spec with
  | none => false
  | some (R, rsF) =>
    checkNodes L fold.graph.kernels && decide (spec.fold = .values) && spec.reads.all (· == .hash) &&
      decide (1 ≤ spec.logRow) && decide (fold.graph.inputLen = base + rsF.cursor) &&
      decide (fold.graph.keyLen = 32) && decide (fold.graph.msgLen = 32) && decide (fold.graph.seedLen = base) &&
      decide (fold.graph.zero = []) && decide (fold.graph.nonzero = rsF.nonzero) && rsF.nonzero.all (isWord L) &&
      decide (fold.graph.given = (base, 3)) && decide (R.head.hashes = [0, 40, 80]) &&
      decide (fold.graph.claims = claimsOfR R setup) &&
      decide (wordBytes (setup.1 % wordModulus) ++
        wordBytes (((setup.2.1 % wordModulus) >>> 192 <<< 192) ||| (setup.2.2 % wordModulus)) =
          LeanPcs.digestBytes (referenceInstance fold).setup.root ++
            elementBytes (referenceInstance fold).setup.oodValue) &&
      decide ((referenceInstance fold).pi1Calls = [])

theorem facts_of_check {fold : Fold} {L : List Node} {spec : VerifierSpec} {setup : Nat × Nat × Nat}
    (hL : fold.graph.nodes.toList = L) (h : factsCheck fold L spec setup = true) :
    ∃ R rsF, Facts fold L spec R rsF setup := by
  unfold factsCheck at h
  rcases hv : verifyR (Index.of L) spec with _ | ⟨R, rsF⟩ <;> rw [hv] at h
  · cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨R, rsF, Replayable.of_check hL hn, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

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

/-- **A packed claim** is the verifier's encoding, given its root and answer words. -/
theorem claimBytes_eq (c : Evm.Claim) {pts : List Nat} {v : Nat} (hp : c.point = pts.map .node)
    (hv : c.value = .node v) {root : Bytes} {ood : E} {cl : Spec.Pi2.Claim}
    (hroot : wordBytes (wordValue C.d (vals C.g C.d) c.rootHead) ++
      wordBytes ((wordValue C.d (vals C.g C.d) c.rootTail >>> 192 <<< 192) ||| wordValue C.d (vals C.g C.d) c.ood) =
        root ++ elementBytes ood)
    (hcl : C.ClaimIs (pts, v) cl) : claimBytes C.d (vals C.g C.d) c = claimBytesOf root ood cl := by
  obtain ⟨hpts, hval⟩ := hcl
  simp only at hpts hval
  have e1 : ((c.point ++ [c.value]).flatMap fun x ↦ (wordBytes (wordValue C.d (vals C.g C.d) x)).drop 8) =
      cl.1.flatMap elementBytes ++ elementBytes cl.2 := by
    rw [hp, hv, List.flatMap_append, C.points_bytes hpts]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [C.drop_wordBytes hval]
  have hlen : c.point.length = cl.1.length := by rw [hp, List.length_map, hpts.length_eq]
  unfold claimBytes claimBytesOf
  simp only [List.append_assoc] at hroot ⊢
  rw [e1, hlen, ← List.append_assoc (wordBytes _), hroot]
  simp only [List.append_assoc]

/-- A root the stream carries, as the contract packs it: its two words and the answer's node. -/
theorem root_words {p o : Nat} {root : Bytes} {ood : E} (hr : C.At p root) (ho : C.Is o ood) :
    wordBytes (wordValue C.d (vals C.g C.d) (.calldata (base + p))) ++
      wordBytes ((wordValue C.d (vals C.g C.d) (.calldata (base + p + 32)) >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.node o)) = root ++ elementBytes ood := by
  obtain ⟨rfl, hb⟩ := hr
  have l1 : (bytesAt C.d (base + p) 32).length = 32 := length_bytesAt _ _ _
  have l2 : (bytesAt C.d (base + p + 32) 32).length = 32 := length_bytesAt _ _ _
  show wordBytes (beNat (bytesAt C.d (base + p) 32)) ++
    wordBytes ((beNat (bytesAt C.d (base + p + 32) 32) >>> 192 <<< 192) ||| Base.Evm.W C.g C.d o) = _
  have h1 : Base.Evm.V C.g C.d o = ood := ho.1
  rw [wordBytes_beNat l1, ofE_V C.hg C.d ho.2, wordBytes_tail l2, h1, ← List.append_assoc]
  congr 1
  have t8 : (bytesAt C.d (base + p + 32) 32).take 8 = (C.d.drop (base + p + 32)).take 8 := by
    unfold bytesAt
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    rfl
  rw [t8, bytesAt_eq (by omega), show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop]

/-- **The claims the contract packs** are the verifier's, when it encodes none of π1's. -/
theorem claims_eq {inst : Instance} (hcalls : inst.pi1Calls = []) {setup : Nat × Nat × Nat}
    (hsetup : wordBytes (setup.1 % wordModulus) ++
      wordBytes (((setup.2.1 % wordModulus) >>> 192 <<< 192) ||| (setup.2.2 % wordModulus)) =
        LeanPcs.digestBytes inst.setup.root ++ elementBytes inst.setup.oodValue)
    {R : ReducedR} {r : Reduced} (h : C.RedRel R r) :
    (claimsOfR R setup).map (claimBytes C.d (vals C.g C.d)) = inst.claims r := by
  obtain ⟨-, hwr, hqr, hwo, hqo, hw, hq, hs, hw2⟩ := h
  have cw := C.claimBytes_eq (claimOfR R.head.witnessRoot R.head.witnessOod R.witness) rfl rfl
    (C.root_words hwr hwo) (cl := r.witness) hw
  have cq := C.claimBytes_eq (claimOfR R.head.quotientRoot R.head.quotientOod R.quotient) rfl rfl
    (C.root_words hqr hqo) (cl := r.quotient) hq
  have hw : ∀ w, wordValue C.d (vals C.g C.d) (.const w) = w % wordModulus := fun _ ↦ rfl
  have hroot : wordBytes (wordValue C.d (vals C.g C.d) (.const setup.1)) ++
      wordBytes ((wordValue C.d (vals C.g C.d) (.const setup.2.1) >>> 192 <<< 192) |||
        wordValue C.d (vals C.g C.d) (.const setup.2.2)) =
      LeanPcs.digestBytes inst.setup.root ++ elementBytes inst.setup.oodValue := by
    simp only [hw]
    exact hsetup
  have cs := C.claimBytes_eq ⟨.const setup.1, .const setup.2.1, .const setup.2.2, R.setup.1.map .node,
    .node R.setup.2⟩ (pts := R.setup.1) (v := R.setup.2) rfl rfl hroot (cl := r.setup) hs
  have cw2 : (R.witness2.map (claimOfR R.head.witnessRoot R.head.witnessOod)).toList.map
      (claimBytes C.d (vals C.g C.d)) =
      (r.witness2.map fun c ↦ claimBytesOf r.witnessRoot r.witnessOod c).toList := by
    revert hw2
    rcases R.witness2 with _ | c <;> rcases r.witness2 with _ | ce <;> intro hw2 <;> simp only [OptClaimIs] at hw2
    · rfl
    · exact congrArg (fun x ↦ [x]) (C.claimBytes_eq (claimOfR R.head.witnessRoot R.head.witnessOod c) rfl rfl
        (C.root_words hwr hwo) hw2)
  unfold Instance.claims claimsOfR
  rw [hcalls, List.map_append, ← cw2]
  simp only [List.map_nil, List.nil_append, List.map_cons]
  rw [cw, cq, cs]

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
    (h : verifyR ix spec = some (R, rsF)) : ∃ seed st rs1, look ix .seed = some seed ∧ statementR ix = some st ∧
      reduceR ix spec st ⟨0, 0, seed, [], false⟩ = some (R, rs1) ∧ rsF.cursor = rs1.cursor ∧
        rsF.nonzero = rs1.nonzero := by
  unfold verifyR at h
  rcases hs : look ix .seed with _ | seed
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
theorem contract_eq_verifyFrame {fold : Fold} {L : List Node} {spec : VerifierSpec} {R : ReducedR} {rsF : RS}
    {setup : Nat × Nat × Nat} (hF : Facts fold L spec R rsF setup) (hD : Deployed fold spec) (d : Bytes) :
    contract fold d = verifyFrame fold d := by
  obtain ⟨seed, st, rs1, hseed, hst, hred, hcur, hnz⟩ := verifyR_parts hF.replay
  have hseedNode := look_spec (Index.of_sound L) hseed
  have hentry : entryOk fold.graph d =
      (d.length == base + rsF.cursor && (publicInputOf (d.take base)).isSome) := by
    rw [publicInputOf_take]
    unfold entryOk
    rw [hF.inputLen, hF.keyLen, hF.msgLen]
    rcases h : d.length == base + rsF.cursor
    · simp
    · have hl : base ≤ d.length := by simp at h; omega
      simp [hl]
  rw [contract, run_eq _ hF.zero, verifyFrame_eq fold hD.1, hentry]
  rcases hpi : publicInputOf (d.take base) with _ | pi
  · simp
  have hbase : base ≤ d.length := by
    have := publicInputOf_take d
    rw [hpi] at this
    simp only [Option.isSome_some] at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this.symm).1).1
  have hpi_eq : pi = (d.take base).drop 34 := publicInputOf_some hpi
  subst hpi_eq
  let C : Ctx := ⟨fold.graph, L, Index.of L, d, hF.replayable, Index.of_sound L, hbase⟩
  have hst' : C.IsL st (statementWords ((d.take base).drop 34)) := C.statementR_is st hst
  have hR0 : C.Rel ⟨0, 0, seed, [], false⟩
      (Chan.init (keccak256 (spec.fold.name ++ (referenceInstance fold).iv ++ d.take base)) (d.drop base)) :=
    ⟨rfl, rfl, rfl, (C.W_seed hseedNode hD.2 hF.seedLen).symm, Nat.zero_le _, by simp⟩
  obtain ⟨ok, bad⟩ := (Ctx.Sim.reduce C spec hF.values hF.reads hF.logRow hst').2 _ _ _ _ hR0 hred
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
      have hnz' : (fold.graph.nonzero.all fun i ↦ W fold.graph d i != 0) = true := by
        rw [hF.nonzero, List.all_eq_true]
        intro i hi
        have := hg.2 i (by rw [← hnz]; exact hi)
        simpa using (W_ne_zero hF.replayable d (hF.nonzeroWord i hi)).mpr this
      simp only [hl, beq_self_eq_true, hnz', and_self, ↓reduceIte, hfin, Option.map_some]
      congr 1
      show _ = Frame.h40 Frame.statementTag (r.hashes ++ ((referenceInstance fold).claims r).map Frame.claimHash).flatten
      have hh : r.hashes.flatten = bytesAt d base (40 * 3) := C.hashes_eq (by rw [← hF.hashes]; exact hrel.1)
      have hc : ((referenceInstance fold).claims r).map Frame.claimHash =
          fold.graph.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals fold.graph d) c) := by
        rw [← C.claims_eq hF.calls hF.setupBytes hrel, hF.claims, List.map_map]
        rfl
      rw [hF.given, List.flatten_append, hh, hc]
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
      have hi' : i ∈ fold.graph.nonzero := by rw [hF.nonzero, hnz]; exact hi
      have := List.all_eq_true.mp hnz' i hi'
      exact (W_ne_zero hF.replayable d (hF.nonzeroWord i (by rw [hnz]; exact hi))).mp (by simpa using this)
    · rfl

end Pi2.Contract

end
