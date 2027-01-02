module

public import Security.LeanPcs
public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Compile.Prog
public import LeanVM.Protocol.LeanPcs.RunWithHash

/-!
# leanPCS's verifier with its fold challenges

The proofs read upstream's verifier (`LeanPcs.verifyReadWith`) in the form of this file, at the rate `1/2`: its levels
(`whirLevels`) also return the fold challenges, those of level `0` first, and a claim (`PcsClaim`) has a point of `n`
coordinates. The program is upstream's up to its result (`verifyWhir_map`). So the verifier accepts what upstream's
accepts (`verifyReadWith_bind`, `verifyWith_eq`, `verifyBytesWith_eq`), the honest prover runs it beside its script
(`prove_eq`), and an accepted opening gives the fold challenges of level `0` that `Prover.Zk.firstFolds` reads
(`firstFolds_of_runWithHash`).
-/

@[expose] public section

namespace Spec.LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile

/-- `ν_0`, the rate exponent of level `0`: upstream's rate `1/2`. -/
abbrev Shape.logInvRate (_ : Shape) : Nat := _root_.LeanPcs.logInvRate

/-- `2^(ℓ_0)`, the number of lanes of level `0`. -/
abbrev Shape.lanes (_ : Shape) : Nat := _root_.LeanPcs.lanes

/-! ## The levels -/

/-- **One level of the opening and every level after it**: upstream's `whirLevels`, which also returns the fold
challenges, those of level `0` first. -/
def whirLevels (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    Nat → List Level → WhirState → VerifierProgram (List E)
  | _, [], _ => VerifierProgram.fail
  | index, ⟨level, foldGrindingBits⟩ :: rest, s => do
    let (alphas, claim) ← foldRounds foldGrindingBits level.fold s.claim
    let s := { s with claim := claim, alphas := s.alphas ++ alphas }
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      -- The final level.
      let folded ← VerifierProgram.readScalars (2 ^ mu)
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf index level.fold row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let weight := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      VerifierProgram.require (weight * multilinearEval folded tail = claim)
      return s.alphas
    | ⟨next, _⟩ :: _ => do
      -- A level before the last: the next commitment, its out-of-domain sample, then the queries
      -- and `λ`, one message under one grind.
      VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      let batched := sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf index level.fold row) alphas) words queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- **The verifier's program of the opening** on `levels` of the claim `(point, value)` on `2^n`
words, the root of level `0` being commitment `0`: the target `value` and the weight
`eq(point, ·)`. It returns the fold challenges, those of level `0` first. -/
def verifyWhir (levels : List Level) (n : Nat) (point : List E) (value : E) :
    VerifierProgram (List E) :=
  whirLevels n ((levels.head?.map (·.whir.fold)).getD 0) (fun x ↦ eqEval point x) 0 levels
    ⟨value, [], []⟩

/-- The levels are upstream's up to their result. -/
theorem whirLevels_map (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState),
      (fun _ ↦ ()) <$> whirLevels logN laneFolds evaluateBasis index levels s =
        _root_.LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s
  | [], _, _ => rfl
  | ⟨level, bits⟩ :: rest, index, s => by
    have ih := whirLevels_map logN laneFolds evaluateBasis rest
    rw [whirLevels, _root_.LeanPcs.whirLevels, map_bind]
    refine bind_congr fun ⟨alphas, claim⟩ ↦ ?_
    rcases rest with _ | ⟨⟨next, nextBits⟩, rest⟩
    · simp only [map_bind, map_pure]
      refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦
        bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
      exact bind_pure _
    · simp only [map_bind]
      iterate 7 refine bind_congr fun _ ↦ ?_
      exact ih _ _

/-- **The program is upstream's up to its result.** -/
theorem verifyWhir_map (levels : List Level) (n : Nat) (point : List E) (value : E) :
    (fun _ ↦ ()) <$> Spec.LeanPcs.verifyWhir levels n point value = _root_.LeanPcs.verifyWhir levels n point value :=
  whirLevels_map _ _ _ _ _ _

/-! ## The claim -/

/-- **The claim that `bytes` encode**: the valid shape, the commitment and the claim whose `claimBytes` are `bytes`, if
there are any. -/
def decodeClaim (bytes : Bytes) : Option ((shape : Shape) × Commitment × PcsClaim shape.n) := do
  let _ :: n :: rest := bytes | none
  let shape : Shape := ⟨n.toNat⟩
  let (root, rest) ← takeBytes 40 rest
  let element := fun k ↦ elementOfBytes ((rest.drop (24 * k)).take 24)
  let commitment : Commitment := ⟨digestOfBytes root⟩
  let claim : PcsClaim shape.n := ⟨Vector.ofFn fun j ↦ element j, element shape.n⟩
  guard (shape.Valid ∧ claimBytes shape commitment claim = bytes)
  pure ⟨shape, commitment, claim⟩

/-- The claim that `bytes` encode is upstream's (`Claim.decode`). -/
theorem decodeClaim_map (bytes : Bytes) :
    (decodeClaim bytes).map (fun decoded ↦ (⟨decoded.2.1, decoded.2.2.point.toList, decoded.2.2.value⟩ : Claim)) =
      _root_.LeanPcs.Claim.decode bytes := by
  have hPoint (n : Nat) (data : Bytes) :
      (Vector.ofFn fun j : Fin n ↦ elementOfBytes ((data.drop (24 * j)).take 24)).toList =
        (List.range n).map fun k ↦ elementOfBytes ((data.drop (24 * k)).take 24) := by
    apply List.ext_getElem <;> simp
  unfold decodeClaim _root_.LeanPcs.Claim.decode
  rcases bytes with _ | ⟨b0, _ | ⟨n, rest⟩⟩
  · rfl
  · rfl
  · dsimp only
    cases takeBytes 40 rest with
    | none => rfl
    | some taken =>
      simp only [Option.bind_eq_bind, Option.bind_some, claimBytes, Shape.Valid, hPoint]
      by_cases hCheck : ValidSize n.toNat ∧
          (⟨⟨digestOfBytes taken.1⟩, (List.range n.toNat).map
            (fun k ↦ elementOfBytes ((taken.2.drop (24 * k)).take 24)),
            elementOfBytes ((taken.2.drop (24 * n.toNat)).take 24)⟩ : Claim).encode = b0 :: n :: rest
      · simp only [guard, hCheck, and_self, ↓reduceIte, Option.pure_def, Option.bind_some, Option.map_some,
          hPoint]
      · simp only [guard, hCheck, ↓reduceIte]
        rfl

/-! ## The verifier -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The sponge's seed of an opening**, over `π`: upstream's (`LeanPcs.claimSeedWith`) on the claim. -/
def claimSeedWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) : M KeccakState := do
  let digest ← shake256_320With π (claimBytes shape commitment claim)
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- **The fold challenges of an accepted opening** of `claim` on `commitment` at a shape, over
`π`, those of level `0` first, or none if the opening is rejected. It rejects a shape with no
levels, and otherwise runs `verifyWhir` from `claimSeedWith`, the root of level `0` as commitment
`0`, its leaves of `2^(ℓ_0)` words. Every byte of the proof must be read. -/
def verifyFoldsWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M (Option (List E)) :=
  match ladder shape.n with
  | some levels@(first :: _) => do
    let seed ← Spec.LeanPcs.claimSeedWith π shape commitment claim
    let program := Spec.LeanPcs.verifyWhir levels shape.n claim.point.toList claim.value
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes)]
    match ← run π program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

/-- **The verifier of an opening** of `claim` on `commitment` at a shape, over `π`: whether the
opening is accepted (`verifyFoldsWith`). -/
def verifyWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M Bool := do
  pure (← verifyFoldsWith π shape commitment claim proof).isSome

end Verify

section Equal

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- A run of a program whose result is mapped is the run of the program, its result mapped. -/
theorem run_map {A B : Type} (f : A → B) (P : VerifierProgram A) : ∀ s : LeanPcsState,
    run π (f <$> P) s = (fun r ↦ r.map fun (a, s) ↦ (f a, s)) <$> run π P s := by
  induction P with
  | ret a => intro s; show run π (.ret (f a)) s = _; simp only [run, map_pure, Option.map_some]
  | fail => intro s; show run π .fail s = _; simp only [run, map_pure, Option.map_none]
  | read k ih =>
    intro s
    show run π (.read fun x ↦ f <$> k x) s = _
    simp only [run]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | _ <;>
      simp only [map_pure, Option.map_none, map_bind]
    exact bind_congr fun _ ↦ ih x _
  | sample k ih =>
    intro s
    show run π (.sample fun x ↦ f <$> k x) s = _
    simp only [run, map_bind]
    exact bind_congr fun ⟨c, _⟩ ↦ ih c _
  | grind bits k ih =>
    intro s
    show run π (.grind bits (f <$> k)) s = _
    simp only [run]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | _ <;>
      simp only [map_pure, Option.map_none, map_bind]
    refine bind_congr fun ⟨pow, _⟩ ↦ ?_
    by_cases hp : powOk bits pow
    · simp only [hp, ↓reduceIte]
      exact ih _
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, map_pure, Option.map_none]
  | commit height width k ih =>
    intro s
    show run π (.commit height width (f <$> k)) s = _
    simp only [run]
    rcases takeRoot s.proof with _ | ⟨root, low, high, rest⟩ <;> rcases s.sponge.ground with _ | _ <;>
      simp only [map_pure, Option.map_none, map_bind]
    exact bind_congr fun _ ↦ bind_congr fun _ ↦ ih _
  | query i ps k ih =>
    intro s
    show run π (.query i ps fun rows ↦ f <$> k rows) s = _
    simp only [run]
    rcases s.roots[i]? with _ | ⟨root, height, width⟩
    · simp only [map_pure, Option.map_none]
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨openings, rest⟩
      · simp only [map_pure, Option.map_none]
      · exact ih _ _

/-- **The verifier accepts what upstream's verifier accepts**: a continuation that reads only whether an opening is
accepted follows upstream's verifier (`verifyReadWith`) as it follows `verifyFoldsWith`. -/
theorem verifyReadWith_bind {n : Nat} {C : Type} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof)
    (f : Bool → M C) :
    (verifyReadWith π ⟨commitment, claim.point.toList, claim.value⟩ proof >>= fun r ↦ f r.isSome) =
      (verifyFoldsWith π ⟨n⟩ commitment claim proof >>= fun r ↦ f r.isSome) := by
  have hLength : claim.point.toList.length = n := by simp
  unfold verifyReadWith verifyFoldsWith
  simp only [hLength]
  rcases ladder n with _ | _ | ⟨first, rest⟩
  · simp only [pure_bind, Option.isSome_none]
  · simp only [pure_bind, Option.isSome_none]
  · simp only [bind_assoc]
    refine bind_congr fun seed ↦ ?_
    rw [← verifyWhir_map, run_map, bind_map_left]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | ⟨folds, s⟩
    · simp only [Option.map_none, pure_bind, Option.isSome_none]
    · simp only [Option.map_some, pure_bind]
      cases s.proof.isEmpty <;> rfl

/-- **The verifier is upstream's**, followed by a continuation on its verdict. -/
theorem verifyReadWith_bind_verifyWith {n : Nat} {C : Type} (commitment : Commitment) (claim : PcsClaim n)
    (proof : Proof) (f : Bool → M C) :
    (verifyReadWith π ⟨commitment, claim.point.toList, claim.value⟩ proof >>= fun r ↦ f r.isSome) =
      (verifyWith π ⟨n⟩ commitment claim proof >>= f) := by
  rw [verifyReadWith_bind, verifyWith, bind_assoc]
  simp only [pure_bind]

/-- **The verifier is upstream's** (`verifyReadWith`). -/
theorem verifyWith_eq {n : Nat} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) :
    verifyWith π ⟨n⟩ commitment claim proof =
      (do pure (← verifyReadWith π ⟨commitment, claim.point.toList, claim.value⟩ proof).isSome) :=
  (verifyReadWith_bind π commitment claim proof pure).symm

/-- **The verifier on bytes is upstream's** (`verifyBytesWith`): it decodes the claim (`decodeClaim`) and verifies
the opening of it. -/
theorem verifyBytesWith_eq (bytes proof : Bytes) :
    verifyBytesWith π bytes proof =
      match decodeClaim bytes with
      | none => pure false
      | some ⟨shape, commitment, claim⟩ => verifyWith π shape commitment claim proof := by
  unfold verifyBytesWith
  rw [← decodeClaim_map]
  rcases decodeClaim bytes with _ | ⟨⟨n⟩, commitment, claim⟩
  · rfl
  · exact (verifyWith_eq π commitment claim proof).symm

omit [LawfulMonad M] in
/-- A prover's run on a program whose result is mapped is its run on the program. -/
theorem runFrom_map {A B C : Type} (f : A → B) (P : VerifierProgram A) :
    ∀ (S : Option (LeanVM.Prover.Script C)) (sp : Sponge) (cs : List Prover.Tree),
      Prover.runFrom π (f <$> P) S sp cs = Prover.runFrom π P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih =>
    intro S sp cs
    show Prover.runFrom π (.read fun x ↦ f <$> k x) S sp cs = _
    simp only [Prover.runFrom, ih]
  | sample k ih =>
    intro S sp cs
    show Prover.runFrom π (.sample fun x ↦ f <$> k x) S sp cs = _
    simp only [Prover.runFrom, ih]
  | grind bits k ih =>
    intro S sp cs
    show Prover.runFrom π (.grind bits (f <$> k)) S sp cs = _
    simp only [Prover.runFrom, ih]
  | commit height width k ih =>
    intro S sp cs
    show Prover.runFrom π (.commit height width (f <$> k)) S sp cs = _
    simp only [Prover.runFrom, ih]
  | query i ps k ih =>
    intro S sp cs
    show Prover.runFrom π (.query i ps fun rows ↦ f <$> k rows) S sp cs = _
    simp only [Prover.runFrom, ih]

omit [LawfulMonad M] in
/-- **The honest opening runs the prover's program beside `verifyWhir`**, from `claimSeedWith`. -/
theorem prove_eq {shape : Shape} (committed : Prover.Committed shape) (point : Vector E shape.n) :
    Prover.prove π committed point =
      match ladder shape.n with
      | some levels => do
        let claim := committed.claimAt point
        let seed ← Spec.LeanPcs.claimSeedWith π shape committed.commitment claim
        let verifier := Spec.LeanPcs.verifyWhir levels shape.n point.toList claim.value
        let prover := Prover.proveWhir levels shape.n committed.words.toArray point.toList
        Prover.runFrom π verifier (some prover) ⟨seed, [], none⟩ [committed.tree]
      | none => pure none := by
  unfold Prover.prove
  rcases ladder shape.n with _ | levels
  · rfl
  · refine bind_congr fun seed ↦ ?_
    rw [← verifyWhir_map, runFrom_map]

end Equal

/-! ## The fold challenges of level `0` -/

section Returns

variable {A B : Type}

/-- Every value that a program returns satisfies `Q`. -/
def Returns (Q : A → Prop) : VerifierProgram A → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Returns Q (k x)
  | .sample k => ∀ x, Returns Q (k x)
  | .grind _ k => Returns Q k
  | .commit _ _ k => Returns Q k
  | .query _ _ k => ∀ rows, Returns Q (k rows)

/-- A program returns only values that satisfy the true predicate. -/
theorem Returns.triv (P : VerifierProgram A) : Returns (fun _ ↦ True) P := by
  induction P with
  | ret => trivial
  | fail => trivial
  | read k ih => exact ih
  | sample k ih => exact ih
  | grind bits k ih => exact ih
  | commit height width k ih => exact ih
  | query i ps k ih => exact ih

/-- **Sequencing.** -/
theorem Returns.bind {Q' : A → Prop} {Q : B → Prop} {f : A → VerifierProgram B}
    (hf : ∀ a, Q' a → Returns Q (f a)) {P : VerifierProgram A} (hP : Returns Q' P) : Returns Q (P >>= f) := by
  induction P with
  | ret a => exact hf a hP
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind bits k ih => exact ih hP
  | commit height width k ih => exact ih hP
  | query i ps k ih => exact fun rows ↦ ih rows (hP rows)

/-- A program returns only values that satisfy a weaker predicate. -/
theorem Returns.mono {Q Q' : A → Prop} (h : ∀ a, Q a → Q' a) {P : VerifierProgram A} (hP : Returns Q P) :
    Returns Q' P := by
  induction P with
  | ret a => exact h a hP
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind bits k ih => exact ih hP
  | commit height width k ih => exact ih hP
  | query i ps k ih => exact fun rows ↦ ih rows (hP rows)

/-- Two continuations that agree on the values that a program returns give the same sequence. -/
theorem bind_congr_returns {Q : A → Prop} {f g : A → VerifierProgram B} {P : VerifierProgram A}
    (hP : Returns Q P) (h : ∀ a, Q a → f a = g a) : P >>= f = P >>= g := by
  induction P with
  | ret a => exact h a hP
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext fun x ↦ ih x (hP x))
  | sample k ih => exact congrArg VerifierProgram.sample (funext fun x ↦ ih x (hP x))
  | grind bits k ih => exact congrArg (VerifierProgram.grind bits) (ih hP)
  | commit height width k ih => exact congrArg (VerifierProgram.commit height width) (ih hP)
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext fun rows ↦ ih rows (hP rows))

/-- A program that never commits nor opens. -/
def NoOpen : VerifierProgram A → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoOpen (k x)
  | .sample k => ∀ x, NoOpen (k x)
  | .grind _ k => NoOpen k
  | .commit _ _ _ => False
  | .query _ _ _ => False

/-- **Sequencing.** -/
theorem NoOpen.bind {f : A → VerifierProgram B} (hf : ∀ a, NoOpen (f a)) {P : VerifierProgram A} (hP : NoOpen P) :
    NoOpen (P >>= f) := by
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind bits k ih => exact ih hP
  | commit height width k ih => exact hP.elim
  | query i ps k ih => exact hP.elim

end Returns

/-- The fold rounds never commit nor open. -/
theorem noOpen_foldRounds (bits : Nat) : ∀ (rounds : Nat) (claim : E), NoOpen (foldRounds bits rounds claim)
  | 0, _ => True.intro
  | rounds + 1, claim => by
    have hScalars : ∀ count, NoOpen (VerifierProgram.readScalars count) := by
      intro count
      induction count with
      | zero => exact True.intro
      | succ count ih =>
        unfold VerifierProgram.readScalars
        refine NoOpen.bind (fun _ ↦ NoOpen.bind (fun _ ↦ ?_) ih) (fun _ ↦ ?_) <;> exact True.intro
    have hGrind : NoOpen (VerifierProgram.grindProofOfWork bits) := by
      unfold VerifierProgram.grindProofOfWork
      split <;> exact True.intro
    unfold foldRounds
    refine NoOpen.bind (fun message ↦ ?_) ?_
    · refine NoOpen.bind (fun _ ↦ ?_) hGrind
      refine NoOpen.bind (fun challenge ↦ ?_) ?_
      · refine NoOpen.bind (fun ⟨_, _⟩ ↦ ?_) (noOpen_foldRounds bits rounds _)
        exact True.intro
      · exact fun _ ↦ True.intro
    · unfold sumcheckRoundPoly
      refine NoOpen.bind (fun _ ↦ ?_) ?_
      · refine NoOpen.bind (fun _ ↦ ?_) (hScalars _)
        exact True.intro
      · exact fun _ ↦ True.intro

/-- The fold rounds return one challenge for each round. -/
theorem returns_foldRounds (bits : Nat) : ∀ (rounds : Nat) (claim : E),
    Returns (fun r ↦ r.1.length = rounds) (foldRounds bits rounds claim)
  | 0, _ => rfl
  | rounds + 1, claim => by
    unfold foldRounds
    refine Returns.bind (fun _ _ ↦ Returns.bind (fun _ _ ↦ Returns.bind (fun challenge _ ↦ ?_) (Returns.triv _))
      (Returns.triv _)) (Returns.triv _)
    refine Returns.bind (fun ⟨point, final⟩ hr ↦ ?_) (returns_foldRounds bits rounds _)
    show (challenge :: point).length = rounds + 1
    rw [List.length_cons, hr]

/-- After the fold rounds of its first level, the levels return the fold challenges of the state and of these rounds
first, if the later levels return those of their state first. -/
private theorem whirLevels_body (logN laneFolds : Nat) (evaluateBasis : List E → E) (level : Level)
    (rest : List Level) (index : Nat) (s : WhirState)
    (hRest : ∀ index s,
      Returns (fun folds ↦ s.alphas <+: folds) (whirLevels logN laneFolds evaluateBasis index rest s)) :
    ∃ W : List E × E → VerifierProgram (List E),
      whirLevels logN laneFolds evaluateBasis index (level :: rest) s =
        foldRounds level.foldGrindingBits level.whir.fold s.claim >>= W ∧
      ∀ r, Returns (fun folds ↦ s.alphas ++ r.1 <+: folds) (W r) := by
  obtain ⟨level, bits⟩ := level
  rw [whirLevels]
  refine ⟨_, rfl, fun ⟨alphas, claim⟩ ↦ ?_⟩
  rcases rest with _ | ⟨next, rest⟩
  · refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun ⟨_, _⟩ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    exact List.prefix_refl _
  · obtain ⟨next, nextBits⟩ := next
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    refine Returns.bind (fun _ _ ↦ ?_) (Returns.triv _)
    dsimp only
    refine Returns.mono ?_ (hRest (index + 1) _)
    exact fun _ h ↦ h

/-- **The levels return the fold challenges of the state first.** -/
theorem returns_whirLevels (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState),
      Returns (fun folds ↦ s.alphas <+: folds) (whirLevels logN laneFolds evaluateBasis index levels s)
  | [], _, _ => trivial
  | level :: rest, index, s => by
    obtain ⟨W, hW, hR⟩ :=
      whirLevels_body logN laneFolds evaluateBasis level rest index s (returns_whirLevels _ _ _ rest)
    rw [hW]
    exact Returns.bind (fun r _ ↦ (hR r).mono fun _ h ↦ (List.prefix_append _ _).trans h) (Returns.triv _)

/-- **After the fold rounds of the first level, the levels return their challenges first.** -/
theorem whirLevels_cons (logN laneFolds : Nat) (evaluateBasis : List E → E) (level : Level) (rest : List Level)
    (index : Nat) (s : WhirState) :
    ∃ W : List E × E → VerifierProgram (List E),
      whirLevels logN laneFolds evaluateBasis index (level :: rest) s =
        foldRounds level.foldGrindingBits level.whir.fold s.claim >>= W ∧
      ∀ r, Returns (fun folds ↦ s.alphas ++ r.1 <+: folds) (W r) :=
  whirLevels_body logN laneFolds evaluateBasis level rest index s (returns_whirLevels _ _ _ rest)

/-- The first level of upstream's ladder folds `Whir.initialFold` variables. -/
theorem ladder_head_fold {n : Nat} {first : Level} {rest : List Level}
    (h : ladder n = some (first :: rest)) : first.whir.fold = LeanVM.Parameters.Whir.initialFold := by
  unfold _root_.LeanPcs.ladder _root_.LeanPcs.ladderShape at h
  split at h
  · dsimp only at h
    split at h
    · revert h
      generalize _root_.LeanPcs.queryTable.getD (n - _root_.LeanPcs.minVariables) [] = queries
      generalize _root_.LeanPcs.foldGrindingTable.getD (n - _root_.LeanPcs.minVariables) [] = bits
      intro h
      rcases queries with _ | ⟨queries, _⟩ <;> rcases bits with _ | ⟨bits, _⟩
      · simp at h
      · simp at h
      · simp at h
      · simp only [List.zip_cons_cons, List.zipWith_cons_cons, Option.some.injEq, List.cons.injEq] at h
        rw [← h.1]
    · simp at h
  · simp at h

section RunId

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

/-- An accepted run of a sequence is an accepted run of its first part, then of the rest. -/
theorem runWithHash_bind_some {A B : Type} (f : A → VerifierProgram B) (P : VerifierProgram A) :
    ∀ {s : LeanPcsState} {b : B} {t : LeanPcsState}, _root_.LeanPcs.runWithHash H π (P >>= f) s = some (b, t) →
      ∃ a s', _root_.LeanPcs.runWithHash H π P s = some (a, s') ∧
        _root_.LeanPcs.runWithHash H π (f a) s' = some (b, t) := by
  induction P with
  | ret a => intro s b t h; exact ⟨a, s, rfl, h⟩
  | fail => intro s b t h; cases h
  | read k ih =>
    intro s b t h
    rw [show VerifierProgram.read k >>= f = .read fun x ↦ k x >>= f from rfl,
      _root_.LeanPcs.runWithHash_read_eq_some_iff] at h
    obtain ⟨x, rest, h1, h2, h3⟩ := h
    obtain ⟨a, s', h4, h5⟩ := ih x h3
    exact ⟨a, s', (_root_.LeanPcs.runWithHash_read_eq_some_iff _ _ _ _ _).2 ⟨x, rest, h1, h2, h4⟩, h5⟩
  | sample k ih =>
    intro s b t h
    exact ih (squeeze π s.sponge).1 (s := { s with sponge := (squeeze π s.sponge).2 }) h
  | grind bits k ih =>
    intro s b t h
    rw [show VerifierProgram.grind bits k >>= f = .grind bits (k >>= f) from rfl,
      _root_.LeanPcs.runWithHash_grind_eq_some_iff] at h
    obtain ⟨x, rest, h1, h2, h3, h4⟩ := h
    obtain ⟨a, s', h5, h6⟩ := ih h4
    exact ⟨a, s', (_root_.LeanPcs.runWithHash_grind_eq_some_iff _ _ _ _ _ _).2 ⟨x, rest, h1, h2, h3, h5⟩, h6⟩
  | commit height width k ih =>
    intro s b t h
    rw [show VerifierProgram.commit height width k >>= f = .commit height width (k >>= f) from rfl,
      _root_.LeanPcs.runWithHash_commit_eq_some_iff] at h
    obtain ⟨root, low, high, rest, h1, h2, h3⟩ := h
    obtain ⟨a, s', h4, h5⟩ := ih h3
    exact ⟨a, s', (_root_.LeanPcs.runWithHash_commit_eq_some_iff _ _ _ _ _ _ _).2
      ⟨root, low, high, rest, h1, h2, h4⟩, h5⟩
  | query i ps k ih =>
    intro s b t h
    rw [show VerifierProgram.query i ps k >>= f = .query i ps (fun rows ↦ k rows >>= f) from rfl,
      _root_.LeanPcs.runWithHash_query_eq_some_iff] at h
    obtain ⟨root, height, width, openings, rest, h1, h2, h3⟩ := h
    obtain ⟨a, s', h4, h5⟩ := ih _ h3
    exact ⟨a, s', (_root_.LeanPcs.runWithHash_query_eq_some_iff _ _ _ _ _ _ _).2
      ⟨root, height, width, openings, rest, h1, h2, h4⟩, h5⟩

/-- A value that an accepted run returns is one that the program returns. -/
theorem returns_of_runWithHash {A : Type} {Q : A → Prop} (P : VerifierProgram A) (hP : Returns Q P) :
    ∀ {s : LeanPcsState} {a : A} {s' : LeanPcsState}, _root_.LeanPcs.runWithHash H π P s = some (a, s') → Q a := by
  induction P with
  | ret a =>
    intro s a' s' h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact hP
  | fail => intro s a s' h; cases h
  | read k ih =>
    intro s a s' h
    obtain ⟨x, _, _, _, h'⟩ := (_root_.LeanPcs.runWithHash_read_eq_some_iff _ _ _ _ _).1 h
    exact ih x (hP x) h'
  | sample k ih => intro s a s' h; exact ih _ (hP _) (s := { s with sponge := (squeeze π s.sponge).2 }) h
  | grind bits k ih =>
    intro s a s' h
    obtain ⟨x, _, _, _, _, h'⟩ := (_root_.LeanPcs.runWithHash_grind_eq_some_iff _ _ _ _ _ _).1 h
    exact ih hP h'
  | commit height width k ih =>
    intro s a s' h
    obtain ⟨_, _, _, _, _, _, h'⟩ := (_root_.LeanPcs.runWithHash_commit_eq_some_iff _ _ _ _ _ _ _).1 h
    exact ih hP h'
  | query i ps k ih =>
    intro s a s' h
    obtain ⟨_, _, _, openings, _, _, _, h'⟩ := (_root_.LeanPcs.runWithHash_query_eq_some_iff _ _ _ _ _ _ _).1 h
    exact ih _ (hP _) h'

/-- A run of a program that never commits nor opens reads no root and no tree hash. -/
theorem runWithHash_noOpen {A : Type} (H' : Bytes → Id Digest320) (roots : List (Digest320 × Nat × Nat))
    (P : VerifierProgram A) (hP : NoOpen P) :
    ∀ {s : LeanPcsState} {a : A} {t : LeanPcsState}, _root_.LeanPcs.runWithHash H π P s = some (a, t) →
      _root_.LeanPcs.runWithHash H' π P { s with roots := roots } = some (a, { t with roots := roots }) := by
  induction P with
  | ret a =>
    intro s a' t h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | fail => intro s a t h; cases h
  | read k ih =>
    intro s a t h
    rw [_root_.LeanPcs.runWithHash_read_eq_some_iff] at h ⊢
    obtain ⟨x, rest, h1, h2, h3⟩ := h
    exact ⟨x, rest, h1, h2, ih x (hP x) h3⟩
  | sample k ih =>
    intro s a t h
    exact ih (squeeze π s.sponge).1 (hP _) (s := { s with sponge := (squeeze π s.sponge).2 }) h
  | grind bits k ih =>
    intro s a t h
    rw [_root_.LeanPcs.runWithHash_grind_eq_some_iff] at h ⊢
    obtain ⟨x, rest, h1, h2, h3, h4⟩ := h
    exact ⟨x, rest, h1, h2, h3, ih hP h4⟩
  | commit height width k ih => exact hP.elim
  | query i ps k ih => exact hP.elim

/-- **An accepted run of `verifyWhir` returns first the fold challenges of level `0`**, which the run of the fold
rounds of level `0` alone returns, with no root. -/
theorem foldRounds_of_verifyWhir {first : Level} {rest : List Level} {n : Nat} {point : List E} {value : E}
    {s s' : LeanPcsState} {folds : List E}
    (h : _root_.LeanPcs.runWithHash H π (Spec.LeanPcs.verifyWhir (first :: rest) n point value) s = some (folds, s')) :
    ∃ r, run π (foldRounds first.foldGrindingBits first.whir.fold value) { s with roots := [] } = some r ∧
      r.1.1 = folds.take first.whir.fold := by
  obtain ⟨W, hW, hR⟩ := whirLevels_cons n (((first :: rest).head?.map (·.whir.fold)).getD 0)
    (fun x ↦ eqEval point x) first rest 0 ⟨value, [], []⟩
  unfold Spec.LeanPcs.verifyWhir at h
  rw [hW] at h
  obtain ⟨r, t, hF, h⟩ := runWithHash_bind_some H π _ _ h
  · obtain ⟨u, hu⟩ := returns_of_runWithHash H π _ (hR r) h
    have hLength := returns_of_runWithHash H π _ (returns_foldRounds _ _ _) hF
    refine ⟨(r, { t with roots := [] }), ?_, ?_⟩
    · rw [_root_.LeanPcs.run_eq_withHash]
      exact runWithHash_noOpen H π (shake256_320With π) [] _ (noOpen_foldRounds _ _ _) hF
    · rw [← hu, List.nil_append, ← hLength, List.take_left]

/-- **The fold challenges of level `0` that `Prover.Zk.firstFolds` reads** are the first ones of an accepted run of
`verifyWhir`, on any tree hash. -/
theorem firstFolds_of_runWithHash (claim : Claim) (proof : Proof) {n : Nat} (hn : claim.point.length = n)
    {levels : List Level} (hl : ladder n = some levels) {roots : List (Digest320 × Nat × Nat)} {folds : List E}
    {s : LeanPcsState}
    (h : _root_.LeanPcs.runWithHash H π (Spec.LeanPcs.verifyWhir levels n claim.point claim.value)
      ⟨⟨_root_.LeanPcs.claimSeedWith π claim, [], none⟩, proof, roots, {}⟩ = some (folds, s)) :
    Prover.Zk.firstFolds π claim proof = some (folds.take LeanVM.Parameters.Whir.initialFold) := by
  subst hn
  rcases levels with _ | ⟨⟨first, bits⟩, rest⟩
  · cases h
  · obtain ⟨r, hr, hr1⟩ := foldRounds_of_verifyWhir H π h
    have hFold : first.fold = LeanVM.Parameters.Whir.initialFold := ladder_head_fold hl
    have hr' : run π (foldRounds bits first.fold claim.value)
        ⟨⟨_root_.LeanPcs.claimSeedWith π claim, [], none⟩, proof, [], {}⟩ = some r := hr
    unfold Prover.Zk.firstFolds
    rw [hl]
    show Option.map (fun x ↦ x.1.1) (run π (foldRounds bits first.fold claim.value)
      ⟨⟨_root_.LeanPcs.claimSeedWith π claim, [], none⟩, proof, [], {}⟩) = _
    rw [hr', Option.map_some, hr1]
    exact congrArg (fun k ↦ some (folds.take k)) hFold

/-- **The fold challenges of level `0` that `Prover.Zk.firstFolds` reads** are the first ones that `verifyFoldsWith`
gives. -/
theorem firstFolds_of_verifyFoldsWith {n : Nat} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof)
    {folds : List E} (h : verifyFoldsWith (M := Id) π ⟨n⟩ commitment claim proof = some folds) :
    Prover.Zk.firstFolds π ⟨commitment, claim.point.toList, claim.value⟩ proof =
      some (folds.take LeanVM.Parameters.Whir.initialFold) := by
  unfold verifyFoldsWith at h
  rcases hl : ladder n with _ | _ | ⟨first, rest⟩
  · simp [hl] at h
  · simp [hl] at h
  · simp only [hl, id_bind] at h
    rcases hrun : run π (Spec.LeanPcs.verifyWhir (first :: rest) n claim.point.toList claim.value)
      ⟨⟨Spec.LeanPcs.claimSeedWith π ⟨n⟩ commitment claim, [], none⟩, proof,
        [(commitment.root, levelHeight n first.whir, Shape.lanes ⟨n⟩)], {}⟩ with _ | ⟨folds', s⟩
    · rw [hrun] at h
      cases h
    · rw [hrun] at h
      have hf : folds' = folds := by
        by_cases he : s.proof.isEmpty
        · simp only [he, ↓reduceIte] at h
          exact Option.some.inj h
        · simp [he] at h
      subst hf
      rw [_root_.LeanPcs.run_eq_withHash] at hrun
      exact firstFolds_of_runWithHash (shake256_320With π) π _ proof (by simp) hl hrun

end RunId

section Good

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- **An opening is good** as the verifier's run, then, if it accepts, the fold challenges of level `0`. -/
theorem goodOpening_eq {n : Nat} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) :
    Prover.Zk.goodOpening π ⟨commitment, claim.point.toList, claim.value⟩ proof =
      verifyFoldsWith π ⟨n⟩ commitment claim proof >>= fun r ↦
        if r.isSome then
          (Option.map fun folds ↦ folds.all fun x ↦ !inK x) <$>
            Prover.Zk.firstFolds π ⟨commitment, claim.point.toList, claim.value⟩ proof
        else pure none := by
  refine Eq.trans ?_ (verifyReadWith_bind π commitment claim proof fun good ↦ if good then
    (Option.map fun folds ↦ folds.all fun x ↦ !inK x) <$>
      Prover.Zk.firstFolds π ⟨commitment, claim.point.toList, claim.value⟩ proof
    else pure none)
  unfold Prover.Zk.goodOpening
  refine bind_congr fun r ↦ ?_
  rcases r with _ | _
  · rfl
  · simp only [Option.isSome_some, ↓reduceIte, map_eq_pure_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | _ <;> rfl

end Good

/-- **In `Id` an opening is good** when the verifier accepts it and no fold challenge of level `0` lies in `K`. -/
theorem goodOpening_id (π : KeccakState → Id KeccakState) {n : Nat} (commitment : Commitment) (claim : PcsClaim n)
    (proof : Proof) :
    Prover.Zk.goodOpening π ⟨commitment, claim.point.toList, claim.value⟩ proof =
      (verifyFoldsWith (M := Id) π ⟨n⟩ commitment claim proof).map fun folds ↦
        (folds.take LeanVM.Parameters.Whir.initialFold).all fun x ↦ !inK x := by
  rw [goodOpening_eq]
  rcases h : verifyFoldsWith (M := Id) π ⟨n⟩ commitment claim proof with _ | folds
  · rfl
  · show Option.map _ (Prover.Zk.firstFolds (M := Id) π _ proof) = _
    rw [firstFolds_of_verifyFoldsWith π commitment claim proof h]
    rfl

end Spec.LeanPcs

end
