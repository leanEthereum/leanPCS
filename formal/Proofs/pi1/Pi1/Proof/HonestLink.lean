module

public import Pi1.Proof.HonestCore
public import Pi1.Proof.HonestRun
public import Pi1.Proof.HonestCheck
public import Pi1.Proof.Knowledge
public import Pi1.Proof.KnowledgeLink
public import LeanPcs.Complete.Levels

/-!
# The honest run's claims

At every permutation `g` the honest prover's stream is a value, and π1's verifier reads on it the claims on `C1`, `C2`
and `F` at their committed words (**`coreFacts`**). The verifier is its chain program (`ObsEq`), which reads the
writer's transcript (`runW_written`), whose last check holds (`check_honest`) when the front is good
(`FrontFacts`), and whose claims are the committed words' values at the point (`claimOn_words`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi1.Proof.Knowledge (chainLayout tailChalsOf prog check modelOf roundAt)
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open Security.Pi1 (Input Root Protocol)

/-- **The honest commitment** at a valid shape is a commitment to the words. -/
theorem commit_valid (π : KeccakState → Id KeccakState) {shape : Spec.LeanPcs.Shape} (h : shape.Valid)
    (words : Vector K (2 ^ shape.n)) :
    ∃ com : Spec.LeanPcs.Prover.Committed shape, Spec.LeanPcs.Prover.commit π shape words = pure (some com) ∧
      com.words = words := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder h
  unfold Spec.LeanPcs.Prover.commit
  rw [hl]
  exact ⟨_, rfl, rfl⟩

/-- **The verifier's claims read the run through `obsOf`.** -/
theorem claimsOf_eq {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState) (layout : Layout)
    (iv publicInput stream : Bytes) :
    claimsOf π layout iv publicInput stream = seedWith π iv publicInput >>= fun seed ↦
      (fun x ↦ acc (obsOf x)) <$>
        runC (verify layout (Spec.Record.publicWords publicInput)) π (KeccakChannel.start seed stream) := by
  unfold claimsOf
  refine bind_congr fun seed ↦ ?_
  rw [map_eq_bind_pure_comp]
  show runC _ π _ >>= _ = _
  refine bind_congr fun r ↦ ?_
  obtain ⟨_ | claims, c⟩ := r
  · rfl
  · show pure _ = pure _
    congr 1
    unfold acc obsOf
    cases hz : c.zeros.all (· == 0) <;> by_cases h : c.cursor = c.stream.size <;> simp [hz, h]

/-- **A claim on committed words** has the row value of the words at the point. -/
theorem claimOn_words {shape : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed shape) {F : ℕ → K}
    (hw : com.words = stackVector shape F) {p : List E} (hp : p.length = shape.n) :
    claimOn com p = ⟨rootHalves (Spec.LeanPcs.digestBytes com.commitment.root), p,
      rowValue (fun y ↦ if y < 2 ^ shape.n then ofK (F y) else 0) p⟩ := by
  unfold claimOn
  rw [Knowledge.multilinearEval_eq_rowValue _ _ (by simp [hp])]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_range, hp] at hy
  simp [hw, stackVector, hy]

/-- The verifier's claims at a function. -/
theorem claimsOf_id (π : KeccakState → Id KeccakState) (layout : Layout) (iv publicInput stream : Bytes) :
    Id.run (claimsOf π layout iv publicInput stream) =
      acc (obsOf (Id.run (runC (verify layout (Spec.Record.publicWords publicInput)) π
        (KeccakChannel.start (Id.run (seedWith π iv publicInput)) stream)))) := by
  rw [claimsOf_eq]
  rfl

theorem acc_readerAt {α : Type} (a : α) {c : KeccakChannel} (hc : Written c) :
    acc (obsOf (Except.ok a, readerAt c c.stream.toList #[0])) = some a := by
  have hc' : c.cursor = c.stream.size := hc
  simp [acc, obsOf, readerAt, hc']

/-- **The front of the honest run holds.** For the setup at a root and a witness for the input, the ports start with
the input's words and send the bytecode's point and its true value, the bytecode is in `F`, and the first five
challenges are good at every `α` off the poles. -/
def FrontFacts (p : LeanVM.Semantics.LeanIsaProgram) (c : Circuit) (bytecode : List UInt64) (shape : Bytes) : Prop :=
  ∀ (root : Root) (s : Setup) (i : Input) (w : Array UInt64),
    Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
    VerifierCircuit.Statement.satisfied p c i w →
    (portsOf c w).take inputPorts = Spec.Record.publicWords i.toList ∧
      ((portsOf c w).drop inputPorts).length = s.layout.bytecode.vars + 1 ∧
      Knowledge.BytecodeTrue s (portsOf c w) ∧
      s.layout.bytecode.stack = f ∧
      ∀ x : List E, x.getD 0 0 ∉ poles s.layout → Good s (portsOf c w) (c1Words s c w) (c2At s c w) x

/-- **The honest run's claims.** -/
theorem coreFacts {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    (hm : IsPi1 m c bytecode shape)
    (hsizes : ∀ (root : Root) (s : Setup), Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hfront : FrontFacts m.program c bytecode shape) : CoreFacts m.program c bytecode shape := by
  intro g root s iv i w hs hw hα
  obtain ⟨s', hs', hfits, -⟩ := hm.setup root
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  have hsz := hsizes root s' hs
  obtain ⟨hpw, hplen, hbc, hf, hgood⟩ := hfront root s' i w hs hw
  set π := permOf g
  set ports := portsOf c w
  set W1 := c1Words s' c w
  set pw := Spec.Record.publicWords i.toList
  set seed := Id.run (seedWith π iv i.toList)
  choose com₁ hcom₁ hw₁ using fun words ↦ commit_valid π (hsz.valid c1 (by decide)) words
  choose com₂ hcom₂ hw₂ using fun words ↦ commit_valid π (hsz.valid c2 (by decide)) words
  set first := com₁ (stackVector _ W1)
  set root₁ := Spec.LeanPcs.digestBytes first.commitment.root
  set w₀ := Id.run (writeRound π root₁ (ports.drop inputPorts) (.wide 5) (KeccakChannel.start seed []))
  set second := com₂ (stackVector _ (c2At s' c w w₀.1))
  set root₂ := Spec.LeanPcs.digestBytes second.commitment.root
  set w₁ := Id.run (writeRound π root₂ [] (.wide 2) w₀.2)
  set t := tailAt s' ports W1 (c2At s' c w) (w₀.1 ++ w₁.1)
  set start : Done :=
    [((some (rootHalves root₁), ports.drop inputPorts), w₀.1), ((some (rootHalves root₂), []), w₁.1)]
  set msg : Done → List E := fun d ↦ Tail.honest t (tailChalsOf d)
  set wr := Id.run (writeRounds π chainLayout msg
    (7 + s'.layout.rows + s'.layout.packs.tables.length + s'.layout.slots) start w₁.2)
  set values := (List.range 3).map fun g ↦ rowValue (t.stack g) ((t.point (tailChalsOf wr.1)).take (t.vars g))
  set cfin := writeBytes wr.2 (scalarsBytes values)
  have hp := packs_log_of_new hs
  have hvalid : t.Valid := tailOf_valid s' ports hfits hp _ _
  have hfront' : Id.run (frontWith π π s' c w iv i.toList) = some (first, w₀.1, w₀.2) := by
    simp only [frontWith, hcom₁, pure_bind]
    rfl
  have hstream : Id.run (streamWith π π s' c w iv i.toList) = some (cfin.stream.toList, first, second) := by
    simp only [streamWith, frontWith, hcom₁, hcom₂, pure_bind]
    rfl
  have hα' : w₀.1.getD 0 0 ∉ poles s'.layout := by
    have h : alphaAt g s' c w iv i.toList = w₀.1.getD 0 0 := by rw [alphaAt, hfront']; rfl
    rwa [h] at hα
  have hfitS : DrawsFit chainLayout start := by
    intro k hk
    rcases k with _ | _ | k
    · exact length_drawWith π (.wide 5) _
    · exact length_drawWith π (.wide 2) _
    · simp [start] at hk
  obtain ⟨hlenD, htake, hfitD, hmsgD⟩ :=
    writeRounds_fst π chainLayout msg (7 + s'.layout.rows +
      s'.layout.packs.tables.length + s'.layout.slots) start w₁.2 hfitS
  have hlen2 : start.length = 2 := rfl
  rw [hlen2] at hlenD htake hmsgD
  have hD : ∀ k < 2, wr.1.getD k default = start.getD k default := fun k hk ↦ by
    rw [← htake, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  have hD0 : wr.1.getD 0 default = ((some (rootHalves root₁), ports.drop inputPorts), w₀.1) := hD 0 (by norm_num)
  have hD1 : wr.1.getD 1 default = ((some (rootHalves root₂), []), w₁.1) := hD 1 (by norm_num)
  have hcheck : check s' pw wr.1 values = true := by
    have h := check_honest W1 (c2At s' c w) hfits hp hf hpw hbc (D := wr.1) (by rw [hlenD]; omega) hfitD
      (by rw [hD0]) (by rw [hD0]; exact hgood _ hα') fun k hk h2 ↦ by
        rw [hmsgD k hk h2, hD0, hD1]
    rw [hD0, hD1] at h
    exact h
  have hmsg : ∀ j < 7 + s'.layout.rows + s'.layout.packs.tables.length + s'.layout.slots,
      ∀ d : Done, d.length = 2 + j → DrawsFit chainLayout d →
      (msg d).length = (roundAt s'.layout (j + 2)).nv := fun j _ d hd hdf ↦ by
    have h := length_tailChalsOf_take hdf (k := j) (by omega)
    rw [List.take_of_length_le (by omega)] at h
    exact length_honest t hvalid rfl h
  have hrun : runC (runW (prog s' pw) chainLayout) π (KeccakChannel.start seed cfin.stream.toList) =
      pure (.ok (Knowledge.claimsOf s' pw wr.1 values), readerAt cfin cfin.stream.toList #[0]) :=
    runW_written π pw (LeanPcs.length_digestBytes _) (LeanPcs.length_digestBytes _) hplen msg hmsg
      (by simp [values]) hcheck
  refine ⟨cfin.stream.toList, first, second, hstream, (modelOf s' pw wr.1).point (tailChalsOf wr.1),
    fun fixed hfw hfc ↦ ?_⟩
  have hobs' : obsOf (Id.run (runC (verify s'.layout (Spec.Record.publicWords i.toList)) π
      (KeccakChannel.start (Id.run (seedWith π iv i.toList)) cfin.stream.toList))) =
      obsOf (Id.run (runC (runW (prog s' pw) chainLayout) π (KeccakChannel.start seed cfin.stream.toList))) :=
    Knowledge.obsEq_prog hs hfits i.toList Id π _
  have hW : Written cfin :=
    (written_writeRounds π _ _ _ _ _ (written_writeRound π _ _ _ (written_writeRound π _ _ _ rfl))).writeBytes _
  rw [claimsOf_id, hobs', hrun]
  refine (acc_readerAt _ hW).trans ?_
  congr 1
  have hroot : s'.layout.fixed = Spec.LeanPcs.digestBytes root.root := by
    obtain ⟨-, -, -, hs''⟩ := setup_new c bytecode hs
    rw [hs'']
    rfl
  have hr : ((modelOf s' pw wr.1).point (tailChalsOf wr.1)).length = s'.layout.packs.rowVars + s'.layout.slots := by
    simp [Tail.point, modelOf, tailOf]
  have hn : ∀ g < 3, (((modelOf s' pw wr.1).point (tailChalsOf wr.1)).take (s'.layout.stacks.getD g 0)).length =
      s'.layout.stacks.getD g 0 := fun g hg ↦ by
    rw [List.length_take, hr]
    exact min_eq_left (hvalid.vars g hg)
  have hw0 : w₀.1.length = 5 := length_drawWith π (.wide 5) _
  have hz5 : (w₀.1 ++ w₁.1).take 5 = w₀.1 := List.take_left' hw0
  rw [claimOn_words first (hw₁ _) (hn c1 (by decide)), claimOn_words second (hw₂ _) (hn c2 (by decide)),
    claimOn_words fixed hfw (hn f (by decide)), hfc, ← hroot]
  unfold Knowledge.claimsOf
  rw [show List.range 3 = [0, 1, 2] from rfl]
  have hst (g : ℕ) : s'.layout.stacks[g]! = s'.layout.stacks.getD g 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  simp only [List.map_cons, List.map_nil, hD0, hD1, hst, List.cons.injEq, and_true]
  refine ⟨rfl, ?_, rfl⟩
  have hv : values[1]! = rowValue (fun y ↦ if y < 2 ^ (stackShape s'.layout c2).n then ofK (c2At s' c w w₀.1 y) else 0)
      (((modelOf s' pw wr.1).point (tailChalsOf wr.1)).take (s'.layout.stacks.getD c2 0)) := by
    show rowValue (fun y ↦ if y < 2 ^ (stackShape s'.layout c2).n then
      ofK (c2At s' c w ((w₀.1 ++ w₁.1).take 5) y) else 0) _ = _
    rw [hz5]
    rfl
  rw [hv]
  rfl

end Pi1.Proof.Honest

end
