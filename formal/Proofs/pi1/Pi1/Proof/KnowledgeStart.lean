module

public import Pi1.Proof.KnowledgeLink
public import Pi1.Proof.WitnessFixed
import LeanVM.Facts.Lanes
import PcsUse.ChainBytes
public import Pi1.Proof.KnowledgeErrors
public import Pi1.Proof.Parts.Deployment

/-!
# A lost start

If the cells that the extractor decodes are a witness of the circuit for the ports that round `0` sends, and the
bytecode's value that round `0` sends is true, the extractor's proof is accepted (`extracts_of_not_lost`). The public
input's words are the circuit's public words (`portWords_eq`), and `F` holds the bytecode (`fixed_bytecode`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open Spec LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Security Security.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit words)

theorem beWord_eq_littleEndianLane {b : Bytes} (hb : b.length = 8) :
    Spec.Chain.beWord b = LeanVM.Protocol.KeccakHash.littleEndianLane b.reverse 0 := by
  conv_rhs => rw [← PcsUse.ChainBytes.wordBe_beWord hb, PcsUse.ChainBytes.wordBe_eq_reverse, List.reverse_reverse]
  simpa using (LeanVM.Protocol.KeccakHash.littleEndianLane_wordBytes_append (Spec.Chain.beWord b) []).symm

/-- **The public input's words are the circuit's public words.** -/
theorem portWords_eq (i : Input) {rest : List E} (hrest : rest ≠ []) :
    portWords (Spec.Record.publicWords i.toList ++ rest) =
      VerifierCircuit.Statement.publicWords i rest.dropLast (rest.getLastD 0) := by
  have hlen : (Spec.Record.publicWords i.toList).length = inputPorts := by simp [Spec.Record.publicWords, inputPorts]
  unfold portWords VerifierCircuit.Statement.publicWords
  rw [List.take_left' hlen, List.drop_left' hlen, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hrest,
    Option.getD_some, List.dropLast_append_getLast hrest]
  congr 2
  simp only [Spec.Record.publicWords, List.map_map]
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  show (Spec.Chain.beWord _) = _
  exact beWord_eq_littleEndianLane (by simp; omega)

theorem getElem!_foldl_setLanes (o : ℕ) (L : List UInt64) (words : Array K) {k : ℕ} (hk : k < L.length)
    (hsz : o + L.length ≤ words.size) :
    (L.zipIdx.foldl (fun words (b, i) ↦ words.set! (o + i) (K.ofLane b)) words)[o + k]! = K.ofLane L[k] := by
  have h : L.zipIdx.foldl (fun words (b, i) ↦ words.set! (o + i) (K.ofLane b)) words =
      ((L.map K.ofLane).zipIdx 0).foldl (fun words (w, i) ↦ words.set! (o + i) w) words := by
    rw [List.zipIdx_map, List.foldl_map]
    rfl
  rw [h, foldl_set_getElem!, List.length_map, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩),
    show o + k - o - 0 = k by omega]
  simp [hk]

theorem size_foldl_setLanes (o : ℕ) : ∀ (L : List UInt64) (n : ℕ) (words : Array K),
    ((L.zipIdx n).foldl (fun words (b, i) ↦ words.set! (o + i) (K.ofLane b)) words).size = words.size
  | [], _, _ => rfl
  | _ :: L, n, words => by rw [List.zipIdx_cons, List.foldl_cons, size_foldl_setLanes o L]; simp

theorem getD_foldl_setLanes (o : ℕ) (L : List UInt64) (words : Array K) {k : ℕ} (hk : k < L.length)
    (hsz : o + L.length ≤ words.size) :
    (L.zipIdx.foldl (fun words (b, i) ↦ words.set! (o + i) (K.ofLane b)) words).getD (o + k) 0 = K.ofLane L[k] := by
  have h := getElem!_foldl_setLanes o L words hk hsz
  rw [Array.getElem!_eq_getD] at h
  exact h

/-- **`F` holds the bytecode** in its bytecode column. -/
theorem fixed_bytecode {c : Circuit} {bytecode : List UInt64} {shape root : Bytes} {s : Setup}
    (hnew : Setup.new c bytecode shape root = some s) {k : ℕ} (hk : k < bytecode.length) :
    s.fixed.getD (s.layout.bytecode.offset + k) 0 = K.ofLane bytecode[k] := by
  obtain ⟨-, -, hvars⟩ := setup_facts hnew
  obtain ⟨hpow, -, -, rfl⟩ := setup_new c bytecode hnew
  have hb : (setupOf c bytecode shape root).layout.bytecode = (fPlaced c bytecode).1[69]! := by
    show (fPlaced c bytecode).1[(blockVars c).length + 8]! = _
    rw [blockVars_length]
  have hend := fPlaced_end c bytecode (t := 69) (by omega)
  rw [← hb, hvars, ← hpow] at hend
  have hsz := fixedOf_size c bytecode
  rw [hb] at hend ⊢
  show (fixedOf c bytecode).getD _ 0 = _
  unfold fixedOf at hsz ⊢
  dsimp only at hsz ⊢
  simp only [blockVars_length, Nat.reduceAdd] at hsz ⊢
  rw [size_foldl_setLanes] at hsz
  exact getD_foldl_setLanes _ bytecode _ hk (by rw [hsz]; exact hend)

/-- **A start that is not lost is extracted.** At the setup `s` of the root of `F`, if the cells decoded from the words
of `C1` that the extractor finds are a witness of the circuit for the ports that the stream sends, and the bytecode's
value is true, the extractor's proof is accepted. -/
theorem extracts_of_not_lost {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)} (h : IsPi1 m c bytecode
                                                                                           shape)
    (hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) serialize)
    {root : Root} {i : Input} {stream : Bytes} {log : Rpm.Log} {s : Setup}
    (hnew : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s)
    {W1 : Vector K (2 ^ (stackShape s.layout c1).n)}
    (hW1 : LeanPcs.pcsExtractor (stackShape s.layout c1) (c1Commitment stream) log = some W1)
    (hnot : ¬ Lost c s i.toList (some ⟨_, W1⟩) ((Pi1.Statement.portsOf s.layout i stream).drop inputPorts)) :
    Extracts m i (extractor LeanPcs.pcsExtractor c bytecode shape serialize (witnessOf c) root i stream log) := by
  obtain ⟨-, -, hvars⟩ := setup_facts hnew
  obtain ⟨hpow, -, -, -⟩ := setup_new c bytecode hnew
  have hlenP : (Spec.Record.publicWords i.toList).length = inputPorts := by
    simp [Spec.Record.publicWords, inputPorts]
  have hports : Spec.Record.publicWords i.toList ++ (Pi1.Statement.portsOf s.layout i stream).drop inputPorts =
      Pi1.Statement.portsOf s.layout i stream := by
    rw [Pi1.Statement.portsOf, List.drop_left' hlenP]
  have hvals : ((Pi1.Statement.portsOf s.layout i stream).drop inputPorts).length = s.layout.bytecode.vars + 1 := by
    rw [Pi1.Statement.portsOf, List.drop_left' hlenP, List.length_map, List.length_range]
  set vals := (Pi1.Statement.portsOf s.layout i stream).drop inputPorts with hv
  have hne : vals ≠ [] := fun h0 ↦ by rw [h0] at hvals; simp at hvals
  have hpa : portsAt s i.toList vals = Pi1.Statement.portsOf s.layout i stream := by
    rw [portsAt, pad_of_length hvals, hports]
  simp only [Lost, not_or, not_not] at hnot
  rw [hpa] at hnot
  obtain ⟨hsat, hbt⟩ := hnot
  have hlast : (Spec.Record.publicWords i.toList ++ vals).getLastD 0 = vals.getLastD 0 := by
    simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast hne, Option.some_or]
  rw [BytecodeTrue, ← hports, List.drop_left' hlenP, hlast] at hbt
  have hcode : LeanVM.bytecodeWords m.program = bytecode.map K.ofLane := h.program.symm
  have hdrop : vals.dropLast.length = s.layout.bytecode.vars := by rw [List.length_dropLast, hvals]; rfl
  have hval : LeanVM.Protocol.Verifier.multilinearEval ((LeanVM.bytecodeWords m.program).map ofK) vals.dropLast =
      vals.getLastD 0 := by
    rw [multilinearEval_eq_rowValue _ _ (by rw [hcode, List.length_map, List.length_map, hdrop, hvars, ← hpow]),
      hbt, rowValue, hdrop]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range, hvars, ← hpow] at hk
    rw [fixed_bytecode hnew hk, hcode, List.map_map, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map]
    rfl
  obtain ⟨u, cl, hser, hdef⟩ := hcc.deferred i _ ⟨vals.dropLast,
    by rw [hcode, List.length_map, hdrop, hvars, ← hpow], by rw [hval, ← portWords_eq i hne, hports]; exact hsat⟩
  refine ⟨u, ?_, acceptsU_of_deferred hdef⟩
  simp only [extractor, hnew, hW1, Option.bind_eq_bind, Option.bind_some]
  rw [show (stacksOf s fun x ↦ W1.toList.getD x 0) = baseWords s (wordsOf (some ⟨_, W1⟩)) from rfl, hser]
  rfl

end Pi1.Proof.Knowledge

end
