module

public import Pi1.Proof.Honest
public import Pi1.Proof.KnowledgeStart
public import Pi1.Proof.KnowledgeErrors

/-!
# The honest ports

For a witness of the circuit at the public words of the input `i` and the elements `rest`, the honest ports
(`portsOf`) are the input's four words and then `rest` (**`portsOf_eq`**), because each port reads back the words
that the circuit's public words hold (`portWords_eq`). So the honest ports start with the input's words and send the
bytecode's point and its true value (**`ports_honest`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit words)
open Security.Pi1 (Input)

theorem getElem?_flatMap_words : ∀ (rest : List E) {e : ℕ} (k : Fin 3), e < rest.length →
    (rest.flatMap fun x ↦ (words x).toList)[3 * e + k]? = rest[e]?.map fun x ↦ (words x)[k]
  | [], _, _, h => absurd h (by simp)
  | a :: rest, 0, k, _ => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simp)]
    simp
  | a :: rest, e + 1, k, h => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
    simp only [Vector.length_toList, show 3 * (e + 1) + k - 3 = 3 * e + k by omega, List.getElem?_cons_succ]
    exact getElem?_flatMap_words rest k (by simpa using h)

/-- **The honest ports are the public values**, the input's words and then the elements that the circuit's public
words hold. -/
theorem portsOf_eq {c : Circuit} {w : Array UInt64} {i : Input} {rest : List E} (hrest : rest ≠ [])
    (hsize : c.ports.size = inputPorts + 3 * rest.length)
    (hports : c.ports.map (w.getD · 0) = VerifierCircuit.Statement.publicWords i rest.dropLast (rest.getLastD 0)) :
    portsOf c w = Spec.Record.publicWords i.toList ++ rest := by
  rw [← Knowledge.portWords_eq i hrest] at hports
  have hpw : (Spec.Record.publicWords i.toList).length = inputPorts := by
    simp [Spec.Record.publicWords, inputPorts]
  have hread (j : ℕ) (hj : j < c.ports.size) :
      some (w.getD c.ports[j]! 0) = (portWords (Spec.Record.publicWords i.toList ++ rest))[j]? := by
    rw [← hports, Array.getElem?_map, Array.getElem?_eq_getElem hj, getElem!_pos c.ports j hj]
    rfl
  refine List.ext_getElem? fun n ↦ ?_
  unfold portsOf
  by_cases hn : n < inputPorts
  · have h := hread n (by omega)
    simp only [portWords, List.take_left' hpw, List.drop_left' hpw, List.getElem?_toArray] at h
    rw [List.getElem?_append_left (by simp [hpw]; omega), List.getElem?_map] at h
    rw [List.getElem?_append_left (by simpa using hn), List.getElem?_append_left (by simpa [hpw] using hn),
      List.getElem?_map, List.getElem?_range hn]
    obtain ⟨x, hx⟩ : ∃ x, (Spec.Record.publicWords i.toList)[n]? = some x :=
      Option.isSome_iff_exists.mp (by simp [hpw, hn])
    rw [hx] at h ⊢
    simp only [Option.map_some, Option.some.injEq] at h ⊢
    rw [cell, h]
    have hx' : x ∈ Spec.Record.publicWords i.toList := List.mem_of_getElem? hx
    simp only [Spec.Record.publicWords, List.mem_map] at hx'
    obtain ⟨k, -, rfl⟩ := hx'
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = inputPorts + m := ⟨n - inputPorts, by omega⟩
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hpw]), List.length_map,
      List.length_range, hpw, Nat.add_sub_cancel_left, List.getElem?_map,
      show (c.ports.size - inputPorts) / 3 = rest.length by omega]
    by_cases hm : m < rest.length
    · rw [List.getElem?_range hm]
      have hk (k : Fin 3) : some (w.getD c.ports[inputPorts + 3 * m + k]! 0) = rest[m]?.map fun x ↦ (words x)[k] := by
        rw [hread _ (by omega), portWords, List.take_left' hpw, List.drop_left' hpw, List.getElem?_toArray,
          List.getElem?_append_right (by rw [List.length_map, hpw]; omega), List.length_map, hpw,
          show inputPorts + 3 * m + k - inputPorts = 3 * m + k by omega, getElem?_flatMap_words rest k hm]
      have h0 := hk 0
      have h1 := hk 1
      have h2 := hk 2
      rw [List.getElem?_eq_getElem hm] at h0 h1 h2 ⊢
      simp only [Option.map_some, Option.some.injEq, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at h0 h1 h2
      rw [Option.map_some, Option.some.injEq]
      simp only [cell, h0, h1, h2]
      rfl
    · rw [List.getElem?_eq_none (by simpa using hm), List.getElem?_eq_none (by omega)]
      rfl

/-- The bytecode's point and value take `vars + 1` ports after the input's, at every witness. -/
theorem length_drop_portsOf {c : Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
    (hs : Setup.new c bytecode shape root = some s) (w : Array UInt64) :
    ((portsOf c w).drop inputPorts).length = s.layout.bytecode.vars + 1 := by
  obtain ⟨-, hsize, -, -⟩ := setup_new c bytecode hs
  obtain ⟨-, -, hvars⟩ := Knowledge.setup_facts hs
  simp [portsOf, hsize, hvars]

/-- **The honest ports of a witness** start with the input's words, then send the bytecode's point and value, and
the value is the bytecode term of `F` at the point. -/
theorem ports_honest {p : LeanVM.Semantics.LeanIsaProgram} {c : Circuit} {bytecode : List UInt64} {shape root :
                                                                                                    Spec.Bytes} {s :
                                                                                                                  Setup} (hprog : bytecode.map K.ofLane = LeanVM.bytecodeWords p)
    (hs : Setup.new c bytecode shape root = some s) {i : Input} {w : Array UInt64}
    (hsat : VerifierCircuit.Statement.satisfied p c i w) :
    (portsOf c w).take inputPorts = Spec.Record.publicWords i.toList ∧
      ((portsOf c w).drop inputPorts).length = s.layout.bytecode.vars + 1 ∧ Knowledge.BytecodeTrue s (portsOf c w) := by
  obtain ⟨point, hpoint, hsat⟩ := hsat
  obtain ⟨hbl, hsize, -, -⟩ := setup_new c bytecode hs
  obtain ⟨-, -, hvars⟩ := Knowledge.setup_facts hs
  set code := LeanVM.bytecodeWords p
  set value := LeanVM.Protocol.Verifier.multilinearEval (code.map ofK) point
  have hlen : point.length = bits bytecode.length := by
    have h : 2 ^ point.length = 2 ^ bits bytecode.length := by
      rw [hpoint, ← hbl, ← hprog, List.length_map]
    exact Nat.pow_right_injective le_rfl h
  have hports := portsOf_eq (c := c) (w := w) (i := i) (rest := point ++ [value]) (by simp)
    (by simp [hsize, hlen])
    (by rw [List.dropLast_concat, List.getLastD_concat]; exact hsat.2.2.2.2.2.2)
  have hpw : (Spec.Record.publicWords i.toList).length = inputPorts := by
    simp [Spec.Record.publicWords, inputPorts]
  rw [hports, List.take_left' hpw, List.drop_left' hpw]
  refine ⟨rfl, by simp [hlen, hvars], ?_⟩
  unfold Knowledge.BytecodeTrue
  rw [List.drop_left' hpw, List.dropLast_concat, ← List.append_assoc, List.getLastD_concat, hvars, ← hlen]
  show LeanVM.Protocol.Verifier.multilinearEval (code.map ofK) point = _
  rw [Knowledge.multilinearEval_eq_rowValue _ _ (by rw [List.length_map, hpoint]), rowValue]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, hpoint] at hk
  have hk' : k < bytecode.length := by rw [← List.length_map (f := K.ofLane), hprog]; exact hk
  rw [Knowledge.fixed_bytecode hs hk', List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  simp only [code, ← hprog, List.getElem_map]

end Pi1.Proof.Honest

end
