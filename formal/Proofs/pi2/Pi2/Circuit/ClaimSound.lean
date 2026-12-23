module

public import Pi2.Circuit.Ports

/-!
# π2's compiled circuit: a hashed claim's message spells its claim

The chunks of a hashed claim (`claimChunks`) spell `tag32("leanPCS-claim") ‖ claim`, the claim as π1's graph run
encodes it (`chunks_bytes`: `Spec.Pi1.claimOfWords` of its words' bytes), the elements' values the expanded graph's;
and the message the circuit hashes holds those bytes' bits (`claim_msg`), chunk by chunk (`chunk_bits`): constant
bits, stream bits, an element's bits (constant, a hashed read's stream bits, or free bits whose packings its limbs
equal, `free_bits`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay

/-- A chunk's bytes: constant bytes, stream bytes, an element's 24 bytes. -/
def chunkBytes (S : Spec.Bytes) (X : Array Value) : Chunk → Spec.Bytes
  | .bytes b => b
  | .stream a len => (S.drop a).take len
  | .elem x => scalarBytes (X[x]!).toE

theorem flatMap_drop_last (l : List Spec.Bytes) :
    l.dropLast.flatMap (·.drop 8) ++ ((l.getLast?.map (·.drop 8)).getD []) = l.flatMap (·.drop 8) := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, rfl⟩
  · subst h; rfl
  · simp

theorem restChunks_bytes (map : Array Nat) (S : Spec.Bytes) (X : Array Value) (V : Array Value)
    (hXV : ∀ id, X[map.getD id 0]! = V[id]!) :
    ∀ (rest : List Spec.Pi1.Word) (chunks : List Chunk), restChunks map rest = some chunks →
      chunks.flatMap (chunkBytes S X) = (rest.map (Word.bytes S V)).flatMap (·.drop 8) := by
  intro rest
  induction rest with
  | nil => intro chunks h; simp [restChunks] at h; subst h; rfl
  | cons w rest ih =>
    intro chunks h
    cases w with
    | const x =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih cs hcs]
      rfl
    | node id =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih cs hcs, chunkBytes, Word.bytes, hXV]
      simp
    | stream a => simp [restChunks] at h

/-- **A claim's chunks spell `tag32 ‖ claim`**, the claim π1's graph run encodes. -/
theorem chunks_bytes (map : Array Nat) (S : Spec.Bytes) (X V : Array Value) (hXV : ∀ id, X[map.getD id 0]! = V[id]!)
    {words : List Spec.Pi1.Word} (hw : 4 ≤ words.length) {chunks : List Chunk}
    (h : claimChunks map words = some chunks)
    (hroot : ∀ a, words.head? = some (.stream a) → a + 40 ≤ S.length) :
    chunks.flatMap (chunkBytes S X) =
      Spec.Frame.tag32 Spec.Frame.claimTag ++ claimOfWords (words.map (Word.bytes S V)) := by
  match words, hw, h, hroot with
  | w0 :: w1 :: w2 :: rest, hw, h, hroot =>
    have hn : (w0 :: w1 :: w2 :: rest).length - 4 = (rest.map (Word.bytes S V)).dropLast.length := by simp
    unfold claimChunks at h
    simp only [List.map_cons, claimOfWords]
    rw [List.append_assoc _ ((rest.map (Word.bytes S V)).dropLast.flatMap _), flatMap_drop_last]
    rw [hn] at h
    split at h
    · rename_i a b rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      split at h
      · rename_i hb
        subst hb
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨cs, hcs, rfl⟩ := h
        have ha := hroot a rfl
        simp only [List.flatMap_cons, chunkBytes, restChunks_bytes map S X V hXV _ cs hcs, Word.bytes]
        have e1 : Spec.bytesAt S a 32 = (S.drop a).take 32 := bytesAt_eq S (by omega)
        have e2 : (Spec.bytesAt S (a + 32) 32).take 8 = (S.drop (a + 32)).take 8 := by
          unfold Spec.bytesAt
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left (by omega)]
        have e3 : (S.drop a).take 40 = (S.drop a).take 32 ++ (S.drop (a + 32)).take 8 := by
          rw [show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
        simp only [List.append_assoc, e1, e2, e3, List.map_cons, List.flatMap_cons]
        rfl
      · cases h
    · rename_i x y rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, chunkBytes, restChunks_bytes map S X V hXV _ cs hcs, Word.bytes]
      simp only [List.append_assoc, List.map_cons, List.flatMap_cons]
      rfl
    · cases h

end Pi2.Circuit

end
