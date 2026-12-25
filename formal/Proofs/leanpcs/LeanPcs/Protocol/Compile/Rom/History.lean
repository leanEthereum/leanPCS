/-
  LeanPcs.Protocol.Compile.Rom.History

  The interactive history of a compiled verifier's run under recorded random-oracle answers:
  the run with every commitment replaced by the word extracted from the answers, the seeded
  verifier, and the facts relating the history to the run.
-/

module

public import LeanPcs.Protocol.Compile.Rom.Extract
public import LeanPcs.Protocol.OpenWithHashC

/-!
# The extracted history of a run

The random-oracle theorem bounds the probability that the compiled verifier accepts a proof
whose *extracted history* passes through a doomed boundary. The extracted history is the
interactive history (`List Ev`, `LeanPcs.Protocol.Compile.VerifierProgram`) of the compiled run, with
every
commitment's word read off the oracles' answers (`extract`): `xrun` is `run` with the hash and
the permutation answered by partial functions `H : Bytes → Option Digest256` and
`F : KState → Option KState` (the oracles' answers, a missing answer stopping the run), recording the scalars read, the
challenges squeezed, the proofs of work, the commitments with their extracted words, and the rows the openings return.

* `xrun_of_run`: an accepting run in `Option` has an extracted history.
* `xrun_prefix`: the history extends the history the run starts from.
* `xrunC`: the run at a hash kit, on the bare state of a run (`RunState`), with a completion of
  the opened leaves (`Completion`), which the final inequality follows; at the Keccak-256 kit, the stock
  completion gives `xrun` (`xrun_eq_xrunC`).
* `answer_of_openWithHashC`: when the answers are injective off the programmed inputs (no
  collision), the leaves an accepted opening rebuilds, completed to the commitment's width
  (`Completion.Fits`), are the rows the extracted word holds (`answer`), so the extracted history
  of an accepted run is an interactive run of the program
  (`LeanPcs.Protocol.Compile.Rom.Final`).

The verifier of the random-oracle theorem seeds its sponge by the seeding `σ` and runs `P`
(`verify`); `extractedFrom` is the extracted history of that run from a given history,
`[]` if it does not run to a verdict.
-/

namespace LeanPcs.Protocol.Compile.Rom

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Protocol.Rom

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-! ## The seeded verifier -/

/-! ## The run with its history -/

/-! ## The run with completed leaves -/

/-- **A completion of opened leaves**: at a history and a position, the leaf the compiled verifier
hashes, from the leaf it rebuilds off the proof's bytes (the zeros, then the row). The compiled
reading with a completion (`xrunC`) opens a commitment whose leaves hold words the proof does not
carry, computed by the verifier from what it has read. -/
abbrev Completion : Type := List Ev → ℕ → List K → List K

/-- The stock completion: the leaf as rebuilt. -/
def Completion.stock : Completion := fun _ _ leaf ↦ leaf

/-- **A completion fits a program**: at every opening of a run, it gives a leaf of the opened
commitment's width from a leaf of that width. -/
def Completion.Fits {α : Type} (cmp : Completion) (P : VerifierProgram α) : Prop :=
  ∀ h i ps k, P.Reachable h → P.after h = some (.query i ps k) → ∀ c, (commits h)[i]? = some c →
    ∀ q ∈ ps, ∀ leaf : List K, leaf.length = c.2.1 → (cmp h q leaf).length = c.2.1

/-- The stock completion fits every program. -/
theorem Completion.fits_stock {α : Type} (P : VerifierProgram α) : Completion.stock.Fits P :=
  fun _ _ _ _ _ _ _ _ _ _ _ hl ↦ hl

section XRunC

variable (kit : HashKit dw) (cmp : Completion) (H : Bytes → Option (Digest dw))
  (F : KeccakState → Option KeccakState)

/-- **The compiled run with completed leaves** at a hash kit, under the answers `H` and `F`, with
its extracted history: every commitment holds the word extracted for its root, read from the proof
and absorbed as the kit says, every opening the rows it returned, its leaves completed by `cmp` at
the history of the opening (`openWithHashC`). `none` on rejection or on a missing answer. At
the Keccak-256 kit the stock completion gives `xrun` (`xrun_eq_xrunC`). -/
noncomputable def xrunC {α : Type} : VerifierProgram α → RunState dw → List Ev →
    Option (α × RunState dw × List Ev)
  | .ret a, s, h => some (a, s, h)
  | .fail, _, _ => none
  | .read k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      xrunC (k x) { s with sponge := sp, proof := rest } (h ++ [Ev.read x])
    | _, _ => none
  | .sample k, s, h => (squeeze (m := Option) F s.sponge).bind fun r ↦
      xrunC (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then
        xrunC k { s with sponge := r.2, proof := rest } (h ++ [Ev.grind bits])
      else none
    | _, _ => none
  | .commit height width row k, s, h => match kit.takeRoot s.proof, s.sponge.ground with
    | some (root, rest), none =>
      (absorb (m := Option) F s.sponge (kit.scalars root).1 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 (kit.scalars root).2 dsObserve).bind fun sp1 ↦
        xrunC k { s with sponge := sp1, proof := rest,
                         roots := s.roots ++ [(root, height, width, row)] }
          (h ++ [Ev.commit height width (extract H root height width)])
    | _, _ => none
  | .query i ps k, s, h => match s.roots[i]? with
    | some (root, height, width, row) =>
      match openWithHashC (m := Option) H root height width row (cmp h) ps s.proof with
      | some (some (openings, rest)) =>
        xrunC (k (openings.map (·.leaf))) { s with proof := rest }
          (h ++ [Ev.query (openings.map (·.leaf))])
      | _ => none
    | none => none

/-- The extracted history of a run with completed leaves extends the history it starts from. -/
theorem xrunC_prefix {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev) {a : α} {s' :
        RunState dw} {hist : List Ev},
      xrunC kit cmp H F p s h = some (a, s', hist) → h <+: hist
  | .ret a, s, h, _, _, _, hr => by
    simp only [xrunC, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2.2]
  | .fail, s, h, _, _, _, hr => by simp [xrunC] at hr
  | .read k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
    · simp at hr
  | .sample k, s, h, _, _, _, hr => by
    simp only [xrunC, Option.bind_eq_some_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
  | .grind bits k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      split at hr
      · exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
      · simp at hr
    · simp at hr
  | .commit height width row k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
    · simp at hr
  | .query i ps k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · split at hr
      · exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
      · simp at hr
    · simp at hr

end XRunC

/-! ## Openings read the extracted rows -/

/-- A scalar read leaves fewer bytes. -/
theorem length_lt_of_takeScalar {bytes rest : Bytes} {x : E}
    (h : takeScalar bytes = some (x, rest)) : rest.length < bytes.length := by
  obtain ⟨pre, hpre, rfl⟩ := takeScalar_eq_some h
  simp [hpre]

/-- A root read leaves fewer bytes. -/
theorem length_lt_of_takeRoot {bytes rest : Bytes} {d : Digest dw}
    (h : kit.takeRoot bytes = some (d, rest)) : rest.length < bytes.length := by
  obtain ⟨pre, hpre, rfl⟩ := kit.takeRoot_eq_some h
  have := kit.rootLength_pos
  simp only [List.length_append, hpre]
  omega

/-- The roots a run holds, each with its height, leaf width and row width, as the commitments of
its extracted history, each one's rows fitting its leaves. -/
structure RootsInv (H : Bytes → Option (Digest dw)) (roots : List (Digest dw × ℕ × ℕ × ℕ))
    (h : List Ev) : Prop where
  /-- The history's commitments are the roots' extracted words. -/
  commits_eq : commits h = roots.map fun r ↦ (r.2.1, r.2.2.1, extract H r.1 r.2.1 r.2.2.1)
  /-- Every root's rows fit its leaves. -/
  fit : ∀ r ∈ roots, r.2.2.2 ≤ r.2.2.1

/-- With answers injective off the programmed inputs, the completed leaves an accepted opening
rebuilds, each of the commitment's width, are the rows the extracted word holds at the
positions. -/
theorem rows_of_openWithHashC {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H) {root : Digest dw} {ht w row : ℕ} {complete : ℕ → List K → List K} {ps : List ℕ}
    (hfit : ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (complete q (List.replicate (w - row) 0 ++ words)).length = w)
    {bytes : Bytes} {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (h : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    openings.map (·.leaf) = ps.map fun q ↦ extract H root ht w (q % 2 ^ ht) := by
  obtain ⟨⟨leafAt, pathAt, rfl⟩, -, hopen⟩ := openWithHashC_some H h
  rw [List.map_map]
  refine List.map_congr_left fun q hq ↦ ?_
  obtain ⟨-, ⟨words, hwords, hleaf⟩, ho⟩ :=
    hopen ⟨q, leafAt q, pathAt q⟩ (List.mem_map_of_mem hq)
  have hlen : (leafAt q).length = w := by
    have := hfit q hq words hwords
    rwa [← hleaf] at this
  rw [show (Merkle.Opening.leaf ⟨q, leafAt q, pathAt q⟩).length = w from hlen] at ho
  exact (extract_eq_of_openOne hH ho).symm

/-- An accepted opening with completed leaves leaves no more bytes than it was given. -/
theorem length_le_of_openWithHashC {H : Bytes → Option (Digest dw)} {root : Digest dw}
    {ht w row : ℕ} {complete : ℕ → List K → List K} {ps : List ℕ} {bytes : Bytes}
    {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (h : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    rest.length ≤ bytes.length := by
  obtain ⟨-, ⟨post, rfl⟩, -⟩ := openWithHashC_some H h
  simp

/-- **Openings with completed leaves answer from the extracted words.** With answers injective
off the programmed inputs, an accepted opening of the `i`-th root whose completed leaves have the
commitment's width returns the rows the `i`-th commitment of the extracted history holds. -/
theorem answer_of_openWithHashC {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H)
    {roots : List (Digest dw × ℕ × ℕ × ℕ)} {h : List Ev} (hR : RootsInv H roots h) {i : ℕ}
    {root : Digest dw} {ht w row : ℕ} (hi : roots[i]? = some (root, ht, w, row))
    {complete : ℕ → List K → List K} {ps : List ℕ}
    (hfit : ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (complete q (List.replicate (w - row) 0 ++ words)).length = w)
    {bytes : Bytes} {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (ho : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    answer h i ps = some (openings.map (·.leaf)) := by
  rw [answer, hR.commits_eq, List.getElem?_map, hi, rows_of_openWithHashC hH hfit ho]
  rfl

/-- **A fitting completion at an opening of a run**: the completed leaf of each position has the
opened commitment's width. -/
theorem Completion.Fits.at {α : Type} {cmp : Completion} {P : VerifierProgram α}
    (hcmp : cmp.Fits P) {H : Bytes → Option (Digest dw)} {roots : List (Digest dw × ℕ × ℕ × ℕ)}
    {h : List Ev} (hR : RootsInv H roots h) (hr : P.Reachable h) {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram α} (ha : P.after h = some (.query i ps k))
    {root : Digest dw} {ht w row : ℕ} (hi : roots[i]? = some (root, ht, w, row)) :
    ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (cmp h q (List.replicate (w - row) 0 ++ words)).length = w := by
  intro q hq words hwords
  have hc : (commits h)[i]? = some (ht, w, extract H root ht w) := by
    rw [hR.commits_eq, List.getElem?_map, hi]
    rfl
  have hrow : row ≤ w := hR.fit _ (List.mem_of_getElem? hi)
  exact hcmp h i ps k hr ha _ hc q hq _ (by simp [hwords]; omega)

section RootsInv

variable {H : Bytes → Option (Digest dw)} {roots : List (Digest dw × ℕ × ℕ × ℕ)} {h : List Ev}

/-- An event that commits nothing keeps the roots' reading. -/
private theorem rootsInv_append (hR : RootsInv H roots h) {e : Ev} (he : commits [e] = []) :
    RootsInv H roots (h ++ [e]) :=
  ⟨by rw [commits_append, he, List.append_nil]; exact hR.commits_eq, hR.fit⟩

theorem rootsInv_append_read (hR : RootsInv H roots h) (x : E) :
    RootsInv H roots (h ++ [Ev.read x]) := rootsInv_append hR rfl

theorem rootsInv_append_sample (hR : RootsInv H roots h) (c : E) :
    RootsInv H roots (h ++ [Ev.sample c]) := rootsInv_append hR rfl

theorem rootsInv_append_grind (hR : RootsInv H roots h) (bits : ℕ) :
    RootsInv H roots (h ++ [Ev.grind bits]) := rootsInv_append hR rfl

theorem rootsInv_append_query (hR : RootsInv H roots h) (rows : List (List K)) :
    RootsInv H roots (h ++ [Ev.query rows]) := rootsInv_append hR rfl

/-- A commitment whose rows fit its leaves keeps the roots' reading, its word the one extracted
for its root. -/
theorem rootsInv_append_commit (hR : RootsInv H roots h) (root : Digest dw) (ht : ℕ) {w row : ℕ}
    (hrow : row ≤ w) :
    RootsInv H (roots ++ [(root, ht, w, row)]) (h ++ [Ev.commit ht w (extract H root ht w)]) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [commits_append, List.map_append, hR.commits_eq]
    rfl
  · rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hR.fit r hr
    · exact hrow

end RootsInv

/-! ## The extracted history of the seeded verifier -/

end
end LeanPcs.Protocol.Compile.Rom
