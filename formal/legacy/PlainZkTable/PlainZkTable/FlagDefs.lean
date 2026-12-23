-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the flagged runs of the honest opening's history game).
import PlainZkTable.PrefixWhir

/-!
# The honest opening's stream of calls (`hd`) and what `hflag` needs of a run and of the prover

The history game `honestG L` replays the honest prover after the leaf digests (`post`) on the answers it is given:
after the queries `.inl dg, .inr y₁, …, .inr y_k` its answer on the table `t` is `hd L p t dg [y₁, …, y_k]`, the
prover's next call of `π` (or its output) when its calls so far were answered `y₁, …, y_k`
(`replay_runQs`: the replay of the run's queries is the list `hdList` of these heads).

* **`RunFacts`**: what a flagged real run of the history game gives (`FlagRun.lean`): its queries are
  `.inl dg, .inr y₁, …, .inr y_k`, its answers the prover's on the real table, each call answered by the
  permutation's edges, and the flag records a state of the run and a bad query of it.
* **`ProverFacts`**: what the honest prover gives (deterministic, about `post` alone; the prefix congruence and the
  opened leaves). At the coins `idCoins` of the run of a table `t₀` against a function `F` that answers the stream
  `ys` along that run (`Consistent`):
  - `full`: two tables with the same view at these coins have the same heads at every prefix of `ys`;
  - `qfree`: before an output with a proof, at any query positions `Q'`;
  - `reveal`: an output with a proof shows the leaves at the query positions.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs WhirView
open scoped ENNReal

noncomputable section

variable (L : Layout)

/-! ## The prover's heads on a stream of answers -/

/-- The honest opening's table game (`honestG L` is its history game). -/
abbrev Γ₀ : TGame L := repTGame L (fun _ _ ↦ ∅) (qp L.n)

/-- **The honest prover's next call or output** on the table `t` from the leaf digests `dg`, its calls so far
answered `ys`. -/
def hd (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) :
    (Γ₀ L).DA :=
  head (advance (post L p t dg) ys)

/-- The heads after each prefix of `ys`, the empty one first. -/
def hdList (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) :
    List (Γ₀ L).DA :=
  (List.range (ys.length + 1)).map fun j ↦ hd L p t dg (ys.take j)

/-- A start query. -/
def qStart (dg : Fin (nLeaves L) → Digest) : (Γ₀ L).DQ := Sum.inl dg

/-- An answer query. -/
def qAns (y : KeccakState) : (Γ₀ L).DQ := Sum.inr y

/-- The history game's query as the table game's. -/
def hq (d : (honestG L).DQ) : (Γ₀ L).DQ := d

/-- The queries of a run: start on `dg`, then the answers `ys`. -/
def runQs (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) : List (Γ₀ L).DQ :=
  qStart L dg :: ys.map (qAns L)

theorem hdList_concat (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState)
    (y : KeccakState) : hdList L p t dg (ys ++ [y]) = hdList L p t dg ys ++ [hd L p t dg (ys ++ [y])] := by
  unfold hdList
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range] at hj
    rw [List.take_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp)]

theorem length_hdList (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) :
    (hdList L p t dg ys).length = ys.length + 1 := by
  simp [hdList]

theorem getElem_hdList (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState)
    (j : ℕ) (hj : j < (hdList L p t dg ys).length) :
    (hdList L p t dg ys)[j] = hd L p t dg (ys.take j) := by
  simp [hdList]

/-- Equal heads at every prefix are equal head lists. -/
theorem hdList_eq_of (p : Fin L.dv → E) (t t' : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState)
    (h : ∀ j ≤ ys.length, hd L p t dg (ys.take j) = hd L p t' dg (ys.take j)) :
    hdList L p t dg ys = hdList L p t' dg ys := by
  unfold hdList
  refine List.map_congr_left fun j hj ↦ h j ?_
  rw [List.mem_range] at hj
  omega

theorem getLast?_hdList (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) : (hdList L p t dg ys).getLast? = some (hd L p t dg ys) := by
  rw [List.getLast?_eq_getElem?, length_hdList, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by rw [length_hdList]; omega), getElem_hdList, List.take_length]

/-- **The replay of a run's queries** on the table `t`: the state is the digests, the answers and the output so far,
the answers the heads. -/
theorem replay_runQs (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) :
    (Γ₀ L).replay p t (runQs L dg ys) = ((dg, ys, (hd L p t dg ys).getRight?), hdList L p t dg ys) := by
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    have e : runQs L dg (ys ++ [y]) = runQs L dg ys ++ [qAns L y] := by
      simp [runQs]
    rw [e, TGame.replay_concat, ih, hdList_concat]
    rfl

/-- **The answers on a run's queries**: `κH` is the head list. -/
theorem κH_runQs (p : Fin L.dv → E) (s : (honestG L).DS) (t : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) (hs : s.1 = runQs L dg ys) :
    (Γ₀ L).κH p s t = hdList L p t dg ys := by
  unfold TGame.κH
  rw [hs, replay_runQs]

/-- **The answer to the last query** of a run's queries is its last head. -/
theorem ans_runQs (p : Fin L.dv → E) (t : Table L.n) (qs : List (Γ₀ L).DQ) (d : (Γ₀ L).DQ)
    (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (h : qs ++ [d] = runQs L dg ys) :
    (Γ₀ L).ans p t qs d = hd L p t dg ys := by
  have h0 := congrArg Prod.snd (replay_runQs L p t dg ys)
  rw [← h, TGame.replay_concat] at h0
  have h2 := congrArg List.getLast? h0
  rw [List.getLast?_concat, getLast?_hdList] at h2
  exact Option.some.inj h2

/-- A prefix of a run's queries (with one more query) is the run's queries up to `k` answers. -/
theorem prefix_runQs {qs : List (Γ₀ L).DQ} {d : (Γ₀ L).DQ} {dg : Fin (nLeaves L) → Digest}
    {ys : List KeccakState} (h : qs ++ [d] <+: runQs L dg ys) :
    ∃ k ≤ ys.length, qs ++ [d] = runQs L dg (ys.take k) := by
  obtain ⟨u, hu⟩ := h
  have hl := congrArg List.length hu
  simp only [runQs, List.length_append, List.length_cons, List.length_map] at hl
  refine ⟨qs.length, by simp at hl; omega, ?_⟩
  have e : qs ++ [d] = (runQs L dg ys).take (qs.length + 1) := by
    rw [← hu, List.take_left' (by simp)]
  rw [e]
  simp only [runQs, List.take_succ_cons, List.map_take]

/-! ## What a flagged run gives -/

/-- **A flagged run of the honest opening's history game** at the table `t` (the real one): it was started on
digests `dg` and answered `ys`, its answers are the prover's heads, each call answered by the permutation's
edges, and the flag holds a state `ds` of the run with a bad query `d` (`ds`'s queries and `d` a prefix of the
run's). -/
def RunFacts (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (p : Fin L.dv → E) (t : Table L.n)
    (z : Bool × (honestG L).FState) : Prop :=
  ∃ (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (ds : (honestG L).DS) (d : (honestG L).DQ),
    z.2.2.1.1 = runQs L dg ys ∧ z.2.2.1.2.1 = hdList L p t dg ys ∧
    z.2.2.2 = some ds ∧ ds.1 ++ [hq L d] <+: z.2.2.1.1 ∧ bad p ds d ∧
    ∀ j (hj : j < ys.length), ∃ x, hd L p t dg (ys.take j) = .inl x ∧ forwardLookup z.2.1 x = some ys[j]

/-! ## What the honest prover gives -/

/-- **The coins of the run of `t₀` against `F`** from the leaf digests `dg` (as `coinsOf`): its out-of-domain point,
`λ`, the lane challenges and its query positions. -/
def idCoins (nq : ℕ) (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) : OpenCoins L.n 1 nq :=
  let tree := hybTree F L.n t (Array.ofFn dg)
  let zo := oodPoint F L.n ⟨tree.root, 0⟩
  let com : Commitment := ⟨tree.root, tableEval t.toArray zo⟩
  let point := List.ofFn (L.point p)
  pathCoins L.n nq zo (openTrace F nonceFuel tree t.toArray com ⟨point, tableEval t.toArray point⟩)

theorem coinsOf_eq (nq : ℕ) (p : Fin L.dv → E) (z : Bool × (honestG L).FState) :
    coinsOf L nq p z = idCoins L nq p (edgeF z.2.1) (runTable L p z.2.2.1) (startDigests z.2.2.1.1) := rfl

/-- **`F` answers the stream `ys` along the run of `t₀`**: each call the run makes is answered by `F` as by `ys`. -/
def Consistent (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) : Prop :=
  ∀ j (hj : j < ys.length) x, hd L p t₀ dg (ys.take j) = .inl x → F x = ys[j]

/-- **The run of `t₀` calls `π` before each answer of `ys`, and `F` answers each call as `ys` does.** -/
def Calls (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) : Prop :=
  ∀ j (hj : j < ys.length), ∃ x, hd L p t₀ dg (ys.take j) = .inl x ∧ F x = ys[j]

/-- **Tables with the same calls have the same coins** (to be proved with the prover's facts; the shared lemma the
freshness argument uses, `runTable` being a choice): if `F` answers the stream `ys` along the run of `t₁`, the run
of `t₂` makes the same calls and both end with an output after `ys`, their coins over `F` are the same. -/
def SameCallsCoins (p : Fin L.dv → E) (nq : ℕ) : Prop :=
  ∀ F t₁ t₂ dg ys, Consistent L p F t₁ dg ys →
    (∀ j ≤ ys.length, hd L p t₁ dg (ys.take j) = hd L p t₂ dg (ys.take j)) →
    (∃ o, hd L p t₁ dg ys = .inr o) → idCoins L nq p F t₁ dg = idCoins L nq p F t₂ dg

/-- **What the honest prover gives** at the claim point `p`, `nq` query positions (the prefix congruence and the
opened leaves; deterministic, about `post` alone). -/
structure ProverFacts (p : Fin L.dv → E) (nq : ℕ) : Prop where
  /-- Tables with the same view at the run's coins have the same heads at every prefix. -/
  full : ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ t t',
    view (idCoins L nq p F t₀ dg) (L.point p) t = view (idCoins L nq p F t₀ dg) (L.point p) t' →
    ∀ k ≤ ys.length, hd L p t dg (ys.take k) = hd L p t' dg (ys.take k)
  /-- Before an output with a proof, the heads do not read the opened rows: any query positions do. -/
  qfree : ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ (Q' : Fin nq → Fin (2 ^ (L.n - 5))) t t',
    view (BadProb.withQ (idCoins L nq p F t₀ dg) Q') (L.point p) t =
      view (BadProb.withQ (idCoins L nq p F t₀ dg) Q') (L.point p) t' →
    ∀ k ≤ ys.length, (∀ o, hd L p t₀ dg (ys.take k) = .inr o → o.2 = none) →
    hd L p t dg (ys.take k) = hd L p t' dg (ys.take k)
  /-- An output with a proof shows the leaves at the query positions. -/
  reveal : ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ o, hd L p t₀ dg ys = .inr o → o.2.isSome →
    ∀ t₁ t₂, hd L p t₁ dg ys = hd L p t₂ dg ys →
    ∀ j, leaf t₁ ((idCoins L nq p F t₀ dg).Q j) = leaf t₂ ((idCoins L nq p F t₀ dg).Q j)

end

end V5zCore.PlainZkTable
