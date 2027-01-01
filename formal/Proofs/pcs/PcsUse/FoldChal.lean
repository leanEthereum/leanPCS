-- New here: the WHIR verifier's fold challenges of level `0` as challenges of duplex runs of a recorded transcript.
module

public import PcsUse.Sponge
public import PcsUse.FrameRpm
public import LeanPcs.Zk.Masked.WithHash
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Zk.Masked.Step.LazyOracle
public import LeanPcs.OpenPruned
public import LeanPcs.Complete.Coupling
public import LeanPcs.Complete.Moves
public import LeanVM.ToMathlib.List
public import LeanVM.Protocol.KeccakHash
public import LeanPcs.Zk.Step.LazyWalk
public import LeanPcs.Zk.Masked.Instance

/-!
# The fold challenges of an opening are duplex challenges of the transcript

leanPCS's verifier (`LeanPcs.verifyFoldsH`) draws its challenges from a duplex sponge over `π`
(`LeanVM.Protocol.Compile.duplex`, `squeeze`, `absorbNonce`), seeded by `π` of `seedInput`, whose
lanes `8..24` are zero. Every permutation input of the duplex keeps lanes `16..24` of the state
before it, so on states with a digest part of 40 bytes (`LeanPcs.pcsKit`) it is that state with a
non-final block absorbed (`pcsKit_laws.keep`): the duplex is a sponge run of the transcript from the
initial state by non-final blocks (`DuplexRooted`).

* `DuplexChal T c`: `c` is the challenge (`challengeOf`) of the end of such a run of `T`, of at least
  one block.
* **`always_recorded_verifyFoldsH`**: computed in a recorded game on a valid shape, the fold
  challenges of level `0` that the verifier returns (the first `Whir.initialFold`) are duplex
  challenges of the game's transcript (`tracks_verifyWhir`: they are challenges `1` to `6`).
* `foldBad`: the digest parts whose challenge is in `K` (the challenge reads lanes `0..3`, inside the
  digest part, `inK_challengeOf_iff`); **`card_foldBad_le`**: at most `2^192` of them.
-/

@[expose] public section

open Security

open OracleComp OracleSpec

namespace PcsUse

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
  LeanPcs.Field Security.LeanPcs
open _root_.LeanPcs hiding claimSeedWith
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)

/-! ## Duplex runs of a transcript -/

/-- **A state of a duplex run of the transcript**: the end of a sponge run from the initial state by
non-final blocks, at least one. -/
def DuplexRooted (T : PermutationTranscript) (st : KeccakState) : Prop :=
  ∃ bs, RunIn (FwdIn T) pcsKit.iv bs (pcsKit.state st) ∧ bs ≠ [] ∧ ∀ B ∈ bs, pcsKit.NF B

/-- **A challenge of a duplex run of the transcript**: the run from the initial state by non-final
blocks, at least one, and the challenge of its end. -/
def DuplexChal (T : PermutationTranscript) (c : E) : Prop :=
  ∃ bs t, RunIn (FwdIn T) pcsKit.iv bs t ∧ bs ≠ [] ∧ (∀ B ∈ bs, pcsKit.NF B) ∧
    c = challengeOf (pcsKit.state.symm t)

theorem DuplexRooted.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {st : KeccakState}
    (hr : DuplexRooted T st) : DuplexRooted T' st :=
  let ⟨bs, hrun, hne, hnf⟩ := hr
  ⟨bs, hrun.mono fun _ hp ↦ FwdIn.mono h hp, hne, hnf⟩

theorem DuplexChal.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : E}
    (hc : DuplexChal T c) : DuplexChal T' c :=
  let ⟨bs, t, hrun, hne, hnf, he⟩ := hc
  ⟨bs, t, hrun.mono fun _ hp ↦ FwdIn.mono h hp, hne, hnf, he⟩

/-- The challenge of a state of a duplex run is a duplex challenge. -/
theorem DuplexRooted.duplexChal {T : PermutationTranscript} {st : KeccakState} (h : DuplexRooted T st) :
    DuplexChal T (challengeOf st) :=
  let ⟨bs, hrun, hne, hnf⟩ := h
  ⟨bs, _, hrun, hne, hnf, by rw [Equiv.symm_apply_apply]⟩

/-- A run extended by a pair at its end. -/
theorem runIn_append_single {P : SpSt × SpSt → Prop} {s t : SpSt}
    {bs : List (Common.DigestBytes320 × Common.KRest320)} (h : RunIn P s bs t)
    {B : Common.DigestBytes320 × Common.KRest320} {y : SpSt} (hp : P (Common.absorb t B, y)) :
    RunIn P s (bs ++ [B]) y := by
  induction h with
  | nil s => exact .cons s B [] y y hp (.nil y)
  | cons s B' bs y' t hp' _ ih => exact .cons s B' (bs ++ [B]) y' y hp' (ih hp)

theorem commitQueries_nil : commitQueries [] = [] := rfl

theorem append_commitQueries (T0 : PermutationTranscript) (L L' : Rpm.Log) :
    T0 ++ commitQueries L ++ commitQueries L' = T0 ++ commitQueries (L ++ L') := by
  rw [commitQueries_append, List.append_assoc]

/-! ## A call of `π` in a duplex run -/

/-- A recorded forward query is a pair of the transcript. -/
theorem fwdIn_query (x y : KeccakState) :
    FwdIn (commitQueries [⟨Rpm.Query.permutation (.forward x), y⟩]) (pcsKit.state x, pcsKit.state y) := by
  simp [FwdIn, commitQueries, SpongeKit.entryTo, LeanVM.RpmVcv.mapQ]

/-- **A call of `π` at a state that keeps lanes `16..24` of a state of a duplex run** answers a
state of a duplex run. -/
theorem always_recorded_perm {T0 : PermutationTranscript} {st : KeccakState} (hr : DuplexRooted T0 st)
    (x : KeccakState) (hx : ∀ i : Fin 25, 16 ≤ i.val → x[i] = st[i]) :
    Always (recorded (Rpm.queryPermutation x)) fun p ↦ DuplexRooted (T0 ++ commitQueries p.2) p.1 := by
  rw [Rpm.queryPermutation, recorded_ask]
  refine always_map fun y ↦ ?_
  obtain ⟨bs, hrun, hne, hnf⟩ := hr
  obtain ⟨hcap, hnfB⟩ := pcsKit_laws.keep x st hx
  refine ⟨bs ++ [Common.blockTo (pcsKit.state st) (pcsKit.state x)],
    runIn_append_single (hrun.mono fun _ hp ↦ FwdIn.mono (fun e he ↦ List.mem_append_left _ he) hp) ?_,
    by simp, fun B hB ↦ ?_⟩
  · rw [Common.absorb_blockTo hcap.symm]
    exact FwdIn.mono (fun e he ↦ List.mem_append_right _ he) (fwdIn_query x y)
  · rcases List.mem_append.mp hB with h | h
    · exact hnf B h
    · rw [List.mem_singleton.mp h]
      exact hnfB

/-- **A call of `π` at a state whose lanes `16..24` are zero** answers a state of a duplex run. -/
theorem always_recorded_perm_zero (x : KeccakState) (hx : ∀ i : Fin 25, 16 ≤ i.val → x[i] = 0) :
    Always (recorded (Rpm.queryPermutation x)) fun p ↦ DuplexRooted (commitQueries p.2) p.1 := by
  rw [Rpm.queryPermutation, recorded_ask]
  refine always_map fun y ↦ ?_
  obtain ⟨hcap, hnfB⟩ := pcsKit_laws.keep x (Vector.replicate 25 0) fun i hi ↦ by
    rw [hx i hi]
    simp
  rw [pcsKit_laws.state_zero] at hcap hnfB
  refine ⟨[Common.blockTo pcsKit.iv (pcsKit.state x)], .cons _ _ _ _ _ ?_ (.nil _), by simp,
    fun B hB ↦ by rw [List.mem_singleton.mp hB]; exact hnfB⟩
  rw [Common.absorb_blockTo hcap.symm]
  exact fwdIn_query x y

/-! ## The duplex -/

/-- The input of a duplexing keeps lanes `16..24` of the state. -/
theorem duplexInput_keep (sp : Sponge) :
    ∀ i : Fin 25, 16 ≤ i.val → (duplexInput sp)[i] = sp.state[i] := by
  intro i hi
  simp only [duplexInput, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs with h
  · omega
  · exact LeanVM.RpmVcv.lane_eq_getElem _ _ i.isLt

/-- The seed's input has lanes `8..24` zero. -/
theorem seedInput_zero (iv pub : Digest256) :
    ∀ i : Fin 25, 16 ≤ i.val → (seedInput iv pub)[i] = 0 := by
  intro i hi
  simp only [seedInput, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs <;> first | omega | rfl

/-- **A sponge of a duplex run**: its state is a state of a duplex run, and the challenge a grind drew
is its state's. -/
def SpOK (T : PermutationTranscript) (sp : Sponge) : Prop :=
  DuplexRooted T sp.state ∧ ∀ c, sp.ground = some c → c = challengeOf sp.state

theorem SpOK.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {sp : Sponge}
    (hs : SpOK T sp) : SpOK T' sp :=
  ⟨hs.1.mono h, hs.2⟩

theorem always_recorded_duplex {T0 : PermutationTranscript} (sp : Sponge) (hr : DuplexRooted T0 sp.state) :
    Always (recorded (duplex Rpm.queryPermutation sp)) fun p ↦
      DuplexRooted (T0 ++ commitQueries p.2) p.1.state ∧ p.1.ground = sp.ground := by
  unfold duplex
  refine always_recorded_bind (always_recorded_perm hr _ (duplexInput_keep sp)) fun p hp ↦ ?_
  rw [recorded_pure]
  exact ⟨by simpa using hp, rfl⟩

theorem always_recorded_absorb {T0 : PermutationTranscript} (sp : Sponge) (x : E) (tag : Nat)
    (hr : DuplexRooted T0 sp.state) :
    Always (recorded (LeanVM.Protocol.Compile.absorb Rpm.queryPermutation sp x tag)) fun p ↦
      DuplexRooted (T0 ++ commitQueries p.2) p.1.state ∧ p.1.ground = sp.ground := by
  unfold LeanVM.Protocol.Compile.absorb
  split
  · refine always_recorded_bind (always_recorded_duplex sp hr) fun p hp ↦ ?_
    rw [recorded_pure]
    exact ⟨by simpa using hp.1, hp.2⟩
  · rw [pure_bind, recorded_pure]
    exact ⟨by simpa [commitQueries_nil] using hr, rfl⟩

theorem always_recorded_squeeze {T0 : PermutationTranscript} (sp : Sponge) (h : SpOK T0 sp) :
    Always (recorded (squeeze Rpm.queryPermutation sp)) fun p ↦
      SpOK (T0 ++ commitQueries p.2) p.1.2 ∧ DuplexChal (T0 ++ commitQueries p.2) p.1.1 := by
  unfold squeeze
  rcases hg : sp.ground with _ | c
  · simp only
    refine always_recorded_bind (always_recorded_duplex sp h.1) fun p hp ↦ ?_
    rw [recorded_pure]
    have hr : DuplexRooted (T0 ++ commitQueries (p.2 ++ [])) p.1.state := by simpa using hp.1
    refine ⟨⟨hr, fun c hc ↦ ?_⟩, hr.duplexChal⟩
    rw [hp.2, hg] at hc
    cases hc
  · simp only
    rw [recorded_pure]
    have hr : DuplexRooted (T0 ++ commitQueries []) sp.state := by simpa [commitQueries_nil] using h.1
    exact ⟨⟨hr, fun c' hc' ↦ by cases hc'⟩, by rw [h.2 c hg]; exact hr.duplexChal⟩

theorem always_recorded_absorbNonce {T0 : PermutationTranscript} (sp : Sponge) (n : E)
    (h : DuplexRooted T0 sp.state) :
    Always (recorded (absorbNonce Rpm.queryPermutation sp n)) fun p ↦
      SpOK (T0 ++ commitQueries p.2) p.1.2 := by
  unfold absorbNonce
  refine always_recorded_bind (always_recorded_absorb sp n _ h) fun p hp ↦ ?_
  refine always_recorded_bind (always_recorded_duplex p.1 hp.1) fun q hq ↦ ?_
  rw [recorded_pure]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · simpa [commitQueries_append, commitQueries_nil, List.append_assoc] using hq.1
  · cases hc
    rfl

/-! ## The verifier's run -/

/-- A step of the run that ends in `none`. -/
theorem always_none {α : Type} {Q : α → Prop} :
    Always (recorded (pure none : Rpm.Comp (Option α))) fun r ↦ ∀ a, r.1 = some a → Q a := by
  rw [recorded_pure]
  intro a h
  cases h

/-- **A report through queries made first**: a run's values reported with challenges of duplex runs
of the transcript `T0 ++ commitQueries L` and the run's queries are reported with challenges of
duplex runs of `T0` and the queries `L ++` the run's. -/
theorem reported_append {A : Type} {Q : List E → A → Prop} {T0 : PermutationTranscript}
    {L : Rpm.Log} {r : Option (A × LeanPcsState) × Rpm.Log}
    (hr : ∀ as, r.1 = some as → ∃ cs', Q cs' as.1 ∧
      ∀ c ∈ cs', DuplexChal (T0 ++ commitQueries L ++ commitQueries r.2) c) :
    ∀ as, r.1 = some as → ∃ cs', Q cs' as.1 ∧
      ∀ c ∈ cs', DuplexChal (T0 ++ commitQueries (L ++ r.2)) c := fun as h ↦ by
  obtain ⟨cs', hQ, hall⟩ := hr as h
  exact ⟨cs', hQ, fun c hc ↦ by rw [← append_commitQueries]; exact hall c hc⟩

/-- **`always_recorded_runWithHash` at a program**: from a sponge of a duplex run and challenges `cs` of
duplex runs, if the program reports its challenges (`Tracks`) after `cs`, every value its run
returns is reported with challenges of duplex runs of the transcript. -/
def RunReports (H : Bytes → Rpm.Comp Digest320) {A : Type} (p : ℕ → Prop)
    (Q : List E → A → Prop) (P : VerifierProgram A) : Prop :=
  ∀ (cs : List E) (s : LeanPcsState) (T0 : PermutationTranscript),
    LeanPcs.Zk.Tracks p Q cs P → SpOK T0 s.sponge → (∀ c ∈ cs, DuplexChal T0 c) →
    Always (recorded (LeanPcs.runWithHash H Rpm.queryPermutation P s)) fun r ↦ ∀ as, r.1 = some as →
      ∃ cs', Q cs' as.1 ∧ ∀ c ∈ cs', DuplexChal (T0 ++ commitQueries r.2) c

/-- A read: the scalar absorbed, a duplex run of the transcript, then the program after it. -/
theorem runReports_read (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} {k : E → VerifierProgram A}
    (ih : ∀ x, RunReports H p Q (k x)) : RunReports H p Q (.read k) := by
  intro cs s T0 hT hs hcs
  rcases htk : takeScalar s.proof with _ | ⟨x, rest⟩
  · simp only [LeanPcs.runWithHash, htk]; exact always_none
  rcases hg : s.sponge.ground with _ | g
  swap
  · simp only [LeanPcs.runWithHash, htk, hg]; exact always_none
  simp only [LeanPcs.runWithHash, htk, hg]
  refine always_recorded_bind (always_recorded_absorb s.sponge x _ hs.1) fun q hq ↦ ?_
  refine (ih x cs
    { s with sponge := q.1, proof := rest, read := { s.read with scalars := s.read.scalars ++ [x] } }
    (T0 ++ commitQueries q.2) (hT x)
    ⟨hq.1, fun c hc ↦ ?_⟩
    fun c hc ↦ (hcs c hc).mono fun e he ↦ List.mem_append_left _ he).mono
    fun r hr ↦ reported_append hr
  rw [hq.2, hg] at hc
  cases hc

/-- A sample: the challenge squeezed, a duplex run's, then the program after it. -/
theorem runReports_sample (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} {k : E → VerifierProgram A}
    (ih : ∀ c, RunReports H p Q (k c)) : RunReports H p Q (.sample k) := by
  intro cs s T0 hT hs hcs
  simp only [LeanPcs.runWithHash]
  refine always_recorded_bind (always_recorded_squeeze s.sponge hs) fun q hq ↦ ?_
  obtain ⟨⟨c, sponge⟩, L⟩ := q
  dsimp only at hq ⊢
  refine (ih c (cs ++ [c]) { s with sponge := sponge } (T0 ++ commitQueries L) (hT c) hq.1
    fun c' hc' ↦ ?_).mono fun r hr ↦ reported_append hr
  rcases List.mem_append.mp hc' with h' | h'
  · exact (hcs c' h').mono fun e he ↦ List.mem_append_left _ he
  · rw [List.mem_singleton.mp h']; exact hq.2

/-- A proof of work: the nonce absorbed, then the program after it. -/
theorem runReports_grind (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} {bits : ℕ} {k : VerifierProgram A}
    (ih : RunReports H p Q k) : RunReports H p Q (.grind bits k) := by
  intro cs s T0 hT hs hcs
  rcases htk : takeScalar s.proof with _ | ⟨n, rest⟩
  · simp only [LeanPcs.runWithHash, htk]; exact always_none
  rcases hg : s.sponge.ground with _ | g
  swap
  · simp only [LeanPcs.runWithHash, htk, hg]; exact always_none
  simp only [LeanPcs.runWithHash, htk, hg]
  refine always_recorded_bind (always_recorded_absorbNonce s.sponge n hs.1) fun q hq ↦ ?_
  obtain ⟨⟨pow, sponge⟩, L⟩ := q
  dsimp only at hq ⊢
  split
  · refine (ih cs
      { s with sponge := sponge, proof := rest, read := { s.read with scalars := s.read.scalars ++ [n] } }
      (T0 ++ commitQueries L) hT hq
      fun c hc ↦ (hcs c hc).mono fun e he ↦ List.mem_append_left _ he).mono
      fun r hr ↦ reported_append hr
  · exact always_none

/-- A commitment: the root's two scalars absorbed, then the program after it. -/
theorem runReports_commit (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} {ht w : ℕ} {k : VerifierProgram A}
    (ih : RunReports H p Q k) : RunReports H p Q (.commit ht w k) := by
  intro cs s T0 hT hs hcs
  rcases htk : takeRoot s.proof with _ | ⟨root, low, high, rest⟩
  · simp only [LeanPcs.runWithHash, htk]; exact always_none
  rcases hg : s.sponge.ground with _ | g
  swap
  · simp only [LeanPcs.runWithHash, htk, hg]; exact always_none
  simp only [LeanPcs.runWithHash, htk, hg]
  refine always_recorded_bind (always_recorded_absorb s.sponge low _ hs.1) fun q hq ↦ ?_
  refine always_recorded_bind (always_recorded_absorb q.1 high _ hq.1) fun q' hq' ↦ ?_
  refine (ih cs { s with sponge := q'.1, proof := rest, roots := s.roots ++ [(root, ht, w)], read := _ }
    (T0 ++ commitQueries q.2 ++ commitQueries q'.2) hT.2 ⟨hq'.1, fun c hc ↦ ?_⟩
    fun c hc ↦ (hcs c hc).mono fun e he ↦ List.mem_append_left _ (List.mem_append_left _ he)).mono
      fun r hr ↦ reported_append (r := (r.1, q'.2 ++ r.2)) (reported_append hr)
  rw [hq'.2, hq.2, hg] at hc
  cases hc

/-- An opening: the rows read, then the program after them. -/
theorem runReports_query (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram A}
    (ih : ∀ leaves, RunReports H p Q (k leaves)) : RunReports H p Q (.query i ps k) := by
  intro cs s T0 hT hs hcs
  rcases hroot : s.roots[i]? with _ | ⟨root, height, width⟩
  · simp only [LeanPcs.runWithHash, hroot]; exact always_none
  simp only [LeanPcs.runWithHash, hroot]
  refine always_recorded_bind (always_true _) fun q _ ↦ ?_
  obtain ⟨o, L⟩ := q
  rcases o with _ | ⟨openings, rest⟩
  · exact always_none
  · dsimp only
    refine (ih (openings.map LeanPcs.Opening.leaf) cs
      { s with proof := rest, read := { s.read with openings := s.read.openings ++ [openings] } }
      (T0 ++ commitQueries L) (hT _)
      (hs.mono fun e he ↦ List.mem_append_left _ he)
      fun c hc ↦ (hcs c hc).mono fun e he ↦ List.mem_append_left _ he).mono
      fun r hr ↦ reported_append hr

/-- **The run of a program that reports its challenges (`Tracks`)**, from a sponge of a duplex run
and challenges of duplex runs: every value it returns is reported with challenges of duplex runs of
the transcript. -/
theorem always_recorded_runWithHash (H : Bytes → Rpm.Comp Digest320) {A : Type} {p : ℕ → Prop}
    {Q : List E → A → Prop} (P : VerifierProgram A) :
    ∀ (cs : List E) (s : LeanPcsState) (T0 : PermutationTranscript),
      LeanPcs.Zk.Tracks p Q cs P → SpOK T0 s.sponge → (∀ c ∈ cs, DuplexChal T0 c) →
      Always (recorded (LeanPcs.runWithHash H Rpm.queryPermutation P s)) fun r ↦ ∀ as, r.1 = some as →
        ∃ cs', Q cs' as.1 ∧ ∀ c ∈ cs', DuplexChal (T0 ++ commitQueries r.2) c := by
  induction P with
  | ret a =>
    intro cs s T0 hT _ hcs
    show Always (recorded (pure (some (a, s)))) _
    rw [recorded_pure]
    intro as h
    cases h
    exact ⟨cs, hT, fun c hc ↦ by simpa [commitQueries_nil] using hcs c hc⟩
  | fail => intro cs s T0 _ _ _; exact always_none
  | read k ih => exact runReports_read H ih
  | sample k ih => exact runReports_sample H ih
  | grind bits k ih => exact runReports_grind H ih
  | commit ht w k ih => exact runReports_commit H ih
  | query i ps k ih => exact runReports_query H ih

/-- **The seed of an opening** is a state of a duplex run. -/
theorem always_recorded_claimSeedWith (shape : Spec.LeanPcs.Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    Always (recorded (claimSeedWith Rpm.queryPermutation shape commitment claim)) fun p ↦
      DuplexRooted (commitQueries p.2) p.1 := by
  unfold Spec.LeanPcs.claimSeedWith
  refine always_recorded_bind (always_true _) fun q _ ↦ ?_
  refine (always_recorded_perm_zero _ (seedInput_zero _ _)).mono fun r hr ↦ ?_
  rw [commitQueries_append]
  exact hr.mono fun e he ↦ List.mem_append_right _ he

/-- **The fold challenges of level `0` of an opening, computed in a recorded game, are duplex
challenges of its transcript**, on a valid shape. -/
theorem always_recorded_verifyFoldsH {shape : Spec.LeanPcs.Shape} (hs : shape.Valid) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Always (recorded (LeanPcs.verifyFoldsH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation
        shape commitment claim proof))
      fun p ↦ ∀ folds, p.1 = some folds → ∀ c ∈ folds.take LeanVM.Parameters.Whir.initialFold,
        DuplexChal (commitQueries p.2) c := by
  obtain ⟨first, rest, hl, hf, -, -, -⟩ := LeanPcs.Complete.exists_ladder hs
  have hfold : first.whir.fold = LeanVM.Parameters.Whir.initialFold := hf.trans (by decide)
  have htr := @LeanPcs.Zk.tracks_verifyWhir (fun _ ↦ True) (fun _ ↦ trivial) first rest hfold
  unfold LeanPcs.verifyFoldsH
  simp only [hl]
  refine always_recorded_bind (always_recorded_claimSeedWith shape commitment claim) fun q1 hq1 ↦ ?_
  refine always_recorded_bind (always_recorded_runWithHash _ _ [] _ (commitQueries q1.2) (htr _ _ _)
    ⟨hq1, fun c hc ↦ by cases hc⟩ fun c hc ↦ by cases hc) fun q2 hq2 ↦ ?_
  obtain ⟨o, L⟩ := q2
  rcases o with _ | ⟨folds, st⟩
  · rw [recorded_pure]; intro folds' h; cases h
  · rw [recorded_pure]
    intro folds' h c hc
    dsimp only at h
    split at h
    · cases h
      obtain ⟨cs', hQ, hall⟩ := hq2 (folds, st) rfl
      dsimp only at hQ
      rw [hQ] at hc
      refine (hall c (List.mem_of_mem_take hc)).mono fun e he ↦ ?_
      simp only [commitQueries_append, List.append_nil, List.mem_append] at he ⊢
      tauto
    · cases h

/-! ## The challenges in `K` -/

/-- **A lane of the first five is read off the digest part.** -/
theorem getElem_eq_of_digest {v v' : KeccakState}
    (h : (state320Equiv v).1.1 = (state320Equiv v').1.1) (i : ℕ) (hi : i < 5) :
    v[i] = v'[i] := by
  refine KeccakHash.wordBytes_injective (List.ext_getElem (by simp [KeccakHash.wordBytes_length])
    fun k hk _ ↦ ?_)
  have hk8 : k < 8 := by simpa [KeccakHash.wordBytes_length] using hk
  have e := LeanPcs.Zk.state320_fst_fst v (8 * i + k) (by omega)
  have e' := LeanPcs.Zk.state320_fst_fst v' (8 * i + k) (by omega)
  rw [h, e'] at e
  have h1 : (8 * i + k) / 8 = i := by omega
  have h2 : (8 * i + k) % 8 = k := by omega
  simp only [h1, h2] at e
  rw [List.getD_eq_getElem _ _ (by simp [KeccakHash.wordBytes_length]; omega),
    List.getD_eq_getElem _ _ (by simp [KeccakHash.wordBytes_length]; omega)] at e
  exact e.symm

/-- **The challenge is read off the digest part.** -/
theorem challengeOf_eq_of_digest {v v' : KeccakState}
    (h : (state320Equiv v).1.1 = (state320Equiv v').1.1) : challengeOf v = challengeOf v' := by
  have e : ∀ i, i < 4 → LeanVM.Semantics.Keccak.lane v i = LeanVM.Semantics.Keccak.lane v' i := fun i hi ↦ by
    rw [LeanVM.RpmVcv.lane_eq_getElem v i (by omega), LeanVM.RpmVcv.lane_eq_getElem v' i (by omega),
      getElem_eq_of_digest h i (by omega)]
  simp only [challengeOf, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

/-- **The digest parts whose challenge is in `K`.** -/
def foldBad (d : Common.DigestBytes320) : Prop :=
  inK (challengeOf (pcsKit.state.symm ((d, Common.KState320.zero.1.2), Common.KState320.zero.2))) = true

instance : DecidablePred foldBad := fun _ ↦ inferInstanceAs (Decidable (_ = true))

/-- **A state's challenge is in `K` exactly when its digest part is in `foldBad`.** -/
theorem inK_challengeOf_iff (t : SpSt) :
    inK (challengeOf (pcsKit.state.symm t)) = true ↔ foldBad t.1.1 := by
  unfold foldBad
  rw [challengeOf_eq_of_digest (v := pcsKit.state.symm t)
    (v' := pcsKit.state.symm ((t.1.1, Common.KState320.zero.1.2), Common.KState320.zero.2))]
  show (state320Equiv (state320Equiv.symm t)).1.1 =
    (state320Equiv (state320Equiv.symm ((t.1.1, Common.KState320.zero.1.2), Common.KState320.zero.2))).1.1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- At most `2^64` elements of `E` lie in `K`. -/
theorem card_inK_le : Fintype.card {c : E // inK c = true} ≤ 2 ^ 64 := by
  rw [← LeanVM.Parameters.K.card]
  refine Fintype.card_le_of_injective (fun c ↦ c.1.c0) fun c c' h ↦ Subtype.ext ?_
  have h1 : c.1.c1 = 0 ∧ c.1.c2 = 0 := of_decide_eq_true c.2
  have h2 : c'.1.c1 = 0 ∧ c'.1.c2 = 0 := of_decide_eq_true c'.2
  exact E.ext_c h (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

/-- At most `2^1472` states have their challenge in `K`. -/
theorem card_states_inK_le :
    Fintype.card {u : KeccakState // inK (challengeOf u) = true} ≤ 2 ^ 64 * (2 ^ 64 * (2 ^ 64) ^ 21) := by
  rw [Fintype.card_congr ((Rom.challengeEquiv.subtypeEquiv fun u ↦ by
      rw [Rom.challengeEquiv_fst]).trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c ↦ inK c = true))),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Rom.card_uint64, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ card_inK_le

/-- **The split states whose digest part satisfies `P`, counted**, for any predicate (stated
generically, so that no decision procedure is unfolded). -/
theorem card_split (P : Common.DigestBytes320 → Prop) [DecidablePred P] :
    Fintype.card {t : Common.KState320 // P t.1.1} = Fintype.card {d // P d} * 256 ^ 96 * 2 ^ 512 := by
  rw [Fintype.card_congr ((Equiv.prodSubtypeFstEquivSubtypeProd (p := fun B : Common.KBlock320 ↦
      P B.1)).trans (Equiv.prodCongr (Equiv.prodSubtypeFstEquivSubtypeProd (p := P)) (Equiv.refl _))),
    Fintype.card_prod, Fintype.card_prod, Common.card_vector_uInt8, Common.card_kCap]

/-- The two counts of the states whose challenge is in `K`. -/
theorem card_split_eq :
    Fintype.card {t : Common.KState320 // foldBad t.1.1} =
      Fintype.card {u : KeccakState // inK (challengeOf u) = true} :=
  Fintype.card_congr (pcsKit.state.symm.subtypeEquiv fun t ↦ (inK_challengeOf_iff t).symm)

theorem pow_eq_1472 : (2 : ℕ) ^ 64 * (2 ^ 64 * (2 ^ 64) ^ 21) = 2 ^ 192 * (256 ^ 96 * 2 ^ 512) := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

/-- At most `2^192` digest parts satisfy `P` when at most `2^1472` split states do (stated
generically, so that no decision procedure is unfolded). -/
theorem card_le_of_split (P : Common.DigestBytes320 → Prop) [DecidablePred P]
    (h : Fintype.card {t : Common.KState320 // P t.1.1} ≤ 2 ^ 64 * (2 ^ 64 * (2 ^ 64) ^ 21)) :
    (Finset.univ.filter P).card ≤ 2 ^ 192 := by
  rw [← Fintype.card_subtype]
  rw [card_split P, pow_eq_1472, mul_assoc] at h
  generalize hcdef : (256 : ℕ) ^ 96 * 2 ^ 512 = c at h
  have hc : 0 < c := by rw [← hcdef]; positivity
  exact Nat.le_of_mul_le_mul_right h hc

/-- **At most `2^192` digest parts have their challenge in `K`.** -/
theorem card_foldBad_le : (Finset.univ.filter foldBad).card ≤ 2 ^ 192 :=
  card_le_of_split foldBad (card_split_eq.trans_le card_states_inK_le)

end PcsUse

end
