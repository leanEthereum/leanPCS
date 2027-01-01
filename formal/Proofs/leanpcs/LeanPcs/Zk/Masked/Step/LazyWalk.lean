module

public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Step.LazyWalk
public import LeanPcs.Zk.Masked.Step.LazyTrees
public import LeanPcs.Zk.Masked.Step.MerkleWalk
import LeanVM.Protocol.KeccakHash
public import LeanVM.Facts.LanesOf

/-!
# The Merkle-lazy run of a script that follows the verifier's program

`lazyWalk`: in the run of the Merkle-lazy game, a script that follows the verifier's program
(`Follows`), its moves answered by `driveLazy` from the planted tree of level `0`, ends
with a grind that found no nonce, or leaves bytes that the verifier's run accepts in `Id`, over
every hash and permutation that answer as the oracles do at the end of the run, every byte read,
at a result that the challenges of the history determine as the program says (`Tracks`).

* `IsHP`, `IsHP.frozen`: the computations of the duplex, the grinds and the verifier's run call
  `H` and the forward permutation only, so they return what they return in `Id`.
* `lazyWalkStop`: the walk of the script and the program stopped at the first of `n₀` challenges
  after `s₀` (`stopScript`, `stopInK`), by induction on the program. In every outcome of the run,
  a grind found no nonce, or a challenge of the window is in `K`, or the conclusion of `lazyWalk`
  holds for the unstopped program.
* `lazyWalk`: the walk, `lazyWalkStop` with no challenge checked.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural claimSeedWith_natural)

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_sumcheckRoundPoly moves_sumcheck
  moves_sampleQueriesAux)
open LeanVM.Prover (Script)
open LeanVM.Prover (findNonceBelow)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec

variable {α β : Type}

/-- A call of the tree hash. -/
def hpHash (data : Bytes) : OracleComp HPSpec Digest320 := liftM (HPSpec.query (.inl data))

/-- In the game, `hpHash data` is the game's call of `H`. -/
theorem hpGame_hash (data : Bytes) : hpGame (hpHash data) = lazyOps.hash data := by
  simp [hpGame, hpHash, hpImplL]

/-- In `Id`, `hpHash data` is the hash. -/
theorem hpId_hash (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (data : Bytes) :
    hpId H π (hpHash data) = H data := by
  simp [hpId, hpHash, hpImplId]

/-- In `Id`, `hpPerm x` is the permutation. -/
theorem hpId_perm (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)
    (x : KeccakState) : hpId H π (hpPerm x) = π x := by
  simp [hpId, hpPerm, hpImplId]

/-! ## Computations of calls of `H` and of forward calls of the permutation, in the game -/

/-- **A computation of the game that calls `H` and the forward permutation only**, with its form
in `Id` over a hash and a permutation. -/
def IsHP (X : OracleComp LSpec α)
    (XI : (Bytes → Id Digest320) → (KeccakState → Id KeccakState) → Id α) : Prop :=
  ∃ Z : OracleComp HPSpec α, X = hpGame Z ∧ ∀ H π, hpId H π Z = XI H π

/-- **Such a computation, in the run**: the oracles keep what they held, and it returns what its
form in `Id` returns over every hash and permutation that answer as the oracles do at its end. -/
theorem IsHP.frozen {X : OracleComp LSpec α}
    {XI : (Bytes → Id Digest320) → (KeccakState → Id KeccakState) → Id α} (h : IsHP X XI)
    (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runS X σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
        HashExt z.2 H → PermExt z.1.2 π → XI H π = z.1.1 := by
  obtain ⟨Z, rfl, hZ⟩ := h
  intro z hz
  obtain ⟨h1, h2, h3⟩ := LeanPcs.Zk.Masked.frozen Z σ c z hz
  exact ⟨h1, h2, fun H π hH hπ ↦ (hZ H π).symm.trans (h3 H π hH hπ)⟩

/-- Such a computation that calls the permutation only, in the run. -/
theorem IsHP.frozen_perm {X : OracleComp LSpec α} {XI : (KeccakState → Id KeccakState) → Id α}
    (h : IsHP X fun _ π ↦ XI π) (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runS X σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ π : KeccakState → Id KeccakState, PermExt z.1.2 π → XI π = z.1.1 := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := h.frozen σ c z hz
  obtain ⟨H, -, hH, -⟩ := exists_ext z.1.2 z.2
  exact ⟨h1, h2, fun π hπ ↦ h3 H π hH hπ⟩

theorem lazyOps_perm_hp : lazyOps.perm = fun x ↦ hpGame (hpPerm x) :=
  funext fun x ↦ (hpGame_perm x).symm

theorem lazyOps_hash_hp : lazyOps.hash = fun data ↦ hpGame (hpHash data) :=
  funext fun data ↦ (hpGame_hash data).symm

/-- An absorption calls the permutation only. -/
theorem isHP_absorb (sp : Sponge) (x : E) (t : ℕ) :
    IsHP (absorb lazyOps.perm sp x t) fun _ π ↦ absorb (m := Id) π sp x t :=
  ⟨absorb hpPerm sp x t, by
    rw [lazyOps_perm_hp]
    exact (absorb_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp x t).symm,
    fun H π ↦ (absorb_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm sp x
      t).trans (by simp only [hpId_perm])⟩

/-- A squeeze calls the permutation only. -/
theorem isHP_squeeze (sp : Sponge) :
    IsHP (squeeze lazyOps.perm sp) fun _ π ↦ squeeze (m := Id) π sp :=
  ⟨squeeze hpPerm sp, by
    rw [lazyOps_perm_hp]
    exact (squeeze_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp).symm,
    fun H π ↦ (squeeze_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      sp).trans (by simp only [hpId_perm])⟩

/-- The absorption of a nonce calls the permutation only. -/
theorem isHP_absorbNonce (sp : Sponge) (x : E) :
    IsHP (absorbNonce lazyOps.perm sp x) fun _ π ↦ absorbNonce (m := Id) π sp x :=
  ⟨absorbNonce hpPerm sp x, by
    rw [lazyOps_perm_hp]
    exact (absorbNonce_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp x).symm,
    fun H π ↦ (absorbNonce_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm sp
      x).trans (by simp only [hpId_perm])⟩

/-- A proof-of-work search calls the permutation only. -/
theorem isHP_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    IsHP (findNonceBelow lazyOps.perm bits sp fuel)
      fun _ π ↦ findNonceBelow (m := Id) π bits sp fuel :=
  ⟨findNonceBelow hpPerm bits sp fuel, by
    rw [lazyOps_perm_hp]
    exact (findNonceBelow_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm bits sp
      fuel).symm,
    fun H π ↦ (findNonceBelow_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      bits sp fuel).trans (by simp only [hpId_perm])⟩

/-- The seed of an opening calls the permutation only. -/
theorem isHP_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    IsHP (Spec.LeanPcs.claimSeedWith lazyOps.perm shape commitment claim)
      fun _ π ↦ Spec.LeanPcs.claimSeedWith (M := Id) π shape commitment claim :=
  ⟨Spec.LeanPcs.claimSeedWith hpPerm shape commitment claim, by
    rw [lazyOps_perm_hp]
    exact (claimSeedWith_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm shape
      commitment claim).symm,
    fun H π ↦ (claimSeedWith_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      shape commitment claim).trans (by simp only [hpId_perm])⟩

/-- The verifier's folds call `H` and the forward permutation only. -/
theorem isHP_verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    IsHP (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof)
      fun H π ↦ verifyFoldsH (M := Id) H π shape commitment claim proof :=
  ⟨verifyFoldsH hpHash hpPerm shape commitment claim proof, by
    rw [lazyOps_hash_hp, lazyOps_perm_hp]
    exact (verifyFoldsH_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpHash hpPerm shape
      commitment claim proof).symm,
    fun H π ↦ (verifyFoldsH_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpHash
      hpPerm shape commitment claim proof).trans (by simp only [hpId_hash, hpId_perm])⟩

/-- An absorption in the run keeps the waiting challenge. -/
theorem ground_of_absorb {sp : Sponge} {x : E} {t : ℕ} {σ : RomSim} {c : RomCache}
    {y : (Sponge × RomSim) × RomCache} (hy : y ∈ support (runS (absorb lazyOps.perm sp x t) σ c)) :
    y.1.1.ground = sp.ground := by
  obtain ⟨-, π, -, hπ⟩ := exists_ext y.1.2 y.2
  obtain ⟨-, -, h⟩ := (isHP_absorb sp x t).frozen_perm σ c y hy
  rw [← h π hπ]
  exact LeanPcs.Complete.absorb_ground π sp x t

/-- A squeeze in the run leaves no challenge waiting. -/
theorem ground_of_squeeze {sp : Sponge} {σ : RomSim} {c : RomCache}
    {y : ((E × Sponge) × RomSim) × RomCache}
    (hy : y ∈ support (runS (squeeze lazyOps.perm sp) σ c)) : y.1.1.2.ground = none := by
  obtain ⟨-, π, -, hπ⟩ := exists_ext y.1.2 y.2
  obtain ⟨-, -, h⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
  rw [← h π hπ]
  exact LeanPcs.Complete.squeeze_ground π sp

/-! ## The trees of the walk -/

/-- The bytes of leaf `x` of a tree. -/
def leafBytesOf (T : Tree) (x : ℕ) : Bytes := (T.word x).flatMap K.toBytes

/-- The digest of leaf `x` of a tree. -/
def leafDigestOf (T : Tree) (x : ℕ) : Digest320 := (T.levels.getD 0 #[]).getD x default

/-- **A tree the opening built, with its leaves' width, is in the cache of `H`**: its leaves and
nodes, its matrix of that width, and its leaves have not `len` bytes. -/
def BuiltOK (len : ℕ) (c : RomCache) (b : Tree × ℕ) : Prop :=
  LeavesIn c b.1.height b.1.word b.1.levels ∧ NodesIn c b.1.height b.1.levels ∧
    WellShaped b.2 b.1.word ∧ 8 * b.2 ≠ len

/-- The nodes of a tree stay in the cache under what the opening keeps, if its planted leaves
have not the `80` bytes of two nodes. -/
theorem NodesIn.frame {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    {height : ℕ} {levels : Array (Array Digest320)} (h : NodesIn c height levels)
    (hf : CFrame len lb ld n c c') (h80 : len ≠ 80) : NodesIn c' height levels :=
  fun l hl j hj ↦ hf.off _ _
    (by rw [List.length_append, digestBytes_length, digestBytes_length]; omega) (h l hl j hj)

theorem BuiltOK.mono {len : ℕ} {c c' : RomCache} {b : Tree × ℕ} (h : BuiltOK len c b)
    (hc : c ≤ c') : BuiltOK len c' b :=
  ⟨h.1.mono hc, fun l hl j hj ↦ hc (h.2.1 l hl j hj), h.2.2⟩

/-- A built tree stays in the cache under what the opening keeps. -/
theorem BuiltOK.frame {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    {b : Tree × ℕ} (h : BuiltOK len c b) (hf : CFrame len lb ld n c c') (h80 : len ≠ 80) :
    BuiltOK len c' b :=
  ⟨fun x hx ↦ hf.off _ _
      (by rw [length_flatMap_toBytes, h.2.2.1 x]; exact h.2.2.2) (h.1 x hx),
    h.2.1.frame hf h80, h.2.2⟩

/-- The trees of the Merkle-lazy run: the planted tree, its matrix unknown, then the built
ones. -/
def drvTrees (T : Tree) (rest : List (Tree × ℕ)) : List Tree :=
  eraseTrees T (rest.map (·.1))

/-- The commitments of the trees, the planted tree's with its true matrix. -/
def cmts (T : Tree) (width₀ : ℕ) (rest : List (Tree × ℕ)) : Whir.Complete.Commits :=
  (T.height, width₀, T.word) :: rest.map fun b ↦ (b.1.height, b.2, b.1.word)

/-- The verifier's roots of the trees. -/
def vRoots (T : Tree) (width₀ : ℕ) (rest : List (Tree × ℕ)) : List (Digest320 × ℕ × ℕ) :=
  (T.root, T.height, width₀) :: rest.map fun b ↦ (b.1.root, b.1.height, b.2)

/-- The matrices of the trees. -/
def scriptWords (T : Tree) (rest : List (Tree × ℕ)) : List Word :=
  T.word :: rest.map (·.1.word)

/-- A challenge sampled when the history holds `s₀` to `s₀ + n₀ - 1` challenges is in the window
of `s₀` challenges skipped and `n₀` taken. -/
theorem mem_window_snoc (l : List E) (c : E) (s₀ n₀ : ℕ) (h₁ : s₀ ≤ l.length)
    (h₂ : l.length < s₀ + n₀) : c ∈ ((l ++ [c]).drop s₀).take n₀ := by
  rw [List.drop_append_of_le_length h₁, List.take_append]
  have h : 0 < n₀ - (l.drop s₀).length := by simp only [List.length_drop]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hm]
  simp

section WalkStop

variable {A B : Type} [Inhabited B] (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- **The Merkle-lazy run of a stopped script that follows the verifier's program.** The pair of
`lazyWalk` stopped by `stopScript s n`, `stopInK s n`, after `s₀ - s` challenges of the history
(the window of `s₀` skipped and `n₀` taken), with the challenges of the window so far none in `K`
(`hI`). In every outcome of the run: a grind found no nonce; or a challenge of the window of the
final history is in `K`; or the conclusion of `lazyWalk`, with the verifier's run on the
unstopped program. -/
theorem lazyWalkStop {g : ℕ → Prop} {cP : Prop} {Qm : A → Prop} {R : Whir.Complete.Commits → B → A → Prop}
    {Qc : List E → A → Prop} (s₀ n₀ : ℕ) (T : Tree) (width₀ len : ℕ)
    (hshape : WellShaped width₀ T.word) (hlen : ∀ x, (leafBytesOf T x).length = len)
    (h80 : len ≠ 80)
    (hclash : ∀ x < 2 ^ T.height, ∀ x' < 2 ^ T.height, leafBytesOf T x = leafBytesOf T x' →
      leafDigestOf T x = leafDigestOf T x')
    (P : VerifierProgram A) :
    ∀ (S : Script B) (s n : ℕ) (sp : Sponge) (rest : List (Tree × ℕ)) (front back : Bytes)
      (heard : History) (σ : RomSim) (c : RomCache) (read : Read),
      s = s₀ - (challengesOf heard).length →
      n + ((challengesOf heard).length - s₀) = n₀ →
      (challengesOf heard).length ≤ s₀ + n₀ →
      Whir.Complete.Follows R S P (cmts T width₀ rest) → EndToEnd.Sound.Moves g cP Qm (fun _ ↦ False) P →
      Tracks (fun w ↦ 8 * w ≠ len) Qc (challengesOf heard) P →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      NodesIn c T.height T.levels → (∀ b ∈ rest, BuiltOK len c b) →
      ∀ z ∈ support (runS ((((stopScript s n S).moves id (scriptWords T rest)).interp
          (driveLazy lazyOps fuel fallback)).run
          ⟨stopInK s n P, sp, drvTrees T rest, front, back, heard, false, false, false⟩) σ c),
        z.1.1.2.failed = true ∨
          (∃ x ∈ ((challengesOf z.1.1.2.heard).drop s₀).take n₀, inK x = true) ∨
          (EdgesLe σ z.1.2 ∧
            CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c z.2 ∧
            ∃ (F Bk : Bytes) (a : A) (st : LeanPcsState),
              z.1.1.2.failed = false ∧ z.1.1.2.front = front ++ F ∧
              z.1.1.2.back = Bk ++ back ∧ st.proof = [] ∧ Qc (challengesOf z.1.1.2.heard) a ∧
              ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
                HashExt z.2 H → PermExt z.1.2 π →
                runWithHash (m := Id) H π P ⟨sp, F ++ Bk, vRoots T width₀ rest, read⟩ = some (a, st)) := by
  revert s₀ n₀
  induction P with
  | ret b =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_pure, StateT.run_pure, runS_pure,
      support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr (Or.inr ⟨EdgesLe.refl _, CFrame.refl _ _ _ _ _, [], [], b,
      ⟨sp, [], vRoots T width₀ rest, read⟩, rfl, (List.append_nil _).symm, rfl, rfl, hT,
      fun H π _ _ ↦ rfl⟩)
  | fail =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF
    cases S <;> simp only [Whir.Complete.Follows] at hF
  | read k ih =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    rename_i x S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_send, bind_assoc, pure_bind] at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_absorb sp x dsObserve).frozen_perm σ c y hy
    have hgr := ground_of_absorb hy
    rcases ih x s₀ n₀ (read := { read with scalars := read.scalars ++ [x] }) S s n y.1.1 rest (front ++ x.toBytes) back
        (heard ++ [(⟨.send x, ()⟩ : (q : Move Word) × q.Answer)]) y.1.2 y.2
        (by rw [challengesOf_snoc_send]; exact hs) (by rw [challengesOf_snoc_send]; exact hn)
        (by rw [challengesOf_snoc_send]; exact hl) hF
        (hM x) (by rw [challengesOf_snoc_send]; exact hT x) (.inl (hgr.trans hg0))
        (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
      hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · exact Or.inr (Or.inl hK)
    · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, x.toBytes ++ F, Bk, a,
        st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      have h := hrun H π hH hπ
      rw [← hfz π (hπ.mono he)] at h
      rw [List.append_assoc]
      simp only [runWithHash, takeScalar_toBytes_append, hg0]
      exact h
  | sample k ih =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    rename_i S
    cases s with
    | succ s' =>
      simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
        driveLazy_sample, bind_assoc, pure_bind] at hz
      rw [runS_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
      have hgr := ground_of_squeeze hy
      rcases ih y.1.1.1 s₀ n₀ (read := read) (S y.1.1.1) s' n y.1.1.2 rest front back
          (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
          y.2 (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
          (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
        hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
      · exact Or.inl hfail
      · exact Or.inr (Or.inl hK)
      · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
          hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
        have h := hrun H π hH hπ
        rw [← hfz π (hπ.mono he)] at h
        simp only [runWithHash]
        exact h
    | zero =>
      cases n with
      | zero =>
        simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_sample, bind_assoc, pure_bind] at hz
        rw [runS_bind, mem_support_bind_iff] at hz
        obtain ⟨y, hy, hz⟩ := hz
        obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
        have hgr := ground_of_squeeze hy
        rw [← stopScript_zero (S y.1.1.1) 0, ← stopInK_zero (k y.1.1.1) 0] at hz
        rcases ih y.1.1.1 _ 0 (read := read) (S y.1.1.1) 0 0 y.1.1.2 rest front back
            (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
            y.2 (Nat.sub_self _).symm (by simp) (by simp) (hF _) (hM _)
            (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
            (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
          hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
        · exact Or.inl hfail
        · simp at hK
        · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
            hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
          have h := hrun H π hH hπ
          rw [← hfz π (hπ.mono he)] at h
          simp only [runWithHash]
          exact h
      | succ n' =>
        simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_sample, bind_assoc, pure_bind] at hz
        rw [runS_bind, mem_support_bind_iff] at hz
        obtain ⟨y, hy, hz⟩ := hz
        obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
        have hgr := ground_of_squeeze hy
        by_cases hK : inK y.1.1.1 = true
        · simp only [hK, ↓reduceIte, Script.moves, Rpm.Free.interp_pure, StateT.run_pure,
            runS_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          refine Or.inr (Or.inl ⟨y.1.1.1, ?_, hK⟩)
          show y.1.1.1 ∈ ((challengesOf (heard ++ [(⟨.sample, y.1.1.1⟩ :
            (q : Move Word) × q.Answer)])).drop s₀).take n₀
          rw [challengesOf_snoc_sample]
          exact mem_window_snoc _ _ _ _ (by omega) (by omega)
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hz
          rcases ih y.1.1.1 s₀ n₀ (read := read) (S y.1.1.1) 0 n' y.1.1.2 rest front back
              (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
              y.2 (by rw [challengesOf_snoc_sample, List.length_append]; simp only
                [List.length_cons, List.length_nil]; omega)
              (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
                List.length_nil]; omega)
              (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
                List.length_nil]; omega)
              (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
              (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
            hfail | hK' | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
          · exact Or.inl hfail
          · exact Or.inr (Or.inl hK')
          · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
              hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
            have h := hrun H π hH hπ
            rw [← hfz π (hπ.mono he)] at h
            simp only [runWithHash]
            exact h
  | grind bits k ih =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    rename_i S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_grind, bind_assoc] at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_findNonceBelow bits sp fuel).frozen_perm σ c y hy
    rcases hn' : y.1.1 with _ | n₁
    · rw [hn'] at hz
      simp only [pure_bind] at hz
      obtain ⟨a', heard', hrun'⟩ := interp_driveLazy_stopped fuel fallback
        ((stopScript s n S).moves id (scriptWords T rest))
        (LazyDriver.hear (⟨.grind bits (stopInK s n k), sp, drvTrees T rest, front, back,
          heard, false, true, true⟩ : LazyDriver A) .grind ()) rfl
      rw [hrun', runS_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
    · rw [hn'] at hz
      simp only [bind_assoc, pure_bind] at hz
      rw [runS_bind, mem_support_bind_iff] at hz
      obtain ⟨y', hy', hz⟩ := hz
      obtain ⟨he₂, hc₂, hfz'⟩ := (isHP_absorbNonce sp n₁).frozen_perm y.1.2 y.2 y' hy'
      have hc₁₂ : c ≤ y'.2 := hc₁.trans hc₂
      rcases ih s₀ n₀ (read := { read with scalars := read.scalars ++ [n₁] }) S s n y'.1.1.2 rest
          (front ++ n₁.toBytes) back
          (heard ++ [(⟨.grind, ()⟩ : (q : Move Word) × q.Answer)]) y'.1.2 y'.2
          (by rw [challengesOf_snoc_grind]; exact hs) (by rw [challengesOf_snoc_grind]; exact hn)
          (by rw [challengesOf_snoc_grind]; exact hl) hF
          hM.2.2 (by rw [challengesOf_snoc_grind]; exact hT) (.inr hM.2.1)
          (fun l hl j hj ↦ hc₁₂ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁₂) z hz with
        hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
      · exact Or.inl hfail
      · exact Or.inr (Or.inl hK)
      · refine Or.inr (Or.inr ⟨(he₁.trans he₂).trans he, (CFrame.of_le hc₁₂).trans hcf,
          n₁.toBytes ++ F, Bk, a, st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ,
          fun H π hH hπ ↦ ?_⟩)
        have hfind := hfz π (hπ.mono (he₂.trans he))
        rw [hn', Protocol.Compile.findNonceBelow_id] at hfind
        have hpow := LeanPcs.Protocol.Compile.powOk_of_findNonce π hfind
        have h := hrun H π hH hπ
        rw [← hfz' π (hπ.mono he)] at h
        rw [List.append_assoc]
        simp only [runWithHash, takeScalar_toBytes_append, hg0]
        change (if powOk bits (absorbNonce (m := Id) π sp n₁).1 = true then _ else _) = _
        simp only [powStep, Id.run] at hpow
        simp only [hpow, ↓reduceIte]
        exact h
  | commit ht w k ih =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    rename_i W S
    obtain ⟨hW, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_commit, bind_assoc, pure_bind, id_eq] at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y₁, hy₁, hz⟩ := hz
    obtain ⟨hs₁, hc₁, hht, hwd, hLv, hNd⟩ := mem_support_runS_buildTreeH ht W hy₁
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y₂, hy₂, hz⟩ := hz
    obtain ⟨he₂, hc₂, hfz₂⟩ := (isHP_absorb sp (Spec.LeanPcs.rootScalars y₁.1.1.root).1 dsObserve).frozen_perm
      y₁.1.2 y₁.2 y₂ hy₂
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y₃, hy₃, hz⟩ := hz
    obtain ⟨he₃, hc₃, hfz₃⟩ := (isHP_absorb y₂.1.1 (Spec.LeanPcs.rootScalars y₁.1.1.root).2
      dsObserve).frozen_perm y₂.1.2 y₂.2 y₃ hy₃
    rw [hs₁] at he₂
    have hgr : y₃.1.1.ground = none :=
      ((ground_of_absorb hy₃).trans (ground_of_absorb hy₂)).trans hg0
    have hc₂₃ : y₁.2 ≤ y₃.2 := hc₂.trans hc₃
    have hc₁₃ : c ≤ y₃.2 := hc₁.trans hc₂₃
    have hwords : scriptWords T (rest ++ [(y₁.1.1, w)]) = scriptWords T rest ++ [W] := by
      simp [scriptWords, hwd]
    have htrees : drvTrees T (rest ++ [(y₁.1.1, w)]) =
        drvTrees T rest ++ [y₁.1.1] := by
      simp [drvTrees, eraseTrees]
    have hcm : cmts T width₀ (rest ++ [(y₁.1.1, w)]) = cmts T width₀ rest ++ [(ht, w, W)] := by
      simp [cmts, hht, hwd]
    have hroots : vRoots T width₀ (rest ++ [(y₁.1.1, w)]) =
        vRoots T width₀ rest ++ [(y₁.1.1.root, ht, w)] := by
      simp [vRoots, hht]
    have hB' : ∀ b ∈ rest ++ [(y₁.1.1, w)], BuiltOK len y₃.2 b := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hB b hb).mono hc₁₃
      · obtain rfl := List.mem_singleton.mp hb
        refine ⟨?_, ?_, ?_, hT.1⟩
        · show LeavesIn y₃.2 y₁.1.1.height y₁.1.1.word y₁.1.1.levels
          rw [hht, hwd]
          exact hLv.mono hc₂₃
        · show NodesIn y₃.2 y₁.1.1.height y₁.1.1.levels
          rw [hht]
          exact fun l hl j hj ↦ hc₂₃ (hNd l hl j hj)
        · show WellShaped w y₁.1.1.word
          rw [hwd]
          exact hW
    rcases ih s₀ n₀ (read := { read with scalars := read.scalars ++
          [(Spec.LeanPcs.rootScalars y₁.1.1.root).1, (Spec.LeanPcs.rootScalars y₁.1.1.root).2] })
        S s n y₃.1.1 (rest ++ [(y₁.1.1, w)])
        (front ++ ((Spec.LeanPcs.rootScalars y₁.1.1.root).1.toBytes ++
          (Spec.LeanPcs.rootScalars y₁.1.1.root).2.toBytes))
        back (heard ++ [(⟨.commit W, ()⟩ : (q : Move Word) × q.Answer)]) y₃.1.2 y₃.2
        (by rw [challengesOf_snoc_commit]; exact hs) (by rw [challengesOf_snoc_commit]; exact hn)
        (by rw [challengesOf_snoc_commit]; exact hl)
        (by rw [hcm]; exact hF) hM.2
        (by rw [challengesOf_snoc_commit]; exact hT.2) (.inl hgr)
        (fun l hl j hj ↦ hc₁₃ (hN l hl j hj)) hB' z (by rw [hwords, htrees]; exact hz) with
      hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · exact Or.inr (Or.inl hK)
    · refine Or.inr (Or.inr ⟨(he₂.trans he₃).trans he, (CFrame.of_le hc₁₃).trans hcf,
        ((Spec.LeanPcs.rootScalars y₁.1.1.root).1.toBytes ++
          (Spec.LeanPcs.rootScalars y₁.1.1.root).2.toBytes) ++ F, Bk, a,
        st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      have h := hrun H π hH hπ
      rw [hroots, ← hfz₃ π (hπ.mono he), ← hfz₂ π (hπ.mono (he₃.trans he))] at h
      rw [List.append_assoc ((Spec.LeanPcs.rootScalars y₁.1.1.root).1.toBytes ++
        (Spec.LeanPcs.rootScalars y₁.1.1.root).2.toBytes) F Bk]
      simp only [runWithHash, LeanPcs.Complete.takeRoot_rootScalars, hg0]
      exact h
  | query i ps k ih =>
    intro s₀ n₀ S s n sp rest front back heard σ c read hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Whir.Complete.Follows] at hF
    rename_i S
    obtain ⟨rows, hans, hlt, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    rw [Whir.Complete.answerOf] at hans
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hans
    have hlt' := hlt C hC
    obtain ⟨tr, wd, tl, hCeq, hdrv, hroot, hword, hth, htl, hsh, hcases⟩ :
        ∃ (tr : Tree) (wd : ℕ) (tl : Tree), C = (tr.height, wd, tr.word) ∧
          (drvTrees T rest)[i]? = some tl ∧
          (vRoots T width₀ rest)[i]? = some (tr.root, tr.height, wd) ∧
          (scriptWords T rest).getD i (fun _ ↦ []) = tr.word ∧
          tl.height = tr.height ∧ tl.levels = tr.levels ∧ WellShaped wd tr.word ∧
          ((i = 0 ∧ T = tr) ∨ (i ≠ 0 ∧ ∃ b ∈ rest, b.1 = tr ∧ b.2 = wd)) := by
      cases i with
      | zero =>
        simp only [cmts, List.getElem?_cons_zero, Option.some.injEq] at hC
        subst hC
        exact ⟨T, width₀, ⟨T.height, fun _ ↦ [], T.levels⟩, rfl, rfl, rfl, rfl, rfl, rfl,
          hshape, Or.inl ⟨rfl, rfl⟩⟩
      | succ j =>
        simp only [cmts, List.getElem?_cons_succ, List.getElem?_map] at hC
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hC
        exact ⟨b.1, b.2, b.1, rfl, by simp [drvTrees, eraseTrees, hb],
          by simp [vRoots, hb], by simp [scriptWords, List.getD_eq_getElem?_getD, hb], rfl, rfl,
          (hB b (List.mem_of_getElem? hb)).2.2.1,
          Or.inr ⟨Nat.succ_ne_zero j, b, List.mem_of_getElem? hb, rfl, rfl⟩⟩
    subst hCeq
    have hrows : (ps.map (· % 2 ^ tl.height)).map tr.word =
        ps.map fun q ↦ tr.word (q % 2 ^ tr.height) := by
      rw [hth, List.map_map]
      rfl
    simp only [stopInK, stopScript, Script.moves] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_query_some fuel fallback i ps k sp _ front back heard tl hdrv, pure_bind] at hz
    simp only [hword] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_rows fuel fallback _ i ps k sp _ front back _ tl hdrv, bind_assoc] at hz
    simp only [hword, pure_bind] at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have key : y.1.2 = σ ∧ CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c y.2 ∧
        ∀ c', CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) y.2 c' →
          (∀ q ∈ ps, c' (.inl (hKey ((tr.word q).flatMap K.toBytes))) =
            some (digest320Equiv ((tr.levels.getD 0 #[]).getD q default))) ∧
          NodesIn c' tr.height tr.levels := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hi, b, hb, rfl, rfl⟩
      · simp only [ite_true] at hy
        rw [htl, forM_zip_map] at hy
        obtain ⟨h1, h2, h3⟩ := CFrame.of_program (n := 2 ^ T.height) hlen hclash
          (ps.map (· % 2 ^ tl.height)) (fun x hx ↦ by
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
            rw [hth]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)) hy
        refine ⟨h1, h2, fun c' hc' ↦ ⟨fun q hq ↦ hc'.leaf q (hlt' q hq) (h3 q ?_),
          (hN.frame h2 h80).frame hc' h80⟩⟩
        exact List.mem_map.mpr ⟨q, hq, Nat.mod_eq_of_lt (by rw [hth]; exact hlt' q hq)⟩
      · simp only [hi, ite_false] at hy
        rw [runS_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have hb' := hB b hb
        refine ⟨rfl, CFrame.refl _ _ _ _ _, fun c' hc' ↦ ⟨fun q hq ↦ hc'.off _ _ ?_
          (hb'.1 q (hlt' q hq)), hb'.2.1.frame hc' h80⟩⟩
        rw [length_flatMap_toBytes, hsh q]
        exact hb'.2.2.2
    obtain ⟨hσ, hcf₁, hkeep⟩ := key
    have hob : Spec.LeanPcs.Prover.Tree.openingBytes { tl with word := fun x ↦
        ((((ps.map (· % 2 ^ tl.height)).zip ((ps.map (· % 2 ^ tl.height)).map tr.word)).lookup
          x).getD []) } ps = tr.openingBytes ps := by
      show Spec.LeanPcs.Prover.Tree.openingBytes ⟨tl.height, _, tl.levels⟩ ps =
        Spec.LeanPcs.Prover.Tree.openingBytes ⟨tr.height, tr.word, tr.levels⟩ ps
      rw [htl]
      simp only [hth]
      refine openingBytes_congr tr.height tr.levels _ tr.word ps fun q hq ↦ ?_
      rw [lookup_zip_map tr.word (ps.map (· % 2 ^ tr.height)) (q % 2 ^ tr.height)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)]
      rfl
    rw [← stopScript_zero (S ((ps.map (· % 2 ^ tl.height)).map tr.word)) 0,
      ← stopInK_zero (k ((ps.map (· % 2 ^ tl.height)).map tr.word)) 0] at hz
    rcases ih ((ps.map (· % 2 ^ tl.height)).map tr.word) _ 0
        (read := { read with openings := read.openings ++ [ps.map fun q ↦ ⟨q, tr.word (q % 2 ^ tr.height),
          pathAt (fun l i ↦ (tr.levels.getD l #[]).getD i default) tr.height q⟩] })
        (S ((ps.map (· % 2 ^ tl.height)).map tr.word)) 0 0 sp rest front _ _ y.1.2 y.2
        (Nat.sub_self _).symm (by simp) (by simp) (by rw [hrows]; exact hF) (hM _)
        (by rw [challengesOf_snoc_rows, challengesOf_snoc_query]; exact hT _) (.inl hg0)
        (hN.frame hcf₁ h80) (fun b hb ↦ (hB b hb).frame hcf₁ h80) z hz with
      hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · simp at hK
    · rw [hσ] at he
      refine Or.inr (Or.inr ⟨he, hcf₁.trans hcf, F, Bk ++ tr.openingBytes ps, a, st, hnf,
        hfront, (hback.trans (congrArg (fun t ↦ Bk ++ (t ++ back)) hob)).trans
          (List.append_assoc _ _ _).symm, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      obtain ⟨hleaf, hnode⟩ := hkeep z.2 hcf
      have hopen := openWithHash_openingBytes H tr hsh ps hlt'
        (fun q hq ↦ hashExt_eq_of_holds hH (hleaf q hq))
        (fun l hl j hj ↦ hashExt_eq_of_holds hH (hnode l hl j hj)) (F ++ Bk)
      have h := hrun H π hH hπ
      rw [hrows] at h
      simp only [runWithHash, hroot]
      change (match openWithHash (m := Id) H tr.root tr.height wd ps
          (F ++ (Bk ++ tr.openingBytes ps)) with
        | some (openings, rem) =>
          runWithHash (m := Id) H π (k (openings.map LeanPcs.Opening.leaf))
            ⟨sp, rem, vRoots T width₀ rest, { read with openings := read.openings ++ [openings] }⟩
        | none => none) = _
      rw [← List.append_assoc, hopen]
      dsimp only
      rw [List.map_map]
      exact h

end WalkStop

section Walk

variable {A B : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- **The Merkle-lazy run of a script that follows the verifier's program.** The planted tree
`T` of level `0` holds its true matrix, whose leaves have `len` bytes, two leaves with the same
bytes the same digest; the cache of `H` holds its nodes, and the trees built so far. In every
outcome of the run of the script's moves in `driveLazy`, a grind found no nonce, or: the oracles
keep the forward calls and what the opening keeps of the cache of `H`, the driver wrote bytes `F`
at the front and `Bk` at the back, and over every hash and permutation that answer as the oracles
do at the end, the verifier's run of the program on `F ++ Bk` returns, every byte read, a value
that `Qc` relates to the challenges of the history. -/
theorem lazyWalk {g : ℕ → Prop} {cP : Prop} {Qm : A → Prop} {R : Whir.Complete.Commits → B → A → Prop}
    {Qc : List E → A → Prop} (T : Tree) (width₀ len : ℕ)
    (hshape : WellShaped width₀ T.word) (hlen : ∀ x, (leafBytesOf T x).length = len)
    (h80 : len ≠ 80)
    (hclash : ∀ x < 2 ^ T.height, ∀ x' < 2 ^ T.height, leafBytesOf T x = leafBytesOf T x' →
      leafDigestOf T x = leafDigestOf T x')
    (P : VerifierProgram A) :
    ∀ (S : Script B) (sp : Sponge) (rest : List (Tree × ℕ)) (front back : Bytes)
      (heard : History) (σ : RomSim) (c : RomCache) (read : Read),
      Whir.Complete.Follows R S P (cmts T width₀ rest) → EndToEnd.Sound.Moves g cP Qm (fun _ ↦ False) P →
      Tracks (fun w ↦ 8 * w ≠ len) Qc (challengesOf heard) P →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      NodesIn c T.height T.levels → (∀ b ∈ rest, BuiltOK len c b) →
      ∀ z ∈ support (runS (((S.moves id (scriptWords T rest)).interp
          (driveLazy lazyOps fuel fallback)).run
          ⟨P, sp, drvTrees T rest, front, back, heard, false, false, false⟩) σ c),
        z.1.1.2.failed = true ∨
          (EdgesLe σ z.1.2 ∧
            CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c z.2 ∧
            ∃ (F Bk : Bytes) (a : A) (st : LeanPcsState),
              z.1.1.2.failed = false ∧ z.1.1.2.front = front ++ F ∧
              z.1.1.2.back = Bk ++ back ∧ st.proof = [] ∧ Qc (challengesOf z.1.1.2.heard) a ∧
              ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
                HashExt z.2 H → PermExt z.1.2 π →
                runWithHash (m := Id) H π P ⟨sp, F ++ Bk, vRoots T width₀ rest, read⟩ = some (a, st)) := by
  intro S sp rest front back heard σ c read hF hM hT hg hN hB z hz
  have : Inhabited B := ⟨z.1.1.1⟩
  rw [← stopScript_zero S 0, ← stopInK_zero P 0] at hz
  rcases lazyWalkStop fuel fallback (challengesOf heard).length 0 T width₀ len hshape hlen h80 hclash P S 0 0
      sp rest front back heard σ c read (Nat.sub_self _).symm (by simp) (by simp) hF hM hT hg hN hB z hz with
    hfail | hK | h
  · exact Or.inl hfail
  · simp at hK
  · exact Or.inr h

end Walk

end LeanPcs.Zk.Masked

end
