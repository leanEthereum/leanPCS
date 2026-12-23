module

public import PcsUse.Zk.Step.MerkleFollows
public import PcsUse.Zk.Stop.Program
public import PcsUse.Zk.AlgInterface

/-!
# The real game beside the Merkle-lazy game

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/MerkleGame.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

`Coupled.game`: the real world (`realWorldStopWith`) and the Merkle-lazy world on the honest table
(`lazyWorldWith`) give the same bit, from related caches, until the log turns bad.

The commitment (`Coupled.zkCommit`) plants a tree beside each tree built, one for each attempt,
and relates the committed tables (`CommitRel`); the opening (`Coupled.zkProve`) walks the prover's
script (`Coupled.walk`) and runs the verifier's run on the same proof.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanPcs.Natural (claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {α γ δ : Type}

/-- **What the real commitment and the Merkle-lazy commitment leave**: both refused, or the same
masks, commitment and levels, the real tree the tree of level `0` of the table, and its leaves in
the real cache and in the log. -/
def CommitRel {n r : Nat} (data : Vector K (ZkLayout.dataLen n)) (c : RomCache) (log : List LazyEvent) :
    Option (Committed ⟨n + 2, r⟩) → Option (LazyCommitted n) → Prop
  | none, none => True
  | some cm, some lc =>
    cm.words = ZkLayout.table data lc.masks ∧ cm.commitment = lc.commitment ∧
      ∃ first rest, ladder (n + 2) r = some (first :: rest) ∧
        cm.tree = ⟨levelHeight (n + 2) first.whir,
          stackWordFast (n + 2) r (ZkLayout.table data lc.masks).toArray, lc.levels⟩ ∧
        TreesOK c log cm.tree
  | _, _ => False

/-- The relation holds as the real cache and the log grow. -/
theorem CommitRel.mono {n r : Nat} {data : Vector K (ZkLayout.dataLen n)} {c c' : RomCache}
    {l l' : List LazyEvent} (hc : c ≤ c') (hl : l <+: l') :
    ∀ {a : Option (Committed ⟨n + 2, r⟩)} {b : Option (LazyCommitted n)},
      CommitRel data c l a b → CommitRel data c' l' a b
  | none, none, _ => trivial
  | some _, some _, ⟨h1, h2, first, rest, h3, h4, h5⟩ =>
    ⟨h1, h2, first, rest, h3, h4, h5.mono c c' l l' hc hl⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- The seed of an opening is a computation of `ZSpec`. -/
theorem isZ_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    IsZ (claimSeedWith lazyOps.perm shape commitment claim) :=
  ⟨claimSeedWith callPi shape commitment claim, by
    rw [lazyOps_perm]
    exact (claimSeedWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape commitment
      claim).symm⟩

/-- The verifier's folds are a computation of `ZSpec`. -/
theorem isZ_verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : IsZ (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof) :=
  ⟨verifyFoldsH callH callPi shape commitment claim proof, by
    rw [lazyOps_hash, lazyOps_perm]
    exact (verifyFoldsH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH callPi shape
      commitment claim proof).symm⟩

/-- The out-of-domain point has `n` coordinates. -/
theorem length_oodPointWith {shape : Shape} {root : Digest320} {point : List E}
    (h : point ∈ support (oodPointWith lazyOps.perm shape root)) : point.length = shape.n := by
  simpa using length_of_mem_support_mapM _ _ point h

/-- **The same computation of `ZSpec` on both sides, then both sides**, as `Coupled.bindZ`, the
possible values of the computation known. -/
theorem Coupled.bindZ_mem {e : List Bytes} {X : OracleComp LSpec α} (hX : IsZ X)
    {f : α → OracleComp LSpec γ} {g : α → OracleComp LSpec δ}
    {I : RomCache → List LazyEvent → Prop}
    (hI : ∀ c c' l l', c ≤ c' → l <+: l' → I c l → I c' l')
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h : ∀ a ∈ support X, Coupled e (f a) (g a) (fun c s ↦ CacheRel e c s ∧ I c s.2) post) :
    Coupled e (X >>= f) (X >>= g) (fun c s ↦ CacheRel e c s ∧ I c s.2) post := by
  refine Coupled.bind' ((Coupled.ofZ hX e).frame hX hI).of_support fun a b ↦ ?_
  refine Coupled.of_pre (P := a = b ∧ b ∈ support X) (fun c s h ↦ ⟨h.1.1.1, h.2⟩) ?_
  rintro ⟨rfl, hb⟩
  exact (h a hb).mono (fun c s h ↦ ⟨h.1.1.2, h.1.2⟩) fun _ _ _ _ h ↦ h

/-- The building of a tree is a computation of `ZSpec`. -/
theorem isZ_buildTreeH (height : ℕ) (word : Word) :
    IsZ (Prover.buildTreeH lazyOps.hash height word) :=
  ⟨Prover.buildTreeH callH height word, by
    rw [lazyOps_hash]
    exact (Prover.buildTreeH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH height
      word).symm⟩

/-- The out-of-domain point of a root is a computation of `ZSpec`. -/
theorem isZ_oodPoint (shape : Shape) (root : Digest320) :
    IsZ (oodPointWith lazyOps.perm shape root) :=
  ⟨oodPointWith callPi shape root, by
    rw [lazyOps_perm]
    exact (oodPointWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape
      root).symm⟩

/-- The planting of a tree of level `0` is a computation of `ZSpec`. -/
theorem isZ_plantLevels (height : ℕ) : IsZ (plantLevels lazyOps height) := by
  unfold plantLevels
  rw [Array.mapM_eq_mapM_toList]
  exact (IsZ.map (IsZ.mapM _ fun _ ↦ isZ_lift _) _).bind fun leaves ↦
    (isZ_levelsH _ _).bind fun _ ↦ IsZ.pure _

/-- **The leaves of a tree are pending**: planted and not opened. -/
def PendingRows (t : Tree) (log : List LazyEvent) : Prop :=
  ∀ d ∈ leafContents t.height t.word, Pending [] log d

/-- `PendingRows` stays when queries of `H` are logged. -/
theorem PendingRows.append_hashed {t : Tree} {log w : List LazyEvent}
    (hw : ∀ ev ∈ w, ∃ i, ev = LazyEvent.hashed i) (h : PendingRows t log) :
    PendingRows t (log ++ w) :=
  fun d hd ↦ (pending_append_allHashed [] log w hw d).mpr (h d hd)

/-- **The same computation of `ZSpec` on both sides, then both sides**, as `Coupled.bindZ`, for a
fact kept by queries of `H`. -/
theorem Coupled.bindZH {e : List Bytes} {X : OracleComp LSpec α} (hX : IsZ X)
    {f : α → OracleComp LSpec γ} {g : α → OracleComp LSpec δ}
    {I : RomCache → List LazyEvent → Prop}
    (hI : ∀ c c' l w, c ≤ c' → (∀ ev ∈ w, ∃ i, ev = LazyEvent.hashed i) → I c l → I c' (l ++ w))
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h : ∀ a, Coupled e (f a) (g a) (fun c s ↦ CacheRel e c s ∧ I c s.2) post) :
    Coupled e (X >>= f) (X >>= g) (fun c s ↦ CacheRel e c s ∧ I c s.2) post := by
  refine Coupled.bind' ((Coupled.ofZ hX e).frameH hX (hashedL_of_isZ hX) hI) fun a b ↦ ?_
  refine Coupled.of_pre (P := a = b) (fun c s h ↦ h.1.1) fun hab ↦ ?_
  subst hab
  exact (h a).mono (fun c s h ↦ ⟨h.1.2, h.2⟩) fun _ _ _ _ h ↦ h

/-- `TreesOK` and `PendingRows` stay as the real cache grows and queries of `H` are logged. -/
theorem treesPending_mono (t : Tree) (c c' : RomCache) (l w : List LazyEvent) (hc : c ≤ c')
    (hw : ∀ ev ∈ w, ∃ i, ev = LazyEvent.hashed i) (h : TreesOK c l t ∧ PendingRows t l) :
    TreesOK c' (l ++ w) t ∧ PendingRows t (l ++ w) :=
  ⟨h.1.mono c c' l (l ++ w) hc (List.prefix_append _ _), h.2.append_hashed hw⟩

/-- **The commitments side by side**, from related caches: the same masks tried on both sides, the
real tree built beside the planted tree. -/
theorem Coupled.zkCommit {n r : Nat} (data : Vector K (ZkLayout.dataLen n)) :
    ∀ ms : List (Vector K (2 ^ (n + 2))),
    Coupled [] (maskedCommitH lazyOps.hash lazyOps.perm r data ms)
      (lazyCommit lazyOps (realPick n data) r ms) (CacheRel [])
      fun a b c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 a b ∧
        ∀ cm, a = some cm → PendingRows cm.tree s.2
  | [] => by
    simp only [maskedCommitH, lazyCommit]
    exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial, fun _ h ↦ nomatch h⟩
  | masks :: rest => by
    simp only [maskedCommitH, lazyCommit]
    by_cases hmin : n + 2 < LeanPcs.Zk.minVariables
    · simp only [hmin, ↓reduceIte]
      exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial, fun _ h ↦ nomatch h⟩
    · simp only [hmin, ↓reduceIte]
      unfold Prover.commitH
      dsimp only
      cases hl : ladder (n + 2) r with
      | none => exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial, fun _ h ↦ nomatch h⟩
      | some levels =>
        cases levels with
        | nil => exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial, fun _ h ↦ nomatch h⟩
        | cons first tail =>
          simp only [bind_assoc, pure_bind, realPick]
          set height := levelHeight (n + 2) first.whir with hheight
          set word := stackWordFast (n + 2) r (ZkLayout.table data masks).toArray with hword
          refine Coupled.bind_right (e₁ := [])
            (mid := fun _ c s ↦ CacheRel [] c s ∧
              (∀ d ∈ leafContents height word, Pending [] s.2 d ∧ c (.inl (hKey d)) = none) ∧
              (leafContents height word).Nodup ∧
              LazyEvent.planted (leafContents height word) ∈ s.2)
            (Coupled.right_step (runL_note _) fun c s h ↦ ?_) (fun _ ↦ ?_)
            fun _ ↦ badKeeps (List.Sublist.refl _) _
          · rcases h.plant_pre (L := leafContents height word) with hb | ⟨hg, hp, hnd⟩
            · exact Or.inl hb.note
            · exact Or.inr ⟨hg.note, fun d hd ↦ ⟨(pending_note _ _ _).mpr (hp d hd).1, (hp d hd).2⟩,
                hnd, by simp⟩
          · refine Coupled.bind' (mid := fun tree levels c s ↦
                tree = ⟨height, word, levels⟩ ∧ CacheRel [] c s ∧ TreesOK c s.2 tree ∧
                  PendingRows tree s.2)
              (((Coupled.plantTree [] height word).frameH (isZ_buildTreeH _ _)
                (hashedL_of_isZ (isZ_plantLevels _))
                (I := fun _ l ↦ LazyEvent.planted (leafContents height word) ∈ l ∧
                  ∀ d ∈ leafContents height word, Pending [] l d)
                (fun _ _ l w _ hw h ↦ ⟨List.mem_append_left _ h.1,
                  fun d hd ↦ (pending_append_allHashed [] l w hw d).mpr (h.2 d hd)⟩)).mono
                (fun c s h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2, fun d hd ↦ (h.2.1 d hd).1⟩)
                fun tree _ _ _ h ↦ ⟨h.1.1, h.1.2.1, by
                  obtain rfl := h.1.1; exact ⟨⟨h.1.2.2, h.2.1⟩, h.2.2⟩⟩)
              fun tree levels ↦ ?_
            refine Coupled.of_pre (P := tree = ⟨height, word, levels⟩) (fun c s h ↦ h.1) ?_
            rintro rfl
            refine Coupled.mono (Coupled.bindZH (isZ_oodPoint _ _)
              (I := fun c l ↦ TreesOK c l ⟨height, word, levels⟩ ∧
                PendingRows ⟨height, word, levels⟩ l)
              (treesPending_mono _) fun o1 ↦ ?_)
              (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h
            refine Coupled.bindZH (isZ_oodPoint _ _) (treesPending_mono _) fun o2 ↦ ?_
            by_cases hall : (o2.all fun x ↦ !inK x) = true
            · simp only [hall, ↓reduceIte]
              exact Coupled.pure_pure fun c s h ↦
                ⟨h.1, ⟨rfl, rfl, first, tail, hl, rfl, h.2.1⟩,
                  fun _ hcm ↦ by cases hcm; exact h.2.2⟩
            · simp only [hall]
              exact (Coupled.zkCommit data rest).mono (fun c s h ↦ h.1) fun _ _ _ _ h ↦ h

/-- **The openings side by side**: from related caches and the commitments related, the same proof
and the caches related. -/
theorem Coupled.zkProve {n r : Nat} (hz : ZkLayout.Valid n r) (data : Vector K (ZkLayout.dataLen n))
    (cm : Committed ⟨n + 2, r⟩) (lc : LazyCommitted n) (p : Vector E n) :
    Coupled [] (zkProveStopH lazyOps.hash lazyOps.perm cm p grindTries)
      (lazyProve lazyOps (realPick n data) r lc p
        (ZkLayout.value data p))
      (fun c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 (some cm) (some lc))
      fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s := by
  refine Coupled.of_pre (P := cm.words = ZkLayout.table data lc.masks ∧
      cm.commitment = lc.commitment ∧ ∃ first rest, ladder (n + 2) r = some (first :: rest) ∧
        cm.tree = ⟨levelHeight (n + 2) first.whir,
          stackWordFast (n + 2) r (ZkLayout.table data lc.masks).toArray, lc.levels⟩)
    (fun c s h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.imp fun first h ↦ h.imp fun rest h ↦ ⟨h.1, h.2.1⟩⟩) ?_
  rintro ⟨hw, hcomm, first, rest, hl, htree⟩
  refine Coupled.mono (pre := fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 cm.tree) ?_
    (fun c s h ↦ ⟨h.1, by obtain ⟨-, -, f, r, -, -, hT⟩ := h.2; exact hT⟩) fun _ _ _ _ h ↦ h
  unfold zkProveStopH lazyProve
  by_cases hh : (!ZkLayout.hides p) = true
  · simp only [hh, ↓reduceIte]
    exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    unfold proveStopH
    dsimp only
    simp only [hl, bind_assoc]
    have hv : cm.claimAt (ZkLayout.point p) =
        ⟨ZkLayout.point p, ZkLayout.value data p⟩ := by
      unfold Committed.claimAt
      rw [hw, show multilinearEval ((ZkLayout.table data lc.masks).toList.map ofK)
        (ZkLayout.point p).toList = ZkLayout.value data p from
        ZkLayoutFacts.layoutEval hz data lc.masks p]
    rw [hv, hw, hcomm, htree]
    simp only [realPick, List.head?_cons, Option.map_some, Option.getD_some]
    refine Coupled.bindZ_mem (isZ_oodPoint _ _) (I := fun c l ↦ TreesOK c l
      ⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (ZkLayout.table data lc.masks).toArray,
        lc.levels⟩) TreesOK.mono fun oodPoint hood ↦ ?_
    refine Coupled.bindZ (isZ_claimSeed _ _ _) TreesOK.mono fun seed ↦ ?_
    have hF := weakFollows_stopScript _ _ 1 Whir.initialFold _
      (proveWhir_weakFollows (shape := ⟨n + 2, r⟩) hz.zk.1 hl (ZkLayout.table data lc.masks)
        (ZkLayout.point p).toList oodPoint (by simp) (length_oodPointWith hood)
        (ZkLayout.value data p) lc.commitment.oodValue)
    have hwalk := Coupled.walk grindTries (fun _ ↦ ((0 : ℕ), ([] : List ℕ)))
      (stopScript 1 Whir.initialFold
        (proveWhir (first :: rest) (n + 2) (ZkLayout.table data lc.masks).toArray (ZkLayout.point p).toList
          oodPoint))
      (⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (ZkLayout.table data lc.masks).toArray,
        lc.levels⟩, (⟨n + 2, r⟩ : Shape).lanes)
      (stopInK 1 Whir.initialFold
        (verifyWhir (first :: rest) (n + 2) (ZkLayout.point p).toList
          (ZkLayout.value data p) oodPoint lc.commitment.oodValue))
      ⟨seed, [], none⟩ [] [] [] [] (by simpa using hF)
    refine Coupled.bind' (mid := fun rb res c s ↦ CacheRel [] c s ∧ res.2.proof = rb)
      (hwalk.mono (fun c s h ↦ h) fun r res c s h ↦ ⟨h.1, by simpa using h.2⟩) fun rb res ↦ ?_
    refine Coupled.of_pre (P := res.2.proof = rb) (fun c s h ↦ h.2) fun hproof ↦ ?_
    rw [hproof]
    cases rb with
    | none => exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
    | some proof =>
      refine (Coupled.bindZ (isZ_verifyFoldsH _ _ _ _) (I := fun _ _ ↦ True)
        (fun _ _ _ _ _ _ _ ↦ trivial) fun folds ↦ ?_).mono (fun c s h ↦ ⟨h.1, trivial⟩)
        fun _ _ _ _ h ↦ h
      rcases folds with _ | folds
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩

/-- **An environment's query beside a planted tree whose leaves are pending** runs alike in the
two runs: the tree stays in the real cache and its leaves pending, or the log turns bad. A
reprogrammed point is asked of `H` first: if it is a leaf of the tree, the query is `M1`. -/
theorem Coupled.envQuery_tree (t : ESpec.Domain) (tree : Tree) :
    Coupled [] (LeanPcs.Zk.Masked.askE t) (LeanPcs.Zk.Masked.askE t)
      (fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree ∧ PendingRows tree s.2)
      fun a b c s ↦ a = b ∧ CacheRel [] c s ∧ TreesOK c s.2 tree ∧ PendingRows tree s.2 := by
  rcases t with t | ⟨data, digest⟩
  · have hZ : IsZ (askE (.inl t)) :=
      ⟨liftM (ZSpec.query t), by simp [embedZ, LeanPcs.Zk.Masked.askE]⟩
    exact ((Coupled.envQuery [] (.inl t)).frameH hZ (hashedL_of_isZ hZ)
      (I := fun c l ↦ TreesOK c l tree ∧ PendingRows tree l) (treesPending_mono tree)).mono
      (fun c s h ↦ ⟨h.1, h.2⟩) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  intro σ c s ⟨hg, ht, hpr⟩
  have hR : runR (LeanPcs.Zk.Masked.askE (.inr (data, digest))) σ c =
      runR (lazyOps.hash data) σ c >>= fun z ↦ runR (lazyOps.program data digest) z.1.2 z.2 :=
    runR_bind (lazyOps.hash data) (fun _ ↦ lazyOps.program data digest) σ c
  have hL : runL (LeanPcs.Zk.Masked.askE (.inr (data, digest))) σ s =
      runL (lazyOps.hash data) σ s >>= fun z ↦ runL (lazyOps.program data digest) z.1.2 z.2 :=
    runL_bind (lazyOps.hash data) (fun _ ↦ lazyOps.program data digest) σ s
  rw [hR, hL, runR_hash, runL_hash, bind_map_left, bind_map_left]
  simp only [runR_program, runL_program]
  by_cases hp : Pending [] s.2 data
  · refine relTriple_of_bad fun w hw ↦ ?_
    rw [mem_support_bind_iff] at hw
    obtain ⟨r, -, hw⟩ := hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine Or.inl ⟨data, s.2, [LazyEvent.opened data], by simp, hp.2,
      hp.1.mono (List.Subset.refl _) ?_⟩
    intro x hx
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append, List.mem_cons]
    exact Or.inl hx
  · have hsame : c (.inl (hKey data)) = s.1 (.inl (hKey data)) :=
      hg.same _ fun x hx h ↦ hp ((hKey_injective h) ▸ hx)
    refine relTriple_bind (relTriple_roStep _ c s.1 hsame) fun p q h ↦ ?_
    have hc₁ : ∀ i, i ≠ (.inl (hKey data) : HFS.Domain) → p.2 i = c i := by
      intro i hi
      rcases h.2 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · rw [h2]
      · rw [h2, QueryCache.cacheQuery_of_ne _ _ hi]
    have hs₁ : ∀ i, i ≠ (.inl (hKey data) : HFS.Domain) → q.2 i = s.1 i := by
      intro i hi
      rcases h.2 with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · rw [h3]
      · rw [h3, QueryCache.cacheQuery_of_ne _ _ hi]
    have hlog : s.2 ++ [LazyEvent.hashed (hKey data)] ++ [LazyEvent.opened data] =
        s.2 ++ [LazyEvent.hashed (hKey data), LazyEvent.opened data] := by simp
    have hne : ∀ d ∈ leafContents tree.height tree.word, d ≠ data :=
      fun d hd hdd ↦ hp (hdd ▸ hpr d hd)
    refine relTriple_pure_pure (Or.inr ⟨rfl, rfl, ?_, ⟨fun x hx ↦ ?_, ?_⟩, fun d hd ↦ ?_⟩)
    · rw [hlog]
      exact hg.reprogram hp hc₁ hs₁ (digest320Equiv digest)
    · have hrow : (tree.word x).flatMap K.toBytes ∈ leafContents tree.height tree.word :=
        List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
      have hk : (.inl (hKey ((tree.word x).flatMap K.toBytes)) : HFS.Domain) ≠
          .inl (hKey data) := by
        simpa using fun h ↦ hne _ hrow (hKey_injective h)
      show (p.2.cacheQuery (.inl (hKey data)) (digest320Equiv digest)) _ = _
      rw [QueryCache.cacheQuery_of_ne _ _ hk, hc₁ _ hk]
      exact ht.1 x hx
    · exact List.mem_append_left _ (List.mem_append_left _ ht.2)
    · rw [hlog, pending_append_reprogram]
      exact ⟨hpr d hd, hne d hd⟩

/-- **An environment's computation beside a planted tree whose leaves are pending** runs alike in
the two runs, the tree kept in the real cache and its leaves pending, or the log turns bad. -/
theorem Coupled.ofE_tree (tree : Tree) (x : OracleComp ESpec α) :
    Coupled [] (lazyOps.env x) (lazyOps.env x)
      (fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree ∧ PendingRows tree s.2)
      fun a b c s ↦ a = b ∧ CacheRel [] c s ∧ TreesOK c s.2 tree ∧ PendingRows tree s.2 := by
  show Coupled [] (embedE x) (embedE x) _ _
  induction x using OracleComp.inductionOn with
  | pure a => rw [embedE_pure]; exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h⟩
  | query_bind t k ih =>
    rw [embedE_bind]
    have hq : embedE (liftM (ESpec.query t) : OracleComp ESpec (ESpec.Range t)) =
        LeanPcs.Zk.Masked.askE t := by
      simp [embedE]
    rw [hq]
    refine Coupled.bind' (Coupled.envQuery_tree t tree) fun a b ↦ ?_
    refine Coupled.of_pre (P := a = b) (fun c s h ↦ h.1) ?_
    rintro rfl
    exact (ih a).mono (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h

/-- **The real game beside the Merkle-lazy game**: from related caches, the same bit; or the log
turns bad. -/
theorem Coupled.game (env : Environment) :
    Coupled [] (realGameE env) (lazyWorldWith lazyOps false realPick env) (CacheRel [])
      fun b r _ _ ↦ b = r := by
  unfold realGameE lazyWorldWith
  refine Coupled.bind' (Coupled.ofE [] env) fun choice choice' ↦ ?_
  refine Coupled.of_pre (P := choice = choice') (fun c s h ↦ h.1) ?_
  rintro rfl
  by_cases hv : ZkLayout.Valid choice.n choice.logInvRate
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    refine Coupled.bind' (Coupled.coins _ _ _) fun masks masks' ↦ ?_
    refine Coupled.of_pre (P := masks = masks') (fun c s h ↦ h.1) ?_
    rintro rfl
    refine Coupled.bind' (mid := fun a b c s ↦ CacheRel [] c s ∧ CommitRel choice.data c s.2 a b ∧
        ∀ cm, a = some cm → PendingRows cm.tree s.2)
      ((Coupled.zkCommit choice.data masks).mono (fun c s h ↦ h.2.2.2) fun _ _ _ _ h ↦ h)
      fun made made' ↦ ?_
    rcases made with _ | cm <;> rcases made' with _ | lc
    · exact Coupled.pure_pure fun c s h ↦ rfl
    · exact Coupled.of_pre (P := False) (fun c s h ↦ h.2.1) fun h ↦ h.elim
    · exact Coupled.of_pre (P := False) (fun c s h ↦ h.2.1) fun h ↦ h.elim
    · refine Coupled.of_pre (P := cm.words = ZkLayout.table choice.data lc.masks ∧
          cm.commitment = lc.commitment ∧ ∃ first rest, ladder (choice.n + 2) choice.logInvRate =
            some (first :: rest) ∧ cm.tree = ⟨levelHeight (choice.n + 2) first.whir,
              stackWordFast (choice.n + 2) choice.logInvRate
                (ZkLayout.table choice.data lc.masks).toArray, lc.levels⟩)
        (fun c s h ↦ ⟨h.2.1.1, h.2.1.2.1,
          h.2.1.2.2.imp fun first h ↦ h.imp fun rest h ↦ ⟨h.1, h.2.1⟩⟩) fun hstat ↦ ?_
      obtain ⟨hw, hcm, first, rest, hl, htree⟩ := hstat
      dsimp only
      rw [hcm]
      refine Coupled.bind' (mid := fun pd pd' c s ↦ pd = pd' ∧ CacheRel [] c s ∧
          CommitRel choice.data c s.2 (some cm) (some lc))
        ((Coupled.ofE_tree cm.tree _).mono
          (fun c s h ↦ ⟨h.1, (by obtain ⟨-, -, f, r, -, -, hT⟩ := h.2.1; exact hT), h.2.2 cm rfl⟩)
          fun _ _ c s h ↦ ⟨h.1, h.2.1, hw, hcm, first, rest, hl, htree, h.2.2.1⟩) fun pd pd' ↦ ?_
      refine Coupled.of_pre (P := pd = pd') (fun c s h ↦ h.1) ?_
      rintro rfl
      obtain ⟨p, decide⟩ := pd
      refine Coupled.bind' (mid := fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s)
        ((Coupled.zkProve hv choice.data cm lc p).mono (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h)
        fun proof res ↦ ?_
      refine Coupled.of_pre (P := proof = res.1) (fun c s h ↦ h.1) ?_
      rintro rfl
      obtain ⟨proof, view⟩ := res
      exact (Coupled.ofE [] _).mono (fun c s h ↦ h.2) fun a b _ _ h ↦ h.1
  · simp only [hv, ↓reduceIte]
    exact Coupled.pure_pure fun _ _ _ ↦ rfl

end LeanPcs.Zk.Masked

end
