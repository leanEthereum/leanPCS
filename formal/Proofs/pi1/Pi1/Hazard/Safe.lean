-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Complete.Glue.Prefix.Form
public import Pi1.Hazard.Defs
public import Pi1.Complete.Glue.Placed.Walk
public import Pi1.Ids.EvalShapes
public import Pi1.Ids.Limbs
import Base.Facts

/-!
# What the verifier's prefix before its merges computes

On `ChannelM Id`, every run of `reduceRels` (`reduce` before its merges) at a valid shape ends well (`Ends`): it
fails only by exhausting the stream (**`reduceRels_error`**), and on `.ok out`, `out` is `outRelsE` of what it read and
drew, Flock's point `11 + κ` long (`reduceRels_ends`, from `reduceRels_eq_nf` and `verifyWalked_eq`). At the reference
shapes (**`prefixFacts_of_ok`**, `PrefixFacts`):

* **`MergeSafe`**: each relation's kind at `t` (`relsAt_kinds`' walk, on any public words and row counts), each term on
  its relation's commitment, each term but a slot at a point at least its column's variables long (the completeness
  side's walk, `relationsWith_placed`, on any public words and row counts; the ring switch at Flock's point, `11 + κ`
  long, `q_flock`'s variables);
* the layouts are `layoutsOf shape`, every column's variables at most its entry's (`colV`) and the batch's, the batch
  over at most `64` variables, every layout's limbs small, `κ ≥ 1`, and the digits start with `t`.
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Flock Pi1.Ids
  Pi1.Complete.Glue.Placed Pi1.Complete.Core

/-! ## Runs that end well -/

/-- A run's end is well: a result satisfying `P`, or the stream exhausted. -/
def EndOK {α : Type} (P : α → Prop) : Except Error α × KeccakChannel → Prop
  | (.ok x, _) => P x
  | (.error e, _) => e = .streamExhausted

/-- **Every run of `p` on `ChannelM Id` ends well**, over every `π` from every channel. -/
def Ends {α : Type} (p : ChannelM Id α) (P : α → Prop) : Prop :=
  ∀ π c, EndOK P (Id.run (runC p π c))

theorem Ends.pure {α : Type} {P : α → Prop} {x : α} (h : P x) : Ends (pure x) P := fun _ _ ↦ h

theorem Ends.bind {α β : Type} {p : ChannelM Id α} {f : α → ChannelM Id β} {P : α → Prop} {Q : β → Prop}
    (hp : Ends p P) (hf : ∀ x, P x → Ends (f x) Q) : Ends (p >>= f) Q := by
  intro π c
  rw [runC_bind]
  have h := hp π c
  generalize runC p π c = r at h ⊢
  obtain ⟨_ | x, c'⟩ := r
  · exact h
  · exact hf x h π c'

theorem Ends.mono {α : Type} {p : ChannelM Id α} {P Q : α → Prop} (hp : Ends p P) (h : ∀ x, P x → Q x) :
    Ends p Q := by
  intro π c
  have h1 := hp π c
  generalize runC p π c = r at h1 ⊢
  obtain ⟨_ | x, c'⟩ := r
  · exact h1
  · exact h x h1

theorem ends_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) :
    Ends (ChannelM.read (m := Id) f) fun _ ↦ True := by
  intro π c
  rw [runC_read]
  rcases f c with _ | ⟨x, c'⟩
  · rfl
  · trivial

theorem ends_nextScalar : Ends (Channel.nextScalar (S := E) (M := ChannelM Id)) fun _ ↦ True :=
  ends_read _

theorem ends_nextRoot : Ends (Channel.nextRoot (S := E) (M := ChannelM Id)) fun _ ↦ True :=
  ends_read _

theorem ends_nextInteger (n : ℕ) : Ends (Channel.nextInteger (S := E) (M := ChannelM Id) n) fun _ ↦ True :=
  ends_read _

theorem ends_sample : Ends (Channel.sample (S := E) (M := ChannelM Id)) fun _ ↦ True := by
  intro π c
  rw [runC_sample]
  trivial

theorem ends_sampleWide (n : ℕ) : Ends (Channel.sampleWide (S := E) (M := ChannelM Id) n) fun _ ↦ True := by
  intro π c
  rw [runC_sampleWide]
  trivial

theorem ends_requireZero (x : E) : Ends (Channel.requireZero (S := E) (M := ChannelM Id) x) fun _ ↦ True := by
  intro π c
  rw [runC_requireZero]
  trivial

/-- **A list's actions**, each ending well, end well with one result each. -/
theorem ends_mapM {α β : Type} {f : β → ChannelM Id α} (h : ∀ x, Ends (f x) fun _ ↦ True) :
    ∀ l : List β, Ends (l.mapM f) fun ys ↦ ys.length = l.length
  | [] => Ends.pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact (h a).bind fun y _ ↦ (ends_mapM h l).bind fun ys hys ↦ Ends.pure (by simp [hys])

theorem ends_nextScalars (n : ℕ) : Ends (nextScalars (S := E) (M := ChannelM Id) n) fun _ ↦ True :=
  (ends_mapM (fun _ ↦ ends_nextScalar) _).mono fun _ _ ↦ trivial

/-! ## Flock's point -/

/-- `sumcheckFold`'s point has one coordinate a pair of an equality and a round. -/
theorem sumcheckFold_length (eqs : List (Option E)) (rounds : List (List E × E)) (claim : E) :
    (sumcheckFold eqs rounds claim).1.length = (eqs.zip rounds).length := by
  have key : ∀ (l : List (Option E × List E × E)) (acc : Array E × E), (l.foldl (fun (s : Array E × E) ar ↦
      (s.1.push ar.2.2, polyEvalE (roundPolyE s.2 ar.1 ar.2.1) ar.2.2)) acc).1.size = acc.1.size + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
  unfold sumcheckFold
  simp only [Array.length_toList, key, List.size_toArray, List.length_nil, zero_add]

/-- **Flock's point from its reads** is `11 + κ` long. -/
theorem flockOutE_length (κ : ℕ) (c' : E) (coset : List E) (z : E) (zc : List (List E × E)) (vab : List E)
    (alpha : E) (lc : List (List E × E)) (hzc : zc.length = 14 + κ) (hlc : lc.length = 11) :
    (flockOutE κ c' coset z zc vab alpha lc).length = qflockRowBits + κ := by
  have hl : (List.map some (Spec.Pi1.fixedChallenges ++
      squaresE c' (keccakR1csLogSize + κ - skip - nFixedChallenges))).length = 14 + κ := by
    simp [length_squaresE, Spec.Pi1.fixedChallenges, keccakR1csLogSize, skip, nFixedChallenges]; omega
  unfold flockOutE
  simp only [List.length_append, List.length_reverse, List.length_drop, sumcheckFold_length, List.length_zip,
    List.length_replicate, hzc, hlc]
  rw [hl]
  simp only [lincheckRounds, Keccak.logSize, packing, skip, qflockRowBits]
  omega

/-- **Flock's verifier ends well**, its point `11 + κ` long. -/
theorem ends_verifyWalked (κ : ℕ) (c' : E) :
    Ends (verifyWalked (keccakR1csLogSize + κ) skip c' : ChannelM Id (List E × List E))
      fun fl ↦ fl.1.length = qflockRowBits + κ := by
  have hround : ∀ x : ℕ, Ends ((fun _ ↦ sumcheckRound (m := Id) 3 false) x) fun _ ↦ True := fun _ ↦
    (ends_nextScalars _).bind fun _ _ ↦ ends_sample.bind fun _ _ ↦ Ends.pure trivial
  rw [verifyWalked_eq]
  exact (ends_nextScalars 8).bind fun coset _ ↦ ends_sample.bind fun z _ ↦
    (ends_mapM hround _).bind fun zc hzc ↦ (ends_nextScalars 2).bind fun vab _ ↦ ends_sample.bind fun alpha _ ↦
    (ends_mapM hround _).bind fun lc hlc ↦ (ends_nextScalars 64).bind fun slices _ ↦
    (ends_requireZero _).bind fun _ _ ↦ Ends.pure
      (flockOutE_length κ c' coset z zc vab alpha lc (by simpa using hzc) (by simpa using hlc))

/-! ## The prefix ends well -/

/-- **What the prefix returns**: `outRelsE` of what it read and drew, Flock's point `11 + κ` long. -/
def NfOut (shape : Shape) (pw : List E) (out : RelsOut E) : Prop :=
  ∃ (countBits : List (List E)) (root1 : E × E) (ood1 : E) (bus : List E) (fl : List E × List E) (root2 : E × E)
    (ood2 : E) (pointDraw vals late : List E), fl.1.length = qflockRowBits + kappa shape ∧
      out = outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late

set_option maxRecDepth 100000 in
/-- **The normal form ends well.** -/
theorem nfRels_ends (shape : Shape) (pw : List E) : Ends (nfRels shape pw) (NfOut shape pw) := by
  unfold nfRels Pi1.Complete.Glue.prefixReads
  have hcount : ∀ r : ℕ, Ends ((fun r ↦ do
      let count ← Channel.nextInteger (S := E) (M := ChannelM Id) 4
      Channel.requireZero (S := E) (M := ChannelM Id) (eBits count (r + 1) 32)
      Channel.requireZero (S := E) (M := ChannelM Id) (eBits count r 1 * eBits count 0 r)
      pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)) r) fun _ ↦ True := fun r ↦
    (ends_nextInteger 4).bind fun _ _ ↦ (ends_requireZero _).bind fun _ _ ↦ (ends_requireZero _).bind fun _ _ ↦
      Ends.pure trivial
  refine (ends_mapM hcount _).bind fun countBits _ ↦ ?_
  refine ends_nextRoot.bind fun root1 _ ↦ ?_
  refine ends_nextScalar.bind fun ood1 _ ↦ ?_
  refine (ends_sampleWide 4).bind fun bus _ ↦ ?_
  refine (ends_verifyWalked _ _).bind fun fl hfl ↦ ?_
  refine ends_nextRoot.bind fun root2 _ ↦ ?_
  refine ends_nextScalar.bind fun ood2 _ ↦ ?_
  refine (ends_sampleWide 5).bind fun pointDraw _ ↦ ?_
  refine (ends_nextScalars _).bind fun vals _ ↦ ?_
  refine (ends_sampleWide 4).bind fun late _ ↦ ?_
  exact Ends.pure ⟨countBits, root1, ood1, bus, fl, root2, ood2, pointDraw, vals, late, hfl, rfl⟩

/-- **The prefix ends well** at a valid shape. -/
theorem reduceRels_ends (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    Ends (reduceRels shape pw : ChannelM Id (RelsOut E)) (NfOut shape pw) := by
  rw [reduceRels_eq_nf shape hv]
  exact nfRels_ends shape pw

/-! ## The relations at `t`: kinds and places -/

/-- **A relation safe to merge**: its kind at `t` and Flock's point `fp`, and placed (`RPlaced`: its terms on one
commitment, each term but a slot listed with its variables `colV`, at a point at least that long). -/
def RSafe (S : Shape) (t : E) (fp : List E) (r : Relation E) : Prop :=
  Kind (digitsAt S t) (yOf S t) fp r ∧ RPlaced S r

theorem wpts {w : List E} (k : ℕ) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (c : E) :
    ∀ tm ∈ [term col (w.take k) c], (∃ k, tm.point = w.take k) ∧ ∀ j, tm.column ≠ .qflockSlot j := by
  intro tm htm
  simp only [List.mem_singleton] at htm
  subst htm
  exact ⟨⟨k, rfl⟩, hcol⟩

/-- **The main relations at `t` are safe**: the tables' parts, the memory's and the bytecode's relations, the
constraint relation. -/
theorem mainRels_safe {S : Shape} (hM : MainShape S) (pw alphas : List E) (hα : alphas.length = 4)
    (weights : List E) (beta gamma t : E) (vals fp : List E) :
    ∀ r ∈ (mainRelsE S pw alphas weights beta gamma t (digitsAt S t) vals).relations, RSafe S t fp r := by
  intro r hm
  unfold mainRelsE at hm
  dsimp only at hm
  simp only [Array.mem_push] at hm
  rcases hm with (((((hm | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · rcases mfold_back _ _ _ _ _ _ _ r hm with hm | ⟨tab, htab, v, hv⟩
    · simp at hm
    · refine ⟨kind_of_pts fun tm htm ↦ ?_, rplaced_c1 fun tm htm ↦ ?_⟩ <;>
        obtain ⟨c, k, rfl, hc⟩ := tablePartE_cols tab htab _ _ _ _ _ r hv tm htm
      · exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
      · exact ⟨rfl, table_tplaced hM t htab hc k⟩
  · exact ⟨kind_of_pts (wpts _ _ (fun _ h ↦ by cases h) _),
      rplaced_single _ _ _ _ (colIn_memory (by decide)) (le_take_len hM t hM.lm)⟩
  · exact ⟨kind_of_pts (wpts _ _ (fun _ h ↦ by cases h) _),
      rplaced_single _ _ _ _ colIn_address (le_take_len hM t hM.lm)⟩
  · refine ⟨kind_of_pts fun tm htm ↦ ?_, rplaced_c1 fun tm htm ↦ ?_⟩ <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htm
    · exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact ⟨rfl, tplaced_of (colIn_memory (by simp at hk; omega)) (le_take_len hM t hM.lm)⟩
  · exact ⟨kind_of_pts (wpts _ _ (fun _ h ↦ by cases h) _),
      rplaced_single _ _ _ _ colIn_bytecodeFinal (le_take_len hM t hM.lb)⟩
  · refine ⟨kind_of_other (c := .setup) (by decide) fun tm htm ↦ ?_, rplaced_single _ _ _ _ colIn_tuple ?_⟩
    · simp only [List.mem_singleton] at htm; subst htm; rfl
    · show S.logBytecode + 4 ≤ (alphas ++ (digitsAt S t).take S.logBytecode).length
      rw [List.length_append, take_len hM t hM.lb, hα]
      omega
  · refine ⟨⟨fun _ tm htm ↦ ?_, fun tm htm j hj ↦ ?_⟩, rplaced_c1 (constraintRelationE_placed hM _ _ _ _ _)⟩
    · obtain ⟨-, -, h | ⟨j, -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
      · exact Or.inl ⟨h.choose, h.choose_spec.1⟩
      · exact Or.inr (Or.inl h)
    · obtain ⟨-, -, ⟨k, -, h⟩ | ⟨j', -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
      · exact absurd hj (h j)
      · exact ⟨h, (commitment_of (fun tm htm ↦ (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1) tm
          htm).symm.trans (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1⟩

/-- **The heap tree's relation is safe**: its four `C2` terms at `t`'s digits, each of its column's variables. -/
theorem treeRel_safe {S : Shape} (hM : MainShape S) (t : E) (fp : List E) (m : MainRels) :
    RSafe S t fp (treeRel S (digitsAt S t) m) := by
  have hh := h_lt_digitCount S
  have hwl : (digitsAt S t).length = digitCount S := digitsAt_length S t
  refine ⟨kind_of_other (c := .c2) (by decide) fun tm htm ↦ ?_, ⟨.c2, fun tm htm ↦ ?_⟩, fun tm htm ↦ ?_⟩
  · simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl <;> rfl
  · simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl <;> rfl
  · simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl
    · refine tplaced_of colIn_heap ?_
      show S.heap.h ≤ (((digitsAt S t).drop 1).take S.heap.h).length
      simp only [List.length_take, List.length_drop]
      rw [show (digitsAt S t).length = digitCount S from hwl]
      omega
    · refine tplaced_of colIn_heap ?_
      show S.heap.h ≤ (((digitsAt S t).take S.heap.h).set 0 _).length
      simp only [List.length_set, take_len hM t hh.le, le_refl]
    · exact tplaced_of colIn_tree0 (le_take_len hM t hh.le)
    · exact tplaced_of colIn_tree1 (by show 0 ≤ _; omega)

/-- **The constraint quotient's relation is safe**: its chunks' `C2` terms, each at a prefix of `t`'s digits as long
as its chunk's variables. -/
theorem cqRel_safe {S : Shape} (hH : HeapOK S) (t : E) (fp : List E) (m : MainRels) :
    RSafe S t fp (cqRel S (digitsAt S t) m) := by
  refine ⟨kind_of_other (c := .c2) (by decide) fun tm htm ↦ ?_, ⟨.c2, fun tm htm ↦ ?_⟩, fun tm htm ↦ ?_⟩ <;>
    simp only [cqRel, quotientTermsE_eq] at htm <;>
    obtain ⟨i, hi, h1, h2, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
  · rw [h1]; rfl
  · rw [h1]; rfl
  · rw [zero_add] at h1
    have he : (chunks (constraintCount S)).getD i 0 < digitCount S := hH.cq _ (Base.getD_mem' hi)
    refine tplaced_of (by rw [h1]; exact colIn_cq hi) ?_
    rw [h1, h2, wtake_length S t he.le]
    exact le_refl _

/-- **A heap block's relation is safe**: its `C2` terms, the heap's at the block's mixed point and its leaf
quotient's chunks, each at a point as long as its column's variables. -/
theorem blockRel_safe {S : Shape} (hH : HeapOK S) (active : List E) (t : E) (fp : List E) (m : MainRels)
    {bi : Block × Nat} (hbi : bi ∈ S.heap.blocks.zipIdx) :
    RSafe S t fp (blockRelE S.heap.h active (digitsAt S t) m bi) := by
  rw [blockRelE_eq]
  have hb : bi.1 ∈ S.heap.blocks := List.fst_mem_of_mem_zipIdx hbi
  have hc2 : ∀ tm ∈ term .heap (mixedOf S.heap.h (digitsAt S t) bi.1) (blockPPCS active (digitsAt S t) m bi.1).1 ::
      qTermsR (fun chunk ↦ .leafQuotient bi.2 chunk) (digitsAt S t) (chunks (blockPPCS active (digitsAt S t) m bi.1).2.2.1) 0
        (blockPPCS active (digitsAt S t) m bi.1).2.2.2,
      tm.column.commitment = .c2 := by
    intro tm htm
    rcases List.mem_cons.mp htm with rfl | htm
    · rfl
    · obtain ⟨i, -, h1, -, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
      rw [h1]; rfl
  refine ⟨kind_of_other (c := .c2) (by decide) hc2, ⟨.c2, hc2⟩, fun tm htm ↦ ?_⟩
  rcases List.mem_cons.mp htm with rfl | htm
  · exact tplaced_of colIn_heap (by
      show S.heap.h ≤ (mixedOf S.heap.h (digitsAt S t) bi.1).length; simp [mixedOf])
  · obtain ⟨i, hi, h1, h2, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
    rw [zero_add] at h1
    rw [← blockSizes_eq] at hi h2
    have hu : bi.1.leaves ≠ .unused := fun hu ↦ by
      obtain ⟨⟨lv, r, pos⟩, j⟩ := bi
      simp only at hu
      subst hu
      simp [blockSizes, leafChunkOf] at hi
    have he : (blockSizes bi.1).getD i 0 < digitCount S := hH.sizes _ hb _ (Base.getD_mem' hi)
    refine tplaced_of (by rw [h1]; exact colIn_leaf (leafChunk_mem hbi hu) hi) ?_
    rw [h1, h2, wtake_length S t he.le]
    show (blockSizes (S.heap.blocks.getD bi.2 default)).getD i 0 ≤ _
    rw [Pi1.Ids.getD_of_mem_zipIdx default hbi]

/-- **The relations at `t` before Flock's are safe**, on any public words, row counts and values, at a shape with
the main and heap facts. -/
theorem heapRels_safe {S : Shape} (hM : MainShape S) (hH : HeapOK S) (pw alphas : List E) (hα : alphas.length = 4)
    (weights : List E) (beta gamma t : E) (active vals fp : List E) :
    ∀ r ∈ (heapRelationsE S active weights beta (digitsAt S t)
      (mainRelsE S pw alphas weights beta gamma t (digitsAt S t) vals)
      (mainRelsE S pw alphas weights beta gamma t (digitsAt S t) vals).relations).1, RSafe S t fp r := by
  intro r hr
  rcases heapRelationsE_back _ _ _ _ _ _ _ r hr with hm | rfl | rfl | rfl | rfl | ⟨bi, hbi, rfl⟩
  · exact mainRels_safe hM pw alphas hα weights beta gamma t vals fp r hm
  · refine ⟨kind_of_other (c := .c2) (by decide) fun tm htm ↦ ?_, rplaced_single _ _ _ _ colIn_heap
      (le_take_len hM t (h_lt_digitCount S).le)⟩
    simp only [heapValRel, List.mem_singleton] at htm; subst htm; rfl
  · exact treeRel_safe hM t fp _
  · refine ⟨kind_of_other (c := .c2) (by decide) fun tm htm ↦ ?_, rplaced_single _ _ _ _ colIn_heap ?_⟩
    · simp only [rootRel, List.mem_singleton] at htm; subst htm; rfl
    · show S.heap.h ≤ ((List.range S.heap.h).map fun l ↦ if l = 0 then (1 : E) else 0).length
      simp
  · exact cqRel_safe hH t fp _
  · exact blockRel_safe hH active t fp _ hbi

/-- **The ring switch's relation is safe**: Flock's point `fp`, of `q_flock`'s variables. -/
theorem ringRel_safe {S : Shape} (t : E) (fp : List E) (hfp : fp.length = qflockRowBits + kappa S) (v : E) :
    RSafe S t fp ⟨[⟨.qflock, fp, ringTwist, 1⟩], v⟩ := by
  refine ⟨⟨fun _ tm htm ↦ ?_, fun tm htm j hj ↦ ?_⟩, ⟨.c1, fun tm htm ↦ ?_⟩, fun tm htm _ ↦ ?_⟩ <;>
    simp only [List.mem_singleton] at htm <;> subst htm
  · exact Or.inr (Or.inr rfl)
  · cases hj
  · rfl
  · refine ⟨⟨false, by simp [columnsOf, c1Columns, colV, Column.commitment]⟩, ?_⟩
    show S.heights.getD opSha3 0 + qflockRowBits ≤ fp.length
    rw [hfp, kappa]
    omega

/-! ## The prefix's output -/

/-- **`outRelsE`, its fields.** -/
theorem outRelsE_eq (shape : Shape) (pw : List E) (countBits : List (List E)) (root1 : E × E) (ood1 : E)
    (bus : List E) (fl : List E × List E) (root2 : E × E) (ood2 : E) (pointDraw vals late : List E) :
    outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late =
      let alphas := squaresE bus[0]! 4
      let weights := (UniStatement.eqKernel alphas).toList
      let t := pointDraw[0]!
      let w := digitsAt shape t
      let active := (countBits.zip shape.heights).map fun (bs, r) ↦ activeVanishingFromBitsE w bs r
      let m := mainRelsE shape pw alphas weights bus[1]! bus[2]! t w vals
      let hr := heapRelationsE shape active weights bus[1]! w m m.relations
      let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
      ⟨(root1, root2), (ood1, ood2), hr.1.push ⟨[⟨.qflock, fl.1, ringTwist, 1⟩], targetE fl.2 ringMap⟩,
        stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape)) hr.2.toList), ringMap,
        late[0]!, late[1]!, t, fl.1⟩ := rfl

/-- **The prefix's facts at the reference shapes**: the merges' safety (`MergeSafe`), the layouts `layoutsOf shape`,
each column's variables at most its entry's and the batch's, the batch over at most `64` variables, every layout's
limbs small, Flock's point `11 + κ` long, `κ ≥ 1`, the digits starting with `t`. -/
structure PrefixFacts (shape : Shape) (out : RelsOut E) : Prop where
  safe : MergeSafe shape out.layouts out.t out.flockPoint out.relations.toList
  layouts : out.layouts = layoutsOf shape
  colV : ∀ col, colVars out.layouts col ≤ colV shape col
  vars : ∀ col, colVars out.layouts col ≤ batchV shape
  batch : batchV shape ≤ 64
  limbs : ∀ c, LimbsSmall (Sound.Code.layoutOf out.layouts c)
  flockPoint : out.flockPoint.length = qflockRowBits + kappa shape
  kappa : 1 ≤ kappa shape
  digit0 : (digitsAt shape out.t).getD 0 0 = out.t

theorem colVars_layoutsOf (S : Shape) (col : Column) : colVars (layoutsOf S) col ≤ colV S col :=
  lv_le_colV S col.commitment col

theorem colVars_batch (S : Shape) (col : Column) : colVars (layoutsOf S) col ≤ batchV S := by
  show lv (layoutOf S col.commitment) col ≤ batchV S
  unfold lv
  rcases hl : (layoutOf S col.commitment).limbs col with _ | ⟨x, l⟩
  · exact Nat.zero_le _
  · obtain ⟨X, hX⟩ := layoutOf_new S col.commitment
    have h1 := new_limbs X col x (by rw [← hX, hl]; exact List.mem_cons_self)
    have h2 := layoutVars S col.commitment
    rw [hX] at h2
    simpa using h1.trans h2

/-- **`MergeSafe` from safe relations.** -/
theorem mergeSafe_of_rsafe {S : Shape} {t : E} {fp : List E} {rels : List (Relation E)}
    (h : ∀ r ∈ rels, RSafe S t fp r) : MergeSafe S (layoutsOf S) t fp rels := by
  refine ⟨fun r hr ↦ (h r hr).1, fun r hr tm htm ↦ ⟨?_, fun hcol ↦ ?_⟩⟩
  · obtain ⟨⟨c, hc⟩, -⟩ := (h r hr).2
    exact commitment_of hc tm htm
  · exact (colVars_layoutsOf S tm.column).trans ((h r hr).2.2 tm htm hcol).2

theorem shape_facts {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    batchV shape ≤ 64 ∧ MainShape shape ∧ HeapOK shape ∧ 1 ≤ kappa shape := by
  obtain ⟨h1, h2, h3, h4⟩ := evalShape_of ⟨shape, default⟩ hs
  exact ⟨h1, h2, h3, h4⟩

theorem digitsAt_getD_zero (S : Shape) (t : E) : (digitsAt S t).getD 0 0 = t := by
  rw [digitsAt_getD S t (by unfold digitCount; omega)]
  simp [digitP]

/-- **The prefix's output at a reference shape**, Flock's point `11 + κ` long, has the prefix's facts. -/
theorem outRelsE_facts {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) (pw : List E)
    (countBits : List (List E)) (root1 : E × E) (ood1 : E) (bus : List E) (fl : List E × List E) (root2 : E × E)
    (ood2 : E) (pointDraw vals late : List E) (hfl : fl.1.length = qflockRowBits + kappa shape) :
    PrefixFacts shape (outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late) := by
  obtain ⟨hB, hM, hH, hκ⟩ := shape_facts hs
  have hlay : (outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late).layouts =
      layoutsOf shape := by
    rw [outRelsE_eq]
    dsimp only
    rw [heapRelationsE_snd]
    rfl
  refine ⟨?_, hlay, fun col ↦ hlay ▸ colVars_layoutsOf shape col, fun col ↦ hlay ▸ colVars_batch shape col, hB,
    fun c ↦ hlay ▸ limbsSmall_of shape hB c, hfl, hκ, digitsAt_getD_zero _ _⟩
  rw [hlay, outRelsE_eq]
  dsimp only
  refine mergeSafe_of_rsafe fun r hr ↦ ?_
  rw [Array.toList_push] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact heapRels_safe hM hH _ _ (length_squaresE _ 4) _ _ _ _ _ _ _ r (Array.mem_toList_iff.mp hr)
  · rw [List.mem_singleton] at hr
    subst hr
    exact ringRel_safe _ _ hfl _

/-- **The batch point's length bounds every column's variables**: `batchVarsOf` of the prefix's layouts. -/
theorem PrefixFacts.colVars_le_batchVarsOf {shape : Shape} {out : RelsOut E} (h : PrefixFacts shape out)
    (col : Column) : colVars out.layouts col ≤ Pi1.Sound.Code.batchVarsOf out.layouts := by
  rw [h.layouts]
  exact colVars_batch shape col

/-! ## On a run -/

/-- **`mergeSafe_of_ok`**: at a reference shape, every `.ok out` of `reduceRels` on `ChannelM Id` (over every `π`,
from every channel) has the prefix's facts, `MergeSafe` among them. -/
theorem mergeSafe_of_ok {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) (pw : List E)
    (π : KeccakState → Id KeccakState) (c c' : KeccakChannel) (out : RelsOut E)
    (h : Id.run (runC (reduceRels shape pw : ChannelM Id (RelsOut E)) π c) = (.ok out, c')) :
    PrefixFacts shape out := by
  have hv : shape.validate = true := by
    simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  have := reduceRels_ends shape hv pw π c
  rw [h] at this
  obtain ⟨countBits, root1, ood1, bus, fl, root2, ood2, pointDraw, vals, late, hfl, rfl⟩ := this
  exact outRelsE_facts hs pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late hfl

theorem relsWith_run (π : KeccakState → Id KeccakState) (shape : Shape) (iv publicInput stream : Bytes) :
    Id.run (relsWith π shape iv publicInput stream) = Id.run (runC (reduceRels shape (publicWords publicInput) :
      ChannelM Id (RelsOut E)) π (Id.run (KeccakChannel.initWith π Spec.Pi1.name iv publicInput stream))) := rfl

/-- **The prefix's facts on a stream** (`relsWith`, as `HazardRun` reads it). -/
theorem prefixFacts_of_relsWith {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) (π : KeccakState → Id KeccakState)
    (iv publicInput stream : Bytes) (out : RelsOut E)
    (h : (Id.run (relsWith π shape iv publicInput stream)).1 = .ok out) : PrefixFacts shape out :=
  mergeSafe_of_ok hs (publicWords publicInput) π (Id.run (KeccakChannel.initWith π Spec.Pi1.name iv publicInput stream))
    _ out ((relsWith_run π shape iv publicInput stream).symm.trans (Prod.ext h rfl))

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.reduceRels_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.reduceRels_ends

/-- info: 'Pi1.Hazard.outRelsE_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.outRelsE_facts

/-- info: 'Pi1.Hazard.mergeSafe_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.mergeSafe_of_ok

/-- info: 'Pi1.Hazard.prefixFacts_of_relsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.prefixFacts_of_relsWith

/-- info: 'Pi1.Hazard.PrefixFacts.colVars_le_batchVarsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.PrefixFacts.colVars_le_batchVarsOf
