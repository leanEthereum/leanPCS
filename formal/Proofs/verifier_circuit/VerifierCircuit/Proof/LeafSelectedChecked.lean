module

public import VerifierCircuit.Proof.MerkleHash
public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.SizesUOrderStep
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.StackUAlgebra
public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.FinishPoolPorts
import LeanPcs.Protocol.Rpm.Lanes
import Batteries.Control.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! # Readings of the selected leaf hash

`hashSelected` hashes the first `n` words of a row, where the one-hot of the row length reads `n`. It absorbs each
block of the row and selects the state of block `n / 17` (`stop`, `pick`). This selection is the Keccak hash of the
first `n` words (`selected_eq`). At each assignment that satisfies the constraints, the plan reads the mask and the
block ends of `n` (`PlanReads`, `plan_checked`), and the rounds read the blocks of the row (`round_reads`,
`rounds_read`). So the digest reads as the selection (`selected_reads`), and `selected_checked_of` joins this reading
with a replay of the hash.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafSelected

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle (Block Plan flag threshold planBlock buildPlan inputAt fixEnd Acc round
  hashSelected prepare hashPrefix leaf)
open HashBlocks (readSeq stateAt absorb_reads)
open LeanVM.RpmVcv (lane_eq_getElem)

theorem rawLeaf_length (path : LeanVM.Protocol.Compile.Opening) (o : OneHot) :
    BuildReturns (leaf path o) (fun row => row.length = o.high) := by
  constructor
  intro s t ws h
  unfold leaf at h
  simpa using mapM_run_length _ _ h

/-! ## The pure selector and the Keccak prefix equation -/

def bit (p : Prop) [Decidable p] : E := if p then 1 else 0

theorem flag_reads {w : Word → UInt64} {o : OneHot} {n : Nat}
    (ho : OneHotReads w o n) (j : Nat) :
    eval w (flag o j) = bit (j = n) := by
  obtain ⟨lo,hi,eq⟩ := ho
  unfold flag
  split
  · simp [eval_constant, bit, show j ≠ n by omega]
  by_cases hj : j - o.low < o.entries.length
  · have e := congrArg (·[j-o.low]?) eq
    simp only [indicator, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at e
    rw [List.getD_eq_getElem _ _ hj, e]
    simp [bit, show j - o.low = n - o.low ↔ j = n by omega]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, eval_constant]
    simp only [bit, ite_eq_right (show j ≠ n by omega)]

theorem threshold_reads {w : Word → UInt64} {m : List Val} {n hi : Nat}
    (hm : m.map (eval w) = (List.range hi).map fun j => if j < n then 1 else 0)
    (fits : n ≤ hi) (k : Nat) : eval w (threshold m k) = bit (k ≤ n) := by
  have len : m.length = hi := by simpa using congrArg List.length hm
  unfold threshold
  split
  · subst k; simp [bit, eval_constant]
  by_cases hk : k-1 < m.length
  · have e := congrArg (·[k-1]?) hm
    simp only [List.getElem?_map, List.getElem?_range (show k-1 < hi by omega),
      List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at e
    rw [List.getD_eq_getElem _ _ hk, e]
    simp [bit, show k-1 < n ↔ k ≤ n by omega]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, eval_constant]
    simp only [bit, ite_eq_right (show ¬ k ≤ n by omega)]

def stop (n i : Nat) := bit (17*i ≤ n) + bit (17*(i+1) ≤ n)

theorem stop_eq (n i : Nat) : stop n i = bit (i = n / 17) := by
  unfold stop bit
  split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

def pad (n i j : Nat) : E :=
  bit (17*i+j = n) + if j = 16 then stop n i * ofK (K.ofBits (2^63)) else 0

def data (ws : List UInt64) (n i j : Nat) : UInt64 :=
  ((bit (17*i+j < n) * ofK (K.ofLane (ws.getD (17*i+j) 0)) + pad n i j).c0).lane

theorem data_eq (xs : List UInt64) {n i j : Nat} (fits : n ≤ xs.length)
    (pre : i ≤ n / 17) (hj : j < 17) :
    data xs n i j = blockLane (((xs.take n).drop (17*i)).take 17) j := by
  have len : (((xs.take n).drop (17*i)).take 17).length = min 17 (n - 17*i) := by
    simp [List.length_take, Nat.min_eq_left fits]
  unfold data blockLane
  rw [len]
  by_cases real : 17*i+j < n
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_take,
      List.getElem_drop, List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
    have h : j = 16 → i ≠ n/17 := by omega
    by_cases e : j = 16
    · subst j; simp [pad, stop_eq, bit, real, Nat.ne_of_lt real, h rfl, ofK]
    · simp [pad, bit, real, Nat.ne_of_lt real, e, ofK]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    have endBlock : i = n / 17 := by omega
    have same : j = min 17 (n - 17*i) ↔ 17*i+j = n := by omega
    simp only [padLane, pad, stop_eq, bit, ite_eq_left endBlock, same, real, ↓reduceIte, zero_mul,
      zero_add, one_mul]
    split_ifs <;> rfl

def step (xs : List UInt64) (n : Nat) (s : KeccakState) (i : Nat) :=
  keccakF1600 (absorbLanes s (data xs n i))

def snap (xs : List UInt64) (n k : Nat) :=
  (List.range' 0 (k+1)).foldl (step xs n) (Vector.replicate 25 0)

private theorem prefix_eq (xs : List UInt64) {n : Nat} (fits : n ≤ xs.length) (k : Nat)
    (hk : k ≤ n / 17 + 1) :
    (List.range' 0 k).foldl (step xs n) (Vector.replicate 25 0) =
    (List.range' 0 k).foldl (blockState (xs.take n)) (Vector.replicate 25 0) := by
  induction k with
  | zero => simp only [List.range'_zero, List.foldl_nil]
  | succ k ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, step, blockState]
    exact congrArg keccakF1600 (absorbLanes_congr _ fun j hj => data_eq xs fits (by omega) hj)

def pick (n : Nat) (f : Nat → E) (k : Nat) : E :=
  (List.range' 0 k).foldl (fun v i => v + stop n i * f i) 0

theorem pick_eq (n : Nat) (f : Nat → E) (k : Nat) :
    pick n f k = if n / 17 < k then f (n/17) else 0 := by
  induction k with
  | zero => simp [pick]
  | succ k ih =>
    unfold pick at *
    rw [List.range'_1_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, stop_eq, bit]
    rcases Nat.lt_trichotomy (n / 17) k with h | h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false (show ¬k = n / 17 by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (show n / 17 < k + 1 by omega)), zero_mul, add_zero]
    · subst h
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_add_one _)), one_mul, zero_add]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬n / 17 < k by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬k = n / 17 by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬n / 17 < k + 1 by omega)), zero_mul, add_zero]

def lo (s : KeccakState) : E :=
  ⟨⟨LeanVM.Semantics.Keccak.lane s 0⟩, ⟨LeanVM.Semantics.Keccak.lane s 1⟩, ⟨LeanVM.Semantics.Keccak.lane s 2⟩⟩

def hi (s : KeccakState) : E := ofK ⟨LeanVM.Semantics.Keccak.lane s 3⟩

def selected (xs : List UInt64) (n : Nat) : Digest256 :=
  let a := pick n (fun i => lo (snap xs n i)) (xs.length / 17 + 1)
  let b := pick n (fun i => hi (snap xs n i)) (xs.length / 17 + 1)
  #v[a.c0.lane, a.c1.lane, a.c2.lane, b.c0.lane]

theorem selected_eq (xs : List UInt64) {n : Nat} (fits : n ≤ xs.length) :
    selected xs n = keccak256 ((xs.take n).flatMap wordBytes) := by
  have ok : n / 17 < xs.length / 17 + 1 := by omega
  rw [keccak256_fold, List.length_take, Nat.min_eq_left fits]
  simp only [selected, pick_eq, ok, ↓reduceIte, snap, prefix_eq xs fits _ (Nat.le_refl _)]
  rfl

theorem threshold_bound {m : List Val} {s : Builder} (hm : ListBound m s) (k : Nat) :
    ValBound (threshold m k) s := by
  unfold threshold
  split
  · exact constant_bound _ _
  · exact ListBound.getD hm _ (constant_bound _ _)

theorem flag_bound {o : OneHot} {s : Builder} (ho : OneHotBound o s) (k : Nat) :
    ValBound (flag o k) s := by
  unfold flag
  split
  · exact constant_bound _ _
  · exact ListBound.getD (xs:=o.entries) ho _ (constant_bound _ _)

def BlockBound (b : Block) (s : Builder) : Prop :=
  ValBound b.stop s ∧ ValBound b.top s ∧ ValBound b.corner s

def BlockReads (w : Word → UInt64) (n i : Nat) (b : Block) : Prop :=
  eval w b.stop = stop n i ∧ eval w b.top = stop n i * ofK (K.ofBits (2^63)) ∧ eval w b.corner = pad n i 16

theorem block_checked {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s)
    {m : List Val} (hm : ListBound m s) (i : Nat) :
    Checked s (planBlock o m i) BlockBound
      (fun w b => ∀ n, OneHotReads w o n →
        m.map (eval w) = (List.range o.high).map (fun j => if j<n then 1 else 0) →
        BlockReads w n i b) := by
  unfold planBlock
  refine Checked.seq (add_checked hs (threshold_bound hm _) (threshold_bound hm _)) fun a t ht st ha => ?_
  refine Checked.seq (mul_checked ht ha (constant_bound _ _)) fun b u hu tu hb => ?_
  refine Checked.seq (add_checked hu (flag_bound (ho.grow (st.trans tu)) _) hb) fun c v hv uv hc => ?_
  refine Checked.pure hv ⟨valBound_grow ha (tu.trans uv),valBound_grow hb uv,hc⟩ ?_
  intro w _ rc rb ra n hn mm
  have sa : eval w a = stop n i := by
    rw [ra]
    exact congrArg₂ (· + ·) (threshold_reads mm hn.high _) (threshold_reads mm hn.high _)
  rw [sa, eval_constant] at rb
  rw [rb] at rc
  refine ⟨sa,rb,?_⟩
  change eval w c = _
  rw [rc]
  exact congrArg (· + _) (flag_reads hn (17*i+16))

def PlanBound (o : OneHot) (p : Plan) (s : Builder) : Prop :=
  p.o = o ∧ p.blocks.length = o.high / 17 + 1 ∧ OneHotBound o s ∧ ListBound p.keep s ∧
  ∀ b ∈ p.blocks, BlockBound b s

def PlanReads (w : Word → UInt64) (n : Nat) (p : Plan) : Prop :=
  OneHotReads w p.o n ∧
  p.keep.map (eval w) = (List.range p.o.high).map (fun j => if j<n then 1 else 0) ∧
  List.Forall₂ (BlockReads w n) (List.range (p.o.high / 17 + 1)) p.blocks

theorem plan_checked {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Checked s (buildPlan o) (PlanBound o)
      (fun w p => ∀ n, OneHotReads w o n → PlanReads w n p) := by
  unfold buildPlan
  refine Checked.seq (oneHot_mask_reads hs ho) fun m t ht st hm => ?_
  let P := fun (w : Word → UInt64) (i : Nat) (b : Block) => ∀ n, OneHotReads w o n →
        m.map (eval w) = (List.range o.high).map (fun j => if j<n then 1 else 0) → BlockReads w n i b
  refine Checked.seq (Checked.mapM (planBlock o m) BlockBound P ?_ _ ht ?_) fun bs u hu tu hb => ?_
  · intro b a z h g
    exact ⟨valBound_grow h.1 g,valBound_grow h.2.1 g,valBound_grow h.2.2 g⟩
  · intro i _ v hv tv
    exact block_checked hv (ho.grow (st.trans tv)) (fun x h => valBound_grow (hm x h) tv) i
  · refine Checked.pure hu ⟨rfl,by simpa using hb.1,ho.grow (st.trans tu),
      fun x h => valBound_grow (hm x h) tu,hb.2⟩ ?_
    intro w _ hbs mask n hn
    refine ⟨hn,mask n hn,?_⟩
    exact hbs.imp fun _ _ h => h n hn (mask n hn)

def start : Acc := (none,.constant 0,.constant 0)

def SelectedReplay : Prop :=
  ∀ {s : Builder} {o : OneHot} {p : Plan} {row : List Word},
    Allocated s → PlanBound o p s → row.length = o.high →
    (∀ j ∈ row, j < s.values.size) → Replay s (hashSelected p row) Bounded

def SelectedReads : Prop :=
  ∀ {p : Plan} {row : List Word} {w : Word → UInt64},
    BaseWords w → row.length = p.o.high → p.blocks.length = p.o.high / 17 + 1 →
    Reads w (hashSelected p row)
      (fun d => ∀ n, PlanReads w n p → d.map w = selected (row.map w) n)

theorem selected_checked_of (replay : SelectedReplay) (reads : SelectedReads)
    {s : Builder} {o : OneHot} {p : Plan} {row : List Word}
    (hs : Allocated s) (hp : PlanBound o p s) (h : row.length = o.high) (hr : ∀ j ∈ row, j < s.values.size) :
    Checked s (hashSelected p row) Bounded
      (fun w d => ∀ n, PlanReads w n p →
        d.map w = keccak256 (((row.map w).take n).flatMap wordBytes)) := by
  have h' : row.length = p.o.high := hp.1.symm ▸ h
  have len : p.blocks.length = p.o.high / 17 + 1 := hp.1.symm ▸ hp.2.1
  refine (Checked.ofReplay (replay hs hp h hr)
    (P := fun w d => ∀ n, PlanReads w n p → d.map w = selected (row.map w) n)
    (fun _ base => reads base h' len)).imp (fun _ _ _ _ x => x) ?_
  intro w d base he n pn
  rw [he n pn,selected_eq _ (by simpa only [List.length_map,h'] using pn.1.high)]

theorem laneGate_reads {w : Word → UInt64} (base : BaseWords w) (m : Val) (x : Word) (c : Val) :
    Reads w (laneGate m x c) (fun y => w y = (eval w m * ofK ⟨w x⟩ + eval w c).c0.lane) := by
  unfold laneGate
  refine readSeq (limbs_reads w base.oneExt m) fun a => ?_
  refine readSeq (limbs_reads w base.oneExt c) fun b => ?_
  refine readSeq (Emits.reads (gate_emits w a _ b)) fun d => Reads.pure w _ ?_
  intro hg hb ha
  have word : readExt w #v[x,0,0] = ofK ⟨w x⟩ := by
    simp [readExt, base.zero, ofK]
    rfl
  rw [ha, word, hb] at hg
  exact congrArg (fun e : E => e.c0.lane) hg

private theorem readWord {w : Word → UInt64} (base : BaseWords w) (row : List Word) (k : Nat) :
    w (row.getD k 0) = (row.map w).getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases row[k]? <;> simp [base.zero]

private theorem mask_read {p : Plan} {w : Word → UInt64} {n k : Nat}
    (hp : PlanReads w n p) :
    eval w (if k+1 = p.o.high then flag p.o p.o.high else p.keep.getD k (.constant 0)) =
      bit (k < n) := by
  split
  · have hn := hp.1.high
    rw [flag_reads hp.1]
    simp only [bit, show p.o.high = n ↔ k < n by omega]
  · simpa [threshold, bit, show k+1 ≤ n ↔ k < n by omega] using
      threshold_reads hp.2.1 hp.1.high (k+1)

/-- Only at an internal block end is the high padding bit still missing. -/
def beforeEnd (p : Plan) (xs : List UInt64) (n i j : Nat) : UInt64 :=
  let k := 17*i+j
  if j = 16 ∧ p.o.low < k ∧ k < p.o.high then
    (bit (k<n) * ofK ⟨xs.getD k 0⟩ + bit (k=n)).c0.lane
  else data xs n i j

theorem inputAt_reads {w : Word → UInt64} (base : BaseWords w) (p : Plan) (row : List Word)
    (b : Block) (i : Nat) (j : Fin 17) :
    Reads w (inputAt p row b i j)
      (fun x => ∀ n, PlanReads w n p → BlockReads w n i b → w x = beforeEnd p (row.map w) n i j) := by
  simp only [inputAt]
  split
  · rename_i small
    refine Reads.pure w _ fun n hp _ => ?_
    have lo := hp.1.1
    have real : 17*i+j.val < n := by omega
    have noTop : j.val = 16 → i ≠ n / 17 := by omega
    rw [readWord base]
    by_cases last : j.val = 16
    · simp [beforeEnd, Nat.not_lt.mpr small.le, data, pad, stop_eq, bit, real, Nat.ne_of_lt real,
        noTop last, ofK]
    · simp [beforeEnd, last, data, pad, bit, real, Nat.ne_of_lt real, ofK]
  split
  · rename_i past
    refine readSeq (limbs_reads w base.oneExt _) fun d => Reads.pure w _ ?_
    intro hd n hp hb
    have hn := hp.1.high
    have padRead : eval w (if j.val = 16 then b.corner else flag p.o (17*i+j.val)) = pad n i j := by
      split
      · rw [‹j.val = 16›]; exact hb.2.2
      · simp only [pad, ‹j.val ≠ 16›, ↓reduceIte, add_zero]
        exact flag_reads hp.1 _
    rw [padRead] at hd
    simp only [beforeEnd, Nat.not_lt.mpr past, and_false, ↓reduceIte, data,
      show bit (17*i+j.val < n) = 0 by simp [bit, show ¬17*i+j.val < n by omega], zero_mul, zero_add]
    exact congrArg (fun e : E => e.c0.lane) hd
  · rename_i lower upper
    have lt := Nat.lt_of_not_ge upper
    refine (laneGate_reads base _ _ _).imp fun x hx n hp hb => ?_
    rw [hx, readWord base, mask_read hp]
    have flagRead : eval w (flag p.o (17*i+j.val)) = bit (17*i+j.val = n) := flag_reads hp.1 _
    by_cases last : j.val = 16
    · by_cases first : 17*i+j.val = p.o.low
      · rw [ite_eq_left ⟨last, first⟩, hb.2.2]
        simp only [beforeEnd, last, data, show 17*i+16 = p.o.low by omega, lt_self_iff_false,
          false_and, and_false, ↓reduceIte]
      · have inside : p.o.low < 17*i+j.val := by omega
        rw [ite_eq_right (fun h => first h.2), flagRead]
        exact (ite_eq_left (show j.val = 16 ∧ p.o.low < 17*i+j.val ∧ 17*i+j.val < p.o.high from
          ⟨last, inside, lt⟩)).symm
    · simp only [beforeEnd, last, false_and, ↓reduceIte, flagRead, data, pad, add_zero]

private theorem inputs_read {w : Word → UInt64} (base : BaseWords w) (p : Plan) (row : List Word)
    (b : Block) (i : Nat) :
    Reads w ((Vector.finRange 17).mapM (inputAt p row b i))
      (fun v => ∀ n, PlanReads w n p → BlockReads w n i b →
        ∀ j : Fin 17, w v[j] = beforeEnd p (row.map w) n i j) := by
  let R (j : Fin 17) (x : Word) :=
    ∀ n, PlanReads w n p → BlockReads w n i b → w x = beforeEnd p (row.map w) n i j
  refine (Reads.vectorMapM _ (Reads.forall₂ (R := R) _ fun j _ =>
    inputAt_reads base p row b i j)).imp ?_
  intro v hv n hp hb j
  have h := hv.get (i := j.val) (by simp) (by simp)
  simpa using h n hp hb

private theorem addTop (a c : E) : (ofK ⟨a.c0.lane⟩ + c).c0.lane = (a+c).c0.lane := rfl

theorem fixEnd_reads {w : Word → UInt64} (base : BaseWords w) (p : Plan) (b : Block)
    (i : Nat) (v : Vector Word 17) :
    Reads w (fixEnd p b i v) (fun out => ∀ (xs : List UInt64) n, BlockReads w n i b →
      (∀ j : Fin 17, w v[j] = beforeEnd p xs n i j) →
      ∀ j : Fin 17, w out[j] = data xs n i j) := by
  unfold fixEnd
  split
  · rename_i inside
    refine readSeq (laneGate_reads base _ _ _) fun z => Reads.pure w _ ?_
    intro hz xs n hb hv j
    by_cases h : j.val = 16
    · obtain rfl : j = ⟨16, by decide⟩ := Fin.ext h
      have e : w v[16] = beforeEnd p xs n i 16 := hv ⟨16, by decide⟩
      rw [eval_constant, one_mul, e, hb.2.1] at hz
      simp only [beforeEnd, inside, and_self, ↓reduceIte, addTop, add_assoc] at hz
      simpa [data, pad] using hz
    · simpa [Fin.getElem_fin, Ne.symm h, beforeEnd, h] using hv j
  · rename_i outside
    refine Reads.pure w _ fun xs n _ hv j => ?_
    have noSplit : ¬ (j.val = 16 ∧ p.o.low < 17*i+j.val ∧ 17*i+j.val < p.o.high) := by omega
    simpa only [beforeEnd, ite_eq_right noSplit] using hv j

theorem assemble_reads {w : Word → UInt64} (base : BaseWords w) (p : Plan) (row : List Word)
    (b : Block) (i : Nat) :
    Reads w (do let v ← (Vector.finRange 17).mapM (inputAt p row b i); fixEnd p b i v)
      (fun v => ∀ n, PlanReads w n p → BlockReads w n i b →
        ∀ j : Fin 17, w v[j] = data (row.map w) n i j) := by
  refine (inputs_read base p row b i).bind (fixEnd_reads base p b i) ?_
  exact fun _ _ hv h n hp hb => h _ n hb (hv n hp hb)

/-- The running state includes all blocks so far, even after the selected digest is complete. -/
def AccReads (w : Word → UInt64) (xs : List UInt64) (n k : Nat) (a : Acc) : Prop :=
  stateAt w a.1 = (List.range' 0 k).foldl (step xs n) (Vector.replicate 25 0) ∧
  eval w a.2.1 = pick n (fun i => lo (snap xs n i)) k ∧
  eval w a.2.2 = pick n (fun i => hi (snap xs n i)) k

private theorem pick_succ (n : Nat) (f : Nat → E) (k : Nat) :
    pick n f (k+1) = pick n f k + stop n k * f k := by
  rw [pick, List.range'_1_concat, List.foldl_append, Nat.zero_add]
  rfl

private theorem next_state {w : Word → UInt64} {a : Acc} {xs : List UInt64} {n i : Nat}
    (ha : AccReads w xs n i a) {v : Vector Word 17}
    (hv : ∀ j : Fin 17, w v[j] = data xs n i j) {s : Lanes}
    (hs : s.map w = keccakF1600 (absorbLanes (stateAt w a.1) fun j => (v.map w).toList.getD j 0)) :
    s.map w = snap xs n i := by
  rw [hs, ha.1, snap, List.range'_1_concat, List.foldl_append, Nat.zero_add,
    List.foldl_cons, List.foldl_nil, step]
  refine congrArg keccakF1600 (absorbLanes_congr _ fun j hj => ?_)
  rw [List.getD_eq_getElem _ _ (by simp [hj]), Vector.getElem_toList, Vector.getElem_map]
  exact hv ⟨j,hj⟩

private theorem lo_eval (w : Word → UInt64) (s : Lanes) :
    eval w (.fromLimbs #v[s[0],s[1],s[2]]) = lo (s.map w) := by
  simp [lo, eval, Val.fromLimbs, readExt, lane_eq_getElem]

private theorem hi_eval {w : Word → UInt64} (base : BaseWords w) (s : Lanes) :
    eval w (.ofWord s[3]) = hi (s.map w) := by
  simp [hi, ofWord_eval w base.zero, lane_eq_getElem]

theorem round_reads {w : Word → UInt64} (base : BaseWords w) (p : Plan) (row : List Word)
    (a : Acc) (b : Block) (i : Nat) :
    Reads w (Universal.Merkle.round p row a (b,i)) (fun y => ∀ n, PlanReads w n p → BlockReads w n i b →
      AccReads w (row.map w) n i a → AccReads w (row.map w) n (i+1) y) := by
  unfold Universal.Merkle.round
  rw [← bind_assoc]
  refine readSeq (assemble_reads base p row b i) fun v => ?_
  refine readSeq (HashBlocks.absorb_reads base a.1 v) fun s => ?_
  refine readSeq (mul_reads w base.oneExt base.zeroExt _ _) fun l => ?_
  refine readSeq (Emits.reads (add_emits w base.oneExt _ _)) fun low => ?_
  refine readSeq (mul_reads w base.oneExt base.zeroExt _ _) fun h => ?_
  refine readSeq (Emits.reads (add_emits w base.oneExt _ _)) fun high => Reads.pure w _ ?_
  intro addH mulH addL mulL hs hv n hp hb ha
  have next := next_state ha (hv n hp hb) hs
  refine ⟨next, ?_, ?_⟩
  · change eval w low = _
    rw [addL, mulL, ha.2.1, hb.1, lo_eval, next, pick_succ]
  · change eval w high = _
    rw [addH, mulH, ha.2.2, hb.1, hi_eval base, next, pick_succ]

private theorem start_reads {w : Word → UInt64} (base : BaseWords w) (xs : List UInt64) (n : Nat) :
    AccReads w xs n 0 start := by
  refine ⟨?_, eval_constant _ _, eval_constant _ _⟩
  ext
  simp [stateAt, start, base.zero]

theorem rounds_read {w : Word → UInt64} (base : BaseWords w) (p : Plan) (row : List Word)
    (bs : List Block) :
    Reads w (bs.zipIdx.foldlM (round p row) start) (fun a => ∀ n, PlanReads w n p →
      (∀ i (h : i < bs.length), BlockReads w n i bs[i]) → AccReads w (row.map w) n bs.length a) := by
  induction bs using List.reverseRecOn with
  | nil => exact Reads.pure w _ fun n _ _ => start_reads base _ n
  | append_singleton bs b ih =>
    rw [List.zipIdx_append, List.foldlM_append]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add, List.foldlM_cons, List.foldlM_nil, bind_pure]
    refine ih.bind (fun a => round_reads base p row a b bs.length) ?_
    intro a y ha hy n hp blocks
    have earlier (i : Nat) (h : i < bs.length) : BlockReads w n i bs[i] := by
      have e := blocks i (by simp; omega)
      rw [List.getElem_append_left h] at e
      exact e
    have last : BlockReads w n bs.length b := by simpa using blocks bs.length (by simp)
    rw [List.length_append, List.length_singleton]
    exact hy n hp last (ha n hp earlier)

theorem digest_reads {w : Word → UInt64} (base : BaseWords w) (a b : Val) :
    Reads w (Spec.VerifierCircuit.Merkle.digest (a,b)) (fun d =>
      d.map w = #v[(eval w a).c0.lane,(eval w a).c1.lane,(eval w a).c2.lane,(eval w b).c0.lane]) := by
  unfold Spec.VerifierCircuit.Merkle.digest
  refine readSeq (limbs_reads w base.oneExt a) fun x => ?_
  refine readSeq (limbs_reads w base.oneExt b) fun y => Reads.pure w _ ?_
  intro hy hx
  rw [← hx, ← hy]
  ext j hj
  interval_cases j <;> simp [readExt]

/-- Reading every scheduled block ties the final packed values to the pure selector. -/
theorem selected_reads : SelectedReads := by
  intro p row w base len count
  refine (rounds_read base p row p.blocks).bind (fun a => digest_reads base a.2.1 a.2.2) ?_
  intro a d ha hd n hp
  have blocks (i : Nat) (h : i < p.blocks.length) : BlockReads w n i p.blocks[i] := by
    simpa only [List.get_eq_getElem, List.getElem_range] using hp.2.2.get (by simpa [count] using h) h
  have r := ha n hp blocks
  rw [hd, r.2.1, r.2.2, selected, List.length_map, len, count]

end VerifierCircuit.Proof.LeafSelected
